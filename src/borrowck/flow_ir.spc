// Core IR borrow-check driver, universal-region checker, drop-elaboration bridge, and diagnostic
// emitter. Orchestrates per-body lowering (`bc_ir_lower`), feature-gated analysis (`bc_run_stages`),
// drop elaboration (`bc_elaborate`), and deduplicated error emission (`bc_ir_analyze`). Any body
// that fails to lower emits a hard error so no body goes unchecked.
import lexer::token as tok;
import stdlib;
import ast::ast as *;
import module::loader as loader;
import typechecker::typechecker as tc;
import borrowck::borrowck as bck;
import ir::core as ir;
import ir::contracts as ir_ct;
import ir::lower as irl;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;
import borrowck::loans as bln;
import ir::drops as ird;
import ir::tailcall as irt;
import ir::recursion as recur;
import ir::inline as inl;
import ir::print as irp;
import ir::verify as irv;
import emit::probe as prb;
import utils::errors as diag;
import utils::diag_codes as dc;

/// Borrow-pass probe regions for `SC_BORROW_STATS` (indices must stay `< prb::P_COUNT`).
pub(package) const BP_LOWER: usize = 0;
pub(package) const BP_REPLAY: usize = 1;
pub(package) const BP_FOREST: usize = 2;
pub(package) const BP_FACTS: usize = 3;
pub(package) const BP_CFG: usize = 4;
pub(package) const BP_LIVE: usize = 5;
pub(package) const BP_MOVES: usize = 6;
pub(package) const BP_SOLVER: usize = 7;
pub(package) const BP_RULES: usize = 8;
pub(package) const BP_EMIT: usize = 9;
pub(package) const BP_SETUP: usize = 10;
pub(package) const BP_DECL: usize = 11;
pub(package) const BP_REACH: usize = 12;
pub(package) const BP_DROPS: usize = 13;
pub(package) const BP_PUBLISH: usize = 14;
pub(package) const BP_KEEP: usize = 15;
pub(package) const BP_TAIL: usize = 16;
const BP_NAMES: [str<'static>; 17] = [
    "lower",
    "replay",
    "forest",
    "facts",
    "cfg",
    "liveness",
    "moves",
    "solver",
    "rules",
    "emit",
    "setup",
    "decl",
    "reach",
    "drops",
    "publish",
    "keep",
    "tail",
];
static_assert(BP_TAIL + 1 == 17, "one name per borrow region");
static_assert(BP_TAIL < prb::P_COUNT, "the borrow regions fit the probe");

pub(package) const BT_BODIES: usize = 0;
pub(package) const BT_BORING: usize = 1;
pub(package) const BT_MV_SKIP: usize = 2;
pub(package) const BT_LV_SKIP: usize = 3;
pub(package) const BT_CFG_SKIP: usize = 4;
pub(package) const BT_LOANS: usize = 5;
pub(package) const BT_PATHS: usize = 6;
pub(package) const BT_POINTS: usize = 7;
pub(package) const BT_BLOCKS: usize = 8;
pub(package) const BT_LOCALS: usize = 9;
pub(package) const BT_PLACES: usize = 10;
pub(package) const BT_PROJS: usize = 11;
pub(package) const BT_STMTS: usize = 12;
pub(package) const BT_LOAN_SKIP: usize = 13;
pub(package) const BT_GENERIC_HELD: usize = 14;
pub(package) const BT_TRIMS: usize = 15;
pub(package) const BT_TAPE: usize = 16;
pub(package) const BT_IR_BYTES: usize = 17;
pub(package) const BT_TY_SLOTS: usize = 18;
pub(package) const BT_ELAB: usize = 19;
pub(package) const BT_DROPS: usize = 20;
pub(package) const BT_COUNT: usize = 21;
const TP_KINDS: usize = 32;
const TOP_N: usize = 8;

/// Per-worker borrow-check profiling counters, tape histogram, and slowest-body leaderboard.
/// Merged across worker threads into the driver report via `merge`.
pub(package) struct BcStats {
    pub(package) pr: prb::Probe,
    pub(package) t: Array<u64, BT_COUNT>, // `BT_*` counters
    pub(package) top_ns: Array<u64, TOP_N>, // descending body check durations in ns
    pub(package) top_id: Array<u64, TOP_N>, // packed `module << 32 | node`
    pub(package) top_sz: Array<u64, TOP_N>, // packed `blocks << 32 | points`
    pub(package) tape: Array<u64, TP_KINDS>,
    pub(package) all: bool,
    pub(package) body_ns: Vector<u64>,
    pub(package) lower_ns: Vector<u64>,
}

extend BcStats {
    pub(package) fn new(on: bool, mem: bool) BcStats {
        return BcStats {
            pr: prb::Probe::new(on, mem),
            t: Array::<u64, BT_COUNT>::new(),
            top_ns: Array::<u64, TOP_N>::new(),
            top_id: Array::<u64, TOP_N>::new(),
            top_sz: Array::<u64, TOP_N>::new(),
            tape: Array::<u64, TP_KINDS>::new(),
        };
    }

    const fn top_insert(self: &mut Self, ns: u64, id: u64, sz: u64) {
        if ns <= self.top_ns[TOP_N - 1] {
            return;
        }
        let mut k = TOP_N - 1;
        while k > 0 && self.top_ns[k - 1] < ns {
            self.top_ns[k] = self.top_ns[k - 1];
            self.top_id[k] = self.top_id[k - 1];
            self.top_sz[k] = self.top_sz[k - 1];
            k -= 1;
        }
        self.top_ns[k] = ns;
        self.top_id[k] = id;
        self.top_sz[k] = sz;
    }

    pub(package) fn merge(self: &mut Self, o: &BcStats) {
        self.pr.merge(&o.pr);
        for k in 0..BT_COUNT {
            self.t[k] += o.t[k];
        }
        for k in 0..TOP_N {
            self.top_insert(o.top_ns[k], o.top_id[k], o.top_sz[k]);
        }
        for k in 0..TP_KINDS {
            self.tape[k] += o.tape[k];
        }
        for k in 0..o.body_ns.len() {
            self.body_ns.push(o.body_ns[k]);
        }
        for k in 0..o.lower_ns.len() {
            self.lower_ns.push(o.lower_ns[k]);
        }
    }

    pub(package) const fn tally_ir(self: &mut Self, lw: &irl::Lowerer) {
        let b = &lw.body;
        for i in 0..lw.tape.len() {
            self.tape[(lw.tape[i] >> 56) as usize % TP_KINDS] += 1;
        }
        self.t[BT_TAPE] += lw.tape.len() as u64;
        self.t[BT_IR_BYTES] += (b.locals_len() * sizeof(ir::LocalDecl) + b.blocks_len() * sizeof(ir::BasicBlock) + b.stmts_len() * sizeof(ir::Statement) + b.places_len() * sizeof(ir::Place) + b.projs_len() * sizeof(ir::Projection) + b.operands_len() * sizeof(ir::Operand) + b.rvalues_len() * sizeof(ir::Rvalue) + b.consts_len() * sizeof(ir::Constant) + (b.oper_pool_len() + b.dest_pool_len() + b.targ_pool.len()) * 4 + (b.switch_pool_len() + b.user_moves.len()) * 8 + b.asms.len() * sizeof(ir::AsmRec) + b.asm_spans.len() * sizeof(tok::Span)) as u64;
        self.t[BT_TY_SLOTS] += (b.locals_len() + b.places_len() + b.projs_len() + b.operands_len() + b.consts_len() + b.targ_pool.len() + b.rvalues_len()) as u64;
    }

    pub(package) fn report(self: &Self, ctx: &BorrowCtx, out: &mut String) {
        let names: []str = BP_NAMES;
        self.pr.report_regions(out, "borrow-probe", names);
        let t = &self.t;
        out.format_into(
            "  bodies {}: every stage skipped {}, loans skipped {}, held by generics {}, scratch trims {}, moves skipped {}, liveness skipped {}, cfg skipped {}, elaborated {} ({} drops)\n",
            t[BT_BODIES],
            t[BT_BORING],
            t[BT_LOAN_SKIP],
            t[BT_GENERIC_HELD],
            t[BT_TRIMS],
            t[BT_MV_SKIP],
            t[BT_LV_SKIP],
            t[BT_CFG_SKIP],
            t[BT_ELAB],
            t[BT_DROPS],
        );
        out.format_into(
            "  sizes: blocks {}, statements {}, locals {}, places {}, projections {}, points {}, move paths {}, loans {}\n",
            t[BT_BLOCKS],
            t[BT_STMTS],
            t[BT_LOCALS],
            t[BT_PLACES],
            t[BT_PROJS],
            t[BT_POINTS],
            t[BT_PATHS],
            t[BT_LOANS],
        );
        out.format_into(
            "  lowered: {} KiB of Core IR, {} type slots; tape {} entries ({} KiB):",
            t[BT_IR_BYTES] >> 10,
            t[BT_TY_SLOTS],
            t[BT_TAPE],
            t[BT_TAPE] * 8 >> 10,
        );
        for k in 0..TP_KINDS {
            if self.tape[k] == 0 {
                continue;
            }
            out.format_into(" {}={}", k, self.tape[k]);
        }
        out.push_str("\n  slowest bodies (module:node ms blocks/points):");
        for k in 0..TOP_N {
            if self.top_ns[k] == 0 {
                break;
            }
            out.format_into(
                " {}:{} {:.2} {}/{}",
                self.top_id[k] >> 32,
                self.top_id[k] & 0xFFFFFFFFu64,
                self.top_ns[k] as f64 / 1000000.0,
                self.top_sz[k] >> 32,
                self.top_sz[k] & 0xFFFFFFFFu64,
            );
        }
        out.format_into(
            "\n  retained scratch: forest {} KiB, facts {} KiB, cfg {} KiB, liveness {} KiB, moves {} KiB, solver {} KiB, drops {} KiB, lowerer pool {} entries\n",
            ctx.forest.scratch_bytes() >> 10,
            ctx.facts.scratch_bytes() >> 10,
            ctx.cfg.scratch_bytes() >> 10,
            ctx.liveness.scratch_bytes() >> 10,
            ctx.moves.scratch_bytes() >> 10,
            ctx.solver.scratch_bytes() >> 10,
            ctx.el.scratch_bytes() >> 10,
            ctx.lower_pool.len(),
        );
    }
}

/// Deduplicated borrow/move/lifetime diagnostic buffered before sorting and reporting.
pub(package) struct FlowErr {
    pub(package) start: u32, // span start byte offset
    pub(package) len: u32, // span length in bytes
    pub(package) note_start: u32, // optional secondary note span start
    pub(package) note_len: u32, // 0 when no secondary note span
    pub(package) cat: u8, // `CAT_*` deduplication category
    pub(package) msg: String,
    pub(package) note_msg: String,
}

/// Reusable nesting stacks for walk-tape replay; `pre` and `acc` are depth-indexed slots (never popped).
pub(package) struct RepSt {
    pub(package) bms: Vector<u32>,
    pub(package) les: Vector<i32>,
    pub(package) mbm: Vector<u32>,
    pub(package) pre: Vector<tc::FlowState>,
    pub(package) acc: Vector<tc::FlowState>,
    pub(package) seg: Vector<u64>,
    pub(package) fdepth: usize,
}

extend RepSt {
    pub(package) const fn new() RepSt {
        return RepSt {};
    }

    pub(package) fn reset(self: &mut Self) {
        self.bms.truncate(0);
        self.les.truncate(0);
        self.mbm.truncate(0);
        self.seg.truncate(0);
        self.fdepth = 0;
    }
}

// Universal-region limits and bit encodings: region 0 is `'static`, up to 64 regions fit in one u64 mask.
const UNI_MAX: usize = 64;
const UNI_NONE: u32 = 0xFFFFFFFF;
const UNI_UNSOURCED: u32 = 0xFFFFFFFE;
const UNI_SLOTS_MAX: u32 = 64;
const UK_GEN: u64 = 1u64 << 62;
const UK_EL: u64 = 1u64 << 61;
const UK_STATIC: u64 = 1u64 << 60;
const UK_OPQ: u64 = 1u64 << 59;
const UK_TY: u64 = 1u64 << 58;
const UK_ANY: u64 = 1u64 << 57;
const UA_BEHIND: u64 = 1u64 << 16;
const UA_CO: u64 = 1u64 << 17;
const UA_CONTRA: u64 = 1u64 << 18;
const POS_NONE: u32 = 0xFFFFFFFF;
const POS_STATIC: u32 = 0xFFFFFFFE;
const EM_NONE: u64 = 0xFFFFFFFFFFFFFFFF;
const EM_COARSE: u64 = 0xFFFFFFFFFFFFFFFE;

// Enclosing function-type signature context used when resolving outer lifetime positions in `UniSt`.
struct UniOuter {
    fy: *const Ty, // enclosing callable `Ty`
    kp: u32, // base position offset for outer lifetime keys
    k0: usize, // start index in `UniSt.keys`
}

// Per-signature lifetime-class cursor used by `bc_uni_call_keys` to map argument and return slots
// to universal-region keys (`UK_*`) and variance flags (`UA_*`).
struct UniSig {
    fy: *const Ty, // callee function/closure `Ty`
    kpos: u32, // current lifetime position index
    ncls: u32, // number of lifetime equivalence classes in the signature
    single: bool, // true when signature has a single elided input lifetime
    gk: u64, // generic-argument key tag
    k0: usize, // base offset in `UniSt.keys`
    vf: u64, // accumulated variance/indirection bits (`UA_*`)
    slot: u32, // current parameter/return slot index
}

/// Reusable scratch for the universal-region check; region 0 is `'static`, other regions are
/// named signature lifetimes or elided input positions.
pub(package) struct UniSt {
    pub(package) names: Vector<tok::Span>,
    pub(package) ol: Vector<u64>,
    pub(package) pos: Vector<u64>,
    pub(package) base: Vector<u32>,
    pub(package) cnt: Vector<u32>,
    pub(package) opq: Vector<bool>,
    pub(package) st: Vector<u64>,
    pub(package) sk: Vector<u64>,
    pub(package) cv: Vector<bool>,
    pub(package) gen: Vector<bool>,
    pub(package) vr: Vector<u8>,
    pub(package) phl: Vector<u32>,
    pub(package) emap: Vector<u64>,
    pub(package) pairs: Vector<u64>,
    pub(package) keys: Vector<u64>,
    pub(package) bind: Vector<u64>,
    pub(package) ka: Vector<u64>,
    pub(package) kof: Vector<u32>,
    pub(package) wargs: Vector<TypeId>,
    pub(package) wdecl: DefId,
    pub(package) pa: Vector<u32>,
    pub(package) pb: Vector<u32>,
    pub(package) pc: Vector<u32>,
    pub(package) toks: Vector<u64>,
    pub(package) start: Vector<u32>,
    pub(package) edges: Vector<u32>,
    pub(package) queue: Vector<u32>,
    pub(package) queued: Vector<bool>,
    pub(package) first: u32,
    pub(package) m0: u64,
    pub(package) m1: u64,
    pub(package) look: bool,
    pub(package) over: bool,
}

extend UniSt {
    pub(package) const fn new() UniSt {
        return UniSt { wdecl: DefId { module: 0, node: NODE_NONE }, first: UNI_NONE };
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        let words = self.ol.capacity() + self.pos.capacity() + self.st.capacity() + self.sk.capacity() + self.emap.capacity() + self.pairs.capacity() + self.keys.capacity() + self.bind.capacity() + self.ka.capacity() + self.toks.capacity();
        let halves = self.kof.capacity() + self.base.capacity() + self.cnt.capacity() + self.phl.capacity() + self.wargs.capacity() + self.pa.capacity() + self.pb.capacity() + self.pc.capacity() + self.start.capacity() + self.edges.capacity() + self.queue.capacity();
        return (self.names.capacity() * sizeof(tok::Span) + words * sizeof(u64) + halves * sizeof(u32) + self.opq.capacity() + self.cv.capacity() + self.gen.capacity() + self.vr.capacity() + self.queued.capacity()) as u64;
    }

    const fn mark(self: &mut Self, r: u32, behind: bool) {
        if behind {
            self.m1 = self.m1 | 1u64 << r as u64;
        } else {
            self.m0 = self.m0 | 1u64 << r as u64;
        }
    }

    const fn fails(self: &Self, rs: u64, s: u64) bool {
        if rs == 0 || s == 0 {
            return false;
        }
        for r in 0..self.names.len() {
            if (rs >> r as u64 & 1u64) != 0 && (self.ol[r] & s) != s {
                return true;
            }
        }
        return false;
    }

    fn pair(self: &mut Self, src: u32, dst: u32) {
        if src < POS_STATIC && dst < POS_STATIC {
            self.pairs.push(src as u64 << 32 | dst as u64);
        }
    }

    const fn fails_at_vr(self: &Self, rs: u64, s: usize, v: u8) bool {
        let sk = self.sk[s];
        if v != 1 && self.fails(rs, sk) {
            return true;
        }
        if v == 0 || rs == 0 || sk == 0 {
            return false;
        }
        for r in 0..self.names.len() {
            if (sk >> r as u64 & 1u64) != 0 && (self.ol[r] & rs) != rs {
                return true;
            }
        }
        return false;
    }

    const fn typed(self: &Self, rs: u64, s: usize) u64 {
        if self.gen[s] {
            return rs & ~self.sk[s];
        }
        return rs;
    }

    const fn all(self: &Self, o: u32) u64 {
        let mut rs: u64 = 0;
        for i in 0..self.cnt[o as usize] {
            rs = rs | self.st[(self.base[o as usize] + i) as usize];
        }
        return rs;
    }

    fn fresh(self: &mut Self, nm: tok::Span) u32 {
        if self.names.len() >= UNI_MAX {
            self.over = true;
            return UNI_NONE;
        }
        let r = self.names.len() as u32;
        self.names.push(nm);
        self.ol.push(1u64 << r as u64);
        return r;
    }
}

/// Reusable per-worker borrow-pipeline context: holds pooled analysis scratch, `lower_pool`,
/// optional `keep` (adopted bodies for emission) and `recur` (LSP recursion summarizer).
/// `built`, `have_cfg`, and `have_moves` record which stages ran for the current body.
pub(package) struct BorrowCtx {
    pub(package) forest: bmp::MoveForest,
    pub(package) facts: bfx::BodyFacts,
    pub(package) cfg: bdf::Cfg,
    pub(package) liveness: bdf::Liveness,
    pub(package) moves: bdf::MoveFlow,
    pub(package) solver: bln::Solver,
    pub(package) alt: bln::Solver,
    pub(package) el: ird::ElabCtx,
    pub(package) ft: u32,
    pub(package) built: bool,
    pub(package) have_cfg: bool,
    pub(package) have_moves: bool,
    pub(package) cap_spans: Vector<u32>,
    pub(package) rep: RepSt,
    pub(package) escaping: Vector<u32>,
    pub(package) uni: UniSt,
    pub(package) lower_pool: Vector<irl::Lowerer>,
    pub(package) keep: *mut irl::Keep,
    pub(package) recur: *mut recur::Summarizer,
    pub(package) st: BcStats,
    pub(package) validate: bool,
    pub(package) elaborate: bool,
}

/// Retained scratch cap across bodies; bodies exceeding this trigger a pool release afterward.
pub(package) const BC_SCRATCH_BUDGET: u64 = 8u64 << 20;

extend BorrowCtx {
    pub(package) const fn scratch_bytes(self: &Self) u64 {
        let mut pool: u64 = 0;
        for i in 0..self.lower_pool.len() {
            pool += self.lower_pool.at(i).retained_bytes();
        }
        return pool + self.forest.scratch_bytes() + self.facts.scratch_bytes() + self.cfg.scratch_bytes() + self.liveness.scratch_bytes() + self.moves.scratch_bytes() + self.solver.scratch_bytes() + self.alt.scratch_bytes() + self.el.scratch_bytes() + self.uni.scratch_bytes();
    }

    fn trim_scratch(self: &mut Self) {
        if self.scratch_bytes() <= BC_SCRATCH_BUDGET {
            return;
        }
        self.forest = bmp::MoveForest::empty();
        self.facts = bfx::BodyFacts::empty();
        self.cfg = bdf::Cfg::empty();
        self.liveness = bdf::Liveness::empty();
        self.moves = bdf::MoveFlow::empty();
        self.solver = bln::Solver::empty();
        self.alt = bln::Solver::empty();
        self.el = ird::ElabCtx::empty();
        self.uni = UniSt::new();
        self.lower_pool = Vector::<irl::Lowerer>::new();
        if self.st.pr.on {
            self.st.t[BT_TRIMS] += 1;
        }
    }

    fn ensure_cfg(self: &mut Self, body: &ir::CoreBody) {
        if !self.have_cfg {
            let t = self.st.pr.start();
            self.cfg.build_into(body);
            self.have_cfg = true;
            self.st.pr.stop(BP_CFG, t);
        }
    }

    fn ensure_moves(self: &mut Self, body: &ir::CoreBody) {
        if !self.have_moves {
            let t = self.st.pr.start();
            self.moves.build_into(body, &self.forest, &self.facts, &self.cfg);
            self.have_moves = true;
            self.st.pr.stop(BP_MOVES, t);
        }
    }

    pub(package) fn new() BorrowCtx {
        return BorrowCtx {
            forest: bmp::MoveForest::empty(),
            facts: bfx::BodyFacts::empty(),
            cfg: bdf::Cfg::empty(),
            liveness: bdf::Liveness::empty(),
            moves: bdf::MoveFlow::empty(),
            solver: bln::Solver::empty(),
            alt: bln::Solver::empty(),
            el: ird::ElabCtx::empty(),
            rep: RepSt::new(),
            uni: UniSt::new(),
            st: BcStats::new(false, false),
            validate: stdlib::getenv("SC_BC_VALIDATE") != null,
        };
    }
}

fn bc_lw_take(ctx: &mut BorrowCtx, pkg: *const loader::Package, m: ModuleId, owner: NodeId) irl::Lowerer {
    switch ctx.lower_pool.pop() {
        Some(lw) => {
            let mut l = lw;
            l.retarget(m);
            return l;
        },
        _ => {},
    }
    return irl::Lowerer::new(pkg, m, owner);
}

/// Over-approximating CoreBody feature bits gating which borrowck stages must run.
pub(package) const FT_CARRIER: u32 = 1; // local carries a borrow or is an untyped temp
pub(package) const FT_BORROWED_PARAM: u32 = 2; // parameter carries a borrow
pub(package) const FT_BORROW_OP: u32 = 4; // borrow/addr/slice/dyn/closure op or `'static`-ref call
pub(package) const FT_GENERIC: u32 = 8; // non-concrete generic type present
pub(package) const FT_OWNED: u32 = 16; // owning (`Free`) local present
pub(package) const FT_UNINIT: u32 = 32; // uninitialized local declaration present
pub(package) const FT_UNKNOWN: u32 = 64; // unrecognized rvalue kind (forces full analysis)

/// Summarize `body`'s feature bits for stage-skip gating (`loan_skip`, `stage_skip`).
pub(package) fn body_features(ow: &mut bfx::Owner, body: &ir::CoreBody) u32 {
    let m = body.module;
    let mut ft: u32 = 0;
    if body.has_uninit_decl {
        ft = ft | FT_UNINIT;
    }
    let nargs_end = body.returns + body.args;
    for l in 0..body.locals_len() {
        let ld = body.local(l as u32);
        if ld.ty == TYPE_NONE {
            if ld.storage == ir::LS_TEMP {
                ft = ft | FT_CARRIER;
            }
            continue;
        }
        if !ow.ast_of(m).type_concrete(ld.ty) {
            ft = ft | FT_GENERIC;
        }
        if ow.carries(m, ld.ty) {
            ft = ft | FT_CARRIER;
            if ld.storage == ir::LS_ARG && l as u32 >= body.returns && l as u32 < nargs_end {
                ft = ft | FT_BORROWED_PARAM;
            }
        }
        if ow.owns(body.owner, m, ld.ty) {
            ft = ft | FT_OWNED;
        }
    }
    for r in 0..body.rvalues_len() {
        let k = body.rvalue(r as u32).kind;
        if k == ir::RV_REF || k == ir::RV_ADDR || k == ir::RV_SLICE || k == ir::RV_DYN || k == ir::RV_CLOSURE {
            ft = ft | FT_BORROW_OP;
        } else if k > ir::RV_SIMD {
            ft = ft | FT_UNKNOWN;
        }
    }
    if loan_skip(ft) {
        for bi in 0..body.blocks_len() {
            let t = body.block(bi as u32).term;
            if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && t.args_len != 0 && ow.takes_static_ref(t.callee) {
                ft = ft | FT_BORROW_OP;
                break;
            }
        }
    }
    return ft;
}

pub(package) const fn loan_skip(ft: u32) bool {
    return (ft & (FT_CARRIER | FT_BORROWED_PARAM | FT_BORROW_OP | FT_GENERIC | FT_UNKNOWN)) == 0;
}

pub(package) const fn stage_skip(ft: u32) bool {
    return loan_skip(ft) && (ft & (FT_OWNED | FT_UNINIT)) == 0;
}

/// Run move-forest, fact-generation, CFG, liveness, move-flow, and loan-solver stages for `body`,
/// skipping provably irrelevant stages unless `ctx.validate` (`SC_BC_VALIDATE`) is enabled.
pub(package) fn bc_run_stages(ow: &mut bfx::Owner, ctx: &mut BorrowCtx, body: &ir::CoreBody) {
    let ft = body_features(ow, body);
    let lskip = loan_skip(ft);
    let sskip = stage_skip(ft);
    let on9 = ctx.st.pr.on;
    let tb = if ctx.st.all {
        std::parallel::platform::now_ns()
    } else {
        0u64
    };
    if on9 {
        ctx.st.t[BT_BODIES] += 1;
        ctx.st.t[BT_BLOCKS] += body.blocks_len() as u64;
        ctx.st.t[BT_STMTS] += body.stmts_len() as u64;
        ctx.st.t[BT_LOCALS] += body.locals_len() as u64;
        ctx.st.t[BT_PLACES] += body.places_len() as u64;
        ctx.st.t[BT_PROJS] += body.projs_len() as u64;
        if sskip {
            ctx.st.t[BT_BORING] += 1;
        } else if lskip {
            ctx.st.t[BT_LOAN_SKIP] += 1;
        }
        if (ft & FT_GENERIC) != 0 && loan_skip(ft & ~FT_GENERIC) {
            ctx.st.t[BT_GENERIC_HELD] += 1;
        }
    }
    ctx.ft = ft;
    ctx.built = false;
    ctx.have_cfg = false;
    ctx.have_moves = false;
    if sskip && !ctx.validate {
        ctx.moves.errs.truncate(0);
        ctx.solver.errs.truncate(0);
        return;
    }
    let t0 = ctx.st.pr.start();
    ctx.forest.build_into(body);
    ctx.built = true;
    let t1 = ctx.st.pr.start();
    ctx.st.pr.stop(BP_FOREST, t0);
    ow.generate_into(body, &ctx.forest, &mut ctx.facts, !lskip || ctx.validate);
    ctx.st.pr.stop(BP_FACTS, t1);
    if ctx.validate {
        assert(ctx.facts.block_base.len() == body.blocks_len());
        if lskip {
            assert(ctx.facts.loans.len() == 0);
        }
        if sskip {
            assert(ctx.facts.nmoves == 0);
        }
    }
    let lv_need = ctx.facts.loans.len() != 0;
    let mv_need = body.has_uninit_decl || ctx.facts.nmoves != 0;
    if lv_need || mv_need {
        ctx.ensure_cfg(body);
    }
    if ctx.facts.drop_uses.len() != 0 {
        if mv_need {
            ctx.ensure_moves(body);
            ow.mark_covered(body.module, &mut ctx.forest);
        }
        for i in 0..ctx.facts.drop_uses.len() {
            let du = *ctx.facts.drop_uses.at(i);
            let runs = !mv_need || ctx.moves.holds_at(&ctx.forest, &ctx.facts, du.block, du.point, du.path);
            ctx.facts.drop_use(i, runs);
        }
    }
    if lv_need {
        let t3 = ctx.st.pr.start();
        ctx.cfg.build_preds();
        ctx.liveness.build_into(&ctx.facts, &ctx.cfg);
        ctx.st.pr.stop(BP_LIVE, t3);
    }
    if mv_need {
        ctx.ensure_moves(body);
    } else {
        ctx.moves.errs.truncate(0);
    }
    let t5 = ctx.st.pr.start();
    ctx.solver.build_into(body, &ctx.facts, &ctx.cfg, &ctx.liveness);
    ctx.st.pr.stop(BP_SOLVER, t5);
    if ctx.validate {
        ctx.alt.build_rows(body, &ctx.facts, &ctx.cfg, &ctx.liveness, !ctx.solver.sparse);
        if ctx.solver.sparse {
            ctx.solver.assert_agrees(&mut ctx.alt);
        } else {
            ctx.alt.assert_agrees(&mut ctx.solver);
        }
        if lv_need || mv_need {
            assert(ctx.cfg.nblocks as usize == body.blocks_len());
        }
        if sskip {
            assert(ctx.moves.errs.len() == 0);
            assert(ctx.solver.errs.len() == 0);
        }
        bc_validate_facts(ctx, body, lv_need, mv_need);
    }
    if on9 {
        ctx.st.t[BT_LOANS] += ctx.facts.loans.len() as u64;
        ctx.st.t[BT_PATHS] += ctx.forest.paths.len() as u64;
        ctx.st.t[BT_POINTS] += ctx.facts.npoints;
        if !mv_need {
            ctx.st.t[BT_MV_SKIP] += 1;
        }
        if !lv_need {
            ctx.st.t[BT_LV_SKIP] += 1;
        }
        if !lv_need && !mv_need {
            ctx.st.t[BT_CFG_SKIP] += 1;
        }
        let dt = std::parallel::platform::now_ns() - t0.ns;
        ctx.st.top_insert(
            dt,
            body.module as u64 << 32 | body.owner.node as u64,
            body.blocks_len() as u64 << 32 | ctx.facts.npoints as u64,
        );
    }
    if ctx.st.all {
        ctx.st.body_ns.push(body.module as u64 << 32 | body.owner.node as u64);
        ctx.st.body_ns.push(std::parallel::platform::now_ns() - tb);
    }
}

fn bc_validate_facts(ctx: &BorrowCtx, body: &ir::CoreBody, lv_need: bool, mv_need: bool) {
    let nl = body.locals_len();
    for p in 0..ctx.forest.paths.len() {
        let mp = ctx.forest.paths.at(p);
        if p < nl {
            assert(mp.parent == bmp::MP_NONE && mp.base as usize == p, "a root path per local");
        } else {
            assert(mp.parent != bmp::MP_NONE && mp.parent as usize < p, "a child path follows its parent");
            assert(ctx.forest.paths.at(mp.parent as usize).base == mp.base, "a path shares its parent's local");
        }
    }
    let nb = body.blocks_len() as u32;
    let nedges = ctx.cfg.succ.len() as u32;
    if mv_need {
        let np = ctx.forest.paths.len() as u32;
        let mut w = (np + 63) / 64;
        if w == 0 {
            w = 1;
        }
        assert(ctx.moves.npaths == np && ctx.moves.words == w, "init rows sized by the path count");
        assert(ctx.moves.mi.len() as u32 == nb * w && ctx.moves.di.len() as u32 == nb * w, "one init row per block");
    }
    for l in 0..ctx.facts.loans.len() {
        let ln = ctx.facts.loans.at(l);
        assert(ln.place as usize < body.places_len(), "a loan borrows a place of the body");
        let mut bi: usize = 0;
        while bi + 1 < ctx.facts.block_base.len() && ctx.facts.block_base[bi + 1] <= ln.issued_at {
            bi += 1;
        }
        let blk = body.block_ref(bi as u32);
        let si = (ln.issued_at - ctx.facts.block_base[bi]) / 2;
        if si == blk.stmt_len {
            assert(blk.term.kind == ir::TM_CALL, "a terminator loan is a call's implicit borrow");
        } else {
            let st = body.stmt_ref(blk.stmt_start + si);
            assert(st.kind == ir::ST_ASSIGN, "a statement loan is issued by a store");
            let rk = body.rvalue_ref(st.rvalue).kind;
            assert(
                rk == ir::RV_REF || rk == ir::RV_USE || rk == ir::RV_SLICE || rk == ir::RV_CLOSURE || rk == ir::RV_AGGREGATE,
                "a loan issues at a borrow operation",
            );
        }
    }
    for e in 0..ctx.solver.errs.len() {
        let er = ctx.solver.errs.at(e);
        assert(er.loan as usize < ctx.facts.loans.len(), "a borrow error names a loan of the body");
        assert(er.point < ctx.facts.npoints, "a borrow error sits at a point of the body");
    }
    if lv_need {
        assert(ctx.liveness.pushes <= nb + 2 * nedges * nl as u32, "the liveness fixpoint stays within its bound");
    }
}

/// Elaborate drops into `body` in place and stamp `body.elaborated` / `body.inline_size_ok`.
/// Reuses stages left in `ctx` by `bc_run_stages` when present.
pub(package) fn bc_elaborate(ow: &mut bfx::Owner, ctx: &mut BorrowCtx, body: &mut ir::CoreBody, verify: bool) {
    let te = ctx.st.pr.start();
    body.inline_size_ok = inl::callee_size_ok(body, ow.p());
    body.elaborated = true;
    let want = (ctx.ft & FT_OWNED) != 0 || ird::assign_may_schedule(ow, body);
    if !want && !ctx.validate {
        ctx.st.pr.stop(BP_DROPS, te);
        return;
    }
    if !ctx.built {
        ctx.forest.build_into(body);
        ow.generate_into(body, &ctx.forest, &mut ctx.facts, false);
        ctx.built = true;
    }
    ctx.ensure_cfg(body);
    ctx.ensure_moves(body);
    ird::elaborate_into(ow, body, &ctx.forest, &ctx.facts, &ctx.moves, &mut ctx.el);
    if ctx.validate && !want {
        assert(ctx.el.sched.drops.len() == 0, "a body outside the schedule gate schedules nothing");
    }
    if ctx.el.sched.drops.len() != 0 {
        ird::insert_drops(body, &mut ctx.el, &ctx.forest);
        if ctx.st.pr.on {
            ctx.st.t[BT_ELAB] += 1;
            ctx.st.t[BT_DROPS] += ctx.el.sched.drops.len() as u64;
        }
    }
    if ctx.validate && verify {
        bc_validate_elaborated(ow, body);
    }
    ctx.st.pr.stop(BP_DROPS, te);
}

/// Verify IR invariants and drop-once soundness on an elaborated body; aborts on failure (`SC_BC_VALIDATE`).
pub(package) fn bc_validate_elaborated(ow: &mut bfx::Owner, body: &ir::CoreBody) {
    let mut v = irv::verify(body, ow.ast_of(body.module).type_bound(), ow.pkg);
    if v.len() == 0 {
        v = ird::verify_drops(ow, body);
    }
    if v.len() != 0 {
        let file = ow.p().modules.at(body.module as usize).file.as_str();
        let text = irp::print_body(body);
        eprintln(
            "SC_BC_VALIDATE: elaborated body {}:{} ({}) fails `{}`\n{}",
            body.module,
            body.owner.node,
            file,
            v,
            text.as_str(),
        );
        assert(false, "an elaborated body verifies and releases every value once");
    }
}

const fn cat_code(cat: u8) u16 {
    let codes: [u16; 23] = [
        dc::USE_OF_UNINITIALIZED,
        dc::USE_OF_MOVED,
        dc::USE_OF_FREED,
        dc::USE_OF_PARTIALLY_MOVED,
        dc::CAPTURE_OF_MOVED,
        dc::READ_WHILE_BORROWED,
        dc::ASSIGN_WHILE_BORROWED,
        dc::MOVE_WHILE_BORROWED,
        dc::FREE_WHILE_BORROWED,
        dc::CAPTURE_WHILE_BORROWED,
        dc::BORROW_CONFLICT,
        dc::DANGLING_REFERENCE,
        dc::ESCAPING_BORROW,
        dc::MOVE_OUT_OF_DEREFERENCE,
        dc::MOVE_OUT_OF_BORROWED_FIELD,
        dc::MOVE_OUT_OF_OWNING_AGGREGATE,
        dc::MOVE_OUT_OF_CLOSURE_CAPTURE,
        dc::MOVE_OUT_OF_CONST,
        dc::USE_OF_MOVED,
        dc::RETURN_OUTLIVES,
        dc::ESCAPING_BORROW,
        dc::REGION_ERROR,
        dc::BORROW_CHECK_LIMIT,
    ];
    if cat as usize >= 23 {
        return dc::REGION_ERROR;
    }
    return codes[cat as usize];
}

const CAT_UNINIT: u8 = 0;
const CAT_MOVED: u8 = 1;
const CAT_FREED: u8 = 2;
const CAT_PARTIAL: u8 = 3;
const CAT_CAP_MOVED: u8 = 4;
const CAT_C_READ: u8 = 5;
const CAT_C_ASSIGN: u8 = 6;
const CAT_C_MOVE: u8 = 7;
const CAT_C_FREE: u8 = 8;
const CAT_C_CAP: u8 = 9;
const CAT_C_ISSUE: u8 = 10;
const CAT_DANGLE: u8 = 11;
const CAT_ESCAPE: u8 = 12;
const CAT_F_DEREF: u8 = 13;
const CAT_F_REF: u8 = 14;
const CAT_F_WHOLE: u8 = 15;
const CAT_F_CAP: u8 = 16;
const CAT_F_CONST: u8 = 17;
const CAT_MOVED_PARAM: u8 = 18;
const CAT_U_RET: u8 = 19;
const CAT_U_STORE: u8 = 20;
const CAT_U_STATIC: u8 = 21;
const CAT_U_LIMIT: u8 = 22;

const fn bit_or_all(k: u32) u64 {
    if k >= 64 {
        return 0xFFFFFFFFFFFFFFFFu64;
    }
    return 1u64 << k as u64;
}

fn bc_subset_csr(f: &bfx::BodyFacts, forward: bool, st: &mut Vector<u32>, items: &mut Vector<u32>) {
    let no = f.norigins as usize;
    st.resize_default(no + 1);
    for e in 0..f.subsets.len() {
        let sb = *f.subsets.at(e);
        let k = ast::pick(forward, sb.from, sb.to) as usize;
        st.set(k + 1, st[k + 1] + 1);
    }
    for o in 0..no {
        st.set(o + 1, st[o + 1] + st[o]);
    }
    let mut cur = Vector::<u32>::with_capacity(no);
    for o in 0..no {
        cur.push(st[o]);
    }
    items.resize_default(f.subsets.len());
    for e in 0..f.subsets.len() {
        let sb = *f.subsets.at(e);
        let k = ast::pick(forward, sb.from, sb.to) as usize;
        items.set(cur[k] as usize, ast::pick(forward, e as u32, sb.from));
        cur.set(k, cur[k] + 1);
    }
}

fn bc_reach_backward(f: &bfx::BodyFacts, into: &mut Vector<bool>, stack: &mut Vector<u32>) {
    let mut st = Vector::<u32>::new();
    let mut src = Vector::<u32>::new();
    bc_subset_csr(f, false, &mut st, &mut src);
    while stack.len() != 0 {
        let x = stack[stack.len() - 1] as usize;
        stack.truncate(stack.len() - 1);
        for i in st[x]..st[x + 1] {
            let y = src[i as usize];
            if !into[y as usize] {
                into.set(y as usize, true);
                stack.push(y);
            }
        }
    }
}

extend tc::TypeChecker {
    fn bc_lower_err(self: &mut Self, lw: &irl::Lowerer, owner: NodeId) {
        if lw.err == irl::UNKNOWN_INTRINSIC_SLUG && self.pkg().bootstrap {
            return;
        }
        let sp = if lw.err_node != NODE_NONE {
            self.ast_ref().at_const(lw.err_node).span
        } else {
            self.ast_ref().at_const(owner).span
        };
        self.errors.emit_span(
            dc::CANNOT_BORROW_CHECK_BODY_UNSUPPORTED_CONSTRUCT,
            sp,
            format("cannot borrow-check this body: unsupported construct ({})", lw.err),
        );
        self.errors.note(format("this is a compiler limitation; please report it"));
    }

    /// Lower `fnid` and every transitively nested closure body into `bodies`, updating `mut_caps`.
    /// Return false if any body failed to lower (already diagnosed via `bc_lower_err`).
    pub(package) fn bc_ir_lower(self: &mut Self, fnid: NodeId, ctx: &mut BorrowCtx, bodies: &mut Vector<irl::Lowerer>) bool {
        let pkg = self.package as *const loader::Package;
        let m = self.cur_module();
        let mut lw = bc_lw_take(ctx, pkg, m, fnid);
        let tl0 = if ctx.st.all {
            std::parallel::platform::now_ns()
        } else {
            0u64
        };
        let lowered = lw.lower_fn(fnid);
        if tl0 != 0 {
            ctx.st.lower_ns.push(m as u64 << 32 | fnid as u64);
            ctx.st.lower_ns.push(std::parallel::platform::now_ns() - tl0);
        }
        if !lowered {
            self.bc_lower_err(&lw, fnid);
            ctx.lower_pool.push(lw);
            return false;
        }
        let mut cns = Vector::<NodeId>::new();
        let mut pars = Vector::<NodeId>::new();
        for c in 0..lw.closures.len() {
            cns.push(lw.closures[c]);
            pars.push(NODE_NONE);
        }
        bodies.push(lw);
        let mut ok = true;
        let mut i: usize = 0;
        while i < cns.len() {
            let cn = cns[i];
            let mut cl = bc_lw_take(ctx, pkg, m, cn);
            if cl.lower_closure_body(cn) {
                for c2 in 0..cl.closures.len() {
                    cns.push(cl.closures[c2]);
                    pars.push(cn);
                }
                bodies.push(cl);
            } else {
                self.bc_lower_err(&cl, cn);
                ctx.lower_pool.push(cl);
                ok = false;
            }
            i += 1;
        }
        for b in 0..bodies.len() {
            let bw = bodies.at(b);
            for k in 0..bw.mut_binds.len() {
                let d = bw.mut_binds[k];
                let mut c = bw.body.owner.node;
                loop {
                    let idx = self.tc_capture_index(c, d);
                    if idx >= 0 && !self.tc_value_owns(
                        self.ast_ref().type_of(
                            self.ast_ref().list(self.ast_ref().ext(c).closure.captures)[idx as usize],
                        ),
                    ) {
                        let old = self.ast_mut().ext_mut(c).closure.mut_caps as u64;
                        self.ast_mut().ext_mut(c).closure.mut_caps = (old | 1u64 << idx as u64) as u32;
                        let rc = switch self.ast_ref().closure_fact_ref(c) {
                            Some(cf) => cf.ref_caps,
                            None => panic("every checked closure has recorded facts"),
                        };
                        let _ = self.ast_mut().set_closure_caps(c, old | 1u64 << idx as u64, rc);
                    }
                    let mut p = NODE_NONE;
                    for j in 0..cns.len() {
                        if cns[j] == c {
                            p = pars[j];
                            break;
                        }
                    }
                    if p == NODE_NONE {
                        break;
                    }
                    c = p;
                }
            }
        }
        return ok;
    }

    /// Analyze `bodies` in inner-closure-first order so closure capture summaries precede enclosing
    /// bodies, appending deduplicated flow diagnostics to `out`.
    pub(package) fn bc_ir_analyze(
        self: &mut Self,
        ow: &mut bfx::Owner,
        bodies: &mut Vector<irl::Lowerer>,
        ctx: &mut BorrowCtx,
        out: &mut Vector<FlowErr>,
    ) {
        let mut seen = Vector::<u64>::new();
        let n = bodies.len();
        let mut order = Vector::<usize>::new();
        if n > 1 {
            order.reserve(n);
            let mut done = Vector::<bool>::new();
            done.resize_default(n);
            let mut stack = Vector::<u64>::new();
            for r in 0..n {
                if done[r] {
                    continue;
                }
                done.set(r, true);
                stack.push(r as u64 << 32);
                while stack.len() != 0 {
                    let top = stack[stack.len() - 1];
                    let b = (top >> 32) as usize;
                    let c = (top & 0xFFFFFFFFu64) as usize;
                    if c == bodies.at(b).closures.len() {
                        stack.truncate(stack.len() - 1);
                        order.push(b);
                        continue;
                    }
                    stack.set(stack.len() - 1, top + 1);
                    let cn = bodies.at(b).closures[c];
                    for cb in 0..n {
                        if !done[cb] && bodies.at(cb).body.owner.node == cn {
                            done.set(cb, true);
                            stack.push(cb as u64 << 32);
                            break;
                        }
                    }
                }
            }
        }
        let mut selfs: u32 = 0;
        let mut tcalls: u32 = 0;
        let mut clean = true;
        let f = self.icx.current_fn;
        let tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_RECURSE) != null;
        let tc_tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_CALL) != null;
        let convert = ctx.keep != null || ctx.elaborate || tagged || tc_tagged;
        for oi in 0..n {
            let b = if n > 1 {
                order[oi]
            } else {
                0usize
            };
            if ctx.st.pr.on {
                ctx.st.tally_ir(bodies.at(b));
            }
            let n0 = out.len();
            let td = ctx.st.pr.start();
            self.bc_gen_sigs(ow, &bodies.at(b).body);
            ctx.st.pr.stop(BP_DECL, td);
            self.bc_ir_body(ow, &bodies.at(b).body, ctx, &mut seen, out);
            if convert {
                let rejected = self.errors.errors.len() != self.err_wm || out.len() != n0 || ctx.moves.errs.len() != 0 || ctx.solver.errs.len() != 0;
                bc_elaborate(ow, ctx, &mut bodies.index_mut(b).body, !rejected);
                clean = clean && !rejected;
                if !rejected {
                    let tt = ctx.st.pr.start();
                    let (ds, dt) = self.bc_tail_calls(ow, ctx, &mut bodies.index_mut(b).body);
                    selfs += ds;
                    tcalls += dt;
                    ctx.st.pr.stop(BP_TAIL, tt);
                }
            }
            ctx.trim_scratch();
        }
        if tagged && clean && selfs == 0 {
            let nm = self.ast_ref().at_const(self.ast_ref().ext_name(f)).span;
            self.errors.emit_span(
                dc::TAIL_RECURSE_FUNCTION_NEVER_CALLS_ITSELF,
                nm,
                format(
                    "'@tail_recurse' function '{}' never calls itself",
                    diag::span_str(self.source, nm.start, nm.end),
                ),
            );
        }
        if tc_tagged && clean && selfs + tcalls == 0 {
            let nm = self.ast_ref().at_const(self.ast_ref().ext_name(f)).span;
            self.errors.emit_span(
                dc::TAIL_CALL_FUNCTION_HAS_NO_TAIL_CALL,
                nm,
                format("'@tail_call' function '{}' has no tail call", diag::span_str(self.source, nm.start, nm.end)),
            );
        }
    }

    fn bc_tail_calls(self: &mut Self, ow: &mut bfx::Owner, ctx: &mut BorrowCtx, body: &mut ir::CoreBody) (u32, u32) {
        let f = self.icx.current_fn;
        let m = self.cur_module();
        let tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_RECURSE) != null;
        let tc_tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_CALL) != null;
        if body.owner.node != f {
            let mut seen: u32 = 0;
            for bi in 0..body.blocks_len() {
                let t = &body.block_ref(bi as u32).term;
                if t.kind == ir::TM_CALL && t.callee.node == f && t.callee.module == m {
                    seen += 1;
                    if tagged {
                        self.bc_tail_err(
                            t.span,
                            format("the call is inside a closure, which runs in a frame of its own"),
                        );
                    }
                }
            }
            return seen, 0;
        }
        if body.contracts.len() != 0 {
            if tagged || tc_tagged {
                let mut conv = ir::CoreBody::compact_from(body);
                ir_ct::skip_contracts(&mut conv, false, ow.p().pat_checks_run(), null, false);
                return self.bc_tail_calls_on(ow, ctx, &mut conv, tagged, tc_tagged, false);
            }
            return 0, 0;
        }
        return self.bc_tail_calls_on(ow, ctx, body, tagged, tc_tagged, true);
    }

    fn bc_tail_calls_on(
        self: &mut Self,
        ow: &mut bfx::Owner,
        ctx: &mut BorrowCtx,
        body: &mut ir::CoreBody,
        tagged: bool,
        tc_tagged: bool,
        validate: bool,
    ) (u32, u32) {
        let mut misses = Vector::<irt::TailMiss>::new();
        let done = irt::convert(body, ow, &mut misses);
        if validate && done != 0 && ctx.validate {
            bc_validate_elaborated(ow, body);
        }
        if tagged {
            for i in 0..misses.len() {
                let ms = *misses.at(i);
                let why = self.bc_tail_reason(body, &ms, false);
                self.bc_tail_err(ms.span, why);
            }
        }
        let mut tcf: u32 = 0;
        if tc_tagged {
            let mut tm = Vector::<irt::TailMiss>::new();
            tcf = irt::check_tail_calls(body, ow, &mut tm);
            for i in 0..tm.len() {
                let ms = *tm.at(i);
                let why = self.bc_tail_reason(body, &ms, true);
                self.bc_tail_call_err(ms.span, why);
            }
        }
        return done + misses.len() as u32, tcf;
    }

    fn bc_tail_err(self: &mut Self, sp: tok::Span, why: String) {
        self.errors.emit_span(
            dc::TAIL_RECURSE_CALL_FUNCTION_ITSELF_CANNOT_BECOME,
            sp,
            format("'@tail_recurse': this call of the function to itself cannot become a jump: {}", why),
        );
    }

    fn bc_tail_call_err(self: &mut Self, sp: tok::Span, why: String) {
        self.errors.emit_span(
            dc::TAIL_CALL_CANNOT_BECOME_JUMP,
            sp,
            format("'@tail_call': this tail call cannot become a jump: {}", why),
        );
    }

    fn bc_tail_reason(self: &mut Self, body: &ir::CoreBody, ms: &irt::TailMiss, is_tail_call: bool) String {
        let mut nm = String::from_str("a temporary");
        if ms.local != irt::LOCAL_UNKNOWN && ms.local < body.locals_len() as u32 {
            let ln = body.local(ms.local).name();
            if ln.end > ln.start {
                nm = format("'{}'", diag::span_str(self.source, ln.start, ln.end));
            }
        } else {
            nm = String::from_str("a local of the call");
        }
        let mut pn = String::new();
        if ms.reason == irt::TR_ADJUST || ms.reason == irt::TR_BORROW {
            if is_tail_call {
                pn = format("argument {}", ms.arg + 1);
            } else {
                let ln = body.local(body.returns + ms.arg).name();
                pn = format("parameter '{}'", diag::span_str(self.source, ln.start, ln.end));
            }
        }
        return switch ms.reason {
            irt::TR_NOT_TAIL => format("it is not in tail position: the function does not return its result as it is"),
            irt::TR_DROP => format("{} is dropped after it returns", nm.as_str()),
            irt::TR_AFTER => if self.bc_in_defer(ms.at) {
                format("a 'defer' block runs after it returns")
            } else {
                format("code runs after it returns")
            },
            irt::TR_INSTANCE => format("it may call another instance of the function (other generic arguments)"),
            irt::TR_ADJUST => format(
                "the argument for {} has another type than the parameter (another instance, or a conversion the jump does not repeat)",
                pn.as_str(),
            ),
            irt::TR_BORROW => if is_tail_call {
                format(
                    "{} may hold a borrow of {}, which the call's frame teardown invalidates",
                    pn.as_str(),
                    nm.as_str(),
                )
            } else {
                format(
                    "the argument for {} may hold a borrow of {}, which the next iteration overwrites",
                    pn.as_str(),
                    nm.as_str(),
                )
            },
            irt::TR_CANCEL => format("it can accept a task cancellation, whose check runs after it returns"),
            irt::TR_VARIADIC => format("variadic functions and calls cannot be tail calls"),
            _ => format("the function takes a raw address of {}, which could be read after the call", nm.as_str()),
        };
    }

    fn bc_in_defer(self: &mut Self, sp: tok::Span) bool {
        let a = self.ast_ref();
        for i in 0..a.nnodes() {
            let n = a.at_const(a.nth_id(i));
            if n.kind == NodeKind::NODE_DEFER && n.span.start <= sp.start && sp.end <= n.span.end {
                return true;
            }
        }
        return false;
    }

    fn bc_gen_sigs(self: &mut Self, ow: &mut bfx::Owner, body: &ir::CoreBody) {
        for bi in 0..body.blocks_len() {
            let t = &body.block_ref(bi as u32).term;
            if t.kind != ir::TM_CALL {
                continue;
            }
            if t.callee.node != NODE_NONE && self.mod_ast_ref(t.callee.module).at_const(t.callee.node).kind == NodeKind::NODE_CLOSURE {
                let key = t.callee.module as u64 << 32 | t.callee.node as u64;
                if !ow.gen_sigs.contains_key(&key) {
                    let mut cls = Vector::<u8>::new();
                    let sig = self.tc_closure_sig(self.mod_ast_ref(t.callee.module).type_of(t.callee.node), &mut cls);
                    self.bc_closure_sig(ow, key, sig, &cls, t.callee);
                }
                continue;
            }
            if t.callee.node != NODE_NONE || t.a == ir::IR_NONE {
                continue;
            }
            let ct = body.operand(t.a).ty;
            let y = *self.type_at(ct);
            let key = y.module as u64 << 32 | y.as_data.decl as u64;
            if y.kind != TypeKind::TYPE_GENERIC && (y.kind != TypeKind::TYPE_FUNCTION || y.fn_sig()) || ow.gen_sigs.contains_key(
                &key,
            ) {
                continue;
            }
            if y.kind == TypeKind::TYPE_FUNCTION {
                let mut cls = Vector::<u8>::new();
                let sig = self.tc_closure_sig(ct, &mut cls);
                self.bc_closure_sig(ow, key, sig, &cls, DefId { module: y.module, node: y.as_data.decl });
                continue;
            }
            let fb = self.generic_fn_bound(y.module, y.as_data.decl);
            if fb != NODE_NONE {
                ow.gen_sigs.insert(key, self.lower_type_in(y.module, fb));
            }
        }
    }

    fn bc_closure_sig(self: &mut Self, ow: &mut bfx::Owner, key: u64, sig: TypeId, cls: &Vector<u8>, c: DefId) {
        if sig == TYPE_NONE {
            return;
        }
        ow.gen_sigs.insert(key, sig);
        ow.gen_cls.insert(key, ow.gen_cls_pool.len() as u64 << 16 | cls.len() as u64);
        for k in 0..cls.len() {
            ow.gen_cls_pool.push(cls[k]);
        }
        if sig == TYPE_ERROR {
            self.errors.emit_span(
                dc::CLOSURE_CANNOT_CALLED_FUNCTION_TYPE_CANNOT,
                self.mod_ast_ref(c.module).at_const(c.node).span,
                format("this closure cannot be called: a function type cannot show how its parameters relate lifetimes"),
            );
            self.note_lt_limits();
        }
    }

    fn bc_ir_free_rules(self: &mut Self, body: &ir::CoreBody, seen: &mut Vector<u64>, out: &mut Vector<FlowErr>) {
        let mut cap_lo: u32 = 0xFFFFFFFFu32;
        let mut cap_hi: u32 = 0;
        let onode = body.owner.node;
        if onode != NODE_NONE {
            if self.mod_ast_ref(body.owner.module).at_const(onode).kind == NodeKind::NODE_CLOSURE {
                cap_lo = body.returns + self.mod_ast_ref(body.owner.module).ext(onode).closure.params.len;
                cap_hi = body.returns + body.args;
            }
        }
        let ghost = ir_ct::ghost_blocks(
            body,
            self.pkg().contract_checks_run(body.module),
            self.pkg().ghost_fn(body.owner),
        );
        for bi in 0..body.blocks_len() {
            if ir::in_blocks(&ghost, bi as u32) {
                continue;
            }
            let blk = body.block_ref(bi as u32);
            for si in 0..blk.stmt_len {
                let s = body.stmt_ref(blk.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = body.rvalue_ref(s.rvalue);
                let k = rv.kind;
                if k == ir::RV_USE || k == ir::RV_UNARY || k == ir::RV_CAST || k == ir::RV_REPEAT || k == ir::RV_DYN {
                    self.bc_free_rule_op(body, cap_lo, cap_hi, rv.a, s.span, false, seen, out);
                } else if k == ir::RV_BINARY {
                    self.bc_free_rule_op(body, cap_lo, cap_hi, rv.a, s.span, false, seen, out);
                    self.bc_free_rule_op(body, cap_lo, cap_hi, rv.b, s.span, false, seen, out);
                } else if k == ir::RV_AGGREGATE || k == ir::RV_CLOSURE {
                    let mut by_ptr: u64 = 0;
                    if k == ir::RV_CLOSURE && rv.item.node != NODE_NONE {
                        if let Some(cf) = self.mod_ast_ref(body.module).closure_fact_ref(rv.item.node) {
                            by_ptr = cf.mut_caps | cf.ref_caps;
                        }
                    }
                    for i in 0..rv.b {
                        if by_ptr != 0 && (by_ptr >> i as u64 & 1u64) != 0 {
                            continue;
                        }
                        self.bc_free_rule_op(
                            body,
                            cap_lo,
                            cap_hi,
                            body.oper_arg((rv.a + i) as usize),
                            s.span,
                            false,
                            seen,
                            out,
                        );
                    }
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_CALL {
                let mut exempt = false;
                if t.args_len == 1 && t.callee.node != NODE_NONE {
                    let fd = self.mod_ast_ref(t.callee.module).at_const(t.callee.node);
                    if fd.kind == NodeKind::NODE_FUNCTION {
                        let nm = self.mod_ast_ref(t.callee.module).at_const(
                            self.mod_ast_ref(t.callee.module).ext_name(t.callee.node),
                        ).as_data.name.text;
                        exempt = tc::span_is(self.mod_src(t.callee.module), nm, "free");
                    }
                }
                for i in 0..t.args_len {
                    self.bc_free_rule_op(
                        body,
                        cap_lo,
                        cap_hi,
                        body.oper_arg((t.args_start + i) as usize),
                        t.span,
                        exempt,
                        seen,
                        out,
                    );
                }
            } else if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                self.bc_free_rule_op(body, cap_lo, cap_hi, t.a, t.span, false, seen, out);
            }
        }
    }

    // Enforces ownership move-out rules for one user-written move operand (`body.user_moves`):
    // rejects moving owning values out of `const` bindings, closure captures, dereferences, indexed
    // aggregates/slices, references, `Free` structs, or foreign `pub(read)` fields (recording
    // `E0507` suppression when inside `unsafe` blocks).
    fn bc_free_rule_op(
        self: &mut Self,
        body: &ir::CoreBody,
        cap_lo: u32,
        cap_hi: u32,
        oi: u32,
        sp: tok::Span,
        exempt: bool,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        if oi == ir::IR_NONE || oi as usize >= body.operands_len() {
            return;
        }
        let op = body.operand(oi);
        if op.kind != ir::OP_MOVE && op.kind != ir::OP_COPY {
            return;
        }
        let uw = (oi / 64) as usize;
        if uw >= body.user_moves.len() || (body.user_moves[uw] >> (oi & 63) as u64 & 1u64) == 0 {
            return;
        }
        // Unprojected root locals: block moving owning values out of `const` items or closure captures.
        let pl = body.place(op.data);
        if pl.proj_len == 0 {
            let bl = body.local(pl.base);
            if bl.storage == ir::LS_STATIC_REF && bl.item.node != NODE_NONE {
                if self.mod_ast_ref(bl.item.module).at_const(bl.item.node).kind == NodeKind::NODE_CONST {
                    let cd = self.mod_ast_ref(bl.item.module).at_const(bl.item.node).as_const_def();
                    if !cd.is_static_mut && !cd.is_extern && self.tc_value_owns(pl.ty) {
                        self.bc_ir_push(
                            out,
                            seen,
                            CAT_F_CONST,
                            sp,
                            format("cannot move a value out of a 'const' binding"),
                        );
                    }
                }
                return;
            }
            if pl.base >= cap_lo && pl.base < cap_hi && self.tc_value_owns(pl.ty) {
                self.bc_ir_push(
                    out,
                    seen,
                    CAT_F_CAP,
                    sp,
                    format("cannot move a captured value out of a closure (the closure's env owns it)"),
                );
            }
            return;
        }
        if !self.tc_value_owns(pl.ty) {
            return;
        }
        // Projected places: reject moves through deref/index, references, `Free` owners, or foreign `pub(read)` fields.
        let mut in_unsafe = false;
        for u in 0..self.bc_unsafe_spans.len() {
            let r = self.bc_unsafe_spans[u];
            if r >> 32 < sp.end as u64 && sp.start as u64 < (r & 0xFFFFFFFFu64) {
                in_unsafe = true;
            }
        }
        let base_ty = body.local(pl.base).ty;
        let bk = if base_ty != TYPE_NONE {
            self.type_at(base_ty).kind
        } else {
            TypeKind::TYPE_ERROR
        };
        let last = body.proj(pl.proj_start + pl.proj_len - 1);
        let mut last_in = base_ty;
        if pl.proj_len > 1 {
            last_in = body.proj(pl.proj_start + pl.proj_len - 2).ty;
        }
        let lik = if last_in != TYPE_NONE {
            self.type_at(last_in).kind
        } else {
            TypeKind::TYPE_ERROR
        };
        let is_index = last.kind == ir::PJ_INDEX_CONST || last.kind == ir::PJ_INDEX_OP;
        let deref_of_ind = lik == TypeKind::TYPE_REFERENCE || lik == TypeKind::TYPE_POINTER || is_index && (lik == TypeKind::TYPE_INSTANCE || lik == TypeKind::TYPE_STRUCT);
        if deref_of_ind && (last.kind == ir::PJ_DEREF || is_index) {
            if !exempt {
                if in_unsafe {
                    self.bc_note_e0507_used(sp);
                } else {
                    let msg = if self.type_at(pl.ty).kind == TypeKind::TYPE_GENERIC {
                        format(
                            "cannot move a value of a type parameter out of a dereference (it would be freed twice); add a 'Copy' bound to the parameter to copy it, or borrow it",
                        )
                    } else {
                        format("cannot move a Free value out of a dereference (it would be freed twice)")
                    };
                    self.bc_ir_push(out, seen, CAT_F_DEREF, sp, msg);
                }
            }
            return;
        }
        if bk == TypeKind::TYPE_POINTER {
            return;
        }
        let has_deref = body.place_has_deref(op.data);
        if bk == TypeKind::TYPE_REFERENCE && has_deref {
            if !exempt {
                if in_unsafe {
                    self.bc_note_e0507_used(sp);
                } else {
                    self.bc_ir_push(
                        out,
                        seen,
                        CAT_F_REF,
                        sp,
                        format(
                            "cannot move a field out of a reference; use 'replace' to swap ownership out (or an 'unsafe' block to take responsibility)",
                        ),
                    );
                }
            }
            return;
        }
        if !has_deref && !exempt && base_ty != TYPE_NONE && self.tc_type_is_free(base_ty) {
            self.bc_ir_push(
                out,
                seen,
                CAT_F_WHOLE,
                sp,
                format(
                    "cannot move a field out of a value implementing Free; move the whole value or swap in a replacement first",
                ),
            );
        }
        if !exempt {
            let mut cur_ty = base_ty;
            for pi in 0..pl.proj_len {
                let pr = body.proj(pl.proj_start + pi);
                if pr.kind == ir::PJ_FIELD && cur_ty != TYPE_NONE {
                    let cy = *self.type_at(cur_ty);
                    let mut sm: ModuleId = 0;
                    let mut sd = NODE_NONE;
                    if cy.kind == TypeKind::TYPE_STRUCT {
                        sm = cy.module;
                        sd = cy.as_data.decl;
                    } else if cy.kind == TypeKind::TYPE_INSTANCE {
                        let inst = *self.ast_ref().instance(cy.as_data.inst);
                        sm = inst.module;
                        sd = inst.decl;
                    }
                    if sd != NODE_NONE && sm != self.cur_module() {
                        if self.mod_ast_ref(sm).at_const(sd).kind == NodeKind::NODE_STRUCT {
                            let ms = self.mod_ast_ref(sm).ext(sd).aggregate.members;
                            let mut fi_idx: u32 = 0;
                            for j in 0..ms.len {
                                let fid = self.mod_ast_ref(sm).list(ms)[j as usize];
                                let fn4 = self.mod_ast_ref(sm).at_const(fid);
                                if fn4.kind == NodeKind::NODE_FIELD {
                                    if fi_idx == pr.data {
                                        if fn4.as_data.field.vis == VIS_PUB_READ {
                                            if in_unsafe {
                                                self.bc_note_e0507_used(sp);
                                            } else {
                                                self.bc_ir_push(
                                                    out,
                                                    seen,
                                                    CAT_F_WHOLE,
                                                    sp,
                                                    format(
                                                        "cannot move out of 'pub(read)' field outside its declaring file",
                                                    ),
                                                );
                                            }
                                        }
                                        break;
                                    }
                                    fi_idx += 1;
                                }
                            }
                        }
                    }
                }
                cur_ty = pr.ty;
            }
        }
    }

    fn bc_note_e0507_used(self: &mut Self, sp: tok::Span) {
        let m = self.cur_module() as u64 << 32;
        for u in 0..self.bc_unsafe_spans.len() {
            let r = self.bc_unsafe_spans[u];
            if r >> 32 < sp.end as u64 && sp.start as u64 < (r & 0xFFFFFFFFu64) {
                self.bc_e0507_used.push(m | r >> 32);
            }
        }
    }

    fn bc_ir_push(
        self: &mut Self,
        out: &mut Vector<FlowErr>,
        seen: &mut Vector<u64>,
        cat: u8,
        sp: tok::Span,
        msg: String,
    ) {
        self.bc_ir_push_note(out, seen, cat, sp, tok::Span::new(0, 0), String::new(), msg);
    }

    fn bc_ir_push_note(
        self: &mut Self,
        out: &mut Vector<FlowErr>,
        seen: &mut Vector<u64>,
        cat: u8,
        sp: tok::Span,
        note_sp: tok::Span,
        note_msg: String,
        msg: String,
    ) {
        let key = cat as u64 << 32 | sp.start as u64;
        for k in 0..seen.len() {
            if seen[k] == key {
                return;
            }
        }
        seen.push(key);
        let same = note_sp.end > note_sp.start && note_sp.start == sp.start && note_sp.end == sp.end;
        let is_move = cat == CAT_MOVED || cat == CAT_MOVED_PARAM || cat == CAT_PARTIAL || cat == CAT_CAP_MOVED;
        let nlen = if note_sp.end > note_sp.start && !same {
            note_sp.end - note_sp.start
        } else {
            0
        };
        let nmsg = if nlen != 0 {
            note_msg
        } else if same && is_move && note_msg.len() != 0 {
            format("{}, in previous iteration of loop", note_msg)
        } else {
            String::new()
        };
        out.push(
            FlowErr {
                start: sp.start,
                len: sp.end - sp.start,
                note_start: note_sp.start,
                note_len: nlen,
                cat: cat,
                msg: msg,
                note_msg: nmsg,
            },
        );
    }

    fn bc_ir_body(
        self: &mut Self,
        ow: &mut bfx::Owner,
        body: &ir::CoreBody,
        ctx: &mut BorrowCtx,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        bc_run_stages(ow, ctx, body);
        let tr = ctx.st.pr.start();
        if body.user_moves.len() != 0 {
            self.bc_ir_free_rules(body, seen, out);
        }
        ctx.cap_spans.truncate(0);
        if ctx.moves.errs.len() != 0 {
            for bi in 0..body.blocks_len() {
                let blk = body.block_ref(bi as u32);
                for si in 0..blk.stmt_len {
                    let s = body.stmt_ref(blk.stmt_start + si);
                    if s.kind == ir::ST_ASSIGN && body.rvalue_ref(s.rvalue).kind == ir::RV_CLOSURE {
                        ctx.cap_spans.push(s.span.start);
                    }
                }
            }
        }
        for e in 0..ctx.moves.errs.len() {
            let er = *ctx.moves.errs.at(e);
            if er.kind == bdf::ME_UNINIT {
                self.bc_ir_push(out, seen, CAT_UNINIT, er.span, format("use of possibly uninitialized value"));
            } else if er.kind == bdf::ME_PARTIAL {
                let msp = ctx.moves.find_move_span(&ctx.forest, &ctx.facts, &ctx.cfg, &er);
                self.bc_ir_push_note(
                    out,
                    seen,
                    CAT_PARTIAL,
                    er.span,
                    msp,
                    format("value partially moved here"),
                    format("use of partially moved value"),
                );
            } else {
                let mut freed = false;
                let mut fp = er.path;
                while fp != bmp::MP_NONE {
                    for f in 0..ctx.facts.freed.len() {
                        if ctx.facts.freed[f] == fp {
                            freed = true;
                        }
                    }
                    fp = ctx.forest.paths.at(fp as usize).parent;
                }
                let mut cap = false;
                for c in 0..ctx.cap_spans.len() {
                    if ctx.cap_spans[c] == er.span.start {
                        cap = true;
                    }
                }
                if freed {
                    self.bc_ir_push(out, seen, CAT_FREED, er.span, format("use after free"));
                } else if cap {
                    let msp = ctx.moves.find_move_span(&ctx.forest, &ctx.facts, &ctx.cfg, &er);
                    self.bc_ir_push_note(
                        out,
                        seen,
                        CAT_CAP_MOVED,
                        er.span,
                        msp,
                        format("value moved here"),
                        format("closure captures a moved value (use of moved value)"),
                    );
                } else {
                    let pty = ctx.forest.paths.at(er.path as usize).ty;
                    let cat = if pty != TYPE_NONE && self.type_at(pty).kind == TypeKind::TYPE_GENERIC {
                        CAT_MOVED_PARAM
                    } else {
                        CAT_MOVED
                    };
                    let msp = ctx.moves.find_move_span(&ctx.forest, &ctx.facts, &ctx.cfg, &er);
                    self.bc_ir_push_note(
                        out,
                        seen,
                        cat,
                        er.span,
                        msp,
                        format("value moved here"),
                        format("use of moved value"),
                    );
                }
            }
        }
        ctx.escaping.truncate(0);
        for e in 0..ctx.solver.errs.len() {
            if ctx.solver.errs.at(e).kind == bln::BE_ESCAPE {
                ctx.escaping.push(ctx.solver.errs.at(e).loan);
            }
        }
        for e in 0..ctx.solver.errs.len() {
            let er = *ctx.solver.errs.at(e);
            if er.kind == bln::BE_CONFLICT {
                if er.acc == bln::ACC_DEAD {
                    let mut esc = false;
                    for k in 0..ctx.escaping.len() {
                        if ctx.escaping[k] == er.loan {
                            esc = true;
                        }
                    }
                    if esc {
                        continue;
                    }
                }
                self.bc_ir_conflict(body, &ctx.facts, &er, seen, out);
            } else if er.kind == bln::BE_ESCAPE {
                self.bc_ir_escape(body, &ctx.facts, &ctx.solver, &er, seen, out);
            }
        }
        if ctx.built {
            for c in 0..ctx.facts.clashes.len() {
                let cl = *ctx.facts.clashes.at(c);
                let k1 = ast::pick(cl.second == 2, "mutable", "immutable");
                let k2 = ast::pick(cl.first == 2, "mutable", "immutable");
                self.bc_ir_push(
                    out,
                    seen,
                    CAT_C_ISSUE,
                    cl.span,
                    format("cannot borrow this value as {} while it is already borrowed as {}", k1, k2),
                );
            }
        }
        if ctx.built && body.owner.node == self.icx.current_fn {
            self.bc_ir_universal(ow, body, ctx, seen, out);
        }
        if ctx.built && body.owner.node != NODE_NONE && self.mod_ast_ref(body.owner.module).at_const(body.owner.node).kind == NodeKind::NODE_CLOSURE {
            self.bc_closure_escape(ow, body, &ctx.facts, seen, out);
        }
        ctx.st.pr.stop(BP_RULES, tr);
    }

    fn bc_closure_escape(
        self: &mut Self,
        ow: &mut bfx::Owner,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let np = self.mod_ast_ref(body.owner.module).ext(body.owner.node).closure.params.len.min(body.args);
        let no = f.norigins as usize;
        if no == 0 {
            return;
        }
        let mut ext = Vector::<bool>::new();
        let mut reach = Vector::<bool>::new();
        let key = body.owner.module as u64 << 32 | body.owner.node as u64;
        let start = ow.cap_reach_pool.len();
        ow.cap_reach_pool.resize_default(start + np as usize);
        ow.cap_reach.insert(key, start as u64 << 16 | np as u64);
        ow.cap_keep.insert(key, self.bc_closure_keep(ow, body, f, np));
        ow.res_deep.insert(key, self.bc_closure_result(body, f, np));
        for p in 0..np {
            let up = f.arg_universal[(body.returns + p) as usize];
            if up == bfx::BF_NONE {
                continue;
            }
            let mut pl = Vector::<tok::Span>::new();
            let st = self.bc_closure_param_lts(body, p, &mut pl);
            ext.truncate(0);
            ext.resize_default(no);
            ext.set(0, !st);
            for i in 0..body.args {
                let l = (body.returns + i) as usize;
                let uo = f.arg_universal[l];
                if st || uo == bfx::BF_NONE || uo == up || pl.len() != 0 && i >= np {
                    continue;
                }
                if i >= np && f.local_origin[l] != bfx::BF_NONE {
                    ext.set(f.local_origin[l] as usize, true);
                }
                let mut ql = Vector::<tok::Span>::new();
                let _ = i < np && self.bc_closure_param_lts(body, i, &mut ql);
                let mut shared = false;
                for a in 0..pl.len() {
                    for b in 0..ql.len() {
                        shared = shared || tc::spans_eq2(self.source, pl[a], self.source, ql[b]);
                    }
                }
                if !shared {
                    ext.set(uo as usize, true);
                }
            }
            reach.truncate(0);
            reach.resize_default(no);
            reach.set(up as usize, true);
            let mut grew = true;
            for _pass in 0..no + 1 {
                if !grew {
                    break;
                }
                grew = false;
                for k in 0..f.subsets.len() {
                    let e = *f.subsets.at(k);
                    if !reach[e.from as usize] || reach[e.to as usize] {
                        continue;
                    }
                    if ext[e.to as usize] {
                        let mut si: u32 = 0;
                        let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
                        let sp = if si < blk.stmt_len {
                            body.stmt(blk.stmt_start + si).span
                        } else {
                            blk.term.span
                        };
                        self.bc_ir_push(
                            out,
                            seen,
                            CAT_U_STORE,
                            sp,
                            format(
                                "borrowed value does not live long enough: a closure argument is stored where it must outlive the closure",
                            ),
                        );
                        continue;
                    }
                    reach.set(e.to as usize, true);
                    grew = true;
                }
            }
            let mut m: u64 = 0;
            for k in np..body.args {
                let l = (body.returns + k) as usize;
                let lo = f.local_origin[l];
                let uo = f.arg_universal[l];
                if lo != bfx::BF_NONE && reach[lo as usize] || uo != bfx::BF_NONE && reach[uo as usize] {
                    m = if k - np < 64 {
                        m | 1u64 << (k - np) as u64
                    } else {
                        0xFFFFFFFFFFFFFFFFu64
                    };
                }
            }
            ow.cap_reach_pool.set(start + p as usize, m);
        }
    }

    fn bc_closure_result(self: &Self, body: &ir::CoreBody, f: &bfx::BodyFacts, np: u32) bool {
        let no = f.norigins as usize;
        if body.args - np > 64 {
            return false;
        }
        let by_ptr = switch self.mod_ast_ref(body.owner.module).closure_fact_ref(body.owner.node) {
            Some(cf) => cf.mut_caps | cf.ref_caps,
            None => 0u64,
        };
        let mut into = Vector::<bool>::new();
        into.resize_default(no);
        let mut stack = Vector::<u32>::new();
        for r in 0..body.returns {
            let lo = f.local_origin[r as usize];
            if lo != bfx::BF_NONE && !into[lo as usize] {
                into.set(lo as usize, true);
                stack.push(lo);
            }
            if r as usize < f.ret_origin.len() {
                let ro = f.ret_origin[r as usize];
                if ro != bfx::BF_NONE && !into[ro as usize] {
                    into.set(ro as usize, true);
                    stack.push(ro);
                }
            }
        }
        bc_reach_backward(f, &mut into, &mut stack);
        for k in np..body.args {
            let l = (body.returns + k) as usize;
            let lo = f.local_origin[l];
            let uo = f.arg_universal[l];
            if (by_ptr >> (k - np) as u64 & 1u64) == 0 && (lo != bfx::BF_NONE && into[lo as usize] || uo != bfx::BF_NONE && into[uo as usize]) {
                return false;
            }
        }
        let mut isret = Vector::<bool>::new();
        let mut fst = Vector::<u32>::new();
        let mut fe = Vector::<u32>::new();
        let mut seen = Vector::<bool>::new();
        for i in 0..f.loans.len() {
            let ln = *f.loans.at(i);
            let b = body.place(ln.place).base;
            if !into[ln.origin as usize] || ln.through || b < body.returns + np || b >= body.returns + body.args {
                continue;
            }
            if isret.len() == 0 {
                isret.resize_default(no);
                for r in 0..body.returns {
                    let lo = f.local_origin[r as usize];
                    if lo != bfx::BF_NONE {
                        isret.set(lo as usize, true);
                    }
                    if r as usize < f.ret_origin.len() && f.ret_origin[r as usize] != bfx::BF_NONE {
                        isret.set(f.ret_origin[r as usize] as usize, true);
                    }
                }
                bc_subset_csr(f, true, &mut fst, &mut fe);
            }
            seen.truncate(0);
            seen.resize_default(no * 3);
            stack.truncate(0);
            let l0 = (ln.level as u32).min(2);
            seen.set(ln.origin as usize * 3 + l0 as usize, true);
            stack.push(ln.origin * 3 + l0);
            while stack.len() != 0 {
                let x = stack[stack.len() - 1];
                stack.truncate(stack.len() - 1);
                let o = (x / 3) as usize;
                if isret[o] {
                    return false;
                }
                for j in fst[o]..fst[o + 1] {
                    let sb = *f.subsets.at(fe[j as usize] as usize);
                    let nd = bfx::sd_level(sb.delta, x % 3);
                    if nd != bfx::SD_DROP as u32 && !seen[sb.to as usize * 3 + nd as usize] {
                        seen.set(sb.to as usize * 3 + nd as usize, true);
                        stack.push(sb.to * 3 + nd);
                    }
                }
            }
        }
        return true;
    }

    fn bc_closure_keep(self: &Self, ow: &mut bfx::Owner, body: &ir::CoreBody, f: &bfx::BodyFacts, np: u32) u64 {
        let no = f.norigins as usize;
        let by_ptr = switch self.mod_ast_ref(body.owner.module).closure_fact_ref(body.owner.node) {
            Some(cf) => cf.mut_caps | cf.ref_caps,
            None => 0u64,
        };
        let mut keep: u64 = 0;
        let mut into = Vector::<bool>::new();
        into.resize_default(no);
        let mut stack = Vector::<u32>::new();
        for k in np..body.args {
            let lo = f.local_origin[(body.returns + k) as usize];
            let ty = body.local(body.returns + k).ty;
            if lo == bfx::BF_NONE || k - np < 64 && (by_ptr >> (k - np) as u64 & 1u64) != 0 || !ow.owns(
                body.owner,
                body.owner.module,
                ty,
            ) || !ow.observes(body.owner.module, ty) {
                continue;
            }
            keep = keep | bit_or_all(k - np);
            if !into[lo as usize] {
                into.set(lo as usize, true);
                stack.push(lo);
            }
        }
        if stack.len() == 0 {
            return keep;
        }
        bc_reach_backward(f, &mut into, &mut stack);
        for k in np..body.args {
            let l = (body.returns + k) as usize;
            let lo = f.local_origin[l];
            let uo = f.arg_universal[l];
            if lo != bfx::BF_NONE && into[lo as usize] || uo != bfx::BF_NONE && into[uo as usize] {
                keep = keep | bit_or_all(k - np);
            }
        }
        for i in 0..f.loans.len() {
            let ln = *f.loans.at(i);
            let b = body.place(ln.place).base;
            if b >= body.returns + np && b < body.returns + body.args && into[ln.origin as usize] {
                keep = keep | bit_or_all(b - body.returns - np);
            }
        }
        return keep;
    }

    fn bc_closure_param_lts(self: &Self, body: &ir::CoreBody, p: u32, out: &mut Vector<tok::Span>) bool {
        let a = self.mod_ast_ref(body.owner.module);
        let ps = a.ext(body.owner.node).closure.params;
        if p >= ps.len {
            return false;
        }
        let tyn = a.slot_type_node(a.list(ps)[p as usize]);
        if tyn == NODE_NONE {
            return false;
        }
        let tn = *a.at_const(tyn);
        if tn.has_lt_slot() && tc::span_is(self.source, self.tc_lt_name(tn.as_data.indirect_type.lifetime), "'static") {
            return true;
        }
        let mut all = Vector::<tok::Span>::new();
        self.tc_typenode_lifetimes(body.owner.module, tyn, &mut all, 0);
        for i in 0..all.len() {
            if !tc::span_is(self.source, all[i], "'static") {
                out.push(all[i]);
            }
        }
        return false;
    }

    fn bc_ir_conflict(
        self: &mut Self,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        er: &bln::BorrowErr,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let active_lo = f.loans.at(er.loan as usize);
        let bsp = active_lo.span;
        let bmsg = if active_lo.kind == bfx::LK_SHARED {
            format("immutable borrow occurs here")
        } else if active_lo.kind == bfx::LK_MUT {
            format("mutable borrow occurs here")
        } else {
            format("borrow occurs here")
        };
        if er.acc == bln::ACC_DEAD {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_DANGLE,
                er.span,
                bsp,
                bmsg,
                format(
                    "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
                ),
            );
            return;
        }
        let mut issue = bfx::BF_NONE;
        for li in 0..f.loans.len() {
            let lo = f.loans.at(li);
            if lo.issued_at == er.point + 1 && lo.span.start == er.span.start && li as u32 != er.loan {
                issue = li as u32;
            }
            if er.acc == bfx::ACC_ACT && lo.activated_at == er.point && lo.span.start == er.span.start && li as u32 != er.loan {
                issue = li as u32;
            }
        }
        let mut autoref_mut = false;
        if issue == bfx::BF_NONE && er.acc == bfx::ACC_WRITE {
            for bi in 0..body.blocks_len() {
                let blk = body.block_ref(bi as u32);
                if f.block_base[bi] + blk.stmt_len * 2 == er.point && blk.term.kind == ir::TM_CALL {
                    autoref_mut = true;
                }
            }
        }
        if issue != bfx::BF_NONE || autoref_mut {
            let mut nk = bfx::LK_MUT;
            if issue != bfx::BF_NONE {
                nk = f.loans.at(issue as usize).kind;
            }
            if nk == bfx::LK_CAP {
                self.bc_ir_push_note(
                    out,
                    seen,
                    CAT_C_CAP,
                    er.span,
                    bsp,
                    bmsg,
                    format("cannot capture this value while it is borrowed"),
                );
                return;
            }
            let k1 = ast::pick(nk == bfx::LK_SHARED, "immutable", "mutable");
            let k2 = ast::pick(active_lo.kind == bfx::LK_SHARED, "immutable", "mutable");
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_ISSUE,
                er.span,
                bsp,
                bmsg,
                format("cannot borrow this value as {} while it is already borrowed as {}", k1, k2),
            );
            return;
        }
        if er.acc == bfx::ACC_READ {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_READ,
                er.span,
                bsp,
                bmsg,
                format("cannot use this value while it is mutably borrowed"),
            );
        } else if er.acc == bfx::ACC_MOVE {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_MOVE,
                er.span,
                bsp,
                bmsg,
                format("cannot move this value while it is borrowed"),
            );
        } else if er.acc == bfx::ACC_FREE {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_FREE,
                er.span,
                bsp,
                bmsg,
                format("cannot free a borrowed value: its owning binding frees it again at scope exit"),
            );
        } else if er.acc == bfx::ACC_CAP {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_CAP,
                er.span,
                bsp,
                bmsg,
                format("cannot capture this value while it is borrowed"),
            );
        } else {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_ASSIGN,
                er.span,
                bsp,
                bmsg,
                format("cannot assign to this value while it is borrowed"),
            );
        }
    }

    // Verifies universal lifetime outlives relations across a body's Core IR subset graph.
    // Computes transitive declared outlives closure over up to `UNI_MAX` signature regions, propagates
    // slot-level region masks monotonically along `BodyFacts.subsets`, and reports missing outlives
    // bounds on returns, `'static` demands, and caller-visible parameter stores.
    fn bc_ir_universal(
        self: &mut Self,
        ow: &mut bfx::Owner,
        body: &ir::CoreBody,
        ctx: &mut BorrowCtx,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let f = &ctx.facts;
        let nu = f.nuniversal;
        let mut into = false;
        for k in 0..f.subsets.len() {
            let e = f.subsets.at(k);
            let tl = f.origin_local[e.to as usize];
            if e.from >= nu && (e.to < nu || tl != bfx::BF_NONE && tl >= body.returns && tl < body.returns + body.args) {
                into = true;
                break;
            }
        }
        if !into {
            return;
        }
        // Phase 1: intern signature lifetime positions (region 0 = `'static`) and close declared outlives via Floyd-Warshall.
        let fnid = body.owner.node;
        let es = self.tc_elision_source(fnid);
        let mut params = NodeList { start: 0, len: 0 };
        let mut rets = NodeList { start: 0, len: 0 };
        let _ = self.ast_ref().sig_lists(fnid, &mut params, &mut rets);
        let np = params.len.min(body.args);
        let nr = rets.len.min(body.returns);
        let u = &mut ctx.uni;
        u.names.truncate(0);
        u.ol.truncate(0);
        u.pos.truncate(0);
        u.over = false;
        u.look = false;
        let _ = u.fresh(tok::Span { start: 0, end: 0 });
        let mut elide = UNI_UNSOURCED;
        for i in 0..np {
            u.first = UNI_NONE;
            u.m0 = 0;
            u.m1 = 0;
            let _ = self.bc_uni_type(
                u,
                self.ast_ref().slot_type_node(self.ast_ref().list(params)[i as usize]),
                false,
                UNI_NONE,
                0,
            );
            if i as i32 == es && u.first != UNI_NONE {
                elide = u.first;
            }
        }
        for r in 0..nr {
            let _ = self.bc_uni_type(
                u,
                self.ast_ref().slot_type_node(self.ast_ref().list(rets)[r as usize]),
                false,
                elide,
                0,
            );
        }
        if u.over {
            let sp = self.name_span(self.ast_ref().ext_name(fnid));
            self.bc_ir_push(
                out,
                seen,
                CAT_U_LIMIT,
                sp,
                format("this function exceeds the borrow checker's limit of {} lifetime positions", UNI_MAX),
            );
            return;
        }
        let n = u.names.len();
        for i in 1..n {
            let ri = self.tc_lt_region_of_name(u.names[i]);
            if ri == tc::REGION_NONE {
                continue;
            }
            for j in 0..n {
                let rj = if j == 0 {
                    tc::REGION_STATIC
                } else {
                    self.tc_lt_region_of_name(u.names[j])
                };
                if j != i && rj != tc::REGION_NONE && self.region_outlives(ri, rj) {
                    u.ol.set(i, u.ol[i] | 1u64 << j as u64);
                }
            }
        }
        let every = if n == UNI_MAX {
            0xFFFFFFFFFFFFFFFFu64
        } else {
            (1u64 << n as u64) - 1u64
        };
        u.ol.set(0, every);
        for k in 0..n {
            for i in 0..n {
                if (u.ol[i] >> k as u64 & 1u64) != 0 {
                    u.ol.set(i, u.ol[i] | u.ol[k]);
                }
            }
        }
        // Phase 2: allocate per-origin lifetime slots (collapsing > `UNI_SLOTS_MAX` types to one opaque slot)
        // and seed parameter, return, and explicitly named closure origins.
        let no = f.norigins as usize;
        u.base.truncate(0);
        u.cnt.truncate(0);
        u.opq.truncate(0);
        let mut ns: u32 = 0;
        for o in 0..no {
            let l = f.origin_local[o];
            let mut c: u32 = UNI_SLOTS_MAX + 1;
            if o >= nu as usize && l != bfx::BF_NONE && l as usize < body.locals_len() {
                c = self.bc_uni_len(body.local(l).ty, 0);
            }
            let opq = c > UNI_SLOTS_MAX;
            if opq {
                c = 1;
            }
            u.base.push(ns);
            u.cnt.push(c);
            u.opq.push(opq);
            ns += c;
        }
        u.st.truncate(0);
        u.st.resize_default(ns as usize);
        u.sk.truncate(0);
        u.sk.resize_default(ns as usize);
        u.cv.truncate(0);
        u.cv.resize_default(ns as usize);
        u.gen.truncate(0);
        u.gen.resize_default(ns as usize);
        u.vr.truncate(0);
        u.vr.resize_default(ns as usize);
        u.queue.truncate(0);
        u.queued.truncate(0);
        u.queued.resize_default(no);
        u.phl.truncate(0);
        for _o in 0..nu {
            u.phl.push(bfx::BF_NONE);
        }
        u.look = true;
        for i in 0..np {
            let l = body.returns + i;
            let uo = f.arg_universal[l as usize];
            if uo != bfx::BF_NONE {
                u.phl.set(uo as usize, l);
            }
            let lo = f.local_origin[l as usize];
            if lo != bfx::BF_NONE {
                self.bc_uni_seed(
                    ow,
                    u,
                    lo,
                    self.ast_ref().slot_type_node(self.ast_ref().list(params)[i as usize]),
                    body.local(l).ty,
                    UNI_NONE,
                    true,
                );
                if u.all(lo) != 0 && !u.queued[lo as usize] {
                    u.queued.set(lo as usize, true);
                    u.queue.push(lo);
                }
            }
        }
        for r in 0..nr {
            let lo = f.local_origin[r as usize];
            if lo != bfx::BF_NONE && lo >= nu {
                self.bc_uni_seed(
                    ow,
                    u,
                    lo,
                    self.ast_ref().slot_type_node(self.ast_ref().list(rets)[r as usize]),
                    body.local(r).ty,
                    elide,
                    false,
                );
            }
        }
        u.look = false;
        for k in 0..f.named.len() {
            let to = (f.named[k] >> 32) as u32;
            let nm = f.uni_name[(f.named[k] & 0xFFFFFFFFu64) as usize];
            for i in 1..u.names.len() {
                if tc::spans_eq2(self.source, u.names[i], self.source, nm) {
                    for s in 0..u.cnt[to as usize] {
                        let at = (u.base[to as usize] + s) as usize;
                        u.st.set(at, u.st[at] | 1u64 << i as u64);
                    }
                    if !u.queued[to as usize] {
                        u.queued.set(to as usize, true);
                        u.queue.push(to);
                    }
                }
            }
        }
        // Phase 3: build CSR adjacency over non-universal subset edges and propagate region masks to fixpoint.
        u.start.truncate(0);
        u.start.resize_default(no + 1);
        for k in 0..f.subsets.len() {
            let e = f.subsets.at(k);
            if e.from >= nu {
                u.start.set(e.from as usize + 1, u.start[e.from as usize + 1] + 1);
            }
        }
        for o in 0..no {
            u.start.set(o + 1, u.start[o + 1] + u.start[o]);
        }
        u.edges.truncate(0);
        u.edges.resize_default(u.start[no] as usize);
        for k in 0..f.subsets.len() {
            let fr = f.subsets.at(k).from as usize;
            if fr >= nu as usize {
                u.edges.set(u.start[fr] as usize, k as u32);
                u.start.set(fr, u.start[fr] + 1);
            }
        }
        let mut o = no;
        while o > 0 {
            u.start.set(o, u.start[o - 1]);
            o -= 1;
        }
        u.start.set(0, 0);
        u.emap.truncate(0);
        for _k in 0..f.subsets.len() {
            u.emap.push(EM_NONE);
        }
        u.pairs.truncate(0);
        let bound = u.queue.len() as u64 + ns as u64 * UNI_MAX as u64;
        let mut pushes = u.queue.len() as u64;
        while u.queue.len() != 0 {
            let x = u.queue[u.queue.len() - 1] as usize;
            u.queue.truncate(u.queue.len() - 1);
            u.queued.set(x, false);
            for k in u.start[x]..u.start[x + 1] {
                let ek = u.edges[k as usize];
                let t = f.subsets.at(ek as usize).to;
                if t < nu {
                    continue;
                }
                if !self.bc_uni_pass(ow, u, body, f, ek) {
                    continue;
                }
                if !u.queued[t as usize] {
                    u.queued.set(t as usize, true);
                    u.queue.push(t);
                    pushes += 1;
                    assert(pushes <= bound, "the universal-region flow stays within its monotone bound");
                }
            }
        }
        // Phase 4: validate every boundary edge (returns, `'static` sinks, and caller-visible parameter stores).
        for k in 0..f.subsets.len() {
            let e = *f.subsets.at(k);
            if e.from < nu {
                continue;
            }
            let mut rs = UNI_NONE;
            for r in 0..nr {
                if f.ret_origin[r as usize] != bfx::BF_NONE && f.local_origin[r as usize] == e.to {
                    rs = r;
                }
            }
            let tl = if e.to >= nu {
                f.origin_local[e.to as usize]
            } else {
                bfx::BF_NONE
            };
            let mut vis = rs == UNI_NONE && tl != bfx::BF_NONE && tl >= body.returns && tl < body.returns + np;
            if vis {
                let mut si: u32 = 0;
                let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
                if si < blk.stmt_len {
                    let st = body.stmt(blk.stmt_start + si);
                    let rv = body.rvalue(st.rvalue);
                    vis = !(st.kind == ir::ST_ASSIGN && (rv.kind == ir::RV_REF || rv.kind == ir::RV_USE && rv.b != 0) && body.place(
                        st.place,
                    ).base == f.origin_local[e.from as usize]);
                }
            }
            if e.to >= nu && rs == UNI_NONE && !vis || e.to < nu && f.origin_local[e.from as usize] < body.returns {
                continue;
            }
            let ph = if rs == UNI_NONE {
                e.to as usize
            } else {
                f.ret_origin[rs as usize] as usize
            };
            if !self.bc_uni_check(ow, u, body, f, k as u32, ph == 0 && rs == UNI_NONE, vis) {
                continue;
            }
            let mut si: u32 = 0;
            let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
            let mut sp = blk.term.span;
            if si < blk.stmt_len {
                sp = body.stmt(blk.stmt_start + si).span;
            }
            let mut cat = CAT_U_STORE;
            let mut msg = format(
                "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive",
            );
            if ph == 0 {
                cat = CAT_U_STATIC;
                msg = format("lifetime mismatch: this argument's lifetime is not declared to outlive 'static");
            } else if rs != UNI_NONE {
                cat = CAT_U_RET;
                msg = format(
                    "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime",
                );
            }
            let mut dup = false;
            for d in self.err_wm..self.errors.errors.len() {
                if self.errors.errors[d].msg.equals(&msg) {
                    dup = true;
                }
            }
            if cat == CAT_U_STORE && seen.contains(&(CAT_U_STATIC as u64 << 32 | sp.start as u64)) || cat == CAT_U_STATIC && seen.contains(
                &(CAT_U_STORE as u64 << 32 | sp.start as u64),
            ) {
                dup = true;
            }
            if !dup {
                self.bc_ir_push(out, seen, cat, sp, msg);
            }
        }
    }

    fn bc_uni_seed(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        o: u32,
        tn: NodeId,
        ty: TypeId,
        elide: u32,
        param: bool,
    ) {
        let b = u.base[o as usize] as usize;
        if param && !u.opq[o as usize] {
            let mut lv = replace(&mut u.toks, Vector::<u64>::new());
            lv.truncate(0);
            self.bc_uni_levels(ty, false, 0, &mut lv);
            for i in 0..lv.len().min(u.cnt[o as usize] as usize) {
                u.cv.set(b + i, lv[i] != 0);
            }
            u.toks = lv;
        }
        let el = ast::pick(param, UNI_NONE, elide);
        let init_flags = ast::pick(param, 0u64, UA_CO);
        u.keys.truncate(0);
        if !u.opq[o as usize] && self.bc_uni_walk(ow, u, self.cur_module(), self.bc_uni_ext(), tn, ty, init_flags, 0) {
            let mut ok = true;
            for i in 0..u.cnt[o as usize] as usize {
                let key = u.keys[2 * i];
                let aux = u.keys[2 * i + 1];
                let mut r: u64 = 0;
                let mut sink = true;
                if key == UK_STATIC {
                    r = 1;
                } else if key >> 63 != 0 {
                    let x = self.bc_uni_named(u, self.tc_lt_name((aux >> 32) as NodeId));
                    if x != UNI_NONE {
                        r = 1u64 << x as u64;
                    }
                } else if (key & UK_EL) != 0 {
                    if param {
                        let at = key ^ UK_EL;
                        let mut j: usize = 0;
                        while j + 1 < u.pos.len() {
                            if u.pos[j] == at {
                                r = 1u64 << u.pos[j + 1];
                            }
                            j += 2;
                        }
                    } else if elide < UNI_UNSOURCED {
                        r = 1u64 << elide as u64;
                    } else {
                        sink = false;
                    }
                } else {
                    u.m0 = 0;
                    u.m1 = 0;
                    let _ = self.bc_uni_type(u, (aux >> 32) as NodeId, false, el, 0);
                    r = u.m0 | u.m1;
                    u.gen.set(b + i, (key & UK_GEN) != 0);
                }
                if r == 0 && sink && !u.gen[b + i] {
                    ok = false;
                }
                if param {
                    u.st.set(b + i, r);
                }
                if sink {
                    u.sk.set(b + i, r);
                    let v = (aux >> 17 & 3u64) as u8;
                    u.vr.set(
                        b + i,
                        if v == 3 {
                            2
                        } else if v == 2 {
                            1
                        } else {
                            0
                        },
                    );
                }
            }
            if ok {
                return;
            }
        }
        u.m0 = 0;
        u.m1 = 0;
        let _ = self.bc_uni_type(u, tn, false, el, 0);
        u.opq.set(o as usize, true);
        if param {
            u.st.set(b, u.m0 | u.m1);
        }
        u.sk.set(b, u.m0 | u.m1);
    }

    fn bc_uni_ext(self: &Self) NodeId {
        let ext = self.enclosing(self.cur_module(), self.icx.current_fn, NodeKind::NODE_EXTEND);
        if ext != NODE_NONE {
            return ext;
        }
        return self.enclosing(self.cur_module(), self.icx.current_fn, NodeKind::NODE_INTERFACE);
    }

    fn bc_uni_pass(self: &Self, ow: &mut bfx::Owner, u: &mut UniSt, body: &ir::CoreBody, f: &bfx::BodyFacts, k: u32) bool {
        let e = *f.subsets.at(k as usize);
        let m = self.bc_uni_map(ow, u, body, f, k);
        let mut grew = false;
        if m == EM_COARSE {
            let rs = u.all(e.from);
            for i in 0..u.cnt[e.to as usize] {
                let at = (u.base[e.to as usize] + i) as usize;
                if (u.st[at] | rs) != u.st[at] {
                    u.st.set(at, u.st[at] | rs);
                    grew = true;
                }
            }
            return grew;
        }
        for i in m >> 32..(m >> 32) + (m & 0xFFFFFFFFu64) {
            let p = u.pairs[i as usize];
            let src = (p >> 32) as usize;
            let dst = (p & 0xFFFFFFFFu64) as usize;
            if (u.st[dst] | u.st[src]) != u.st[dst] {
                u.st.set(dst, u.st[dst] | u.st[src]);
                grew = true;
            }
        }
        return grew;
    }

    fn bc_uni_check(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        k: u32,
        stat: bool,
        vis: bool,
    ) bool {
        let e = *f.subsets.at(k as usize);
        if stat {
            return u.fails(self.bc_uni_static(ow, u, body, f, &e), 1);
        }
        let mut tor = e.to;
        if e.to < f.nuniversal {
            let l = u.phl[e.to as usize];
            if l == bfx::BF_NONE {
                return false;
            }
            tor = f.local_origin[l as usize];
        }
        let m = self.bc_uni_map(ow, u, body, f, k);
        if m == EM_COARSE {
            let rs = u.all(e.from);
            for i in 0..u.cnt[tor as usize] {
                let s = (u.base[tor as usize] + i) as usize;
                if (!vis || u.cv[s]) && u.fails_at_vr(u.typed(rs, s), s, u.vr[s]) {
                    return true;
                }
            }
            return false;
        }
        let param_store = vis || e.to < f.nuniversal && u.phl[e.to as usize] != bfx::BF_NONE;
        let mut pvr = Vector::<u64>::new();
        if param_store {
            let mut si: u32 = 0;
            let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
            if si < blk.stmt_len && body.stmt(blk.stmt_start + si).kind == ir::ST_ASSIGN {
                let st = body.stmt(blk.stmt_start + si);
                let dty = body.place(st.place).ty;
                let mut vbuf = replace(&mut u.toks, Vector::<u64>::new());
                vbuf.truncate(0);
                self.bc_uni_ty_vr(ow, dty, 1, 0, &mut vbuf);
                let mut has_inv = false;
                for vi in 0..vbuf.len() {
                    if vbuf[vi] == 2 {
                        has_inv = true;
                        break;
                    }
                }
                if has_inv {
                    let tl = f.origin_local[tor as usize];
                    let mut pb = replace(&mut u.pb, Vector::<u32>::new());
                    let mut pc = replace(&mut u.pc, Vector::<u32>::new());
                    let nc = self.bc_uni_dest(ow, u, body, tor, tl, st.place, &mut pb, &mut pc) as usize;
                    let lv = vbuf.len();
                    if nc != 0 && pb.len() == nc * lv {
                        for cnd in 0..nc {
                            for vi in 0..lv {
                                if vbuf[vi] == 2 && pb[cnd * lv + vi] < POS_STATIC {
                                    pvr.push(pb[cnd * lv + vi]);
                                }
                            }
                        }
                    }
                    u.pb = pb;
                    u.pc = pc;
                }
                u.toks = vbuf;
            }
        }
        for i in m >> 32..(m >> 32) + (m & 0xFFFFFFFFu64) {
            let p = u.pairs[i as usize];
            let s = (p & 0xFFFFFFFFu64) as usize;
            let mut v = u.vr[s];
            if v != 2 && pvr.contains(&(s as u64)) {
                v = 2;
            }
            if (!vis || u.cv[s]) && u.fails_at_vr(u.typed(u.st[(p >> 32) as usize], s), s, v) {
                return true;
            }
        }
        return false;
    }

    fn bc_uni_static(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        e: &bfx::SubsetAt,
    ) u64 {
        let x = e.from;
        let xl = f.origin_local[x as usize];
        if u.opq[x as usize] {
            return u.all(x);
        }
        let mut reads = replace(&mut u.pc, Vector::<u32>::new());
        reads.truncate(0);
        self.bc_uni_reads(body, f, e.point, xl, &mut reads);
        let mut pa = replace(&mut u.pa, Vector::<u32>::new());
        let mut rs: u64 = 0;
        let mut all = reads.len() == 0;
        let drops = bfx::sd_level(e.delta, 0) == bfx::SD_DROP as u32;
        for i in 0..reads.len() {
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, x, reads[i], &mut pa) {
                all = true;
                break;
            }
            let deref = drops && !self.bc_uni_through(body, reads[i]);
            rs = rs | self.bc_uni_behind(u, &pa, body.place(reads[i]).ty, deref);
        }
        if all {
            pa.truncate(0);
            for i in 0..u.cnt[x as usize] {
                pa.push(u.base[x as usize] + i);
            }
            rs = self.bc_uni_behind(u, &pa, body.local(xl).ty, drops);
        }
        u.pa = pa;
        u.pc = reads;
        return rs;
    }

    fn bc_uni_behind(self: &Self, u: &mut UniSt, pos: &Vector<u32>, ty: TypeId, deref: bool) u64 {
        let mut keep = replace(&mut u.toks, Vector::<u64>::new());
        keep.truncate(0);
        if deref {
            self.bc_uni_levels(ty, false, 0, &mut keep);
        }
        let mut rs: u64 = 0;
        for i in 0..pos.len() {
            if pos[i] < POS_STATIC && (!deref || i < keep.len() && keep[i] != 0) {
                rs = rs | u.st[pos[i] as usize];
            }
        }
        u.toks = keep;
        return rs;
    }

    fn bc_uni_levels(self: &Self, ty: TypeId, behind: bool, depth: i32, out: &mut Vector<u64>) {
        let n = self.bc_uni_len(ty, depth);
        if n == 0 || n > UNI_SLOTS_MAX {
            return;
        }
        let b = ast::pick(behind, 1u64, 0u64);
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            out.push(b);
            self.bc_uni_levels(y.as_data.elem, true, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_ARRAY {
            self.bc_uni_levels(y.as_data.arr.elem, behind, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            let view = self.bc_uni_view(it.module, it.decl);
            for _k in 0..self.mod_ast_ref(it.module).lifetimes_of(it.decl).len {
                out.push(b);
            }
            for i in 0..it.n {
                self.bc_uni_levels(it.args[i as usize], behind || view, depth + 1, out);
            }
        } else if y.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&y) == TYPE_NONE {
            out.push(b);
            if self.ast_ref().instance_valid(y.as_data.inst) {
                let it = *self.ast_ref().instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    for _k in 0..self.mod_ast_ref(it.module).lifetimes_of(it.decl).len {
                        out.push(1u64);
                    }
                    for i in 0..it.n {
                        self.bc_uni_levels(it.args[i as usize], true, depth + 1, out);
                    }
                }
            }
        } else {
            for _k in 0..n {
                out.push(b);
            }
        }
    }

    fn bc_uni_ty_vr(self: &Self, ow: &mut bfx::Owner, ty: TypeId, v: u64, depth: i32, out: &mut Vector<u64>) {
        let n = self.bc_uni_len(ty, depth);
        if n == 0 || n > UNI_SLOTS_MAX {
            return;
        }
        let vr = if v == 3 {
            2u64
        } else if v == 2 {
            1u64
        } else {
            0u64
        };
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            out.push(vr);
            let iv = if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                3u64
            } else {
                v
            };
            self.bc_uni_ty_vr(ow, y.as_data.elem, iv, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_ARRAY {
            self.bc_uni_ty_vr(ow, y.as_data.arr.elem, v, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            let (dm, dd) = if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.ast_ref().instance(y.as_data.inst);
                (it.module, it.decl)
            } else {
                (y.module, y.as_data.decl)
            };
            let vm = ow.var_mask(dm, dd, 0);
            let nlt = self.mod_ast_ref(dm).lifetimes_of(dd).len;
            for k in 0..nlt {
                let pv = bfx::Owner::var_slot(vm, k);
                let cv = bfx::Owner::var_combine(v, pick(pv == 0, 1u32, pv));
                out.push(
                    if cv == 3 {
                        2u64
                    } else if cv == 2 {
                        1u64
                    } else {
                        0u64
                    },
                );
            }
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.ast_ref().instance(y.as_data.inst);
                for i in 0..it.n {
                    let pv = bfx::Owner::var_slot(vm, nlt + i);
                    let cv = bfx::Owner::var_combine(v, pick(pv == 0, 1u32, pv));
                    self.bc_uni_ty_vr(ow, it.args[i as usize], cv, depth + 1, out);
                }
            }
        } else if y.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&y) == TYPE_NONE {
            out.push(vr);
            for _k in 1..n {
                out.push(2u64);
            }
        } else {
            for _k in 0..n {
                out.push(vr);
            }
        }
    }

    fn bc_uni_reads(self: &Self, body: &ir::CoreBody, f: &bfx::BodyFacts, point: u32, xl: u32, out: &mut Vector<u32>) {
        let mut si: u32 = 0;
        let blk = body.block(self.bc_uni_site(f, point, &mut si) as u32);
        let mut start: u32 = 0;
        let mut len: u32 = 0;
        let mut pool = true;
        if si < blk.stmt_len {
            let st = body.stmt(blk.stmt_start + si);
            if st.kind != ir::ST_ASSIGN {
                return;
            }
            let rv = body.rvalue(st.rvalue);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE {
                if body.place(rv.a).base == xl {
                    out.push(rv.a);
                }
                return;
            }
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_DYN || rv.kind == ir::RV_REPEAT {
                start = rv.a;
                len = 1;
                pool = false;
            } else if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE {
                start = rv.a;
                len = rv.b;
            }
        } else if blk.term.kind == ir::TM_CALL {
            start = blk.term.args_start;
            len = blk.term.args_len;
        }
        for k in 0..len {
            let oi = if pool {
                body.oper_arg((start + k) as usize)
            } else {
                start
            };
            if oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && body.place(op.data).base == xl {
                out.push(op.data);
            }
        }
    }

    fn bc_uni_len(self: &Self, ty: TypeId, depth: i32) u32 {
        if ty == TYPE_NONE {
            return 0;
        }
        if depth > 8 {
            return UNI_SLOTS_MAX + 1;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return (1 + self.bc_uni_len(y.as_data.elem, depth + 1)).min(UNI_SLOTS_MAX + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.bc_uni_len(y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.mod_ast_ref(y.module).lifetimes_of(y.as_data.decl).len;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            if !self.ast_ref().instance_valid(y.as_data.inst) {
                return UNI_SLOTS_MAX + 1;
            }
            let it = *self.ast_ref().instance(y.as_data.inst);
            let mut n = self.mod_ast_ref(it.module).lifetimes_of(it.decl).len;
            for i in 0..it.n {
                n += self.bc_uni_len(it.args[i as usize], depth + 1);
                if n > UNI_SLOTS_MAX {
                    return UNI_SLOTS_MAX + 1;
                }
            }
            return n;
        }
        if y.fn_sig() && !self.bc_uni_wide(&y) {
            return self.bc_uni_outer_count(&y);
        }
        if y.kind == TypeKind::TYPE_DYN {
            if self.ast_ref().dyn_fn_sig(&y) != TYPE_NONE {
                return 1 + self.bc_uni_outer_count(self.type_at(self.ast_ref().dyn_fn_sig(&y)));
            }
            let mut n: u32 = 1;
            if self.ast_ref().instance_valid(y.as_data.inst) {
                let it = *self.ast_ref().instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    n += self.mod_ast_ref(it.module).lifetimes_of(it.decl).len;
                    for i in 0..it.n {
                        n += self.bc_uni_len(it.args[i as usize], depth + 1);
                        if n > UNI_SLOTS_MAX {
                            return UNI_SLOTS_MAX + 1;
                        }
                    }
                }
            }
            return n;
        }
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_FIELD_PROJECTION || y.kind == TypeKind::TYPE_SLICE {
            return 1;
        }
        return 0;
    }

    fn bc_uni_wide(self: &Self, y: &Ty) bool {
        return self.ast_ref().instance(y.as_data.fnp.sig).lts == LTS_WIDE;
    }

    fn bc_uni_outer_count(self: &Self, y: &Ty) u32 {
        let a = self.ast_ref();
        let mut g: u32 = 0;
        for k in 0..a.sig_lt_len(y) {
            let c = a.sig_lt_class(y, k);
            if c >= LC_OUTER && c != LC_TOO_MANY && (c - LC_OUTER) as u32 >= g {
                g = (c - LC_OUTER) as u32 + 1;
            }
        }
        return g;
    }

    const fn bc_uni_view(self: &Self, m: ModuleId, d: NodeId) bool {
        return d != NODE_NONE && (m == self.ph_slice.mid && d == self.ph_slice.node || m == self.ph_slicemut.mid && d == self.ph_slicemut.node);
    }

    fn bc_uni_decl(self: &Self, ty: TypeId, d: &mut DefId, nargs: &mut u32) bool {
        let y = *self.type_at(ty);
        *nargs = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *d = DefId { module: y.module, node: y.as_data.decl };
            return y.as_data.decl != NODE_NONE;
        }
        if y.kind != TypeKind::TYPE_INSTANCE || !self.ast_ref().instance_valid(y.as_data.inst) {
            return false;
        }
        let it = *self.ast_ref().instance(y.as_data.inst);
        *d = DefId { module: it.module, node: it.decl };
        *nargs = it.n;
        return true;
    }

    fn bc_uni_arg(self: &Self, ty: TypeId, i: u32) TypeId {
        let it = *self.ast_ref().instance(self.type_at(ty).as_data.inst);
        return it.args[i as usize];
    }

    fn bc_uni_unself(self: &Self, m: ModuleId, ext: NodeId, tyn: NodeId) NodeId {
        if tyn == NODE_NONE || self.mod_ast_ref(m).at_const(tyn).kind != NodeKind::NODE_TYPE_PATH || !self.tc_path_is_self(
            m,
            tyn,
        ) {
            return tyn;
        }
        if ext == NODE_NONE {
            return NODE_NONE;
        }
        if self.mod_ast_ref(m).at_const(ext).kind == NodeKind::NODE_INTERFACE {
            return tyn;
        }
        return self.mod_ast_ref(m).ext(ext).extend_def.target_type;
    }

    fn bc_uni_ltkey(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        at: NodeId,
        slot: u32,
        bf: u64,
    ) {
        if lt != NODE_NONE && tc::span_is(self.mod_src(m), self.tc_lt_name_in(m, lt), "'static") {
            u.keys.push(UK_STATIC);
            u.keys.push(bf);
            return;
        }
        let tk = ow.lt_tok(m, lt);
        if tk == 0 {
            u.keys.push(UK_EL | at as u64 << 8 | slot as u64);
            u.keys.push(bf);
            return;
        }
        u.keys.push(tk);
        u.keys.push(lt as u64 << 32 | bf);
    }

    fn bc_uni_walk(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn0: NodeId,
        ty: TypeId,
        flags: u64,
        depth: i32,
    ) bool {
        let ns = self.bc_uni_len(ty, 0);
        if ns == 0 {
            return true;
        }
        if ns > UNI_SLOTS_MAX || depth > 8 {
            return false;
        }
        let tn = self.bc_uni_unself(m, ext, tn0);
        if tn == NODE_NONE {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        let bf = flags;
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let mut d = a.path_def(tn);
            if ext != NODE_NONE && a.at_const(ext).kind == NodeKind::NODE_INTERFACE && self.tc_path_is_self(m, tn) {
                d = DefId { module: m, node: ext };
            }
            if d.node != NODE_NONE && (d.node == ext && d.module == m || self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM) {
                if u.wdecl.node != NODE_NONE {
                    let gi = self.bc_uni_gen_index(u.wdecl, d);
                    if gi != UNI_NONE && (gi as usize >= u.wargs.len() || u.wargs[gi as usize] != ty) {
                        return false;
                    }
                }
                for j in 0..ns {
                    u.keys.push(UK_GEN | d.module as u64 << 32 | d.node as u64);
                    u.keys.push(tn as u64 << 32 | bf | j as u64);
                }
                return true;
            }
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !n.is_ref_type() {
                return false;
            }
            self.bc_uni_ltkey(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, bf);
            let mut nf = bf | UA_BEHIND;
            if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && (bf & (UA_CO | UA_CONTRA)) != 0 {
                nf = nf | UA_CO | UA_CONTRA;
            }
            return self.bc_uni_walk(ow, u, m, ext, n.as_data.indirect_type.ty, y.as_data.elem, nf, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return n.kind == NodeKind::NODE_ARRAY_TYPE && self.bc_uni_walk(
                ow,
                u,
                m,
                ext,
                n.as_data.array_type.element,
                y.as_data.arr.elem,
                bf,
                depth + 1,
            );
        }
        if y.fn_sig() && !self.bc_uni_wide(&y) {
            return self.bc_uni_walk_fn(ow, u, m, tn, &y, ns, bf, depth);
        }
        if y.kind == TypeKind::TYPE_DYN {
            if n.kind == NodeKind::NODE_TYPE_PATH && a.at_const(tn).as_data.type_path.args.len >= 1 {
                let bd = a.path_def(tn);
                if bd.node == self.ph_box.node && bd.module == self.ph_box.mid {
                    return self.bc_uni_walk(
                        ow,
                        u,
                        m,
                        ext,
                        a.list(a.at_const(tn).as_data.type_path.args)[0],
                        ty,
                        bf,
                        depth + 1,
                    );
                }
            }
            if n.is_ref_type() {
                let itn = self.bc_uni_unself(m, ext, n.as_data.indirect_type.ty);
                if itn != NODE_NONE && a.at_const(itn).kind == NodeKind::NODE_TYPE_PATH {
                    let mut id = a.path_def(itn);
                    if ext != NODE_NONE && a.at_const(ext).kind == NodeKind::NODE_INTERFACE && self.tc_path_is_self(
                        m,
                        itn,
                    ) {
                        id = DefId { module: m, node: ext };
                    }
                    if id.node != NODE_NONE && id.node == ext && id.module == m {
                        for j in 0..ns {
                            u.keys.push(UK_GEN | id.module as u64 << 32 | id.node as u64);
                            u.keys.push(tn as u64 << 32 | bf | j as u64);
                        }
                        return true;
                    }
                }
            }
            if n.kind != NodeKind::NODE_DYN_TYPE {
                return false;
            }
            if y.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                u.keys.push(UK_STATIC);
                u.keys.push(bf);
            } else {
                self.bc_uni_ltkey(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, bf);
            }
            let fsid = self.ast_ref().dyn_fn_sig(&y);
            if fsid != TYPE_NONE {
                let fy = *self.type_at(fsid);
                return self.bc_uni_walk_fn(ow, u, m, n.as_data.indirect_type.ty, &fy, ns - 1, bf, depth);
            }
            if ns == 1 {
                return true;
            }
            if self.ast_ref().instance_valid(y.as_data.inst) {
                let it = *self.ast_ref().instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    let mut nf = bf | UA_BEHIND;
                    if (bf & (UA_CO | UA_CONTRA)) != 0 {
                        nf = nf | UA_CO | UA_CONTRA;
                    }
                    return self.bc_uni_walk_decl(
                        ow,
                        u,
                        m,
                        ext,
                        n.as_data.indirect_type.ty,
                        ty,
                        DefId { module: it.module, node: it.decl },
                        it.n,
                        nf,
                        depth + 1,
                        None,
                    );
                }
            }
            return true;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(ty, &mut d, &mut nargs) {
            u.keys.push(UK_OPQ);
            u.keys.push(tn as u64 << 32 | bf);
            return true;
        }
        return self.bc_uni_walk_decl(ow, u, m, ext, tn, ty, d, nargs, bf, depth, None);
    }

    fn bc_uni_walk_fn(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        tn: NodeId,
        y: &Ty,
        ns: u32,
        bf: u64,
        depth: i32,
    ) bool {
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        if n.kind != NodeKind::NODE_FUNCTION_TYPE {
            return false;
        }
        let k0 = u.keys.len();
        for _g in 0..ns {
            u.keys.push(0);
            u.keys.push(bf & UA_BEHIND);
        }
        let ft = n.as_fn_type();
        let mut ou = UniOuter { fy: y, kp: 0, k0: k0 };
        let ov = bf >> 17 & 3u64;
        for i in 0..ft.returns.len + ft.params.len {
            let r = i < ft.returns.len;
            let j = if r {
                i
            } else {
                i - ft.returns.len
            };
            let sl = a.list(
                if r {
                    ft.returns
                } else {
                    ft.params
                },
            )[j as usize];
            let st = self.ast_ref().sig_at(y, r, j);
            let mut f = ast::pick(r, UA_CO, UA_CONTRA);
            if ov != 0 {
                f = bfx::Owner::var_combine(ov, f >> 17) << 17;
            }
            if !self.bc_uni_outer(ow, u, m, a.slot_type_node(sl), st, &mut ou, f, depth + 1) {
                return false;
            }
        }
        for g in 0..ns as usize {
            if u.keys[k0 + 2 * g] == 0 {
                return false;
            }
        }
        return true;
    }

    fn bc_uni_walk_decl(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn: NodeId,
        ty: TypeId,
        d: DefId,
        nargs: u32,
        flags: u64,
        depth: i32,
        ou0: Option<&mut UniOuter>,
    ) bool {
        let mut ou = ou0;
        let has_ou = ou.is_some();
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        if n.kind == NodeKind::NODE_SLICE_TYPE {
            if nargs != 1 || !has_ou && !self.bc_uni_view(d.module, d.node) {
                return false;
            }
            self.bc_uni_lt_or_outer(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, flags, &mut ou);
            let mut cf = ast::pick(has_ou, flags, flags | UA_BEHIND);
            if d.module == self.ph_slicemut.mid && d.node == self.ph_slicemut.node && (has_ou || (flags & (UA_CO | UA_CONTRA)) != 0) {
                cf = cf | UA_CO | UA_CONTRA;
            }
            return self.bc_uni_rec(
                ow,
                u,
                m,
                ext,
                n.as_data.indirect_type.ty,
                self.bc_uni_arg(ty, 0),
                cf,
                depth + 1,
                &mut ou,
            );
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            if es.len != nargs {
                return false;
            }
            for i in 0..nargs {
                if !self.bc_uni_rec(
                    ow,
                    u,
                    m,
                    ext,
                    a.list(es)[i as usize],
                    self.bc_uni_arg(ty, i),
                    flags,
                    depth + 1,
                    &mut ou,
                ) {
                    return false;
                }
            }
            return true;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let pd = a.path_def(tn);
        if pd.node != d.node || pd.module != d.module {
            return false;
        }
        let inner = ast::pick(has_ou, UA_CO | UA_CONTRA, UA_BEHIND);
        let ov = if has_ou {
            0u64
        } else {
            flags >> 17 & 3u64
        };
        let is_iface = self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_INTERFACE;
        let vm = if ov != 0 && !is_iface {
            ow.var_mask(d.module, d.node, 0)
        } else {
            0u64
        };
        let nlt = self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        let args = a.at_const(tn).as_data.type_path.args;
        let mut k: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME && k < nlt {
                let lf = Self::bc_uni_slot_flags(inner, ov, is_iface, vm, k);
                self.bc_uni_lt_or_outer(ow, u, m, aid, tn, k, lf, &mut ou);
                k += 1;
            }
        }
        while k < nlt {
            let lf = Self::bc_uni_slot_flags(inner, ov, is_iface, vm, k);
            self.bc_uni_lt_or_outer(ow, u, m, NODE_NONE, tn, k, lf, &mut ou);
            k += 1;
        }
        let mut ti: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind != NodeKind::NODE_LIFETIME {
                let tf = Self::bc_uni_slot_flags(inner, ov, is_iface, vm, nlt + ti);
                if ti >= nargs || !self.bc_uni_rec(ow, u, m, ext, aid, self.bc_uni_arg(ty, ti), tf, depth + 1, &mut ou) {
                    return false;
                }
                ti += 1;
            }
        }
        if has_ou {
            return ti == nargs;
        }
        while ti < nargs {
            if self.bc_uni_len(self.bc_uni_arg(ty, ti), 0) != 0 {
                return false;
            }
            ti += 1;
        }
        return true;
    }

    const fn bc_uni_slot_flags(inner: u64, ov: u64, is_iface: bool, vm: u64, slot: u32) u64 {
        if ov == 0 {
            return inner;
        }
        let pv = if is_iface {
            3u64
        } else {
            bfx::Owner::var_slot(vm, slot)
        };
        return UA_BEHIND | bfx::Owner::var_combine(ov, pick(pv == 0, 1u64, pv)) << 17;
    }

    fn bc_uni_lt_or_outer(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        tn: NodeId,
        k: u32,
        flags: u64,
        ou: &mut Option<&mut UniOuter>,
    ) {
        switch ou {
            Some(o) => {
                // Safety: `o.fy` points to the live signature `Ty` borrowed by the caller's walk.
                self.bc_uni_outer_at(ow, u, m, lt, tn, k, unsafe &*o.fy, &mut o.kp, o.k0, flags);
            },
            None => {
                self.bc_uni_ltkey(ow, u, m, lt, tn, k, flags);
            },
        }
    }

    fn bc_uni_rec(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn: NodeId,
        ty: TypeId,
        flags: u64,
        depth: i32,
        ou: &mut Option<&mut UniOuter>,
    ) bool {
        switch ou {
            Some(o) => {
                return self.bc_uni_outer(ow, u, m, tn, ty, *o, flags, depth);
            },
            None => {
                return self.bc_uni_walk(ow, u, m, ext, tn, ty, flags, depth);
            },
        }
    }

    fn bc_uni_outer(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        tn: NodeId,
        ty: TypeId,
        ou: &mut UniOuter,
        vf: u64,
        depth: i32,
    ) bool {
        if ty == TYPE_NONE {
            return true;
        }
        if tn == NODE_NONE || depth > 16 {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        let y = *self.type_at(ty);
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let gd = a.path_def(tn);
            if gd.node != NODE_NONE && self.mod_ast_ref(gd.module).at_const(gd.node).kind == NodeKind::NODE_GENERIC_PARAM {
                let mut sg = UniSig {
                    fy: ou.fy,
                    kpos: ou.kp,
                    gk: UK_GEN | gd.module as u64 << 32 | gd.node as u64,
                    k0: ou.k0,
                    vf: vf,
                };
                let ok = self.bc_uni_sig_walk(u, &mut sg, ty, false, true, depth + 1);
                ou.kp = sg.kpos;
                return ok;
            }
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !n.is_ref_type() {
                return false;
            }
            // Safety: `ou.fy` points to the live signature `Ty` borrowed by the caller's walk.
            self.bc_uni_outer_at(
                ow,
                u,
                m,
                n.as_data.indirect_type.lifetime,
                tn,
                0,
                unsafe &*ou.fy,
                &mut ou.kp,
                ou.k0,
                vf,
            );
            let iv = ast::pick(y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, UA_CO | UA_CONTRA, vf);
            return self.bc_uni_outer(ow, u, m, n.as_data.indirect_type.ty, y.as_data.elem, ou, iv, depth + 1);
        }
        if y.kind == TypeKind::TYPE_POINTER {
            return n.kind == NodeKind::NODE_POINTER_TYPE && self.bc_uni_outer(
                ow,
                u,
                m,
                n.as_data.indirect_type.ty,
                y.as_data.elem,
                ou,
                UA_CO | UA_CONTRA,
                depth + 1,
            );
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return n.kind == NodeKind::NODE_ARRAY_TYPE && self.bc_uni_outer(
                ow,
                u,
                m,
                n.as_data.array_type.element,
                y.as_data.arr.elem,
                ou,
                vf,
                depth + 1,
            );
        }
        if y.fn_sig() || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            return false;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(ty, &mut d, &mut nargs) {
            return true;
        }
        return self.bc_uni_walk_decl(ow, u, m, NODE_NONE, tn, ty, d, nargs, vf, depth, Some(ou));
    }

    fn bc_uni_outer_key(self: &Self, u: &mut UniSt, gk: u64, j: u32, fy: &Ty, kp: &mut u32, k0: usize, vf: u64) {
        let c = self.ast_ref().sig_lt_class(fy, *kp);
        *kp += 1;
        if c < LC_OUTER || c == LC_TOO_MANY {
            return;
        }
        let g = k0 + 2 * (c - LC_OUTER) as usize;
        if g >= u.keys.len() {
            return;
        }
        u.keys.set(g + 1, u.keys[g + 1] | vf);
        if u.keys[g] == 0 {
            u.keys.set(g, gk);
            u.keys.set(g + 1, u.keys[g + 1] | j as u64);
        }
    }

    fn bc_uni_outer_at(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        at: NodeId,
        slot: u32,
        fy: &Ty,
        kp: &mut u32,
        k0: usize,
        vf: u64,
    ) {
        let c = self.ast_ref().sig_lt_class(fy, *kp);
        *kp += 1;
        if c < LC_OUTER || c == LC_TOO_MANY {
            return;
        }
        let g = k0 + 2 * (c - LC_OUTER) as usize;
        if g >= u.keys.len() {
            return;
        }
        u.keys.set(g + 1, u.keys[g + 1] | vf);
        if u.keys[g] != 0 {
            return;
        }
        let k1 = u.keys.len();
        self.bc_uni_ltkey(ow, u, m, lt, at, slot, 0);
        let key = u.keys[k1];
        let aux = u.keys[k1 + 1];
        u.keys.truncate(k1);
        if key >> 63 != 0 {
            u.keys.set(g, key);
            u.keys.set(g + 1, u.keys[g + 1] | aux);
        }
    }

    fn bc_uni_gen_index(self: &Self, d: DefId, g: DefId) u32 {
        if g.module != d.module {
            return UNI_NONE;
        }
        let gs = self.mod_ast_ref(d.module).ext(d.node).aggregate.generics;
        for i in 0..gs.len {
            if self.mod_ast_ref(d.module).list(gs)[i as usize] == g.node {
                return i;
            }
        }
        return UNI_NONE;
    }

    fn bc_uni_field(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        pty: TypeId,
        fnode: NodeId,
        fty: TypeId,
        pos: &mut Vector<u32>,
        mark: usize,
    ) bool {
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if fnode == NODE_NONE || !self.bc_uni_decl(pty, &mut d, &mut nargs) {
            return false;
        }
        let w0 = u.wdecl;
        let k0 = u.keys.len();
        let a0 = u.wargs.len();
        u.wdecl = d;
        for i in 0..nargs {
            u.wargs.push(self.bc_uni_arg(pty, i));
        }
        let mut wa = replace(&mut u.wargs, Vector::<TypeId>::new());
        let mut own = Vector::<TypeId>::new();
        for i in a0..wa.len() {
            own.push(wa[i]);
        }
        wa.truncate(a0);
        u.wargs = own;
        let ok = self.bc_uni_walk(ow, u, d.module, NODE_NONE, fnode, fty, 0, 0);
        u.wargs = wa;
        u.wdecl = w0;
        if !ok {
            u.keys.truncate(k0);
            return false;
        }
        let da = self.mod_ast_ref(d.module);
        let lts = da.lifetimes_of(d.node);
        let pl = pos.len();
        let mut i = k0;
        while i + 1 < u.keys.len() {
            let key = u.keys[i];
            let aux = u.keys[i + 1];
            i += 2;
            if key == UK_STATIC {
                pos.push(POS_STATIC);
                continue;
            }
            let mut at = POS_NONE;
            if key >> 63 != 0 {
                for k in 0..lts.len {
                    if ow.lt_tok(d.module, da.list(lts)[k as usize]) == key {
                        at = (mark + k as usize) as u32;
                    }
                }
            } else if (key & UK_GEN) != 0 {
                let gi = self.bc_uni_gen_index(
                    d,
                    DefId { module: (key >> 32 & 0xFFFFFF) as ModuleId, node: (key & 0xFFFFFFFFu64) as NodeId },
                );
                if gi != UNI_NONE && gi < nargs {
                    let mut off = lts.len;
                    for g in 0..gi {
                        off += self.bc_uni_len(self.bc_uni_arg(pty, g), 0);
                    }
                    at = (mark + (off + (aux & 0xFFFF) as u32) as usize) as u32;
                }
            }
            if at == POS_NONE || at as usize >= pl {
                pos.truncate(pl);
                u.keys.truncate(k0);
                return false;
            }
            pos.push(pos[at as usize]);
        }
        u.keys.truncate(k0);
        let cnt = pos.len() - pl;
        for j in 0..cnt {
            pos.set(mark + j, pos[pl + j]);
        }
        pos.truncate(mark + cnt);
        return true;
    }

    fn bc_uni_field_node(self: &Self, ty: TypeId, variant: NodeId, pj: &ir::Projection) NodeId {
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(ty, &mut d, &mut nargs) {
            return NODE_NONE;
        }
        let da = self.mod_ast_ref(d.module);
        let ms = if variant != NODE_NONE {
            da.at_const(variant).as_data.variant.payload
        } else {
            da.ext(d.node).aggregate.members
        };
        let mut mn = NODE_NONE;
        if pj.sub != NODE_NONE {
            for j in 0..ms.len {
                if da.list(ms)[j as usize] == pj.sub {
                    mn = pj.sub;
                }
            }
        } else if pj.data < ms.len {
            mn = da.list(ms)[pj.data as usize];
        }
        if mn != NODE_NONE && da.at_const(mn).kind == NodeKind::NODE_FIELD {
            return da.at_const(mn).as_data.field.ty;
        }
        return mn;
    }

    fn bc_uni_project(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        o: u32,
        p: ir::PlaceId,
        out: &mut Vector<u32>,
    ) bool {
        let mark = out.len();
        if u.opq[o as usize] {
            return false;
        }
        for i in 0..u.cnt[o as usize] {
            out.push(u.base[o as usize] + i);
        }
        let pl = body.place(p);
        let mut ty = body.local(pl.base).ty;
        let mut variant = NODE_NONE;
        for k in 0..pl.proj_len {
            let pj = body.proj(pl.proj_start + k);
            let y = *self.type_at(ty);
            if pj.kind == ir::PJ_DEREF || pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST {
                let mut d = DefId { module: 0, node: NODE_NONE };
                let mut nargs: u32 = 0;
                let view = pj.kind != ir::PJ_DEREF && self.bc_uni_decl(ty, &mut d, &mut nargs) && self.bc_uni_view(
                    d.module,
                    d.node,
                );
                if y.kind == TypeKind::TYPE_REFERENCE && pj.kind == ir::PJ_DEREF || view {
                    for j in mark..out.len() - 1 {
                        out.set(j, out[j + 1]);
                    }
                    out.truncate(out.len() - 1);
                } else if y.kind == TypeKind::TYPE_POINTER {
                    out.truncate(mark);
                    for _j in 0..self.bc_uni_len(pj.ty, 0) {
                        out.push(POS_NONE);
                    }
                } else if y.kind != TypeKind::TYPE_ARRAY && !y.is_vec() {
                    return false;
                }
            } else if pj.kind == ir::PJ_DOWNCAST {
                variant = pj.sub;
            } else if pj.kind == ir::PJ_FIELD {
                if !self.bc_uni_field(ow, u, ty, self.bc_uni_field_node(ty, variant, &pj), pj.ty, out, mark) {
                    return false;
                }
                variant = NODE_NONE;
            } else {
                return false;
            }
            ty = pj.ty;
        }
        return out.len() - mark == self.bc_uni_len(pl.ty, 0) as usize;
    }

    fn bc_uni_through(self: &Self, body: &ir::CoreBody, p: ir::PlaceId) bool {
        let pl = body.place(p);
        let mut ty = body.local(pl.base).ty;
        for k in 0..pl.proj_len {
            let pj = body.proj(pl.proj_start + k);
            let mut d = DefId { module: 0, node: NODE_NONE };
            let mut nargs: u32 = 0;
            if pj.kind == ir::PJ_DEREF && self.type_at(ty).kind == TypeKind::TYPE_REFERENCE || (pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST) && self.bc_uni_decl(
                ty,
                &mut d,
                &mut nargs,
            ) && self.bc_uni_view(d.module, d.node) {
                return true;
            }
            ty = pj.ty;
        }
        return false;
    }

    fn bc_uni_locate(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        c: TypeId,
        src: &Vector<u32>,
        at: usize,
        w: TypeId,
        out: &mut Vector<u32>,
        depth: i32,
    ) u32 {
        let lc = self.bc_uni_len(c, 0);
        if depth > 4 || lc > UNI_SLOTS_MAX || at + lc as usize > src.len() {
            return 0;
        }
        if c == w {
            for i in 0..lc {
                out.push(src[at + i as usize]);
            }
            return 1;
        }
        let y = *self.type_at(c);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return self.bc_uni_locate(ow, u, y.as_data.elem, src, at + 1, w, out, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.bc_uni_locate(ow, u, y.as_data.arr.elem, src, at, w, out, depth + 1);
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(c, &mut d, &mut nargs) {
            return 0;
        }
        let mut n: u32 = 0;
        let mut off = self.mod_ast_ref(d.module).lifetimes_of(d.node).len as usize;
        for i in 0..nargs {
            let ai = self.bc_uni_arg(c, i);
            n += self.bc_uni_locate(ow, u, ai, src, at + off, w, out, depth + 1);
            off += self.bc_uni_len(ai, 0) as usize;
        }
        let dn = *self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind == NodeKind::NODE_STRUCT {
            let ms = self.mod_ast_ref(d.module).ext(d.node).aggregate.members;
            for j in 0..ms.len {
                let fd = self.mod_ast_ref(d.module).list(ms)[j as usize];
                if self.mod_ast_ref(d.module).at_const(fd).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let mark = out.len();
                for i in 0..lc {
                    out.push(src[at + i as usize]);
                }
                if self.bc_uni_field(ow, u, c, self.mod_ast_ref(d.module).at_const(fd).as_data.field.ty, w, out, mark) {
                    n += 1;
                } else {
                    out.truncate(mark);
                }
            }
        }
        return n;
    }

    fn bc_uni_map(self: &Self, ow: &mut bfx::Owner, u: &mut UniSt, body: &ir::CoreBody, f: &bfx::BodyFacts, k: u32) u64 {
        if u.emap[k as usize] != EM_NONE {
            return u.emap[k as usize];
        }
        let e = *f.subsets.at(k as usize);
        let mut tor = e.to;
        if e.to < f.nuniversal {
            let l = u.phl[e.to as usize];
            tor = if l == bfx::BF_NONE {
                bfx::BF_NONE
            } else {
                f.local_origin[l as usize]
            };
        }
        let mut r = EM_COARSE;
        if tor != bfx::BF_NONE && !u.opq[e.from as usize] && !u.opq[tor as usize] {
            let start = u.pairs.len();
            let mut pa = replace(&mut u.pa, Vector::<u32>::new());
            let mut pb = replace(&mut u.pb, Vector::<u32>::new());
            let mut pc = replace(&mut u.pc, Vector::<u32>::new());
            pa.truncate(0);
            pb.truncate(0);
            pc.truncate(0);
            if self.bc_uni_map_op(ow, u, body, f, &e, tor, &mut pa, &mut pb, &mut pc) {
                r = start as u64 << 32 | (u.pairs.len() - start) as u64;
            } else {
                u.pairs.truncate(start);
            }
            u.pa = pa;
            u.pb = pb;
            u.pc = pc;
        }
        u.emap.set(k as usize, r);
        return r;
    }

    fn bc_uni_dest(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        tor: u32,
        tl: u32,
        p: ir::PlaceId,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) u32 {
        pb.truncate(0);
        if body.place(p).base == tl {
            if self.bc_uni_project(ow, u, body, tor, p, pb) {
                return 1;
            }
            pb.truncate(0);
            return 0;
        }
        pc.truncate(0);
        for i in 0..u.cnt[tor as usize] {
            pc.push(u.base[tor as usize] + i);
        }
        return self.bc_uni_locate(ow, u, body.local(tl).ty, pc, 0, body.place(p).ty, pb, 0);
    }

    // Maps one `SubsetAt` edge's source origin `e.from` to target origin `tor` at fine slot
    // granularity by inspecting the Core IR statement or call at `e.point` and appending `(src, dst)`
    // slot pairs to `u.pairs`. Returns `false` so the caller falls back to coarse all-to-all flow.
    fn bc_uni_map_op(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        e: &bfx::SubsetAt,
        tor: u32,
        pa: &mut Vector<u32>,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) bool {
        let xl = f.origin_local[e.from as usize];
        let tl = f.origin_local[tor as usize];
        let mut si: u32 = 0;
        let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
        if si >= blk.stmt_len {
            return blk.term.kind == ir::TM_CALL && self.bc_uni_map_call(
                ow,
                u,
                body,
                e,
                xl,
                tor,
                tl,
                &blk.term,
                pa,
                pb,
                pc,
            );
        }
        let st = body.stmt(blk.stmt_start + si);
        if st.kind != ir::ST_ASSIGN {
            return false;
        }
        // Reference/reborrow/slice assignments: handle reverse flow through reborrowed places and
        // forward lifetime-slot shifting by +1 for the newly created reference layer.
        let rv = body.rvalue(st.rvalue);
        let dty = body.place(st.place).ty;
        let mut q: ir::PlaceId = ir::IR_NONE;
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE {
            q = rv.a;
        } else if rv.kind == ir::RV_USE && rv.b != 0 {
            let op = body.operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                q = op.data;
            }
        }
        if q != ir::IR_NONE && rv.kind != ir::RV_SLICE && body.place(st.place).base == xl && body.place(q).base == tl {
            if !self.bc_uni_project(ow, u, body, e.from, st.place, pa) || !self.bc_uni_project(ow, u, body, tor, q, pb) || pa.len() != pb.len() + 1 {
                return false;
            }
            for i in 0..pb.len() {
                u.pair(pa[i + 1], pb[i]);
            }
            return true;
        }
        let nc = self.bc_uni_dest(ow, u, body, tor, tl, st.place, pb, pc);
        let lv = self.bc_uni_len(dty, 0) as usize;
        if nc == 0 || pb.len() != nc as usize * lv {
            return false;
        }
        if q != ir::IR_NONE {
            if body.place(q).base != xl {
                return false;
            }
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, q, pa) {
                return false;
            }
            if rv.kind == ir::RV_SLICE {
                pc.truncate(0);
                let mut d = DefId { module: 0, node: NODE_NONE };
                let mut nargs: u32 = 0;
                if !self.bc_uni_decl(dty, &mut d, &mut nargs) || nargs != 1 {
                    return false;
                }
                let elem = self.bc_uni_arg(dty, 0);
                let le = self.bc_uni_len(elem, 0) as usize;
                let ne = self.bc_uni_locate(ow, u, body.place(q).ty, pa, 0, elem, pc, 0) as usize;
                if le + 1 != lv || ne == 0 && le != 0 {
                    return false;
                }
                for c in 0..nc as usize {
                    for j in 0..ne {
                        for i in 0..le {
                            u.pair(pc[j * le + i], pb[c * lv + 1 + i]);
                        }
                    }
                }
                return true;
            }
            if pa.len() + 1 != lv {
                return false;
            }
            for c in 0..nc as usize {
                for i in 0..pa.len() {
                    u.pair(pa[i], pb[c * lv + 1 + i]);
                }
            }
            return true;
        }
        // Direct copies/casts/coercions (including `dyn` unsizing) and aggregate/closure field packing.
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_DYN {
            let op = body.operand(rv.a);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || body.place(op.data).base != xl {
                return false;
            }
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, op.data, pa) {
                return false;
            }
            if rv.kind == ir::RV_DYN {
                let qty = body.place(op.data).ty;
                let qy = *self.type_at(qty);
                if qy.kind == TypeKind::TYPE_DYN && pa.len() == lv {
                    for c in 0..nc as usize {
                        for i in 0..lv {
                            u.pair(pa[i], pb[c * lv + i]);
                        }
                    }
                    return true;
                }
                let start = if qy.kind == TypeKind::TYPE_REFERENCE && self.ast_ref().dyn_fn_sig(self.type_at(dty)) == TYPE_NONE {
                    1usize
                } else {
                    0usize
                };
                for c in 0..nc as usize {
                    if start == 1 && pa.len() != 0 && lv != 0 {
                        u.pair(pa[0], pb[c * lv]);
                    }
                    for i in start..pa.len() {
                        for j in 0..lv {
                            u.pair(pa[i], pb[c * lv + j]);
                        }
                    }
                }
                return true;
            }
            if pa.len() != lv {
                return false;
            }
            for c in 0..nc as usize {
                for i in 0..lv {
                    u.pair(pa[i], pb[c * lv + i]);
                }
            }
            return true;
        }
        if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE {
            let mut hit = false;
            for i in 0..rv.b {
                let oi = body.oper_arg((rv.a + i) as usize);
                if oi == ir::IR_NONE {
                    continue;
                }
                let op = body.operand(oi);
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || body.place(op.data).base != xl {
                    continue;
                }
                hit = true;
                pa.truncate(0);
                if !self.bc_uni_project(ow, u, body, e.from, op.data, pa) {
                    return false;
                }
                for c in 0..nc as usize {
                    if rv.kind == ir::RV_CLOSURE {
                        for s in 0..pa.len() {
                            for j in 0..lv {
                                u.pair(pa[s], pb[c * lv + j]);
                            }
                        }
                        continue;
                    }
                    pc.truncate(0);
                    for j in 0..lv {
                        pc.push(pb[c * lv + j]);
                    }
                    if rv.c != ir::AGG_ARRAY {
                        let mut fnode = NODE_NONE;
                        let mut d = DefId { module: 0, node: NODE_NONE };
                        let mut nargs: u32 = 0;
                        if self.bc_uni_decl(dty, &mut d, &mut nargs) {
                            let da = self.mod_ast_ref(d.module);
                            let ms = if rv.c == ir::AGG_VARIANT {
                                da.at_const(rv.item.node).as_data.variant.payload
                            } else {
                                da.ext(d.node).aggregate.members
                            };
                            if i < ms.len {
                                fnode = da.list(ms)[i as usize];
                                if da.at_const(fnode).kind == NodeKind::NODE_FIELD {
                                    fnode = da.at_const(fnode).as_data.field.ty;
                                }
                            }
                        }
                        if !self.bc_uni_field(ow, u, dty, fnode, body.place(op.data).ty, pc, 0) {
                            return false;
                        }
                    }
                    if pc.len() != pa.len() {
                        return false;
                    }
                    for s in 0..pa.len() {
                        u.pair(pa[s], pc[s]);
                    }
                }
            }
            return hit;
        }
        return false;
    }

    fn bc_uni_arg_keys(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        pn: NodeId,
        qty: TypeId,
    ) bool {
        let tn = self.bc_uni_unself(m, ext, pn);
        if tn == NODE_NONE {
            return false;
        }
        let n = *self.mod_ast_ref(m).at_const(tn);
        let yk = self.type_at(qty).kind;
        if n.is_ref_type() && yk != TypeKind::TYPE_REFERENCE && yk != TypeKind::TYPE_POINTER {
            return self.bc_uni_walk(ow, u, m, ext, n.as_data.indirect_type.ty, qty, UA_BEHIND, 0);
        }
        return self.bc_uni_walk(ow, u, m, ext, tn, qty, 0, 0);
    }

    fn bc_uni_gen_open(self: &Self, g: DefId) bool {
        let ga = self.mod_ast_ref(g.module);
        if ga.at_const(g.node).kind == NodeKind::NODE_INTERFACE {
            return ga.ext(g.node).interface_def.generics.len != 0 || ga.lifetimes_of(g.node).len != 0;
        }
        let bs = ga.ext(g.node).generic_param.bounds;
        for i in 0..bs.len {
            let b = *ga.at_const(ga.list(bs)[i as usize]);
            if b.kind != NodeKind::NODE_TYPE_PATH || ga.at_const(ga.list(bs)[i as usize]).as_data.type_path.args.len != 0 {
                return true;
            }
        }
        for w in 0..ga.where_bounds.len() {
            if ga.where_scope(w, g.node, NODE_NONE) != WHERE_NONE {
                return true;
            }
        }
        return false;
    }

    fn bc_uni_take(self: &Self, ow: &bfx::Owner, u: &mut UniSt, rel: u64, key: u64, aux: u64, dst: u32) {
        if dst >= POS_STATIC {
            return;
        }
        let gen = (key & UK_GEN) != 0 && key >> 63 == 0;
        let open = gen && self.bc_uni_gen_open(
            DefId { module: (key >> 32 & 0xFFFFFF) as ModuleId, node: (key & 0xFFFFFFFFu64) as NodeId },
        );
        let lt = key >> 63 != 0 || (key & UK_EL) != 0 || key == UK_STATIC;
        let mut toks = replace(&mut u.toks, Vector::<u64>::new());
        toks.truncate(0);
        if key >> 63 != 0 {
            toks.push(key);
            ow.rel_widen(rel, true, &mut toks);
        }
        let mut i: usize = 0;
        while i + 2 < u.bind.len() {
            let bk = u.bind[i];
            let ba = u.bind[i + 1];
            let src = u.bind[i + 2] as u32;
            i += 3;
            let bgen = (bk & UK_GEN) != 0 && bk >> 63 == 0;
            let ok = open || bk == UK_ANY || bgen && self.bc_uni_gen_open(
                DefId { module: (bk >> 32 & 0xFFFFFF) as ModuleId, node: (bk & 0xFFFFFFFFu64) as NodeId },
            ) || bk == key && (!gen || (ba & 0xFFFF) == (aux & 0xFFFF)) || lt && (bk == UK_STATIC || toks.contains(&bk));
            if ok {
                u.pair(src, dst);
            }
        }
        u.toks = toks;
    }

    fn bc_uni_first(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn0: NodeId,
        depth: i32,
        first: &mut u64,
    ) u32 {
        let tn = self.bc_uni_unself(m, ext, tn0);
        if tn == NODE_NONE || depth > 6 {
            return 0;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        if n.has_lt_slot() {
            self.bc_uni_firstkey(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, first);
            return 1 + self.bc_uni_first(ow, u, m, ext, n.as_data.indirect_type.ty, depth + 1, first);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.bc_uni_first(ow, u, m, ext, n.as_data.array_type.element, depth + 1, first);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            let mut c: u32 = 0;
            for i in 0..es.len {
                c += self.bc_uni_first(ow, u, m, ext, a.list(es)[i as usize], depth + 1, first);
            }
            return c;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let d = a.path_def(tn);
        let mut nlt: u32 = 0;
        if d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_GENERIC_PARAM {
            nlt = self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        }
        let args = a.at_const(tn).as_data.type_path.args;
        let mut c: u32 = 0;
        let mut named: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                if named < nlt {
                    self.bc_uni_firstkey(ow, u, m, aid, tn, named, first);
                    named += 1;
                }
            } else {
                c += self.bc_uni_first(ow, u, m, ext, aid, depth + 1, first);
            }
        }
        if named < nlt {
            self.bc_uni_firstkey(ow, u, m, NODE_NONE, tn, named, first);
        }
        return c + nlt;
    }

    fn bc_uni_firstkey(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        at: NodeId,
        slot: u32,
        first: &mut u64,
    ) {
        if *first != 0 {
            return;
        }
        let k0 = u.keys.len();
        self.bc_uni_ltkey(ow, u, m, lt, at, slot, 0);
        *first = u.keys[k0];
        u.keys.truncate(k0);
    }

    fn bc_uni_call_keys(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        term: &ir::Terminator,
        rel: &mut u64,
    ) bool {
        u.ka.truncate(0);
        u.kof.truncate(0);
        *rel = 0;
        let c = term.callee;
        if c.node == NODE_NONE {
            return self.bc_uni_fn_keys(u, body, term);
        }
        let cm = c.module;
        let ca = self.mod_ast_ref(cm);
        let fnn = *ca.at_const(c.node);
        if fnn.kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let ps = ca.ext(c.node).function.params;
        let rets = ca.ext(c.node).function.returns;
        let mut ext = ca.container_of(c.node);
        if ext != NODE_NONE && ca.at_const(ext).kind != NodeKind::NODE_EXTEND && ca.at_const(ext).kind != NodeKind::NODE_INTERFACE {
            ext = NODE_NONE;
        }
        *rel = ow.callee_rel(c);
        let mut etok: u64 = 0;
        let mut inputs: u32 = 0;
        for i in 0..ps.len {
            let pid = ca.list(ps)[i as usize];
            let mut first: u64 = 0;
            let cnt = self.bc_uni_first(ow, u, cm, ext, ca.slot_type_node(pid), 0, &mut first);
            if i == 0 && cnt != 0 && tc::span_is(
                self.mod_src(cm),
                ca.at_const(ca.at_const(pid).as_data.parameter.name).as_data.name.text,
                "self",
            ) {
                etok = first;
                inputs = 1;
                break;
            }
            if cnt != 0 {
                etok = first;
            }
            inputs += cnt;
        }
        if inputs != 1 {
            etok = 0;
        }
        for j in 0..term.args_len {
            u.kof.push(u.ka.len() as u32);
            let oi = body.oper_arg((term.args_start + j) as usize);
            if j >= ps.len || oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let k0 = u.keys.len();
            let qty = body.place(op.data).ty;
            if !self.bc_uni_arg_keys(ow, u, cm, ext, ca.slot_type_node(ca.list(ps)[j as usize]), qty) || u.keys.len() - k0 != 2 * self.bc_uni_len(
                qty,
                0,
            ) as usize {
                u.keys.truncate(k0);
                return false;
            }
            for i in k0..u.keys.len() {
                u.ka.push(u.keys[i]);
            }
            u.keys.truncate(k0);
        }
        for d in 0..term.dests_len {
            u.kof.push(u.ka.len() as u32);
            if d >= rets.len {
                continue;
            }
            let dty = body.place(body.dest_arg((term.dests_start + d) as usize)).ty;
            let k0 = u.keys.len();
            if !self.bc_uni_walk(ow, u, cm, ext, ca.slot_type_node(ca.list(rets)[d as usize]), dty, 0, 0) || u.keys.len() - k0 != 2 * self.bc_uni_len(
                dty,
                0,
            ) as usize {
                u.keys.truncate(k0);
                return false;
            }
            for i in 0..(u.keys.len() - k0) / 2 {
                let mut key = u.keys[k0 + 2 * i];
                if key >> 63 == 0 && (key & UK_EL) != 0 {
                    if etok == 0 {
                        u.keys.truncate(k0);
                        return false;
                    }
                    key = etok;
                }
                u.ka.push(key);
                u.ka.push(u.keys[k0 + 2 * i + 1]);
            }
            u.keys.truncate(k0);
        }
        u.kof.push(u.ka.len() as u32);
        for i in 0..u.ka.len() / 2 {
            if u.ka[2 * i] == UK_OPQ {
                return false;
            }
        }
        return true;
    }

    fn bc_uni_fn_keys(self: &Self, u: &mut UniSt, body: &ir::CoreBody, term: &ir::Terminator) bool {
        if term.a == ir::IR_NONE {
            return false;
        }
        let fo = body.operand(term.a);
        if fo.kind != ir::OP_COPY && fo.kind != ir::OP_MOVE {
            return false;
        }
        let a = self.ast_ref();
        let mut fy = *self.type_at(body.place(fo.data).ty);
        if fy.kind == TypeKind::TYPE_DYN && a.dyn_fn_sig(&fy) != TYPE_NONE {
            fy = *self.type_at(a.dyn_fn_sig(&fy));
        }
        if !fy.fn_sig() || self.bc_uni_wide(&fy) {
            return false;
        }
        let it = *a.instance(fy.as_data.fnp.sig);
        let nres = it.module as u32;
        let npar = it.decl;
        let ncls = a.sig_lt_len(&fy);
        let mut nrpos: u32 = 0;
        for r in 0..nres {
            if !self.bc_uni_fn_walk(u, &fy, a.sig_at(&fy, true, r), false, &mut nrpos, ncls, false) {
                return false;
            }
        }
        let mut npos = nrpos;
        for p in 0..npar {
            if !self.bc_uni_fn_walk(u, &fy, a.sig_at(&fy, false, p), false, &mut npos, ncls, false) {
                return false;
            }
        }
        let single = ncls == 0 && npos - nrpos == 1;
        let mut kp = nrpos;
        for j in 0..term.args_len {
            u.kof.push(u.ka.len() as u32);
            if j >= npar {
                continue;
            }
            let pt = a.sig_at(&fy, false, j);
            let k0 = u.keys.len();
            let oi = body.oper_arg((term.args_start + j) as usize);
            let ok = self.bc_uni_fn_walk(u, &fy, pt, true, &mut kp, ncls, single);
            let mut lq: usize = 0;
            if oi != ir::IR_NONE && (body.operand(oi).kind == ir::OP_COPY || body.operand(oi).kind == ir::OP_MOVE) {
                lq = self.bc_uni_len(body.place(body.operand(oi).data).ty, 0) as usize;
            }
            if !ok || u.keys.len() - k0 != 2 * lq && lq != 0 {
                u.keys.truncate(k0);
                return false;
            }
            if lq != 0 {
                for i in k0..u.keys.len() {
                    u.ka.push(u.keys[i]);
                }
            }
            u.keys.truncate(k0);
        }
        kp = 0;
        for d in 0..term.dests_len {
            u.kof.push(u.ka.len() as u32);
            if d >= nres {
                continue;
            }
            let k0 = u.keys.len();
            let dty = body.place(body.dest_arg((term.dests_start + d) as usize)).ty;
            if !self.bc_uni_fn_walk(u, &fy, a.sig_at(&fy, true, d), true, &mut kp, ncls, single) || u.keys.len() - k0 != 2 * self.bc_uni_len(
                dty,
                0,
            ) as usize {
                u.keys.truncate(k0);
                return false;
            }
            for i in k0..u.keys.len() {
                u.ka.push(u.keys[i]);
            }
            u.keys.truncate(k0);
        }
        u.kof.push(u.ka.len() as u32);
        return true;
    }

    fn bc_uni_sig_walk(self: &Self, u: &mut UniSt, sg: &mut UniSig, ty: TypeId, behind: bool, emit: bool, depth: i32) bool {
        if ty == TYPE_NONE {
            return true;
        }
        if depth > 16 {
            return false;
        }
        let y = *self.type_at(ty);
        let bf = ast::pick(behind, UA_BEHIND, 0u64);
        // Safety: `sg.fy` points to the live signature `Ty` borrowed by the caller's walk.
        let fy = unsafe &*sg.fy;
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !self.bc_uni_sig_pos(u, sg, fy, emit, bf) {
                return false;
            }
            return self.bc_uni_sig_walk(u, sg, y.as_data.elem, true, emit, depth + 1);
        }
        if y.kind == TypeKind::TYPE_POINTER {
            return self.bc_uni_sig_walk(u, sg, y.as_data.elem, true, false, depth + 1);
        }
        if y.arr_like() {
            return self.bc_uni_sig_walk(u, sg, y.as_data.arr.elem, behind, emit, depth + 1);
        }
        if y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_DYN || y.fn_sig() {
            return false;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if self.bc_uni_decl(ty, &mut d, &mut nargs) {
            for _k in 0..self.mod_ast_ref(d.module).lifetimes_of(d.node).len {
                if !self.bc_uni_sig_pos(u, sg, fy, emit, UA_BEHIND) {
                    return false;
                }
            }
            for i in 0..nargs {
                if !self.bc_uni_sig_walk(u, sg, self.bc_uni_arg(ty, i), true, emit, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if sg.gk != 0 && emit {
            sg.slot += self.bc_uni_len(ty, 0);
        } else if emit && self.bc_uni_len(ty, 0) == 1 {
            u.keys.push(UK_TY | ty as u64);
            u.keys.push(bf);
        }
        return true;
    }

    fn bc_uni_sig_pos(self: &Self, u: &mut UniSt, sg: &mut UniSig, fy: &Ty, emit: bool, bf: u64) bool {
        if sg.gk != 0 && emit {
            self.bc_uni_outer_key(u, sg.gk, sg.slot, fy, &mut sg.kpos, sg.k0, sg.vf);
            sg.slot += 1;
            return true;
        }
        if emit && !self.bc_uni_fn_key(u, fy, sg.kpos, sg.ncls, sg.single, bf) {
            return false;
        }
        sg.kpos += 1;
        return true;
    }

    fn bc_uni_fn_walk(
        self: &Self,
        u: &mut UniSt,
        fy: &Ty,
        ty: TypeId,
        emit: bool,
        kpos: &mut u32,
        ncls: u32,
        single: bool,
    ) bool {
        let mut sg = UniSig { fy: fy, kpos: *kpos, ncls: ncls, single: single };
        let ok = self.bc_uni_sig_walk(u, &mut sg, ty, false, emit, 0);
        *kpos = sg.kpos;
        return ok;
    }

    fn bc_uni_fn_key(self: &Self, u: &mut UniSt, fy: &Ty, k: u32, ncls: u32, single: bool, bf: u64) bool {
        let mut key = UK_EL | 1u64 << 40 | k as u64;
        if ncls == 0 {
            if single {
                key = UK_EL | 1u64 << 41;
            }
        } else {
            let c = self.ast_ref().sig_lt_class(fy, k);
            if c == LC_TOO_MANY {
                return false;
            }
            if c == LC_STATIC {
                key = UK_STATIC;
            } else if c >= LC_OUTER {
                key = UK_EL | 1u64 << 42 | (c - LC_OUTER) as u64;
            } else if c >= LC_GROUP {
                key = UK_EL | 1u64 << 41 | (c - LC_GROUP) as u64;
            }
        }
        u.keys.push(key);
        u.keys.push(bf);
        return true;
    }

    // Maps universal-region slots across a `TM_CALL` terminator by binding argument slots of `xl`
    // against callee signature keys (`bc_uni_call_keys`) and routing matching keys into callable
    // environments, return destinations, and mutable/interior-mutable reference arguments of `tl`.
    fn bc_uni_map_call(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        e: &bfx::SubsetAt,
        xl: u32,
        tor: u32,
        tl: u32,
        term: &ir::Terminator,
        pa: &mut Vector<u32>,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) bool {
        // Bind signature lifetime keys for every argument originating from `xl` (and `dyn Fn` callee).
        let mut rel: u64 = 0;
        if !self.bc_uni_call_keys(ow, u, body, term, &mut rel) {
            return false;
        }
        u.bind.truncate(0);
        let mut hit = false;
        for j in 0..term.args_len {
            let oi = body.oper_arg((term.args_start + j) as usize);
            if oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || body.place(op.data).base != xl {
                continue;
            }
            hit = true;
            let ks = u.kof[j as usize] as usize;
            let ke = u.kof[j as usize + 1] as usize;
            if ks == ke {
                continue;
            }
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, op.data, pa) || ke - ks != 2 * pa.len() {
                return false;
            }
            for i in 0..pa.len() {
                if pa[i] < POS_STATIC {
                    u.bind.push(u.ka[ks + 2 * i]);
                    u.bind.push(u.ka[ks + 2 * i + 1]);
                    u.bind.push(pa[i]);
                }
            }
        }
        let mut fl = bfx::BF_NONE;
        let mut off: usize = 0;
        let mut fp: ir::PlaceId = ir::IR_NONE;
        if term.callee.node == NODE_NONE && term.a != ir::IR_NONE {
            let fo = body.operand(term.a);
            if fo.kind == ir::OP_COPY || fo.kind == ir::OP_MOVE {
                let fy = *self.type_at(body.place(fo.data).ty);
                if fy.fn_sig() || fy.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&fy) != TYPE_NONE {
                    fl = body.place(fo.data).base;
                    fp = fo.data;
                    if !fy.fn_sig() {
                        off = 1;
                    }
                }
            }
        }
        if fl == xl && off == 1 {
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, fp, pa) || pa.len() == 0 {
                return false;
            }
            u.bind.push(UK_ANY);
            u.bind.push(0);
            u.bind.push(pa[0]);
            hit = true;
        }

        if !hit {
            return fl == xl;
        }
        // Route bound outer-lifetime keys into the callable environment, call destinations, or out-parameters.
        if fl == tl {
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, tor, fp, pa) {
                return false;
            }
            let mut i: usize = 0;
            while i + 2 < u.bind.len() {
                let g = off + (u.bind[i] & 0xFFFFFFFFu64) as usize;
                let outer = (u.bind[i] & (UK_EL | 1u64 << 42)) == (UK_EL | 1u64 << 42) && u.bind[i] >> 63 == 0;
                if outer && g < pa.len() {
                    u.pair(u.bind[i + 2] as u32, pa[g]);
                }
                i += 3;
            }
            return true;
        }
        let mut reached = false;
        for d in 0..term.dests_len {
            let ks = u.kof[(term.args_len + d) as usize] as usize;
            let ke = u.kof[(term.args_len + d) as usize + 1] as usize;
            let dp = body.dest_arg((term.dests_start + d) as usize);
            let lv = self.bc_uni_len(body.place(dp).ty, 0) as usize;
            if ks == ke || lv == 0 {
                continue;
            }
            let nc = self.bc_uni_dest(ow, u, body, tor, tl, dp, pb, pc) as usize;
            if nc == 0 {
                continue;
            }
            if pb.len() != nc * lv || ke - ks != 2 * lv {
                return false;
            }
            reached = true;
            for i in 0..lv {
                for cnd in 0..nc {
                    self.bc_uni_take(ow, u, rel, u.ka[ks + 2 * i], u.ka[ks + 2 * i + 1], pb[cnd * lv + i]);
                }
            }
        }
        for j in 0..term.args_len {
            let ks = u.kof[j as usize] as usize;
            let ke = u.kof[j as usize + 1] as usize;
            let oi = body.oper_arg((term.args_start + j) as usize);
            if ks == ke || oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let q = op.data;
            let qty = body.place(q).ty;
            let qy = *self.type_at(qty);
            let mut nc: usize = 0;
            let mut skip: usize = 0;
            pb.truncate(0);
            if body.place(q).base == tl {
                if !self.bc_uni_project(ow, u, body, tor, q, pb) {
                    return false;
                }
                nc = 1;
            } else if qy.kind == TypeKind::TYPE_REFERENCE {
                pc.truncate(0);
                for i in 0..u.cnt[tor as usize] {
                    pc.push(u.base[tor as usize] + i);
                }
                nc = self.bc_uni_locate(ow, u, body.local(tl).ty, pc, 0, qy.as_data.elem, pb, 0) as usize;
                skip = 1;
            } else {
                if self.bc_uni_interior(ow, u, body, tor, tl, qty, ks, (ke - ks) / 2, rel, pa, pb, pc) {
                    reached = true;
                }
                continue;
            }
            if nc == 0 {
                continue;
            }
            reached = true;
            let lq = (ke - ks) / 2;
            let lw = lq - skip;
            if pb.len() != nc * lw {
                return false;
            }
            for i in skip..lq {
                let key = u.ka[ks + 2 * i];
                let aux = u.ka[ks + 2 * i + 1];
                let gen = key >> 63 == 0 && (key & UK_GEN) != 0;
                if (aux & UA_BEHIND) == 0 && !(gen && self.bc_uni_gen_open(
                    DefId { module: (key >> 32 & 0xFFFFFF) as ModuleId, node: (key & 0xFFFFFFFFu64) as NodeId },
                )) {
                    continue;
                }
                for cnd in 0..nc {
                    self.bc_uni_take(ow, u, rel, key, aux, pb[cnd * lw + i - skip]);
                }
            }
        }
        return reached;
    }

    fn bc_uni_interior(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        tor: u32,
        tl: u32,
        qty: TypeId,
        ks: usize,
        lq: usize,
        rel: u64,
        pa: &mut Vector<u32>,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) bool {
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(qty, &mut d, &mut nargs) || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        pa.truncate(0);
        for i in 0..u.cnt[tor as usize] {
            pa.push(u.base[tor as usize] + i);
        }
        pc.truncate(0);
        self.bc_uni_subtrees(body.local(tl).ty, 0, pc, 0);
        let da = self.mod_ast_ref(d.module);
        let ms = da.ext(d.node).aggregate.members;
        let mut hit = false;
        for j in 0..ms.len {
            let fd = da.list(ms)[j as usize];
            if da.at_const(fd).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fnode = *da.at_const(da.at_const(fd).as_data.field.ty);
            if !fnode.has_lt_slot() {
                continue;
            }
            let mut c: usize = 0;
            while c + 1 < pc.len() {
                let sty = pc[c];
                let sat = pc[c + 1] as usize;
                c += 2;
                pb.truncate(0);
                for i in 0..lq {
                    pb.push(i as u32);
                }
                if !self.bc_uni_field(ow, u, qty, fnode.as_data.indirect_type.ty, sty, pb, 0) {
                    continue;
                }
                hit = true;
                for i in 0..pb.len() {
                    if pb[i] < POS_STATIC && sat + i < pa.len() {
                        let ai = pb[i] as usize;
                        self.bc_uni_take(ow, u, rel, u.ka[ks + 2 * ai], u.ka[ks + 2 * ai + 1], pa[sat + i]);
                    }
                }
            }
        }
        return hit;
    }

    fn bc_uni_subtrees(self: &Self, c: TypeId, at: u32, out: &mut Vector<u32>, depth: i32) {
        let lc = self.bc_uni_len(c, 0);
        if depth > 4 || lc == 0 || lc > UNI_SLOTS_MAX {
            return;
        }
        out.push(c);
        out.push(at);
        let y = *self.type_at(c);
        if y.kind == TypeKind::TYPE_REFERENCE {
            self.bc_uni_subtrees(y.as_data.elem, at + 1, out, depth + 1);
            return;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            self.bc_uni_subtrees(y.as_data.arr.elem, at, out, depth + 1);
            return;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(c, &mut d, &mut nargs) {
            return;
        }
        let mut off = at + self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        for i in 0..nargs {
            let ai = self.bc_uni_arg(c, i);
            self.bc_uni_subtrees(ai, off, out, depth + 1);
            off += self.bc_uni_len(ai, 0);
        }
    }

    pub(package) fn bc_names_lt(self: &Self, m: ModuleId, tyn: NodeId, nm: tok::Span, depth: i32) bool {
        if tyn == NODE_NONE || depth > 6 {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tyn);
        if n.kind == NodeKind::NODE_LIFETIME {
            return tc::spans_eq2(self.mod_src(m), self.tc_lt_name_in(m, tyn), self.mod_src(m), nm);
        }
        if n.has_lt_slot() {
            return self.bc_names_lt(m, n.as_data.indirect_type.lifetime, nm, depth + 1) || self.bc_names_lt(
                m,
                n.as_data.indirect_type.ty,
                nm,
                depth + 1,
            );
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.bc_names_lt(m, n.as_data.array_type.element, nm, depth + 1);
        }
        let args = if n.kind == NodeKind::NODE_TYPE_PATH {
            a.at_const(tyn).as_data.type_path.args
        } else if n.kind == NodeKind::NODE_TUPLE_TYPE {
            n.as_data.array_literal.elements
        } else {
            NodeList { start: 0, len: 0 }
        };
        for i in 0..args.len {
            if self.bc_names_lt(m, a.list(args)[i as usize], nm, depth + 1) {
                return true;
            }
        }
        return false;
    }

    const fn bc_uni_site(self: &Self, f: &bfx::BodyFacts, point: u32, si: &mut u32) usize {
        let mut lo: usize = 0;
        let mut hi = f.block_base.len();
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if f.block_base[mid] <= point {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        *si = (point - f.block_base[lo]) / 2;
        return lo;
    }

    fn bc_uni_named(self: &Self, u: &mut UniSt, nm: tok::Span) u32 {
        if tc::span_is(self.source, nm, "'static") {
            return 0;
        }
        for i in 1..u.names.len() {
            if tc::spans_eq2(self.source, u.names[i], self.source, nm) {
                return i as u32;
            }
        }
        if u.look {
            return UNI_NONE;
        }
        return u.fresh(nm);
    }

    fn bc_uni_region(self: &Self, u: &mut UniSt, lt: NodeId, elide: u32, at: NodeId, slot: u32) u32 {
        let mut r = elide;
        if lt != NODE_NONE {
            r = self.bc_uni_named(u, self.tc_lt_name(lt));
        } else if elide == UNI_NONE && u.look {
            r = UNI_NONE;
            let key = at as u64 << 8 | slot as u64;
            let mut i: usize = 0;
            while i + 1 < u.pos.len() {
                if u.pos[i] == key {
                    r = u.pos[i + 1] as u32;
                }
                i += 2;
            }
        } else if elide == UNI_NONE {
            r = u.fresh(tok::Span { start: 0, end: 0 });
            if r != UNI_NONE {
                u.pos.push(at as u64 << 8 | slot as u64);
                u.pos.push(r);
            }
        } else if elide == UNI_UNSOURCED {
            r = UNI_NONE;
        }
        if u.first == UNI_NONE {
            u.first = r;
        }
        return r;
    }

    fn bc_uni_type(self: &Self, u: &mut UniSt, tyn: NodeId, behind: bool, elide: u32, depth: i32) u64 {
        if tyn == NODE_NONE || depth > 6 {
            return 0;
        }
        let a = self.ast_ref();
        let n = *a.at_const(tyn);
        if n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE {
            let r = self.bc_uni_region(u, n.as_data.indirect_type.lifetime, elide, tyn, 0);
            let inner = self.bc_uni_type(u, n.as_data.indirect_type.ty, true, elide, depth + 1);
            if r == UNI_NONE {
                return inner;
            }
            for x in 0..u.names.len() {
                if (inner >> x as u64 & 1u64) != 0 {
                    u.ol.set(x, u.ol[x] | 1u64 << r as u64);
                }
            }
            u.mark(r, behind);
            return inner | 1u64 << r as u64;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.bc_uni_type(u, n.as_data.array_type.element, behind, elide, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let mut m: u64 = 0;
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                m = m | self.bc_uni_type(u, a.list(es)[i as usize], behind, elide, depth + 1);
            }
            return m;
        }
        if n.kind == NodeKind::NODE_DYN_TYPE {
            let fm = self.bc_uni_fn(u, n.as_data.indirect_type.ty, behind, depth);
            if n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_NONE {
                u.mark(0, behind);
                return 1u64 | fm;
            }
            let r = self.bc_uni_region(u, n.as_data.indirect_type.lifetime, elide, tyn, 0);
            if r == UNI_NONE {
                return fm;
            }
            u.mark(r, behind);
            u.mark(r, true);
            return 1u64 << r as u64 | fm;
        }
        if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            return self.bc_uni_fn(u, tyn, behind, depth);
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        if self.tc_path_is_self(self.cur_module(), tyn) {
            let ext = self.enclosing(self.cur_module(), self.icx.current_fn, NodeKind::NODE_EXTEND);
            if ext == NODE_NONE {
                return 0;
            }
            return self.bc_uni_type(u, a.ext(ext).extend_def.target_type, behind, elide, depth + 1);
        }
        let d = a.path_def(tyn);
        if d.node == NODE_NONE {
            return 0;
        }
        if self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM {
            if d.module != self.cur_module() {
                return 0;
            }
            let mut gm = self.bc_uni_bounds(u, a.ext(d.node).generic_param.bounds, behind, elide, depth);
            for w in 0..a.where_bounds.len() {
                let sc = a.where_scope(w, d.node, self.icx.current_fn);
                if sc == WHERE_OWN || sc == WHERE_IN {
                    let pred = a.where_bounds.at(w).pred;
                    gm = gm | self.bc_uni_bounds(
                        u,
                        a.at_const(pred).as_data.where_predicate.bounds,
                        behind,
                        elide,
                        depth,
                    );
                }
            }
            return gm;
        }
        let mut m: u64 = 0;
        let mut named: u32 = 0;
        let args = a.at_const(tyn).as_data.type_path.args;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                named += 1;
                let r = self.bc_uni_region(u, aid, elide, tyn, named - 1);
                if r != UNI_NONE {
                    u.mark(r, behind);
                    m = m | 1u64 << r as u64;
                }
            } else {
                m = m | self.bc_uni_type(u, aid, behind, elide, depth + 1);
            }
        }
        let nlt = self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        for k in named..nlt {
            let r = self.bc_uni_region(u, NODE_NONE, elide, tyn, k);
            if r != UNI_NONE {
                u.mark(r, behind);
                m = m | 1u64 << r as u64;
            }
        }
        return m;
    }

    fn bc_uni_fn(self: &Self, u: &mut UniSt, fnn: NodeId, behind: bool, depth: i32) u64 {
        let a = self.ast_ref();
        if fnn == NODE_NONE || depth > 6 || a.at_const(fnn).kind != NodeKind::NODE_FUNCTION_TYPE {
            return 0;
        }
        let mut out = Vector::<tok::Span>::new();
        let ft = a.at_const(fnn).as_fn_type();
        for i in 0..ft.params.len + ft.returns.len {
            let sl = if i < ft.params.len {
                a.list(ft.params)[i as usize]
            } else {
                a.list(ft.returns)[(i - ft.params.len) as usize]
            };
            self.tc_typenode_lifetimes(self.cur_module(), a.slot_type_node(sl), &mut out, 0);
        }
        let bound = a.lifetimes_of(fnn);
        let mut m: u64 = 0;
        for i in 0..out.len() {
            let sp = out[i];
            let mut own = false;
            for k in 0..bound.len {
                own = own || tc::spans_eq2(self.source, self.tc_lt_name(a.list(bound)[k as usize]), self.source, sp);
            }
            let r = self.bc_uni_named(u, sp);
            if own || r == UNI_NONE {
                continue;
            }
            u.mark(r, behind);
            u.mark(r, true);
            m = m | 1u64 << r as u64;
        }
        return m;
    }

    fn bc_uni_bounds(self: &Self, u: &mut UniSt, bs: NodeList, behind: bool, elide: u32, depth: i32) u64 {
        let a = self.ast_ref();
        let mut m: u64 = 0;
        for i in 0..bs.len {
            let b = a.list(bs)[i as usize];
            if a.at_const(b).kind == NodeKind::NODE_FUNCTION_TYPE {
                m = m | self.bc_uni_fn(u, b, behind, depth);
                continue;
            }
            if a.at_const(b).kind != NodeKind::NODE_TYPE_PATH {
                continue;
            }
            let args = a.at_const(b).as_data.type_path.args;
            for j in 0..args.len {
                let aid = a.list(args)[j as usize];
                if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    let r = self.bc_uni_region(u, aid, elide, b, j);
                    if r != UNI_NONE {
                        u.mark(r, behind);
                        m = m | 1u64 << r as u64;
                    }
                } else {
                    m = m | self.bc_uni_type(u, aid, behind, elide, depth + 1);
                }
            }
        }
        return m;
    }

    fn bc_ir_escape(
        self: &mut Self,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        sv: &bln::Solver,
        er: &bln::BorrowErr,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let lo = f.loans.at(er.loan as usize);
        let mut ret: u32 = bfx::BF_NONE;
        for r in 0..body.returns {
            if r as usize < f.local_origin.len() && f.local_origin[r as usize] != bfx::BF_NONE && sv.origin_reaches(
                lo.origin,
                f.local_origin[r as usize],
            ) {
                ret = r;
            }
        }
        if ret == bfx::BF_NONE {
            let msg = if sv.origin_reaches(lo.origin, 0) {
                format("borrowed value does not live long enough: this value must satisfy 'static")
            } else {
                format(
                    "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive",
                )
            };
            self.bc_ir_push(out, seen, CAT_ESCAPE, er.span, msg);
            return;
        }
        let rty = body.local(ret).ty;
        let mut is_ref = false;
        if rty != TYPE_NONE {
            let k = self.type_at(rty).kind;
            is_ref = k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_POINTER;
        }
        if is_ref && !lo.pin {
            let base = body.place(lo.place).base;
            let mut what = "local variable";
            if body.local(base).storage == ir::LS_ARG {
                what = "function parameter";
                if body.owner.node != NODE_NONE && self.mod_ast_ref(body.owner.module).at_const(body.owner.node).kind == NodeKind::NODE_CLOSURE && base >= body.returns + self.mod_ast_ref(
                    body.owner.module,
                ).ext(body.owner.node).closure.params.len {
                    what = "closure capture (a closure holds its captures by copy; capture a reference instead)";
                }
            }
            self.bc_ir_push(
                out,
                seen,
                CAT_ESCAPE,
                er.span,
                format("returning a pointer/reference to a {}, which does not outlive the call", what),
            );
        } else {
            let what = ast::pick(is_ref, "a reference borrowed", "a value borrowing");
            self.bc_ir_push(
                out,
                seen,
                CAT_ESCAPE,
                er.span,
                format("returning {} from a local, which does not outlive the call", what),
            );
        }
    }

    pub(package) fn bc_ir_emit(self: &mut Self, res: &mut Vector<FlowErr>) {
        for i in 0..res.len() {
            let start = res.at(i).start;
            let len = res.at(i).len;
            let nstart = res.at(i).note_start;
            let nlen = res.at(i).note_len;
            let cat = res.at(i).cat;
            let msg = replace(&mut res[i].msg, String::new());
            let nmsg = replace(&mut res[i].note_msg, String::new());
            let di = self.errors.emit_ordered(cat_code(cat), self.err_wm, start, len, msg);
            if nmsg.len() != 0 {
                if nlen != 0 {
                    self.errors.note_span_at(di, tok::Span::new(nstart, nstart + nlen), nmsg);
                } else {
                    self.errors.note_at(di, nmsg);
                }
            }
            if cat == CAT_F_CONST {
                self.errors.note_at(
                    di,
                    format(
                        "a constant of an owning type is read or borrowed, never moved: the copy would free storage the constant still owns",
                    ),
                );
            }
            if cat == CAT_MOVED_PARAM {
                self.errors.note_at(
                    di,
                    format(
                        "a value of a type parameter moves on every use: add a 'Copy' bound to the parameter to copy it, or borrow it",
                    ),
                );
            }
            if cat == CAT_U_RET {
                self.errors.note_at(
                    di,
                    format(
                        "declare the relationship in the signature, e.g. add `'b: 'a` where the argument's lifetime must outlive the return",
                    ),
                );
            }
            if cat == CAT_U_STORE {
                self.errors.note_at(
                    di,
                    format(
                        "tie the lifetimes with a shared parameter, e.g. `fn f<'a>(dst: &mut Vector<&'a T>, src: &'a T)`",
                    ),
                );
            }
            if cat == CAT_C_ISSUE {
                self.errors.note_at(
                    di,
                    format(
                        "a value may have many '&' borrows or a single '&mut', not both; the earlier borrow must end first",
                    ),
                );
            }
        }
    }
}
