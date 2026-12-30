// Flow-sensitive borrowck context, telemetry, and stage runners.
import lexer::token as tok;
import stdlib;
import ast::ast as *;
import module::loader as loader;
import typechecker::typechecker as tc;
import ir::core as ir;
import ir::lower as irl;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;
import borrowck::loans as bln;
import ir::drops as ird;
import ir::recursion as recur;
import ir::inline as inl;
import ir::print as irp;
import ir::verify as irv;
import emit::probe as prb;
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
pub(module) const UNI_MAX: usize = 64;
pub(module) const UNI_NONE: u32 = 0xFFFFFFFF;
pub(module) const UNI_UNSOURCED: u32 = 0xFFFFFFFE;
pub(module) const UNI_SLOTS_MAX: u32 = 64;
pub(module) const UK_GEN: u64 = 1u64 << 62;
pub(module) const UK_EL: u64 = 1u64 << 61;
pub(module) const UK_STATIC: u64 = 1u64 << 60;
pub(module) const UK_OPQ: u64 = 1u64 << 59;
pub(module) const UK_TY: u64 = 1u64 << 58;
pub(module) const UK_ANY: u64 = 1u64 << 57;
pub(module) const UA_BEHIND: u64 = 1u64 << 16;
pub(module) const UA_CO: u64 = 1u64 << 17;
pub(module) const UA_CONTRA: u64 = 1u64 << 18;
pub(module) const POS_NONE: u32 = 0xFFFFFFFF;
pub(module) const POS_STATIC: u32 = 0xFFFFFFFE;
pub(module) const EM_NONE: u64 = 0xFFFFFFFFFFFFFFFF;
pub(module) const EM_COARSE: u64 = 0xFFFFFFFFFFFFFFFE;

// Enclosing function-type signature context used when resolving outer lifetime positions in `UniSt`.
pub(module) struct UniOuter {
    pub(module) fy: *const Ty, // enclosing callable `Ty`
    pub(module) kp: u32, // base position offset for outer lifetime keys
    pub(module) k0: usize, // start index in `UniSt.keys`
}

// Per-signature lifetime-class cursor used by `bc_uni_call_keys` to map argument and return slots
// to universal-region keys (`UK_*`) and variance flags (`UA_*`).
pub(module) struct UniSig {
    pub(module) fy: *const Ty, // callee function/closure `Ty`
    pub(module) kpos: u32, // current lifetime position index
    pub(module) ncls: u32, // number of lifetime equivalence classes in the signature
    pub(module) single: bool, // true when signature has a single elided input lifetime
    pub(module) gk: u64, // generic-argument key tag
    pub(module) k0: usize, // base offset in `UniSt.keys`
    pub(module) vf: u64, // accumulated variance/indirection bits (`UA_*`)
    pub(module) slot: u32, // current parameter/return slot index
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

    pub(module) const fn mark(self: &mut Self, r: u32, behind: bool) {
        if behind {
            self.m1 = self.m1 | 1u64 << r as u64;
        } else {
            self.m0 = self.m0 | 1u64 << r as u64;
        }
    }

    pub(module) const fn fails(self: &Self, rs: u64, s: u64) bool {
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

    pub(module) fn pair(self: &mut Self, src: u32, dst: u32) {
        if src < POS_STATIC && dst < POS_STATIC {
            self.pairs.push(src as u64 << 32 | dst as u64);
        }
    }

    pub(module) const fn fails_at_vr(self: &Self, rs: u64, s: usize, v: u8) bool {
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

    pub(module) const fn typed(self: &Self, rs: u64, s: usize) u64 {
        if self.gen[s] {
            return rs & ~self.sk[s];
        }
        return rs;
    }

    pub(module) const fn all(self: &Self, o: u32) u64 {
        let mut rs: u64 = 0;
        for i in 0..self.cnt[o as usize] {
            rs = rs | self.st[(self.base[o as usize] + i) as usize];
        }
        return rs;
    }

    pub(module) fn fresh(self: &mut Self, nm: tok::Span) u32 {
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

    pub(module) fn trim_scratch(self: &mut Self) {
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

pub(module) fn bc_lw_take(ctx: &mut BorrowCtx, pkg: *const loader::Package, m: ModuleId, owner: NodeId) irl::Lowerer {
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

pub(module) const fn cat_code(cat: u8) u16 {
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

pub(module) const CAT_UNINIT: u8 = 0;
pub(module) const CAT_MOVED: u8 = 1;
pub(module) const CAT_FREED: u8 = 2;
pub(module) const CAT_PARTIAL: u8 = 3;
pub(module) const CAT_CAP_MOVED: u8 = 4;
pub(module) const CAT_C_READ: u8 = 5;
pub(module) const CAT_C_ASSIGN: u8 = 6;
pub(module) const CAT_C_MOVE: u8 = 7;
pub(module) const CAT_C_FREE: u8 = 8;
pub(module) const CAT_C_CAP: u8 = 9;
pub(module) const CAT_C_ISSUE: u8 = 10;
pub(module) const CAT_DANGLE: u8 = 11;
pub(module) const CAT_ESCAPE: u8 = 12;
pub(module) const CAT_F_DEREF: u8 = 13;
pub(module) const CAT_F_REF: u8 = 14;
pub(module) const CAT_F_WHOLE: u8 = 15;
pub(module) const CAT_F_CAP: u8 = 16;
pub(module) const CAT_F_CONST: u8 = 17;
pub(module) const CAT_MOVED_PARAM: u8 = 18;
pub(module) const CAT_U_RET: u8 = 19;
pub(module) const CAT_U_STORE: u8 = 20;
pub(module) const CAT_U_STATIC: u8 = 21;
pub(module) const CAT_U_LIMIT: u8 = 22;

pub(module) const fn bit_or_all(k: u32) u64 {
    if k >= 64 {
        return 0xFFFFFFFFFFFFFFFFu64;
    }
    return 1u64 << k as u64;
}

pub(module) fn bc_subset_csr(f: &bfx::BodyFacts, forward: bool, st: &mut Vector<u32>, items: &mut Vector<u32>) {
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

pub(module) fn bc_reach_backward(f: &bfx::BodyFacts, into: &mut Vector<bool>, stack: &mut Vector<u32>) {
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
