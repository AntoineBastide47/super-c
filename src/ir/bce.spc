// Bounds-check elimination: a local, near-linear proof pass over one final elaborated CoreBody. It rewrites IN_BOUNDS / IN_RANGE_BOUNDS operations to their
// PROVEN twins ONLY when the proof holds at the exact operation site; anything unknown, mutated,
// called-past, joined-away, or over-limit keeps its check. The pass is the first client of the
// Core fact service (`ir::facts`): the versions, generations, effects and integer facts come from
// there; it never imports the C emitter.
//
// Fact model (dense, per body): a value fact is keyed by (local, version) (`fx::VKey`), and a
// collection-length fact additionally by (place structure, heap generation, base generation). Facts
// flow along edges into blocks with one forward predecessor, loop headers included (the header's
// entry bumps everything the loop can write), which is enough for the canonical indexed loop: the
// header's `index < length` branch fact reaches the loop body; an integer comparison's false edge
// gives the negated fact (`!(a < b)` is `b <= a`: an early-return guard), and a proof chains
// through up to two `x <= y` facts. The solved integer facts (intervals, strides) are the second
// proof source.
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::capture as cap;
import ir::core as ir;
import ir::facts as fx;
import ir::inline as inl;
import ir::layout as lay;
import module::loader as loader;
import stdlib;
import std::spec::arith as arith;
import utils::opt_report as optr;

// Retained-check reasons (report order).
pub(package) const BR_UNKNOWN_INDEX: u8 = 0;
pub(package) const BR_UNKNOWN_LENGTH: u8 = 1;
pub(package) const BR_OVERFLOW_UNKNOWN: u8 = 2;
pub(package) const BR_JOIN_LOST_FACT: u8 = 3;
pub(package) const BR_RESOURCE_LIMIT: u8 = 4;
pub(package) const BR_WIDENED: u8 = 5; // the index's interval was lost to loop-header widening
pub(package) const BR_COUNT: usize = 6;

pub(package) struct BceStats {
    pub(package) total: u32,
    pub(package) removed: u32,
    pub(package) ranges_total: u32,
    pub(package) ranges_removed: u32,
    pub(package) coalesced: u32,
    pub(package) folded: u32,
    pub(package) sig_kept: u32, // calls the walk crossed without discarding collection facts (signature transparency)
    pub(package) reasons: [u32; 6],
}

extend BceStats {
    pub(package) fn new() BceStats {
        return BceStats {
            total: 0,
            removed: 0,
            ranges_total: 0,
            ranges_removed: 0,
            coalesced: 0,
            folded: 0,
            sig_kept: 0,
            reasons: [[0] = 0u32],
        };
    }
}

// One established or branch-derived fact. kinds: 0 = idx < len, 1 = idx <= len.
// Fields sort by size (8, 4, then 1 byte) so the struct has no padding holes.
pub(package) struct Fact {
    // index key: a constant or a (local, version) value plus an affine constant offset
    pub(package) ic: i64,
    pub(package) ioff: i64,
    // length value identity (local, version, affine offset), or a constant length (`lconst`)
    pub(package) ln_off: i64,
    pub(package) lc: i64,
    pub(package) il: u32,
    pub(package) iv: u32,
    pub(package) ln_l: u32,
    pub(package) ln_v: u32,
    // length place identity (structural place + generations at capture)
    pub(package) lp: u32,
    pub(package) lp_hg: u32,
    pub(package) lp_bg: u32,
    pub(package) lp_pg: u32,
    pub(package) lp_fg: u32,
    pub(package) lp_xv: u32,
    // an index side read in place (no local holds it): its identity in `pvals`, IR_NONE else; `il`
    // is IR_NONE then, and a later read of the place takes the fact on (`place_read`)
    pub(package) ip: u32,
    pub(package) kind: u8,
    pub(package) iconst: bool,
    pub(package) ln_ok: bool,
    pub(package) lp_ok: bool,
    pub(package) lconst: bool,
}

const MAX_EDGE_FACTS: usize = 96;
const CMAX: i64 = 1i64 << 40; // the constants the offset rules take: no sum of two wraps an i64
const CMIN: i64 = 0 - CMAX;
const IV_BLOCKS_MAX: usize = 512; // the loop blocks `iv_scan` reads
const IV_MAX: usize = 8; // the counters one header records
const SIDE_MAX: u32 = 8; // the blocks of a branch side `phi_facts` reads
const PVALS_MAX: usize = 64; // the places one body's facts read in place
const MAX_TOTAL_FACTS: usize = 16384;

// Per-local length bindings, stamped with the version of the OWNER local at definition time so a
// redefinition invalidates them without any sweep.
pub(package) struct LenBind {
    pub(package) pl: u32, // the measured place (structural identity)
    pub(package) hg: u32,
    pub(package) bg: u32,
    pub(package) pg: u32,
    pub(package) fg: u32, // the buffer generation; compared only for a place that heap memory may hold
    // The version of the place's one dynamic index local at capture (IR_NONE: no such index, or
    // more): two reads of `m[i].len` through different operands of an unchanged `i` match.
    pub(package) xv: u32,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}
// Canonical comparison binding: every <, <=, > and >= records as `a OP b` with OP in {<, <=}
// (the operand pair swaps for > and >=). `a_lp`/`b_lp` are the sides' length-place identities
// captured AT THE COMPARISON (a still-current length local, or a direct prelude len-field read),
// so a later fold proof can match the side against a recorded length fact.
pub(package) struct CmpBind {
    pub(package) a: fx::VKey,
    pub(package) b: fx::VKey,
    pub(package) a_lp: LenBind,
    pub(package) b_lp: LenBind,
    pub(package) le: bool, // true: a <= b, false: a < b
    pub(package) my_v: u32,
    pub(package) ok: bool,
    // 0: the comparison. Else the binding of `IN_GROUP_FITS(a, b, w)`: true means `a + k < b` for
    // every k < w; false means nothing.
    pub(package) w: i64,
    pub(package) ao: u32, // a comparison's operands for `a` and `b` (IR_NONE for a group)
    pub(package) bo: u32,
}
// `l = a == b` (`ne`: `a != b`) over integers at version `my_v`: the sides' keys and length places,
// `uns` when they are unsigned.
pub(package) struct EqBind {
    pub(package) a: fx::VKey,
    pub(package) b: fx::VKey,
    pub(package) a_lp: LenBind,
    pub(package) b_lp: LenBind,
    pub(package) my_v: u32,
    pub(package) ne: bool,
    pub(package) uns: bool,
    pub(package) ok: bool,
}
// `l = a - b` over unsigned values at version `my_v`, `b` not a constant: a later `x + b` with `x <= l`
// is at most `a` (`window_fact`).
pub(package) struct DiffBind {
    pub(package) a: fx::VKey,
    pub(package) b: fx::VKey,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}
// A loop counter at a header (`iv_scan`): `l` steps by `step` (1 or -1) once per iteration, and an
// exit test that runs before its step (`after`: after it) keeps it below `y` (`yk`, or a place the
// loop reads into a local and does not write: `ylp`, captured on entry) while the loop runs; `ek` is
// its key on entry, `up` whether the entry value meets the bound the loop keeps.
// A local every write in a loop bounds (`iv_scan`): `l < n` (`strict`, a remainder) or `l <= n` (a
// mask) at the header, where its entry value is.
pub(package) struct IvBound {
    pub(package) nk: fx::VKey,
    pub(package) l: u32,
    pub(package) strict: bool,
}

pub(package) struct IvCand {
    pub(package) yk: fx::VKey,
    pub(package) ek: fx::VKey,
    pub(package) ylp: LenBind,
    pub(package) yop: u32, // the operand that reads `ylp`'s place
    pub(package) l: u32,
    pub(package) step: i64,
    pub(package) after: bool,
    pub(package) up: bool,
}

// `l = IN_CHUNK(i, e)` at version `my_v`: `l <= e`, so a branch fact `x < l` (or `x <= l`) also
// holds for `e`, whose key and length place are captured here. A strip-mined loop's body learns
// its index bound through this.
pub(package) struct ChunkBind {
    pub(package) e: fx::VKey,
    pub(package) e_lp: LenBind,
    pub(package) l: u32,
    pub(package) my_v: u32,
}
// `l = x % c` (usize, c > 0) at version `my_v`: `x - l` is at most `x` and a multiple of `c`.
pub(package) struct RemBind {
    pub(package) x: fx::VKey,
    pub(package) x_lp: LenBind,
    pub(package) c: i64,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}
// The value of a local at version `my_v` is a multiple of `st` (0: no binding).
pub(package) struct AlBind {
    pub(package) st: u64,
    pub(package) my_v: u32,
}
// Local `l` at version `v` holds the length `lb` names: its solved interval bounds that length.
pub(package) struct LRead {
    pub(package) lb: LenBind,
    pub(package) l: u32,
    pub(package) v: u32,
}
const LREADS_MAX: usize = 16;

pub(package) struct ViewBind {
    pub(package) lb: LenBind,
    pub(package) my_v: u32,
    pub(package) my_pg: u32,
    pub(package) ok: bool,
}

pub(package) struct Bce {
    pub(package) fx: fx::Facts,
    pub(package) lenof: Vector<LenBind>,
    pub(package) viewof: Vector<ViewBind>,
    pub(package) glp: LenBind, // a guard proof's length operand read in place: its place identity
    pub(package) reads: Vector<u32>, // per local of the body: the operands that read it whole (`local_reads`; empty until asked)
    pub(package) cmpof: Vector<CmpBind>,
    pub(package) remof: Vector<RemBind>,
    pub(package) diffof: Vector<DiffBind>,
    pub(package) eqof: Vector<EqBind>,
    pub(package) alof: Vector<AlBind>,
    pub(package) chunks: Vector<ChunkBind>, // the body's chunk ends, few per body
    pub(package) lreads: Vector<LRead>, // the latest length reads, at most LREADS_MAX
    // Integer facts solve on demand: `iwant` when the body could use them, `itried` once solved,
    // `clens` the length identities compared with a constant of 2 or more, `ialign` when a
    // remainder alignment was bound, and the walk's position for the replay.
    pub(package) iwant: bool,
    pub(package) itried: bool,
    pub(package) ialign: bool,
    pub(package) clens: Vector<LenBind>,
    pub(package) cur_blk: u32,
    pub(package) cur_sid: u32,
    pub(package) facts: Vector<Fact>, // facts of the block being processed
    // Facts entering each block, filled by its single forward predecessor: block k's facts are
    // in_facts[in_start[k] .. in_start[k] + in_len[k]] (one pool per pass, no per-block vectors).
    pub(package) in_facts: Vector<Fact>,
    pub(package) in_start: Vector<u32>,
    pub(package) in_len: Vector<u32>,
    pub(package) in_set: Vector<bool>,
    // A join takes the facts its immediate dominator holds on exit (each local written on the way
    // has a fresh version there, so every one still holds): the exit facts of a block that is a
    // join's immediate dominator (`jdom`) are in_facts[out_start[k] .. out_start[k] + out_len[k]].
    pub(package) out_start: Vector<u32>,
    pub(package) out_len: Vector<u32>,
    pub(package) out_set: Vector<bool>,
    pub(package) jdom: Vector<bool>,
    pub(package) doom: Vector<bool>, // per block: `doomed_panic`, found once per body
    pub(package) pvals: Vector<LenBind>, // the places facts read in place (`Fact.ip`), per body
    pub(package) total_facts: usize,
    pub(package) limited: bool,
    pub(package) off: bool, // SC_BCE=0
    pub(package) no_fold: bool, // SC_BCE_DISABLE rule switches
    pub(package) no_widen: bool,
    pub(package) no_int: bool,
    pub(package) no_join: bool,
    pub(package) no_eq: bool,
    pub(package) no_off: bool,
    pub(package) no_iv: bool,
    pub(package) no_bnd: bool,
    pub(package) no_phi: bool,
    pub(package) traps: bool, // the build traps on integer overflow: a window's `+` or `-` can panic
    // per local, the source keys of its last two copies and their blocks (`phi_facts`)
    pub(package) cp1: Vector<fx::VKey>,
    pub(package) cp2: Vector<fx::VKey>,
    pub(package) cp1b: Vector<u32>,
    pub(package) cp2b: Vector<u32>,
    // `iv_scan` scratch: per local, the loop's whole writes (`ivw_n`, valid where `ivw_s` is
    // `iv_stamp`) and the last one's block and statement; per block, `iv_stamp` in `ivin` inside a
    // nested loop
    pub(package) ivs: Vector<IvCand>,
    pub(package) ivw_s: Vector<u32>,
    pub(package) ivw_n: Vector<u32>,
    pub(package) ivw_b: Vector<u32>,
    pub(package) ivw_i: Vector<u32>,
    pub(package) ivin: Vector<u32>,
    pub(package) iv_stamp: u32,
    // per local, the bound every write in the loop gives (`ivm_k`, valid where `ivm_s` is
    // `iv_stamp`; `ivm_n` such writes, `ivm_bad` one gives another), and the locals seen
    pub(package) ivm_s: Vector<u32>,
    pub(package) ivm_k: Vector<fx::VKey>,
    pub(package) ivm_n: Vector<u32>,
    pub(package) ivm_bad: Vector<bool>,
    pub(package) ivm_strict: Vector<bool>,
    pub(package) ivm_list: Vector<u32>,
    pub(package) ivb: Vector<IvBound>,
    // Coalescing-lookahead scratch (per try_coalesce call; kept for capacity). `cwritten[l] ==
    // cstamp` marks a local reassigned inside the current window, whose recorded binds describe its
    // OLD value; each window takes a fresh stamp, so no per-window reset touches every local.
    pub(package) cwritten: Vector<u32>,
    pub(package) cstamp: u32,
    pub(package) la_dest: Vector<u32>,
    pub(package) la_off: Vector<i64>,
    pub(package) ll_dest: Vector<u32>,
    pub(package) ll_pl: Vector<u32>,
    // Widening-lookahead scratch: the window's references (`rf_dest[i] = &rf_pl[i]`).
    pub(package) rf_dest: Vector<u32>,
    pub(package) rf_pl: Vector<u32>,
    // The window's members index elements of a nonzero size (`elem_step`): the first member's
    // access lies in an object, so a root step up to 7 past it cannot wrap. Else only `+1` can't.
    pub(package) wsized: bool,
    pub(package) lay: lay::Svc, // element sizes, per body (`lay_used`: reset at the next body)
    pub(package) lay_used: bool,
    pub(package) rep: *const optr::Report, // optional `--opt-report` sink; null when off
    pub(package) rep_fn: String,
    pub(package) rep_batch: Vector<optr::Entry>,
    pub(package) sbk_pkg: *const loader::Package, // package whose std bounds modules/methods are cached below
    pub(package) sbk_mod_off: Vector<u32>, // per module ID: start offset in `sbk_flat` (u32::MAX if non-std)
    pub(package) sbk_mod_len: Vector<u32>, // per module ID: node count in `sbk_flat`
    pub(package) sbk_flat: Vector<u8>, // flat per-node SBK_* cache (254 = uncomputed, 255 = len/is_empty)
}

// The successor a two-way branch on a bool takes when the bool is `v`, or IR_NONE for another shape
// (`switch t [1 -> x] otherwise y` and `switch t [0 -> y] otherwise x` both branch to x on true).
// The relation `l OP y` an exit test's staying edge keeps, for comparison `op` with the counter on
// `side` (1: the right operand) and the staying value `stay`.

const fn stay_rel(op: u8, side: u32, stay: bool) u8 {
    let mut o = op as tt::TokenType;
    if side == 1 {
        o = (switch o {
            tt::TokenType::LessThan => tt::TokenType::GreaterThan,
            tt::TokenType::GreaterThan => tt::TokenType::LessThan,
            tt::TokenType::LessThanEqual => tt::TokenType::GreaterThanEqual,
            tt::TokenType::GreaterThanEqual => tt::TokenType::LessThanEqual,
            _ => o,
        });
    }
    if !stay {
        o = (switch o {
            tt::TokenType::LessThan => tt::TokenType::GreaterThanEqual,
            tt::TokenType::GreaterThanEqual => tt::TokenType::LessThan,
            tt::TokenType::LessThanEqual => tt::TokenType::GreaterThan,
            tt::TokenType::GreaterThan => tt::TokenType::LessThanEqual,
            tt::TokenType::EqualEqual => tt::TokenType::BangEqual,
            _ => tt::TokenType::EqualEqual,
        });
    }
    return o as u8;
}

// Do keys `a` and `b` name one value?
const fn same_key(a: &fx::VKey, b: &fx::VKey) bool {
    if a.is_const || b.is_const {
        return a.is_const && b.is_const && a.c == b.c;
    }
    return a.is_local && b.is_local && a.l == b.l && a.v == b.v && a.off == b.off;
}

// The fact `ik < lk` (kind 0) or `ik <= lk` (kind 1) over two keys and an optional length place.
const fn key_fact_lp(kind: u8, ik: &fx::VKey, lk: &fx::VKey, lp: &LenBind) Fact {
    return Fact {
        kind: kind,
        iconst: ik.is_const,
        ic: ik.c,
        il: ik.l,
        iv: ik.v,
        ioff: ik.off,
        ln_ok: lk.is_local,
        ln_l: lk.l,
        ln_v: lk.v,
        ln_off: lk.off,
        lc: lk.c,
        lp_ok: lp.ok,
        lp: lp.pl,
        lp_hg: lp.hg,
        lp_bg: lp.bg,
        lp_pg: lp.pg,
        lp_fg: lp.fg,
        lp_xv: lp.xv,
        lconst: lk.is_const && lk.c >= CMIN && lk.c <= CMAX,
        ip: ir::IR_NONE,
    };
}

const fn key_fact(kind: u8, ik: &fx::VKey, lk: &fx::VKey) Fact {
    let lp = lenbind_none();
    return key_fact_lp(kind, ik, lk, &lp);
}

// Push `(iop, lop, const(w))` to `b.oper_pool` and return the starting pool index.
fn push_group_ops(b: &mut ir::CoreBody, iop: u32, lop: u32, w: i64, ut: TypeId) u32 {
    return b.push_group_ops(iop, lop, w, ut);
}

const fn bool_target(b: &ir::CoreBody, t: &ir::Terminator, v: bool) u32 {
    if t.kind != ir::TM_SWITCH || t.sw_len != 1 || t.a == ir::IR_NONE {
        return ir::IR_NONE;
    }
    let pair = b.switch_pair(t.sw_start as usize);
    let pv = pair >> 32;
    let target = (pair & 0xFFFFFFFFu64) as u32;
    if pv > 1 || target == t.t0 {
        return ir::IR_NONE;
    }
    if pv == 1 == v {
        return target;
    }
    return t.t0;
}

// The length-place identity a fact captured.
const fn fact_lp(f: &Fact) LenBind {
    return LenBind { pl: f.lp, hg: f.lp_hg, bg: f.lp_bg, pg: f.lp_pg, fg: f.lp_fg, xv: f.lp_xv, my_v: 0, ok: f.lp_ok };
}

const fn lenbind_none() LenBind {
    return LenBind { pl: 0, hg: 0, bg: 0, pg: 0, fg: 0, xv: ir::IR_NONE, my_v: 0, ok: false };
}

// `lb` bound to local version `my_v`.
const fn lenbind_at(lb: LenBind, my_v: u32) LenBind {
    let mut x = lb;
    x.my_v = my_v;
    return x;
}

const fn viewbind_none() ViewBind {
    return ViewBind { lb: lenbind_none(), my_v: 0, my_pg: 0, ok: false };
}

extend Bce {
    /// Emission-lifetime state (one per DropCtx): the env switches read once, every per-body
    /// table kept for capacity. `run` resets what a body needs, and sets the package.
    pub(package) fn new() Bce {
        let dis = stdlib::get_env("SC_BCE_DISABLE").unwrap_or(String::new());
        let d = dis.as_str();
        return Bce {
            fx: fx::Facts::new(d.contains("sig")),
            lenof: Vector::<LenBind>::with_capacity(fx::TABLE_MIN),
            viewof: Vector::<ViewBind>::with_capacity(fx::TABLE_MIN),
            glp: lenbind_none(),
            cmpof: Vector::<CmpBind>::with_capacity(fx::TABLE_MIN),
            remof: Vector::<RemBind>::with_capacity(fx::TABLE_MIN),
            diffof: Vector::<DiffBind>::with_capacity(fx::TABLE_MIN),
            eqof: Vector::<EqBind>::with_capacity(fx::TABLE_MIN),
            alof: Vector::<AlBind>::with_capacity(fx::TABLE_MIN),
            in_facts: Vector::<Fact>::with_capacity(fx::TABLE_MIN),
            in_start: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            in_len: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            in_set: Vector::<bool>::with_capacity(fx::TABLE_MIN),
            out_start: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            out_len: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            out_set: Vector::<bool>::with_capacity(fx::TABLE_MIN),
            jdom: Vector::<bool>::with_capacity(fx::TABLE_MIN),
            doom: Vector::<bool>::with_capacity(fx::TABLE_MIN),
            off: stdlib::env_is("SC_BCE", "0"),
            no_fold: d.contains("fold"),
            no_widen: d.contains("widen"),
            no_int: d.contains("int"),
            no_join: d.contains("join"),
            no_eq: d.contains("eq"),
            no_off: d.contains("off"),
            no_iv: d.contains("iv"),
            no_bnd: d.contains("bnd"),
            no_phi: d.contains("phi"),
            cp1: Vector::<fx::VKey>::with_capacity(fx::TABLE_MIN),
            cp2: Vector::<fx::VKey>::with_capacity(fx::TABLE_MIN),
            cp1b: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            cp2b: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivw_s: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivw_n: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivw_b: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivw_i: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivin: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivm_s: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivm_k: Vector::<fx::VKey>::with_capacity(fx::TABLE_MIN),
            ivm_n: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            ivm_bad: Vector::<bool>::with_capacity(fx::TABLE_MIN),
            ivm_strict: Vector::<bool>::with_capacity(fx::TABLE_MIN),
            cwritten: Vector::<u32>::with_capacity(fx::TABLE_MIN),
            lay: lay::Svc::new(null),
            rep: null,
            sbk_pkg: null,
            sbk_mod_off: Vector::<u32>::new(),
            sbk_mod_len: Vector::<u32>::new(),
            sbk_flat: Vector::<u8>::new(),
        };
    }

    fn report_check(
        self: &mut Self,
        b: &ir::CoreBody,
        sp: tok::Span,
        status: u8,
        kind: str<'static>,
        reason: str<'static>,
    ) {
        if self.rep == null {
            return;
        }
        let pk = self.fx.p();
        let m = b.module as usize;
        if self.rep_fn.len() == 0 {
            let om = b.owner.module as usize;
            if b.owner.node != NODE_NONE && om < pk.modules.len() && pk.modules[om].has_ast {
                let oa = pk.module_ast_const(b.owner.module);
                let mp = pk.modules[om].path.as_str();
                if mp.len() != 0 {
                    self.rep_fn.push_str(mp);
                    self.rep_fn.push_str("::");
                }
                if oa.valid(b.owner.node) && oa.at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION {
                    let nn = oa.ext_name(b.owner.node);
                    if oa.valid(nn) {
                        let ns = oa.at_const(nn).as_data.name.text;
                        let osrc = pk.modules[om].source.as_str();
                        if ns.end as usize <= osrc.len() {
                            self.rep_fn.push_str(osrc.slice(ns.start as usize, ns.end as usize));
                        }
                    }
                } else {
                    self.rep_fn.push_str("<closure>");
                }
            }
            if self.rep_fn.len() == 0 {
                self.rep_fn.push_str("<anon>");
            }
        }
        let file = if m < pk.modules.len() {
            pk.modules[m].file.as_str()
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
                status: status,
                line: line,
                col: col,
                lanes: 0,
                copies: 0,
                file: String::from_str(file),
                function: self.rep_fn.clone(),
                callee: String::new(),
                kind: String::from_str(kind),
                reason: String::from_str(reason),
            },
        );
    }

    // ---- operand resolution --------------------------------------------------------------------

    /// Do two length-place identities name one length: the same place, heap and base generations,
    /// and no write into the place between their path generations?
    fn lp_same(self: &Self, b: &ir::CoreBody, x: &LenBind, y: &LenBind) bool {
        return (x.hg == y.hg || !self.fx.reachable(b, x.pl)) && x.bg == y.bg && (self.fx.places_eq(b, x.pl, y.pl) || x.xv != ir::IR_NONE && x.xv == y.xv && self.fx.places_eq_index(
            b,
            x.pl,
            y.pl,
        )) && self.fx.path_alive(b, x.pl, x.pg, y.pg) && (x.fg == y.fg || !self.fx.resident(b, x.pl));
    }

    const fn vkey(self: &Self, b: &ir::CoreBody, opid: u32) fx::VKey {
        return self.fx.vkey(b, opid);
    }

    /// `vkey` refusing any resolution step through a local reassigned inside the current coalescing
    /// window (its recorded binds describe its OLD value).
    const fn vkey_c(self: &Self, b: &ir::CoreBody, opid: u32) fx::VKey {
        return self.fx.vkey_w(b, opid, &self.cwritten, self.cstamp, true);
    }

    /// A compile-time length for the measured place of a still-current length binding: the fixed
    /// extent of a raw array, or -1 when unknown.
    const fn const_len_of(self: &Self, b: &ir::CoreBody, l: u32) i64 {
        let lb = *self.lenof.at(l as usize);
        if !lb.ok || lb.my_v != self.fx.ver(l) || (lb.pl & fx::SYNTH_PL) != 0 {
            return 0 - 1;
        }
        let ty = b.place(lb.pl).ty;
        if ty == TYPE_NONE {
            return 0 - 1;
        }
        let pk = self.fx.p();
        let y = *pk.module_ast_const(b.module).type_at(ty);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len != 0 {
            return y.as_data.arr.len;
        }
        return 0 - 1;
    }

    /// Length key `lk` as a constant when it reads the length of a fixed array (`const_len_of`), else
    /// `lk` itself.
    const fn array_extent(self: &Self, b: &ir::CoreBody, lk: &fx::VKey) fx::VKey {
        if lk.is_local && lk.off == 0 {
            let cl = self.const_len_of(b, lk.l);
            if cl > 0 && cl <= CMAX {
                return fx::VKey { is_const: true, c: cl, is_local: false, l: 0, v: 0, off: 0 };
            }
        }
        return *lk;
    }

    /// The len-place identity carried by a resolved local, when its binding is still current.
    const fn len_place_of(self: &Self, l: u32) LenBind {
        let lb = *self.lenof.at(l as usize);
        if lb.ok && lb.my_v == self.fx.ver(l) {
            return lb;
        }
        return lenbind_none();
    }

    /// The length identity of place `pl` read now (current generations), bound to local version
    /// `my_v`.
    const fn len_capture(self: &Self, b: &ir::CoreBody, pl: u32, my_v: u32) LenBind {
        return LenBind {
            pl: pl,
            hg: self.fx.heapgen,
            bg: self.fx.bgen(b.place(pl).base),
            pg: self.fx.pgen[b.place(pl).base as usize],
            fg: self.fx.bufgen,
            xv: self.fx.index_ver(b, pl),
            my_v: my_v,
            ok: true,
        };
    }

    /// The length identity of place `pl` read now, resolving through a still-current prelude view
    /// binding (`viewof`) when `pl` is a whole unescaped local whose version and path generation
    /// still match the binding (element writes bump only `bufgen`/`heapgen`, leaving `ver` and
    /// `pgen` intact).
    const fn view_len_capture(self: &Self, b: &ir::CoreBody, pl: u32, my_v: u32) LenBind {
        let p = b.place(pl);
        if p.proj_len == 0 && !self.fx.reachable(b, pl) {
            let rl = self.fx.copy_root(p.base);
            if !self.fx.escroot[rl as usize] && !self.fx.bufexp[rl as usize] && b.local(rl).storage != ir::LS_STATIC_REF {
                let vb = *self.viewof.at(rl as usize);
                if vb.ok && vb.my_v >= self.fx.vfloor && vb.my_v == self.fx.ver(rl) && vb.my_pg == self.fx.pgen[rl as usize] {
                    return lenbind_at(vb.lb, my_v);
                }
            }
        }
        return self.len_capture(b, pl, my_v);
    }

    /// A length-place identity for a comparison operand: a still-current length local (behind
    /// copies), a read of a prelude view's `len` field in place, a direct `[r, deref, .len]` read
    /// of a prelude view whose base resolves through a current reference binding, or a read of any
    /// other integer field (a user container's length) -- stamped with the CURRENT generations,
    /// because the read happens here.
    fn oper_len_lp(self: &mut Self, b: &mut ir::CoreBody, opid: u32) LenBind {
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return lenbind_none();
        }
        let p = b.place(op.data);
        if p.proj_len == 0 {
            return self.len_place_of(self.fx.copy_root(p.base));
        }
        let last = b.proj(p.proj_start + p.proj_len - 1);
        if last.kind != ir::PJ_FIELD || last.data == ir::PJ_UNION_FIELD {
            return lenbind_none();
        }
        let vt = if p.proj_len == 1 {
            b.local(p.base).ty
        } else {
            b.proj(p.proj_start + p.proj_len - 2).ty
        };
        if !self.fx.is_prelude_field(b, vt, last.sub, "len") {
            // The field place itself names the value: its generations end the identity at every
            // write that can reach it.
            if !self.int_ty(b, last.ty) {
                return lenbind_none();
            }
            return self.len_capture(b, op.data, 0);
        }
        if p.proj_len != 2 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
            // A `len` field read in place of a view (a spliced callee's `len()` reads its receiver's
            // field so when the receiver is the caller's place): a new place names the view, so its
            // length identity matches the view's `len` checks.
            let np = b.push_place(
                ir::Place { base: p.base, proj_start: p.proj_start, proj_len: p.proj_len - 1, ty: vt },
            );
            return self.view_len_capture(b, np, 0);
        }
        let rl = self.fx.copy_root(p.base);
        let rb = *self.fx.refof.at(rl as usize);
        if rb.ok && rb.my_v == self.fx.ver(rl) {
            return self.view_len_capture(b, rb.pl, 0);
        }
        // No reference binding (a &view parameter): the reference VALUE is the collection
        // identity. A synthetic id keys it; `bg` carries the root local's version so a reassign
        // of the reference kills the match.
        return LenBind {
            pl: fx::SYNTH_PL | rl,
            hg: self.fx.heapgen,
            bg: self.fx.ver(rl),
            pg: 0,
            fg: self.fx.bufgen,
            xv: ir::IR_NONE,
            my_v: 0,
            ok: true,
        };
    }

    /// Prove `ik OP lk` (OP is < unless `need_le`, then <=) from the standing facts. The length
    /// side matches by value identity or by the captured place identity `l_lp`.
    /// Its steps are proved by the lemmas at the end of the file: `bc_chain`.
    fn fold_proved(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, lk: &fx::VKey, l_lp: &LenBind, need_le: bool) bool {
        if !ik.is_const && !ik.is_local {
            return false;
        }
        // Zero is at most any unsigned value.
        if need_le && ik.is_const && ik.c == 0 && lk.is_local && lk.off == 0 {
            let t = b.local(lk.l).ty;
            if t != TYPE_NONE {
                let y = *self.fx.p().module_ast_const(b.module).type_at(t);
                if y.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y.builtin()) {
                    return true;
                }
            }
        }
        // A constant below a value's least bound (`1 <= len - 1` after `4 <= len`).
        if ik.is_const && ik.c >= 0 && ik.c <= CMAX && lk.is_local && self.sum_ok(b, lk.l, lk.v, lk.off) {
            let lo = self.lower_of(b, lk.l, lk.v);
            if lo > CMIN && lo + lk.off >= ik.c + pick(need_le, 0i64, 1i64) {
                return true;
            }
        }
        // A value is at most itself: the same value, or a read of the same length place.
        if need_le && ik.is_local && ik.off == 0 {
            if lk.is_local && lk.l == ik.l && lk.v == ik.v && lk.off == 0 {
                return true;
            }
            let ilp = self.len_place_of(ik.l);
            if ilp.ok && l_lp.ok && self.lp_same(b, &ilp, l_lp) {
                return true;
            }
        }
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if f.kind != 0 && !need_le && !(f.iconst && ik.is_const && ik.c >= 0 && ik.c < f.ic) {
                continue; // a <= fact proves strict < only for a smaller constant
            }
            if !self.idx_matches(&f, ik, true) {
                continue;
            }
            if lk.is_local && f.ln_ok && f.ln_l == lk.l && f.ln_v == lk.v && f.ln_off == lk.off {
                return true;
            }
            let flp = fact_lp(&f);
            if f.lp_ok && l_lp.ok && self.lp_same(b, l_lp, &flp) {
                return true;
            }
        }
        if self.const_lt(b, ik, lk, l_lp, need_le) {
            return true;
        }
        return !self.no_off && self.offset_lt(b, ik, lk, l_lp, need_le);
    }

    /// The least constant the facts keep `(l, v) + off` at or below (CMAX + 1: none): a constant bound,
    /// or with `hops` left a bound on a value the facts keep it below (`i < n` and `n == 16`). A bound on
    /// the same value at another offset counts where neither sum wraps (`i <= 16` bounds `i - 1` for
    /// `1 <= i`), and an unsigned value of a known stride lies at or below the greatest value of its
    /// phase under the bound (`i < 16` with `i` even: `i + 1 <= 15`).
    /// Its steps are proved by the lemmas at the end of the file: `bc_const`, `bc_stride`.
    fn const_hi(self: &Self, b: &ir::CoreBody, l: u32, v: u32, off: i64, hops: u32) i64 {
        let mut hi = CMAX + 1;
        let mut hx = CMAX + 1; // the bound on `(l, v)` itself, from the facts whose sums do not wrap
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if f.iconst || f.il != l || f.iv != v {
                continue;
            }
            let strict: i64 = pick(f.kind == 0, 1, 0);
            let mut c = CMAX + 1;
            if f.lconst {
                c = f.lc - strict;
            } else if hops != 0 && f.ln_ok && f.ln_l != l {
                let y = self.const_hi(b, f.ln_l, f.ln_v, f.ln_off, hops - 1);
                if y <= CMAX {
                    c = y - strict;
                }
            }
            if c > CMAX {
                continue;
            }
            if f.ioff == off {
                hi = hi.min(c);
            }
            if f.ioff == 0 || self.sum_ok(b, l, v, f.ioff) {
                hx = hx.min(c - f.ioff);
            }
        }
        if hx > CMAX || off != 0 && !self.sum_ok(b, l, v, off) {
            return hi;
        }
        if self.uns_ty(b, b.local(l).ty) {
            let mut st: u64 = 1;
            let mut ph: u64 = 0;
            self.stride_of(l, v, &mut st, &mut ph);
            if st > 1 && st <= CMAX as u64 && ph < st && hx >= ph as i64 {
                hx = hx - (hx - ph as i64) % st as i64;
            }
        }
        return hi.min(hx + off);
    }

    /// `ik < lk` (`<=` with `le`) through constants: a constant bound on `ik` (`const_hi`) against a
    /// constant `lk`, or below a constant bound on `lk` (`i < 10`, `20 < len`).
    /// Its steps are proved by the lemmas at the end of the file: `bc_const`.
    fn const_lt(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, lk: &fx::VKey, l_lp: &LenBind, le: bool) bool {
        if !ik.is_local {
            return false;
        }
        let hi = self.const_hi(b, ik.l, ik.v, ik.off, 1);
        // a signed value below a constant may be negative: an index check reads it as a huge one
        if hi > CMAX || !self.uns_ty(b, b.local(ik.l).ty) && self.lower_of(b, ik.l, ik.v) + ik.off < 0 {
            return false;
        }
        let need: i64 = pick(le, 0, 1);
        if lk.is_const {
            return hi + need <= lk.c;
        }
        // the greatest constant the facts keep `lk` at or above
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if !f.iconst || f.ic < 0 || f.ic > CMAX {
                continue;
            }
            let flp = fact_lp(&f);
            if lk.is_local && f.ln_ok && f.ln_l == lk.l && f.ln_v == lk.v && f.ln_off == lk.off || lk.off == 0 && f.lp_ok && l_lp.ok && self.lp_same(
                b,
                l_lp,
                &flp,
            ) {
                let lo = f.ic + if f.kind == 0 {
                    1
                } else {
                    0
                };
                if hi + need <= lo {
                    return true;
                }
            }
        }
        return false;
    }

    /// `ik < lk` (`ik <= lk` with `le`) from a fact over the same two values at other offsets, where
    /// no offset sum wraps (`nowrap`): `xs[i - 1]` after `i < len` and `1 <= i`, `xs[i + 1]` after
    /// `i < len - 1`, `xs[len - 1]` after `0 < len`.
    /// Its steps are proved by the lemmas at the end of the file: `bc_offset`.
    fn offset_lt(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, lk: &fx::VKey, l_lp: &LenBind, le: bool) bool {
        if !ik.is_local {
            return false;
        }
        let need: i64 = if le {
            0
        } else {
            1
        }; // ik + need <= lk
        if lk.is_local && lk.l == ik.l && lk.v == ik.v {
            return ik.off + need <= lk.off && self.sum_ok(b, ik.l, ik.v, ik.off) && self.sum_ok(b, lk.l, lk.v, lk.off);
        }
        if !self.sum_ok(b, ik.l, ik.v, ik.off) || lk.is_local && !self.sum_ok(b, lk.l, lk.v, lk.off) {
            return false;
        }
        if lk.off == 0 && l_lp.ok && ik.off + need <= 0 {
            // a value below the length it read: `len - 1` against `len`
            let ilp = self.len_place_of(ik.l);
            if ilp.ok && self.lp_same(b, &ilp, l_lp) {
                return true;
            }
        }
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if f.iconst || f.il != ik.l || f.iv != ik.v {
                continue;
            }
            // the fact's length side against the check's: one value at offsets, or one place
            let mut gap: i64 = 0;
            let flp = fact_lp(&f);
            if lk.is_local && f.ln_ok && f.ln_l == lk.l && f.ln_v == lk.v {
                gap = lk.off - f.ln_off;
            } else if !(lk.off == 0 && f.ln_off == 0 && f.lp_ok && l_lp.ok && self.lp_same(b, l_lp, &flp)) {
                continue;
            }
            // x + fo + fneed <= L + lo gives x + io + need <= L + lk.off when io - fo + need - fneed <= gap
            let fneed: i64 = pick(f.kind == 0, 1, 0);
            if ik.off - f.ioff + need - fneed <= gap && self.sum_ok(b, f.il, f.iv, f.ioff) && (!f.ln_ok || self.sum_ok(
                b,
                f.ln_l,
                f.ln_v,
                f.ln_off,
            )) {
                return true;
            }
        }
        return false;
    }

    /// `nowrap` for the key of a value the body computed (an operand's, a fact's): where overflow
    /// traps, every `+` and `-` on the way stayed in range, so its sum is the exact one.
    fn sum_ok(self: &Self, b: &ir::CoreBody, l: u32, v: u32, off: i64) bool {
        return self.traps || self.nowrap(b, l, v, off);
    }

    /// Is `(l, v) + off` computed without wrapping: a lower bound of at least `-off` below 0; above, an
    /// interval whose top leaves room for `off`, or strict bounds `x + k < y` for every `k < off` (each
    /// sum lies below the largest value, so the next one does not wrap: `x < y` for `+1`)?
    /// Its steps are proved by the lemmas at the end of the file: `bc_nowrap`, `bc_nowrap_len`,
    /// `bc_nowrap_strict`.
    fn nowrap(self: &Self, b: &ir::CoreBody, l: u32, v: u32, off: i64) bool {
        if off == 0 {
            return true;
        }
        if off < 0 {
            return off >= 0 - CMAX && self.lower_of(b, l, v) >= 0 - off;
        }
        if off > 64 {
            return false;
        }
        // an unsigned key's offset adds in usize (`fx` binds affine steps of usize values only)
        if self.fx.ion && self.fx.ver(l) == v && self.uns_ty(b, b.local(l).ty) {
            let it = self.fx.ilocal(l);
            if !it.ln && !it.hn && it.hi <= ~0u64 - off as u64 {
                return true;
            }
        }
        // at most a length of elements of a nonzero size (at most isize::MAX): an offset to 64 stays
        if self.uns_ty(b, b.local(l).ty) {
            for i in 0..self.facts.len() {
                let f = *self.facts.at(i);
                if f.kind > 1 || f.iconst || f.il != l || f.iv != v || f.ioff != 0 {
                    continue;
                }
                if f.lp_ok && f.ln_off <= 0 && self.sized_view(b, f.lp) {
                    return true;
                }
                if f.ln_ok && f.ln_off <= 0 && self.fx.ver(f.ln_l) == f.ln_v {
                    let lb = self.len_place_of(f.ln_l);
                    if lb.ok && self.sized_view(b, lb.pl) {
                        return true;
                    }
                }
            }
        }
        if off > 63 {
            return false;
        }
        let mut seen: u64 = 0;
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if f.kind == 0 && !f.iconst && f.il == l && f.iv == v && f.ioff >= 0 && f.ioff < off {
                seen = seen | 1u64 << f.ioff as u64;
            }
        }
        let all = (1u64 << off as u64) - 1;
        return (seen & all) == all;
    }

    /// Does length place `pl` measure a prelude view (`Slice`, `SliceMut`, `Vector`, a slice, `str` or
    /// `String`, or a reference to one) of elements of a nonzero size (a scalar or a pointer)? Its
    /// length then bounds a byte range: at most `isize::MAX`.
    fn sized_view(self: &Self, b: &ir::CoreBody, pl: u32) bool {
        let mut t = if (pl & fx::SYNTH_PL) != 0 {
            b.local(pl & ~fx::SYNTH_PL).ty
        } else {
            b.place(pl).ty
        };
        if t == TYPE_NONE {
            return false;
        }
        let pk = self.fx.p();
        let da = pk.module_ast_const(b.module);
        let mut y = *da.type_at(t);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            t = y.as_data.elem;
            y = *da.type_at(t);
        }
        let mut et = TYPE_NONE;
        if y.kind == TypeKind::TYPE_SLICE {
            et = y.as_data.elem;
        } else {
            let mut m9: ModuleId = 0;
            let mut dn = NODE_NONE;
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *da.instance(y.as_data.inst);
                m9 = it.module;
                dn = it.decl;
                if it.n >= 1 {
                    et = it.args[0];
                }
            } else if y.kind == TypeKind::TYPE_STRUCT {
                m9 = y.module;
                dn = y.as_data.decl;
            }
            if dn == NODE_NONE || m9 as usize >= pk.modules.len() || !pk.modules.at(m9 as usize).prelude {
                return false;
            }
            let fa = pk.module_ast_const(m9);
            let sp = fa.at_const(fa.ext_name(dn)).as_data.name.text;
            let nm = pk.modules.at(m9 as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
            if et == TYPE_NONE {
                return nm == "str" || nm == "String";
            }
            if nm != "Slice" && nm != "SliceMut" && nm != "Vector" {
                return false;
            }
        }
        if et == TYPE_NONE {
            return false;
        }
        let ey = *da.type_at(et);
        return ey.kind == TypeKind::TYPE_BUILTIN && ey.builtin() != BuiltinType::BT_VOID && ey.builtin() != BuiltinType::BT_VALIST || ey.kind == TypeKind::TYPE_POINTER || ey.kind == TypeKind::TYPE_REFERENCE;
    }

    /// The least value `(l, v)` holds here: 0 for an unsigned type, raised by the facts `c <= x`,
    /// `c < x`, `y < x` (an unsigned `y`) and the solved interval; CMIN when unknown.
    fn lower_of(self: &Self, b: &ir::CoreBody, l: u32, v: u32) i64 {
        let uns = self.uns_ty(b, b.local(l).ty);
        let mut lo = pick(uns, 0i64, CMIN);
        // the length a read of it holds, which a fact can name by place
        let lpl = if self.fx.ver(l) == v {
            self.len_place_of(l)
        } else {
            lenbind_none()
        };
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            let flp = fact_lp(&f);
            if !(f.ln_ok && f.ln_l == l && f.ln_v == v && f.ln_off == 0 || lpl.ok && f.lp_ok && f.ln_off == 0 && self.lp_same(
                b,
                &lpl,
                &flp,
            )) {
                continue;
            }
            let strict: i64 = pick(f.kind == 0, 1, 0);
            if f.iconst && f.ic >= 0 && f.ic <= CMAX {
                lo = lo.max(f.ic + strict);
            } else if !f.iconst && f.ip == ir::IR_NONE && strict == 1 && f.ioff == 0 && self.uns_ty(b, b.local(f.il).ty) {
                lo = lo.max(1);
            }
        }
        if self.fx.ion && self.fx.ver(l) == v {
            let it = self.fx.ilocal(l);
            if !it.ln && it.lo <= CMAX as u64 {
                lo = lo.max(it.lo as i64);
            }
        }
        return lo;
    }

    /// `@noreturn` on the callee decl: the call is a trap terminator.
    fn callee_noreturn(self: &Self, d: DefId) bool {
        let pk = self.fx.p();
        if d.node == NODE_NONE || d.module as usize >= pk.modules.len() || !pk.modules.at(d.module as usize).has_ast {
            return false;
        }
        return pk.module_ast_const(d.module).attr_of(d.node, AttrKind::ATTR_NORETURN) != null;
    }

    /// The panic-guard shape: from `blk0`, through at most four effect-free goto hops, every path
    /// ends in a trap (an unreachable terminator or a direct `@noreturn` call). Statements on
    /// the way may only be storage markers or pure whole-local RV_USE/RV_REF assigns and
    /// qualified type names (a message naming a type).
    const fn doomed_panic(self: &Self, blk0: u32) bool {
        return self.doom[blk0 as usize];
    }

    /// `doomed_panic` computed for block `blk0` (`doom` caches it per body).
    fn doom_scan(self: &Self, b: &ir::CoreBody, blk0: u32) bool {
        let mut cur = blk0;
        let mut guard = 0;
        while guard < 4 {
            guard += 1;
            let bb = b.block(cur);
            for si in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + si);
                if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
                    continue;
                }
                if s.kind != ir::ST_ASSIGN {
                    return false;
                }
                if b.place(s.place).proj_len != 0 {
                    return false; // a memory write is a visible effect
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind != ir::RV_USE && rv.kind != ir::RV_REF && !(rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_TYPE_NAME) {
                    return false;
                }
            }
            let t = &bb.term;
            if t.kind == ir::TM_UNREACHABLE {
                return true;
            }
            if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && self.callee_noreturn(t.callee) {
                return true;
            }
            if t.kind == ir::TM_GOTO {
                cur = t.t0;
                continue;
            }
            return false;
        }
        return false;
    }

    /// Can block `blk` fold: a branch of the fold shape with a pure panic successor?
    const fn fold_site(self: &Self, b: &ir::CoreBody, blk: u32) bool {
        let t = &b.block(blk).term;
        if t.kind != ir::TM_SWITCH || t.sw_len != 1 || t.a == ir::IR_NONE || b.switch_pair(t.sw_start as usize) >> 32 != 1 {
            return false;
        }
        return self.doomed_panic((b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32) || self.doomed_panic(t.t0);
    }

    // ---- fact recording ------------------------------------------------------------------------

    /// Fold the branch of block `blk` (terminator `t`) whose condition always has the value `dir`
    /// names (1 true, 2 false) when the other edge only panics: a goto that keeps the condition
    /// operand in `a`, the doomed block in `args_start` and `dir` in `args_len`, so the SC_CORE_IR
    /// re-proof can prove it again.
    const fn fold_to(self: &Self, b: &mut ir::CoreBody, blk: u32, t: &mut ir::Terminator, dir: u32, st: &mut BceStats) {
        let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
        let doomed = pick(dir == 1, t.t0, tt9);
        let survivor = pick(dir == 1, tt9, t.t0);
        if !self.doomed_panic(doomed) {
            return;
        }
        t.kind = ir::TM_GOTO;
        t.t0 = survivor;
        t.args_start = doomed;
        t.args_len = dir;
        t.sw_len = 0;
        b.set_term(blk, *t);
        st.folded += 1;
    }

    /// Does the equality binding `eb` always have value `v` here: `a == b` false where one side is
    /// below the other, true where each is at most the other?
    fn eq_always(self: &Self, b: &ir::CoreBody, eb: &EqBind, v: bool) bool {
        if v != eb.ne {
            return self.fold_proved(b, &eb.a, &eb.b, &eb.b_lp, true) && self.fold_proved(
                b,
                &eb.b,
                &eb.a,
                &eb.a_lp,
                true,
            );
        }
        return self.fold_proved(b, &eb.a, &eb.b, &eb.b_lp, false) || self.fold_proved(b, &eb.b, &eb.a, &eb.a_lp, false);
    }

    /// Push the edge fact `p < rk` (`<=` with `le`) whose index side is place `p` read in place.
    fn place_fact(self: &mut Self, le: bool, p: &LenBind, rk: &fx::VKey, rlp: &LenBind, st0: usize) {
        if self.in_facts.len() - st0 >= MAX_EDGE_FACTS {
            return;
        }
        let mut k = ir::IR_NONE;
        for i in 0..self.pvals.len() {
            if self.lp_same_at(&self.pvals[i], p) {
                k = i as u32;
                break;
            }
        }
        if k == ir::IR_NONE {
            if self.pvals.len() >= PVALS_MAX {
                return;
            }
            k = self.pvals.len() as u32;
            self.pvals.push(*p);
        }
        let none = fx::VKey { is_const: false, c: 0, is_local: false, l: ir::IR_NONE, v: 0, off: 0 };
        let kind: u8 = pick(le, 1, 0);
        let mut f = key_fact(kind, &none, rk);
        f.ip = k;
        if rlp.ok && rk.off == 0 {
            f.lp_ok = true;
            f.lp = rlp.pl;
            f.lp_hg = rlp.hg;
            f.lp_bg = rlp.bg;
            f.lp_pg = rlp.pg;
            f.lp_fg = rlp.fg;
            f.lp_xv = rlp.xv;
        }
        self.in_facts.push(f);
    }

    /// Two place identities with the same place and generations (no body needed: `places_eq` is
    /// left to the read that matches, `place_read`).
    const fn lp_same_at(self: &Self, x: &LenBind, y: &LenBind) bool {
        return x.pl == y.pl && x.hg == y.hg && x.bg == y.bg && x.pg == y.pg && x.fg == y.fg && x.xv == y.xv;
    }

    /// `d = copy p` read place `p` (identity `rp`): the facts over `p` read in place hold for `d`.
    fn place_read(self: &mut Self, b: &ir::CoreBody, rp: &LenBind, d: u32, dv: u32) {
        if self.pvals.len() == 0 {
            return;
        }
        let n = self.facts.len();
        for i in 0..n {
            let mut f = self.facts[i];
            if f.ip == ir::IR_NONE || !self.lp_same(b, &self.pvals[f.ip as usize], rp) {
                continue;
            }
            f.ip = ir::IR_NONE;
            f.il = d;
            f.iv = dv;
            f.ioff = 0;
            self.push_fact(f);
        }
    }

    /// Record that block `cur_blk` wrote local `l` last with a copy of `k` (none: another write).
    const fn note_copy(self: &mut Self, l: u32, k: &fx::VKey) {
        if self.cp1b[l as usize] == self.cur_blk {
            self.cp1.set(l as usize, *k); // the block's last write
            return;
        }
        self.cp2.set(l as usize, self.cp1[l as usize]);
        self.cp2b.set(l as usize, self.cp1b[l as usize]);
        self.cp1.set(l as usize, *k);
        self.cp1b.set(l as usize, self.cur_blk);
    }

    /// Restate the facts over value `(l, v)` over `(d, dv)`, which holds the same value.
    fn rename_facts(self: &mut Self, l: u32, v: u32, d: u32, dv: u32) {
        let n = self.facts.len();
        for i in 0..n {
            let mut f = self.facts[i];
            let on_i = !f.iconst && f.il == l && f.iv == v;
            let on_l = f.ln_ok && f.ln_l == l && f.ln_v == v;
            if !on_i && !on_l {
                continue;
            }
            if on_i {
                f.il = d;
                f.iv = dv;
            }
            if on_l {
                f.ln_l = d;
                f.ln_v = dv;
            }
            self.push_fact(f);
        }
    }

    /// Push `ik < lk` (kind 0) or `ik <= lk` (kind 1) where the length side is a value or a place.
    fn stmt_fact(self: &mut Self, kind: u8, ik: &fx::VKey, lk: &fx::VKey, lp: &LenBind) {
        if !lk.is_local && !lk.is_const && !lp.ok || ik.is_const && lk.is_const {
            return;
        }
        let mut f = key_fact(kind, ik, lk);
        if lp.ok && lk.off == 0 {
            f.lp_ok = true;
            f.lp = lp.pl;
            f.lp_hg = lp.hg;
            f.lp_bg = lp.bg;
            f.lp_pg = lp.pg;
            f.lp_fg = lp.fg;
            f.lp_xv = lp.xv;
        }
        self.push_fact(f);
    }

    fn push_fact(self: &mut Self, f: Fact) {
        if self.facts.len() >= MAX_EDGE_FACTS || self.total_facts >= MAX_TOTAL_FACTS {
            self.limited = true;
            return;
        }
        self.total_facts += 1;
        self.facts.push(f);
    }

    fn fact_from_check(self: &mut Self, b: &ir::CoreBody, kind: u8, ik: fx::VKey, lop: u32) {
        if !ik.is_const && !ik.is_local {
            return;
        }
        let lk = self.vkey(b, lop);
        let mut lp = lenbind_none();
        if lk.is_local && lk.off == 0 {
            lp = self.len_place_of(lk.l);
        }
        if !lk.is_local && !lk.is_const {
            return;
        }
        // constant lengths become (const idx-vs-const len) proofs only; keep the value identity
        self.push_fact(key_fact_lp(kind, &ik, &lk, &lp));
    }

    // ---- proofs --------------------------------------------------------------------------------

    const fn idx_matches(self: &Self, f: &Fact, ik: &fx::VKey, allow_smaller_const: bool) bool {
        if ik.is_const && f.iconst {
            if allow_smaller_const {
                return ik.c >= 0 && ik.c <= f.ic;
            }
            return ik.c == f.ic;
        }
        if ik.is_local && !f.iconst {
            // exact value identity only: equal (local, version, offset). An inequality between two
            // DIFFERENT offsets is never derived -- the smaller sum may still wrap past the larger.
            return f.il == ik.l && f.iv == ik.v && f.ioff == ik.off;
        }
        return false;
    }

    /// Does a recorded fact still say `len` (the current check's length operand) names the same
    /// value the fact captured?
    fn len_matches(self: &mut Self, b: &ir::CoreBody, f: &Fact, lop: u32) bool {
        let lk = self.vkey(b, lop);
        if lk.is_local && f.ln_ok && f.ln_l == lk.l && f.ln_v == lk.v && f.ln_off == lk.off {
            return true;
        }
        // a view built by a struct literal: its length is the value its `len` holds
        if self.fx.views && f.ln_ok && f.ln_off == 0 {
            let vk = self.fx.view_len(b, lop);
            if vk.is_local && f.ln_l == vk.l && f.ln_v == vk.v {
                return true;
            }
        }
        if lk.is_local && lk.off == 0 && f.lp_ok {
            let lp = self.len_place_of(lk.l);
            let flp = fact_lp(f);
            if lp.ok && self.lp_same(b, &lp, &flp) {
                return true;
            }
        }
        // a length read in place (an inlined guard's `self.len`): its place identity
        if !lk.is_local && !lk.is_const && self.glp.ok && f.lp_ok {
            let flp = fact_lp(f);
            if self.lp_same(b, &self.glp, &flp) {
                return true;
            }
        }
        return false;
    }

    /// Does a chain of at most `hops + 1` facts `x <= y` (each over a whole value) lead from value
    /// `(l, v)` to the length operand `lop`? A guard (`if s.len() < n { return; }`) bounds a loop's
    /// limit this way.
    /// Its steps are proved by the lemmas at the end of the file: `bc_chain`.
    fn le_len(self: &mut Self, b: &ir::CoreBody, l: u32, v: u32, lop: u32, hops: u32) bool {
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if f.iconst || f.il != l || f.iv != v || f.ioff != 0 {
                continue;
            }
            if self.len_matches(b, &f, lop) || hops != 0 && f.ln_ok && f.ln_off == 0 && self.le_len(
                b,
                f.ln_l,
                f.ln_v,
                lop,
                hops - 1,
            ) {
                return true;
            }
        }
        return false;
    }

    /// Is local `l` of an integer type? A float comparison's false edge gives no fact: a NaN makes
    /// both `a < b` and `b <= a` false.
    const fn int_local(self: &Self, b: &ir::CoreBody, l: u32) bool {
        return self.int_ty(b, b.local(l).ty);
    }

    /// The whole local operand `opid` reads, or IR_NONE.
    const fn op_local(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        return self.fx.whole_local(b, op.data);
    }

    /// Is `t` an unsigned integer type?
    const fn uns_ty(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_int_width(y.builtin(), false) != 0 && bt_is_unsigned(y.builtin());
    }

    const fn int_ty(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_int_width(y.builtin(), false) != 0;
    }

    /// Prove `index < length` for one IN_BOUNDS site. Returns true when removable; fills the
    /// retained reason otherwise.
    /// Its steps are proved by the lemmas at the end of the file: `bc_chain`.
    fn prove_elem(self: &mut Self, b: &ir::CoreBody, iop: u32, lop: u32, reason: &mut u8) bool {
        let ik = self.vkey(b, iop);
        let lk = self.vkey(b, lop);
        if ik.is_const && lk.is_const {
            if ik.c >= 0 && lk.c >= 0 && ik.c < lk.c {
                return true;
            }
            *reason = BR_OVERFLOW_UNKNOWN; // a constant check that can fail must fail at runtime
            return false;
        }
        if !ik.is_const && !ik.is_local {
            *reason = BR_UNKNOWN_INDEX;
            return false;
        }
        if lk.is_const && self.narrow_below(b, &ik, lk.c) {
            return true;
        }
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            // `c <= len` proves a constant index below `c`
            if f.kind != 0 && !(f.iconst && ik.is_const && ik.c >= 0 && ik.c < f.ic) {
                continue;
            }
            if self.idx_matches(&f, &ik, true) && (self.len_matches(b, &f, lop) || f.ln_ok && f.ln_off == 0 && self.le_len(
                b,
                f.ln_l,
                f.ln_v,
                lop,
                1,
            )) {
                return true;
            }
        }
        if !self.no_off {
            // the length's place: the read its local holds, or a guard's in-place read
            let llp = self.lop_place(b, lop);
            if self.offset_lt(b, &ik, &lk, &llp, false) {
                return true;
            }
            // a chain through one value at an offset: `j <= n - 1` and `n - 1 < len` (at most four
            // middle values, each one offset proof)
            let mut tries = 0;
            for i in 0..self.facts.len() {
                let f = *self.facts.at(i);
                if tries >= 4 {
                    break;
                }
                if f.iconst || !f.ln_ok || !self.idx_matches(&f, &ik, false) {
                    continue;
                }
                tries += 1;
                let mid = fx::VKey { is_const: false, c: 0, is_local: true, l: f.ln_l, v: f.ln_v, off: f.ln_off };
                if self.offset_lt(b, &mid, &lk, &llp, f.kind == 0) {
                    return true;
                }
            }
        }
        if !self.no_off {
            let llp = if lk.is_local && lk.off == 0 {
                self.len_place_of(lk.l)
            } else {
                lenbind_none()
            };
            if self.const_lt(b, &ik, &lk, &llp, false) {
                return true;
            }
            // a fixed array's length read is its constant extent
            let ck = self.array_extent(b, &lk);
            if ck.is_const && (self.narrow_below(b, &ik, ck.c) || self.const_lt(b, &ik, &ck, &llp, false)) {
                return true;
            }
        }
        // the second source: the solved integer facts
        if self.prove_aligned(b, &ik, lop) {
            return true; // a relational chain, with the strides known so far
        }
        if !self.ints_for(b, lop) {
            // nothing to solve
        } else if self.int_le(b, iop, lop, true) {
            return true;
        } else if self.int_len_bound(b, iop, lop, true) {
            return true;
        } else if self.prove_aligned(b, &ik, lop) {
            return true;
        } else if !self.no_off {
            // a constant bound rounded down to the index's stride, known now
            let ck = self.array_extent(b, &lk);
            let llp = lenbind_none();
            if ck.is_const && self.const_lt(b, &ik, &ck, &llp, false) {
                return true;
            }
        }
        if self.limited || self.fx.ilimited {
            *reason = BR_RESOURCE_LIMIT;
            return false;
        }
        if !lk.is_local && !lk.is_const {
            *reason = BR_UNKNOWN_LENGTH;
            return false;
        }
        *reason = BR_UNKNOWN_INDEX;
        if ik.is_local {
            *reason = BR_JOIN_LOST_FACT;
        }
        if self.int_widened(b, iop) {
            *reason = BR_WIDENED;
        }
        return false;
    }

    /// Is index `ik` an unsigned value of fewer bits cast up, whole, so that it stays below the
    /// constant length `len` (a `u8` index into 256 elements)?
    /// Its steps are proved by the lemmas at the end of the file: `bc_narrow`.
    fn narrow_below(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, len: i64) bool {
        if !ik.is_local || ik.off != 0 {
            return false;
        }
        // the key's own narrower unsigned type (a widening cast keys as its source)
        let t0 = b.local(ik.l).ty;
        if t0 != TYPE_NONE {
            let y0 = *self.fx.p().module_ast_const(b.module).type_at(t0);
            if y0.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y0.builtin()) {
                let w0 = bt_int_width(y0.builtin(), false);
                if w0 != 0 && w0 < 40 && 1i64 << w0 as i64 <= len {
                    return true;
                }
            }
        }
        if ik.l as usize >= self.fx.ndef.len() || self.fx.ndef[ik.l as usize] != 1 {
            return false;
        }
        let rv = b.rvalue(b.stmt(self.fx.def1[ik.l as usize]).rvalue);
        if rv.kind != ir::RV_CAST {
            return false;
        }
        let o = b.operand(rv.a);
        if o.ty == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(o.ty);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        let bt = y.builtin();
        let w = bt_int_width(bt, false);
        return (bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32) && w < 63 && 1i64 << w as i64 <= len;
    }

    /// Prove `start <= len && w <= len - start` for the group check of a vector access: its last lane
    /// `start + w - 1` is below the length, by the facts, the aligned strides or the intervals.
    /// Its steps are proved by the lemmas at the end of the file: `bc_group`.
    fn prove_group(self: &mut Self, b: &ir::CoreBody, iop: u32, lop: u32, w: i64, reason: &mut u8) bool {
        let mut ik = self.vkey(b, iop);
        let lk = self.vkey(b, lop);
        if ik.is_const && lk.is_const {
            return ik.c >= 0 && lk.c >= 0 && ik.c <= lk.c && w <= lk.c - ik.c;
        }
        if !ik.is_local {
            return false;
        }
        // The facts and the strides bound the last lane `start + w - 1`. That bounds `start + w` for a
        // start that is the true sum of its key, and from a fact over the last lane's key only when
        // the last lane does not wrap either.
        let sum = ik.off >= 0 || self.sum_ok(b, ik.l, ik.v, ik.off);
        ik.off += w - 1;
        if sum && self.lane_fact(b, &ik, lop) || sum && self.prove_aligned(b, &ik, lop) {
            return true;
        }
        if self.ints_for(b, lop) {
            let mut xw: u32 = 0;
            let mut xs = false;
            let mut yw: u32 = 0;
            let mut ys = false;
            let x = self.fx.ival(b, iop, &mut xw, &mut xs);
            let y = self.fx.ival(b, lop, &mut yw, &mut ys);
            if xw != 0 && yw != 0 && !xs && !ys && !x.hn && !y.ln && y.lo >= w as u64 && x.hi <= y.lo - w as u64 {
                return true;
            }
            if sum && (self.lane_fact(b, &ik, lop) || self.prove_aligned(b, &ik, lop)) {
                return true;
            }
        }
        *reason = pick(self.limited || self.fx.ilimited, BR_RESOURCE_LIMIT, BR_JOIN_LOST_FACT);
        return false;
    }

    /// A fact `last < len` over last lane key `ik` (length operand `lop`) whose sum does not wrap.
    fn lane_fact(self: &mut Self, b: &ir::CoreBody, ik: &fx::VKey, lop: u32) bool {
        if !self.nowrap(b, ik.l, ik.v, ik.off) {
            return false;
        }
        for i in 0..self.facts.len() {
            let f = *self.facts.at(i);
            if f.kind == 0 && self.idx_matches(&f, ik, true) && self.len_matches(b, &f, lop) {
                return true;
            }
        }
        return false;
    }

    /// Prove `start <= end <= len` for one IN_RANGE_BOUNDS site.
    /// Its steps are proved by the lemmas at the end of the file: `bc_ints`.
    fn prove_range(self: &mut Self, b: &ir::CoreBody, sop: u32, eop: u32, lop: u32, reason: &mut u8) bool {
        let sk = self.vkey(b, sop);
        let ek = self.vkey(b, eop);
        let lk = self.vkey(b, lop);
        // full-view and constant forms: start <= end from const/identity, end <= len from identity
        let mut e_le_l = false;
        if ek.is_local && lk.is_local && ek.l == lk.l && ek.v == lk.v && ek.off == lk.off {
            e_le_l = true; // end IS the length value
        } else if ek.is_const && lk.is_const && ek.c >= 0 && ek.c <= lk.c {
            e_le_l = true;
        } else if ek.is_local && lk.is_local && ek.off == 0 && lk.off == 0 {
            // both carry the same still-current length-place identity
            let ep = self.len_place_of(ek.l);
            let lp = self.len_place_of(lk.l);
            if ep.ok && lp.ok && self.lp_same(b, &ep, &lp) {
                e_le_l = true;
            }
        } else if ek.is_const && lk.is_local && lk.off == 0 {
            // a constant end against the fixed extent of a raw array
            let cl = self.const_len_of(b, lk.l);
            if cl >= 0 && ek.c >= 0 && ek.c <= cl {
                e_le_l = true;
            }
        }
        if !e_le_l {
            // a fact recorded by an earlier equal-or-stronger range check
            for i in 0..self.facts.len() {
                let f = *self.facts.at(i);
                if f.kind == 1 && self.idx_matches(&f, &ek, true) && self.len_matches(b, &f, lop) {
                    e_le_l = true;
                    break;
                }
            }
        }
        if !e_le_l {
            // the facts over the end: below the length, or below a fixed array's extent
            let llp = if lk.is_local && lk.off == 0 {
                self.len_place_of(lk.l)
            } else {
                lenbind_none()
            };
            let ck = self.array_extent(b, &lk);
            e_le_l = self.fold_proved(b, &ek, &lk, &llp, true) || ck.is_const && self.const_lt(b, &ek, &ck, &llp, true);
        }
        if !e_le_l && !(self.ints_for(b, lop) && (self.int_le(b, eop, lop, false) || self.int_len_bound(
            b,
            eop,
            lop,
            false,
        ))) {
            *reason = BR_UNKNOWN_LENGTH;
            return false;
        }
        let mut s_le_e = false;
        if sk.is_const && sk.c == 0 {
            s_le_e = true;
        } else if sk.is_const && ek.is_const && sk.c >= 0 && sk.c <= ek.c {
            s_le_e = true;
        } else if sk.is_local && ek.is_local && sk.l == ek.l && sk.v == ek.v && sk.off == ek.off {
            s_le_e = true;
        } else {
            // the facts over the start against the end
            let elp = if ek.is_local && ek.off == 0 {
                self.len_place_of(ek.l)
            } else {
                lenbind_none()
            };
            s_le_e = self.fold_proved(b, &sk, &ek, &elp, true);
        }
        if !s_le_e && !(self.ints_for(b, lop) && self.int_le(b, sop, eop, false)) {
            *reason = BR_UNKNOWN_INDEX;
            return false;
        }
        return true;
    }

    /// Do the solved integer facts prove `x < y` (`strict`) or `x <= y` here? A signed operand counts when
    /// its interval is non-negative, where its value is its unsigned one (an `i32` counter from 0).
    /// Its steps are proved by the lemmas at the end of the file: `bc_ints`.
    fn int_le(self: &Self, b: &ir::CoreBody, xop: u32, yop: u32, strict: bool) bool {
        let mut xw: u32 = 0;
        let mut xs = false;
        let mut yw: u32 = 0;
        let mut ys = false;
        let x = self.fx.ival(b, xop, &mut xw, &mut xs);
        let y = self.fx.ival(b, yop, &mut yw, &mut ys);
        if xw == 0 || yw == 0 || x.ln && x.lo != 0 || x.hn || y.ln {
            return false;
        }
        if strict {
            return x.hi < y.lo;
        }
        return x.hi <= y.lo;
    }

    /// Did a loop-header widening change the index's interval?
    fn int_widened(self: &Self, b: &ir::CoreBody, iop: u32) bool {
        let mut w: u32 = 0;
        let mut sg = false;
        let f = self.fx.ival(b, iop, &mut w, &mut sg);
        return w != 0 && f.wid;
    }

    /// The stride and phase of the value (local `l`, version `v`): the solved facts when the version
    /// is current, or an alignment binding. (1, 0) when nothing is known.
    const fn stride_of(self: &Self, l: u32, v: u32, st: &mut u64, ph: &mut u64) {
        *st = 1;
        *ph = 0;
        let ab = *self.alof.at(l as usize);
        if ab.st > 1 && ab.my_v == v {
            *st = ab.st;
            return;
        }
        if self.fx.ver(l) != v {
            return;
        }
        let f = self.fx.ilocal(l);
        let s = fx::istride(&f);
        if s == 1 {
            return;
        }
        *st = s;
        if s == 0 {
            *ph = f.lo; // exact: the phase is the value (a non-negative index)
            if f.ln {
                *st = 1;
            }
            return;
        }
        *ph = f.ph;
    }

    /// Prove `l + c < len` (the index key `ik`) from a fact `l < y` (or `l <= y`) and a fact `y <= len`
    /// (or `y < len`): `l` and `y` are multiples of a common stride A with the same phase, so `l < y`
    /// gives `l + c < y` for every `c < A`, with no wrap of `l + c`.
    /// Its steps are proved by the lemmas at the end of the file: `bc_chain`, `bc_aligned`, `bc_phase`.
    fn prove_aligned(self: &mut Self, b: &ir::CoreBody, ik: &fx::VKey, lop: u32) bool {
        if !ik.is_local || ik.off < 0 {
            return false;
        }
        for i in 0..self.facts.len() {
            let f1 = *self.facts.at(i);
            if f1.iconst || f1.il != ik.l || f1.iv != ik.v || f1.ioff != 0 || !f1.ln_ok || f1.ln_off != 0 {
                continue;
            }
            let mut need_strict = false; // f2 must be y < len
            if f1.kind == 0 {
                if ik.off > 0 {
                    let mut sl: u64 = 1;
                    let mut pl: u64 = 0;
                    let mut sy: u64 = 1;
                    let mut py: u64 = 0;
                    self.stride_of(ik.l, ik.v, &mut sl, &mut pl);
                    self.stride_of(f1.ln_l, f1.ln_v, &mut sy, &mut py);
                    let mut a = fx::gcd(sl, sy);
                    if a == 0 || pl % a != py % a {
                        a = 1;
                    }
                    if ik.off as u64 >= a {
                        continue;
                    }
                }
            } else {
                if ik.off != 0 {
                    continue;
                }
                need_strict = true;
            }
            for j in 0..self.facts.len() {
                let f2 = *self.facts.at(j);
                if f2.iconst || f2.il != f1.ln_l || f2.iv != f1.ln_v || f2.ioff != 0 || need_strict && f2.kind != 0 {
                    continue;
                }
                if self.len_matches(b, &f2, lop) || f2.ln_ok && f2.ln_off == 0 && self.le_len(
                    b,
                    f2.ln_l,
                    f2.ln_v,
                    lop,
                    1,
                ) {
                    return true;
                }
            }
        }
        return false;
    }

    /// The receiver place behind the single `&self` argument of a len call, or IR_NONE. The
    /// argument may sit behind whole-local copies of the autoref temp.
    const fn len_call_receiver(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) u32 {
        let opid = b.oper_arg(t.args_start as usize);
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        let l = self.fx.whole_local(b, op.data);
        if l != ir::IR_NONE {
            let rb = *self.fx.refof.at(l as usize);
            if rb.ok && rb.my_v == self.fx.ver(l) {
                return rb.pl;
            }
        }
        // the receiver reached the call as a direct place copy (by-value view or elided autoref):
        // that place IS the collection identity
        return op.data;
    }

    /// Populate the per-package stdlib bounds module table once per worker.
    fn init_sbk(self: &mut Self, pkg: &loader::Package) {
        if self.sbk_pkg == pkg as *const loader::Package {
            return;
        }
        self.sbk_pkg = pkg;
        self.sbk_mod_off.clear();
        self.sbk_mod_len.clear();
        self.sbk_flat.clear();
        let pk = pkg;
        for m in 0..pk.modules.len() {
            let mut off = u32::MAX;
            let mut n: u32 = 0;
            if pk.modules.at(m).has_ast {
                let mp = pk.modules.at(m).path.as_str();
                if mp == "__std::vector" || mp == "std::vector" || mp == "__std::slice" || mp == "std::slice" || mp == "__std::str" || mp == "std::str" || mp == "__std::array" || mp == "std::array" {
                    let a = pk.module_ast_const(m as ModuleId);
                    off = self.sbk_flat.len() as u32;
                    n = a.nodes.len() as u32;
                    for _ in 0..n {
                        self.sbk_flat.push(254);
                    }
                }
            }
            self.sbk_mod_off.push(off);
            self.sbk_mod_len.push(n);
        }
    }

    /// Cached O(1) stdlib bounds-check classification for call target `d` (255 = `len`/`is_empty`).
    fn sbk_of(self: &mut Self, d: DefId, args_len: u32) u8 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.sbk_mod_off.len() {
            return ir::SBK_NONE;
        }
        let off = self.sbk_mod_off[d.module as usize];
        if off == u32::MAX || d.node >= self.sbk_mod_len[d.module as usize] {
            return ir::SBK_NONE;
        }
        let idx = (off + d.node) as usize;
        let cached = self.sbk_flat[idx];
        if cached != 254 {
            return cached;
        }
        let pk = self.fx.p();
        let mut k = inl::std_bounds_kind(pk, d, args_len);
        if k == ir::SBK_NONE && args_len == 1 {
            let md = pk.modules.at(d.module as usize);
            let a = pk.module_ast_const(d.module);
            if a.at_const(d.node).kind == NodeKind::NODE_FUNCTION {
                let sp = a.at_const(a.ext_name(d.node)).span;
                let nm = md.source.as_str().slice(sp.start as usize, sp.end as usize);
                if nm == "len" || nm == "is_empty" {
                    k = 255;
                }
            }
        }
        self.sbk_flat.set(idx, k);
        return k;
    }

    /// Whether block `blk` ends in a stdlib bounds-checked call (`SBK_*`) that `bce` can prove.
    fn sbk_site(self: &mut Self, b: &ir::CoreBody, blk: u32) bool {
        let t = &b.block_ref(blk).term;
        if t.kind != ir::TM_CALL || t.intr != ir::CI_NONE || t.proved == ir::CP_BOUNDS || t.callee.node == NODE_NONE || t.args_len < 2 {
            return false;
        }
        let k = self.sbk_of(t.callee, t.args_len);
        return k == ir::SBK_ELEM_PTR || k == ir::SBK_ARR_ELEM_PTR || k == ir::SBK_STR_BYTE_AT || k == ir::SBK_ELEM_SET || k == ir::SBK_SLICE_SET || k == ir::SBK_ARR_SET || k == ir::SBK_STR_SLICE;
    }

    /// Whether operand `opid` has an unsigned builtin integer type.
    const fn is_unsigned_op(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        let ty = b.operand(opid).ty;
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(ty);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y.builtin());
    }

    /// Compile-time length `N` of an `Array<T, N>` receiver operand (`SBK_ARR_*`), or -1 when unknown.
    const fn sbk_array_len(self: &Self, b: &ir::CoreBody, opid: u32) i64 {
        let mut ty = b.operand(opid).ty;
        if ty == TYPE_NONE {
            return 0 - 1;
        }
        let pk = self.fx.p();
        let a = pk.module_ast_const(b.module);
        let mut y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            ty = y.as_data.elem;
            if ty == TYPE_NONE {
                return 0 - 1;
            }
            y = *a.type_at(ty);
        }
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len > 0 && y.as_data.arr.len <= CMAX {
            return y.as_data.arr.len;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return 0 - 1;
        }
        let inst = a.instance(y.as_data.inst);
        if inst.n < 2 {
            return 0 - 1;
        }
        let ay = *a.type_at(inst.args[1]);
        if ay.kind != TypeKind::TYPE_CONST {
            return 0 - 1;
        }
        let c = ay.cval();
        if c.is_negative() || c.limb(1) != 0 {
            return 0 - 1;
        }
        let n = c.limb(0);
        if n == 0 || n > CMAX as u64 {
            return 0 - 1;
        }
        return n as i64;
    }

    /// Prove a stdlib bounds-checked call (`Vector::at/set/index/index_mut`, `Slice::index/index_mut/set`,
    /// `str::byte_at/slice`, `Array::at/set/index/index_mut`) using the standing BCE facts, marking
    /// `CP_BOUNDS` when proved and recording the post-call bounds fact for dominated accesses.
    fn check_sbk_call(self: &mut Self, b: &mut ir::CoreBody, blk: u32, t: &mut ir::Terminator, check_only: bool) {
        if t.kind != ir::TM_CALL || t.intr != ir::CI_NONE || t.callee.node == NODE_NONE || t.args_len < 2 {
            return;
        }
        let k = self.sbk_of(t.callee, t.args_len);
        if k == ir::SBK_NONE || k == ir::SBK_RANGE_SLICE || k == ir::SBK_ARR_RANGE_SLICE {
            return;
        }
        let iop = b.oper_arg((t.args_start + 1) as usize);
        if !self.is_unsigned_op(b, iop) {
            return;
        }
        let lp_none = lenbind_none();
        let lk_none = fx::vkey_none();
        if k == ir::SBK_ARR_ELEM_PTR || k == ir::SBK_ARR_SET {
            let n = self.sbk_array_len(b, b.oper_arg(t.args_start as usize));
            if n <= 0 {
                return;
            }
            let ik = self.vkey(b, iop);
            let lk = fx::VKey { is_const: true, c: n, is_local: false, l: 0, v: 0, off: 0 };
            if !check_only && t.proved != ir::CP_BOUNDS {
                let ok = ik.is_const && ik.c >= 0 && ik.c < n || self.narrow_below(b, &ik, n) || self.fold_proved(
                    b,
                    &ik,
                    &lk,
                    &lp_none,
                    false,
                );
                if ok {
                    b.set_term_proved(blk, ir::CP_BOUNDS);
                    t.proved = ir::CP_BOUNDS;
                }
            }
            if ik.is_const || ik.is_local {
                self.stmt_fact(0, &ik, &lk, &lp_none);
            }
            return;
        }
        let recv = self.len_call_receiver(b, t);
        if recv == ir::IR_NONE {
            return;
        }
        let lp = self.view_len_capture(b, recv, 0);
        if !lp.ok {
            return;
        }
        if k == ir::SBK_STR_SLICE {
            if t.args_len < 3 {
                return;
            }
            let hop = b.oper_arg((t.args_start + 2) as usize);
            if !self.is_unsigned_op(b, hop) {
                return;
            }
            let lok = self.vkey(b, iop);
            let hik = self.vkey(b, hop);
            if !check_only && t.proved != ir::CP_BOUNDS {
                let lo_le_hi = lok.is_const && hik.is_const && lok.c >= 0 && lok.c <= hik.c || self.fold_proved(
                    b,
                    &lok,
                    &hik,
                    &lp_none,
                    true,
                );
                let hi_le_len = self.fold_proved(b, &hik, &lk_none, &lp, true);
                if lo_le_hi && hi_le_len {
                    b.set_term_proved(blk, ir::CP_BOUNDS);
                    t.proved = ir::CP_BOUNDS;
                }
            }
            if lok.is_const || lok.is_local {
                self.stmt_fact(1, &lok, &hik, &lp_none);
            }
            if hik.is_const || hik.is_local {
                self.stmt_fact(1, &hik, &lk_none, &lp);
            }
            return;
        }
        let ik = self.vkey(b, iop);
        if !check_only && t.proved != ir::CP_BOUNDS && self.fold_proved(b, &ik, &lk_none, &lp, false) {
            b.set_term_proved(blk, ir::CP_BOUNDS);
            t.proved = ir::CP_BOUNDS;
        }
        if ik.is_const || ik.is_local {
            self.stmt_fact(0, &ik, &lk_none, &lp);
        }
    }

    // ---- range-check coalescing ----------------------------------------------------------------

    // The absolute offset from coalescing root `ik` of operand `opid` (whole local `x`, IR_NONE
    // when it is none): an in-window alias of `x` first, else the operand's own clean chain.
    const fn root_off(self: &mut Self, b: &ir::CoreBody, x: u32, opid: u32, ik: &fx::VKey, off: &mut i64) bool {
        if x != ir::IR_NONE {
            let mut q = self.la_dest.len();
            while q > 0 {
                q -= 1;
                if self.la_dest[q] == x {
                    *off = self.la_off[q];
                    return true;
                }
            }
        }
        let k = self.vkey_c(b, opid);
        if k.is_local && k.l == ik.l && k.v == ik.v {
            *off = k.off;
            return true;
        }
        return false;
    }

    /// Can a window's `+` or `-` not panic? Where overflow wraps, always. Where it traps, only a step of
    /// the root (`aff`) to an offset `off` among the members' (`root` to `root + 7`): the first check
    /// passed, so `root + root_off` lies below the length and such a sum cannot overflow.
    /// Its steps are proved by the lemmas at the end of the file: `bc_reach`.
    const fn quiet_step(self: &Self, aff: bool, off: i64, root_off: i64) bool {
        return !self.traps || aff && off >= root_off && self.reach_ok(off - root_off);
    }

    /// May a window reach a member `d` past the first? `+1` always: the first member is below its length.
    /// Further only where the members index elements of a nonzero size (`wsized`): a zero-sized element's
    /// length bounds no byte range, and `root + d` could wrap (a widened guard would then panic where
    /// the member's index wrapped, or before its overflow trap).
    /// Its steps are proved by the lemmas at the end of the file: `bc_reach`.
    const fn reach_ok(self: &Self, d: i64) bool {
        return d <= 1 || self.wsized && d < 8;
    }

    /// Does place `pl` index elements of a nonzero size by root `ik` at its own offset (the first
    /// member's access)?
    fn elem_step(self: &mut Self, b: &ir::CoreBody, pl: u32, ik: &fx::VKey) bool {
        let p = b.place(pl);
        for i in 0..p.proj_len {
            let pj = b.proj(p.proj_start + i);
            if pj.kind != ir::PJ_INDEX_OP {
                continue;
            }
            let o = b.operand(pj.data);
            let x = if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
                self.fx.whole_local(b, o.data)
            } else {
                ir::IR_NONE
            };
            let mut off: i64 = 0;
            if self.root_off(b, x, pj.data, ik, &mut off) && off == ik.off && pj.ty != TYPE_NONE {
                if !self.lay_used {
                    self.lay.reset();
                    self.lay_used = true;
                }
                let l = self.lay.layout(b.module, pj.ty);
                return l.ok && l.size > 0;
            }
        }
        return false;
    }

    /// Lookahead from the unproven element check at `si` for later checks over the same affine
    /// root and the same length value, separated only by statements that cannot write memory or
    /// panic. On a hit the CURRENT check is rewritten in place to IN_BOUNDS_GROUP covering the
    /// widest offset span (one stronger check at the first site; the members then prove against
    /// the per-offset facts recorded here). Returns the number of later member checks covered.
    fn try_coalesce(self: &mut Self, b: &mut ir::CoreBody, bb: &ir::BasicBlock, si: u32, rid: usize, iop: u32, lop: u32) u32 {
        let ik = self.vkey(b, iop);
        if !ik.is_local {
            return 0;
        }
        let lk = self.vkey(b, lop);
        if !lk.is_const && !lk.is_local {
            return 0;
        }
        // the base length identity: a value key, plus a place identity when one is bound
        let mut lb = lenbind_none();
        if lk.is_local && lk.off == 0 {
            lb = self.len_place_of(lk.l);
        }
        self.cstamp += 1;
        // in-window definitions: affine aliases of the root (absolute offsets) and length copies
        self.la_dest.clear();
        self.la_off.clear();
        self.ll_dest.clear();
        self.ll_pl.clear();
        let mut maxoff = ik.off;
        let mut members: u32 = 0;
        let mut sj = si + 1;
        // a length known below CMAX bounds the root: no member step wraps
        let ck0 = self.array_extent(b, &lk);
        self.wsized = ck0.is_const && ck0.c >= 0 && ck0.c <= CMAX;
        let scan_end = if bb.stmt_len > si + 48 {
            si + 48
        } else {
            bb.stmt_len
        };
        while sj < scan_end {
            let s2 = b.stmt(bb.stmt_start + sj);
            if s2.kind == ir::ST_STORAGE_LIVE {
                sj += 1;
                continue;
            }
            if s2.kind != ir::ST_ASSIGN {
                break;
            }
            let p2 = b.place(s2.place);
            if p2.proj_len != 0 {
                break; // an interior or deref write can alias the collection
            }
            if p2.base == ik.l || lk.is_local && p2.base == lk.l || lb.ok && p2.base == b.place(lb.pl).base {
                break; // the root index, the length value, or the collection itself is redefined
            }
            // resolve one whole-local-copy operand to an absolute root offset, through the
            // in-window aliases first, then the clean pre-window chains
            let rv2 = b.rvalue(s2.rvalue);
            let k2 = rv2.kind;
            let mut bind_aff = false;
            let mut bind_off: i64 = 0;
            let mut bind_len = false;
            let mut bind_pl: u32 = 0;
            if k2 == ir::RV_INTRINSIC && rv2.c == ir::IN_BOUNDS {
                if rv2.item.node == ir::CHECK_LANES {
                    break; // a lane check keeps its own trap text
                }
                let iop2 = b.oper_arg(rv2.a as usize);
                let lop2 = b.oper_arg((rv2.a + 1) as usize);
                let mut off2: i64 = 0;
                let o2 = b.operand(iop2);
                let mut x = ir::IR_NONE;
                if o2.kind == ir::OP_COPY || o2.kind == ir::OP_MOVE {
                    x = self.fx.whole_local(b, o2.data);
                }
                let have2 = self.root_off(b, x, iop2, &ik, &mut off2);
                // length identity: same value key, or an in-window copy of the same length place
                let mut same_len = false;
                let k3 = self.vkey_c(b, lop2);
                if lk.is_const {
                    same_len = k3.is_const && k3.c == lk.c;
                } else if k3.is_local && k3.l == lk.l && k3.v == lk.v && k3.off == lk.off {
                    same_len = true;
                } else if lb.ok {
                    let o3 = b.operand(lop2);
                    if o3.kind == ir::OP_COPY || o3.kind == ir::OP_MOVE {
                        let xl = self.fx.whole_local(b, o3.data);
                        if xl != ir::IR_NONE {
                            let mut q = self.ll_dest.len();
                            while q > 0 && !same_len {
                                q -= 1;
                                if self.ll_dest[q] == xl && self.fx.places_eq(b, self.ll_pl[q], lb.pl) {
                                    same_len = true;
                                }
                            }
                        }
                    }
                }
                if !have2 || !same_len || off2 < ik.off || !self.reach_ok(off2 - ik.off) {
                    break; // an unrelated check is another possible panic: never move past it
                }
                if off2 > maxoff {
                    maxoff = off2;
                }
                members += 1;
                bind_aff = true; // the checked-index temp carries the member value
                bind_off = off2;
            } else if k2 == ir::RV_USE {
                let o2 = b.operand(rv2.a);
                if o2.kind == ir::OP_COPY || o2.kind == ir::OP_MOVE {
                    let x = self.fx.whole_local(b, o2.data);
                    if x != ir::IR_NONE {
                        bind_aff = self.root_off(b, x, rv2.a, &ik, &mut bind_off);
                        let mut q3 = self.ll_dest.len();
                        while q3 > 0 && !bind_len {
                            q3 -= 1;
                            if self.ll_dest[q3] == x {
                                bind_len = true;
                                bind_pl = self.ll_pl[q3];
                            }
                        }
                    }
                }
            } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::Plus as u8 || rv2.c == tt::TokenType::Minus as u8) {
                let ka = self.vkey_c(b, rv2.a);
                let kb = self.vkey_c(b, rv2.b);
                let ao = b.operand(rv2.a);
                let bo = b.operand(rv2.b);
                let mut basex = ir::IR_NONE;
                let mut ck: i64 = 0;
                let mut aside = false;
                if (ao.kind == ir::OP_COPY || ao.kind == ir::OP_MOVE) && kb.is_const {
                    basex = self.fx.whole_local(b, ao.data);
                    ck = if rv2.c == tt::TokenType::Plus as u8 {
                        kb.c
                    } else {
                        0 - kb.c
                    };
                    aside = true;
                } else if ka.is_const && rv2.c == tt::TokenType::Plus as u8 && (bo.kind == ir::OP_COPY || bo.kind == ir::OP_MOVE) {
                    basex = self.fx.whole_local(b, bo.data);
                    ck = ka.c;
                }
                if basex != ir::IR_NONE {
                    let side = pick(aside, rv2.a, rv2.b);
                    let mut baseoff: i64 = 0;
                    if self.root_off(b, basex, side, &ik, &mut baseoff) {
                        bind_aff = true;
                        bind_off = baseoff + ck;
                    }
                }
                if !self.quiet_step(bind_aff, bind_off, ik.off) {
                    break; // an overflow trap would come before the group's panic
                }
            } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::LessThan as u8 || rv2.c == tt::TokenType::LessThanEqual as u8) {
                // pure comparison
            } else if k2 == ir::RV_INTRINSIC && rv2.c == ir::IN_BOUNDS_PROVEN {
                // cannot panic
            } else if k2 == ir::RV_LEN {
                if lb.ok && self.fx.places_eq(b, rv2.a, lb.pl) {
                    bind_len = true;
                    bind_pl = rv2.a;
                }
            } else if k2 == ir::RV_REF || k2 == ir::RV_ADDR || k2 == ir::RV_DISCRIMINANT {
                // pure reads
                if !self.wsized && k2 != ir::RV_DISCRIMINANT && self.elem_step(b, rv2.a, &ik) {
                    self.wsized = true;
                }
            } else {
                break; // anything else may write memory, allocate, or panic
            }
            // a reassigned local no longer names its old value anywhere below
            self.cwritten.set(p2.base as usize, self.cstamp);
            let mut q2: usize = 0;
            while q2 < self.la_dest.len() {
                if self.la_dest[q2] == p2.base {
                    self.la_dest.set(q2, ir::IR_NONE);
                }
                q2 += 1;
            }
            q2 = 0;
            while q2 < self.ll_dest.len() {
                if self.ll_dest[q2] == p2.base {
                    self.ll_dest.set(q2, ir::IR_NONE);
                }
                q2 += 1;
            }
            if bind_aff && self.la_dest.len() < 16 {
                self.la_dest.push(p2.base);
                self.la_off.push(bind_off);
            }
            if bind_len && self.ll_dest.len() < 16 {
                self.ll_dest.push(p2.base);
                self.ll_pl.push(bind_pl);
            }
            sj += 1;
        }
        if members == 0 || maxoff <= ik.off {
            return 0;
        }
        // rewrite this check to the group form: (index, len, width)
        let w = maxoff - ik.off + 1;
        let ut = b.rvalue(rid as u32).target;
        let start = push_group_ops(b, iop, lop, w, ut);
        let mut rv0 = b.rvalue(rid as u32);
        rv0.a = start;
        rv0.b = 3;
        rv0.c = ir::IN_BOUNDS_GROUP;
        b.set_rv(rid as u32, rv0);
        // per-offset facts: the group proves root+k < len for every covered offset
        for k in 0..w {
            let mut ikk = ik;
            ikk.off = ik.off + k;
            self.fact_from_check(b, 0, ikk, lop);
        }
        return members;
    }

    // ---- guard widening ------------------------------------------------------------------------

    // The block a panic-guard path from `blk0` ends in (the `doomed_panic` walk), or IR_NONE.
    const fn doomed_end(self: &Self, b: &ir::CoreBody, blk0: u32) u32 {
        let mut cur = blk0;
        for _h in 0..4 {
            let t = &b.block(cur).term;
            if t.kind != ir::TM_GOTO {
                return cur;
            }
            cur = t.t0;
        }
        return ir::IR_NONE;
    }

    // The value operand `opid` names on the panic-guard path from `blk0`: a constant (its id), or the
    // qualified-name rvalue the path last assigned its whole local (its id, `is_rv` set). IR_NONE for
    // anything else.
    const fn path_value(self: &Self, b: &ir::CoreBody, blk0: u32, opid: u32, is_rv: &mut bool) u32 {
        *is_rv = false;
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return op.data;
        }
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        let x = self.fx.whole_local(b, op.data);
        if x == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut found = ir::IR_NONE;
        let mut cur = blk0;
        for _h in 0..4 {
            let bb = b.block(cur);
            for si in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + si);
                if s.kind != ir::ST_ASSIGN || self.fx.whole_local(b, s.place) != x {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                found = ir::IR_NONE;
                *is_rv = false;
                if rv.kind == ir::RV_USE && b.operand(rv.a).kind == ir::OP_CONST {
                    found = b.operand(rv.a).data;
                } else if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_TYPE_NAME {
                    found = s.rvalue;
                    *is_rv = true;
                }
            }
            if bb.term.kind != ir::TM_GOTO {
                break;
            }
            cur = bb.term.t0;
        }
        return found;
    }

    /// Do the panic-guard paths from `d1` and `d2` fail alike: both end in an unreachable trap, or
    /// both call one `@noreturn` callee with equal constant arguments (one literal of one source, or
    /// the qualified name of one type)?
    const fn same_panic(self: &Self, b: &ir::CoreBody, d1: u32, d2: u32) bool {
        let e1 = self.doomed_end(b, d1);
        let e2 = self.doomed_end(b, d2);
        if e1 == ir::IR_NONE || e2 == ir::IR_NONE {
            return false;
        }
        let t1 = b.block(e1).term;
        let t2 = b.block(e2).term;
        if t1.kind == ir::TM_UNREACHABLE && t2.kind == ir::TM_UNREACHABLE {
            return true;
        }
        if t1.kind != ir::TM_CALL || t2.kind != ir::TM_CALL || t1.callee.module != t2.callee.module || t1.callee.node != t2.callee.node || t1.args_len != t2.args_len {
            return false;
        }
        for k in 0..t1.args_len {
            let mut r1 = false;
            let mut r2 = false;
            let c1 = self.path_value(b, d1, b.oper_arg((t1.args_start + k) as usize), &mut r1);
            let c2 = self.path_value(b, d2, b.oper_arg((t2.args_start + k) as usize), &mut r2);
            if c1 == ir::IR_NONE || c2 == ir::IR_NONE || r1 != r2 {
                return false;
            }
            if r1 {
                if b.rvalue(c1).b != b.rvalue(c2).b {
                    return false;
                }
                continue;
            }
            let x = b.constant(c1);
            let y = b.constant(c2);
            if x.kind != y.kind || x.ty != y.ty || x.val != y.val {
                return false;
            }
            if x.kind == ir::CK_STR {
                // Two literals of one text (`val` keeps their form).
                if self.const_text(b, &x) != self.const_text(b, &y) {
                    return false;
                }
            } else if x.kind != ir::CK_INT && x.kind != ir::CK_BOOL && (x.raw.start != y.raw.start || x.raw.end != y.raw.end || x.item.module != y.item.module || x.item.node != y.item.node) {
                return false;
            }
        }
        return true;
    }

    // The source text of constant `c`: an inlined one spans the module its `item` names.
    const fn const_text(self: &Self, b: &ir::CoreBody, c: &ir::Constant) str {
        let m = pick(c.item.node != NODE_NONE, c.item.module, b.module);
        let src = self.fx.p().modules.at(m as usize).source.as_str();
        if c.raw.end < c.raw.start || c.raw.end as usize > src.len() {
            return "";
        }
        return src.slice(c.raw.start as usize, c.raw.end as usize);
    }

    // The local a length identity's place is based on.
    const fn lp_base(self: &Self, b: &ir::CoreBody, lb: &LenBind) u32 {
        if (lb.pl & fx::SYNTH_PL) != 0 {
            return lb.pl & ~fx::SYNTH_PL;
        }
        return b.place(lb.pl).base;
    }

    // The statement of block `blk` that last assigns whole local `l`, or IR_NONE.
    const fn def_in(self: &Self, b: &ir::CoreBody, blk: u32, l: u32) u32 {
        let bb = b.block(blk);
        let mut si = bb.stmt_len;
        while si > 0 {
            si -= 1;
            let s = b.stmt(bb.stmt_start + si);
            if s.kind == ir::ST_ASSIGN && self.fx.whole_local(b, s.place) == l {
                return bb.stmt_start + si;
            }
        }
        return ir::IR_NONE;
    }

    /// The panic guard block `blk` ends in, branching on the comparison statement `sid`: when one
    /// edge is a pure panic and the other needs a strict `index < len`, sets the index and length
    /// operands, the survivor and the doomed block, and `len_b` when the length is the canonical
    /// right side (`index < len`; else the guard panics on `len <= index`).
    const fn guard_shape(
        self: &Self,
        b: &ir::CoreBody,
        blk: u32,
        sid: u32,
        iop: &mut u32,
        lop: &mut u32,
        surv: &mut u32,
        doom: &mut u32,
        len_b: &mut bool,
    ) bool {
        let t = b.block(blk).term;
        let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
        let rv = b.rvalue(b.stmt(sid).rvalue);
        if rv.kind != ir::RV_BINARY {
            return false;
        }
        // canonical `ca OP cb` with OP in {<, <=}
        let swap = rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
        let le = rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
        if !swap && !le && rv.c != tt::TokenType::LessThan as u8 {
            return false;
        }
        let ca = pick(swap, rv.b, rv.a);
        let cb = pick(swap, rv.a, rv.b);
        let d_false = self.doomed_panic(t.t0);
        let d_true = self.doomed_panic(tt9);
        if d_false && !d_true && !le {
            *iop = ca;
            *lop = cb;
            *surv = tt9;
            *doom = t.t0;
            *len_b = true;
            return true;
        }
        if d_true && !d_false && le {
            *iop = cb;
            *lop = ca;
            *surv = t.t0;
            *doom = tt9;
            *len_b = false;
            return true;
        }
        return false;
    }

    // How many operands read whole local `l`: counted once per body, since the run adds no operand
    // that reads a local and rewrites none.
    fn local_reads(self: &mut Self, b: &ir::CoreBody, l: u32) u32 {
        if self.reads.len() == 0 {
            self.reads.resize_default(b.locals_len());
            for i in 0..b.operands_len() {
                let op = b.operand(i as u32);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    let x = b.place(op.data).base as usize;
                    self.reads.set(x, self.reads[x] + 1);
                }
            }
        }
        return self.reads[l as usize];
    }

    // The place operand `opid` reads in place (a copy of a projected place), else IR_NONE.
    const fn in_place_read(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let op = b.operand(opid);
        if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && b.place(op.data).proj_len != 0 {
            return op.data;
        }
        return ir::IR_NONE;
    }

    /// One statement of a widening window: true when it writes no memory, cannot panic (the
    /// arithmetic `try_coalesce` crosses too) and redefines none of the index root `ik`, the length
    /// local `lk` and the locals `pr` the length read is based on. Records in-window affine aliases of
    /// the root (like `try_coalesce`), references, and copies of in-place reads.
    fn widen_step(self: &mut Self, b: &ir::CoreBody, s2: &ir::Statement, ik: &fx::VKey, lk: &fx::VKey, pr: &[u32; 3]) bool {
        if s2.kind == ir::ST_STORAGE_LIVE {
            return true;
        }
        let kept = |l: u32| l != ik.l && !(lk.is_local && l == lk.l) && l != pr[0] && l != pr[1] && l != pr[2];
        if s2.kind == ir::ST_STORAGE_DEAD {
            return kept(s2.a);
        }
        if s2.kind != ir::ST_ASSIGN {
            return false;
        }
        let p2 = b.place(s2.place);
        if p2.proj_len != 0 || !kept(p2.base) {
            return false;
        }
        let rv2 = b.rvalue(s2.rvalue);
        let k2 = rv2.kind;
        let mut bind_aff = false;
        let mut bind_off: i64 = 0;
        let mut bind_pl = ir::IR_NONE; // the place an in-place read copies
        let mut bind_rf = ir::IR_NONE; // the place a reference is taken of
        if k2 == ir::RV_USE {
            let o2 = b.operand(rv2.a);
            if o2.kind == ir::OP_COPY || o2.kind == ir::OP_MOVE {
                let x = self.fx.whole_local(b, o2.data);
                if x != ir::IR_NONE {
                    bind_aff = self.root_off(b, x, rv2.a, ik, &mut bind_off);
                    bind_pl = self.window_copy(&self.ll_dest, &self.ll_pl, x);
                    bind_rf = self.window_copy(&self.rf_dest, &self.rf_pl, x);
                } else {
                    bind_pl = o2.data;
                    if !self.wsized && self.elem_step(b, o2.data, ik) {
                        self.wsized = true;
                    }
                }
            }
        } else if k2 == ir::RV_REF {
            bind_rf = rv2.a;
            if !self.wsized && self.elem_step(b, rv2.a, ik) {
                self.wsized = true;
            }
        } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::Plus as u8 || rv2.c == tt::TokenType::Minus as u8) {
            let ka = self.vkey_c(b, rv2.a);
            let kb = self.vkey_c(b, rv2.b);
            let ao = b.operand(rv2.a);
            let bo = b.operand(rv2.b);
            let mut basex = ir::IR_NONE;
            let mut ck: i64 = 0;
            let mut side = rv2.a;
            if (ao.kind == ir::OP_COPY || ao.kind == ir::OP_MOVE) && kb.is_const {
                basex = self.fx.whole_local(b, ao.data);
                ck = pick(rv2.c == tt::TokenType::Plus as u8, kb.c, 0 - kb.c);
            } else if ka.is_const && rv2.c == tt::TokenType::Plus as u8 && (bo.kind == ir::OP_COPY || bo.kind == ir::OP_MOVE) {
                basex = self.fx.whole_local(b, bo.data);
                ck = ka.c;
                side = rv2.b;
            }
            let mut baseoff: i64 = 0;
            if basex != ir::IR_NONE && self.root_off(b, basex, side, ik, &mut baseoff) {
                bind_aff = true;
                bind_off = baseoff + ck;
            }
            if !self.quiet_step(bind_aff, bind_off, ik.off) {
                return false; // an overflow trap would come before the widened guard's panic
            }
        } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::LessThan as u8 || rv2.c == tt::TokenType::LessThanEqual as u8 || rv2.c == tt::TokenType::GreaterThan as u8 || rv2.c == tt::TokenType::GreaterThanEqual as u8) {
            // a pure comparison
        } else if k2 == ir::RV_INTRINSIC && (rv2.c == ir::IN_BOUNDS_PROVEN || rv2.c == ir::IN_BOUNDS_GROUP_PROVEN || rv2.c == ir::IN_GROUP_FITS) {
            // cannot panic
        } else if k2 != ir::RV_ADDR && k2 != ir::RV_LEN && k2 != ir::RV_DISCRIMINANT {
            return false; // anything else may write memory, allocate, or panic
        }
        // a reassigned local no longer names its old value anywhere below
        self.cwritten.set(p2.base as usize, self.cstamp);
        for q in 0..self.la_dest.len() {
            if self.la_dest[q] == p2.base {
                self.la_dest.set(q, ir::IR_NONE);
            }
        }
        for q in 0..self.ll_dest.len() {
            if self.ll_dest[q] == p2.base {
                self.ll_dest.set(q, ir::IR_NONE);
            }
        }
        for q in 0..self.rf_dest.len() {
            if self.rf_dest[q] == p2.base {
                self.rf_dest.set(q, ir::IR_NONE);
            }
        }
        if bind_aff && self.la_dest.len() < 16 {
            self.la_dest.push(p2.base);
            self.la_off.push(bind_off);
        }
        if bind_pl != ir::IR_NONE && self.ll_dest.len() < 16 {
            self.ll_dest.push(p2.base);
            self.ll_pl.push(bind_pl);
        }
        if bind_rf != ir::IR_NONE && self.rf_dest.len() < 16 {
            self.rf_dest.push(p2.base);
            self.rf_pl.push(bind_rf);
        }
        return true;
    }

    // The place window table `dest`/`pl` binds local `x` to, else IR_NONE.
    const fn window_copy(self: &Self, dest: &Vector<u32>, pl: &Vector<u32>, x: u32) u32 {
        let mut q = dest.len();
        while q > 0 {
            q -= 1;
            if dest[q] == x {
                return pl[q];
            }
        }
        return ir::IR_NONE;
    }

    // Read place `pl` written from its root: when it first derefs a reference bound to `&q` (in the
    // window, else by the walk and not reassigned in the window), `q` with `skip` 1; else IR_NONE.
    const fn read_root(self: &Self, b: &ir::CoreBody, pl: u32, skip: &mut u32) u32 {
        *skip = 0;
        let p = b.place(pl);
        if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
            return ir::IR_NONE;
        }
        *skip = 1;
        let q = self.window_copy(&self.rf_dest, &self.rf_pl, p.base);
        if q != ir::IR_NONE {
            return q;
        }
        let rl = self.fx.copy_root(p.base);
        let rb = *self.fx.refof.at(rl as usize);
        if self.cwritten[p.base as usize] != self.cstamp && self.cwritten[rl as usize] != self.cstamp && rb.ok && rb.my_v == self.fx.ver(
            rl,
        ) && (rb.pl & fx::SYNTH_PL) == 0 {
            return rb.pl;
        }
        *skip = 0;
        return ir::IR_NONE;
    }

    // Projection `i` of read place `pl` written from its root `root` (IR_NONE: `pl` itself) past `skip`.
    const fn read_proj(self: &Self, b: &ir::CoreBody, root: u32, pl: u32, skip: u32, i: u32) ir::Projection {
        let n0 = if root == ir::IR_NONE {
            0u32
        } else {
            b.place(root).proj_len
        };
        if i < n0 {
            return b.proj(b.place(root).proj_start + i);
        }
        return b.proj(b.place(pl).proj_start + skip + i - n0);
    }

    // The projection count of root `r` (IR_NONE: none).
    const fn root_len(self: &Self, b: &ir::CoreBody, r: u32) u32 {
        if r == ir::IR_NONE {
            return 0;
        }
        return b.place(r).proj_len;
    }

    /// Do read places `p1` and `p2` name one place once each is written from its root: one base local
    /// and equal projections (no dynamic index)?
    const fn same_read(self: &Self, b: &ir::CoreBody, p1: u32, p2: u32) bool {
        let mut s1: u32 = 0;
        let mut s2: u32 = 0;
        let r1 = self.read_root(b, p1, &mut s1);
        let r2 = self.read_root(b, p2, &mut s2);
        let base1 = b.place(pick(r1 == ir::IR_NONE, p1, r1)).base;
        let base2 = b.place(pick(r2 == ir::IR_NONE, p2, r2)).base;
        let n1 = self.root_len(b, r1) + b.place(p1).proj_len - s1;
        let n2 = self.root_len(b, r2) + b.place(p2).proj_len - s2;
        if base1 != base2 || n1 != n2 {
            return false;
        }
        for i in 0..n1 {
            let x = self.read_proj(b, r1, p1, s1, i);
            let y = self.read_proj(b, r2, p2, s2, i);
            if x.kind != y.kind || x.kind == ir::PJ_INDEX_OP || x.data != y.data || x.sub != y.sub {
                return false;
            }
        }
        return true;
    }

    // The base locals read place `pl` depends on: its own base, and its root's (`read_root`).
    const fn read_bases(self: &Self, b: &ir::CoreBody, pl: u32, pr: &mut [u32; 3]) {
        let mut sk: u32 = 0;
        let r = self.read_root(b, pl, &mut sk);
        pr[0] = b.place(pl).base;
        pr[1] = if r == ir::IR_NONE {
            ir::IR_NONE
        } else {
            b.place(r).base
        };
    }

    // The place length operand `lop` reads in place, through an in-window copy (`widen_step`), else
    // IR_NONE.
    const fn window_read(self: &Self, b: &ir::CoreBody, lop: u32) u32 {
        let r = self.in_place_read(b, lop);
        if r != ir::IR_NONE {
            return r;
        }
        let o = b.operand(lop);
        if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        let x = self.fx.whole_local(b, o.data);
        if x == ir::IR_NONE {
            return ir::IR_NONE;
        }
        return self.window_copy(&self.ll_dest, &self.ll_pl, x);
    }

    // The place whole local `l` holds a read of, through the copies made of it in block `blk` and in
    // the blocks that reach it alone by a goto, when nothing after the read writes memory or a base
    // local the read depends on (`read_bases`); IR_NONE else.
    fn block_read(self: &Self, b: &ir::CoreBody, blk: u32, l: u32) u32 {
        let mut chain: [u32; 4] = [[0] = ir::IR_NONE]; // the blocks after `cur`, up to `blk`
        let mut nc: usize = 0;
        let mut cur = blk;
        let mut x = l;
        for _h in 0..8 {
            let sid = self.def_in(b, cur, x);
            if sid == ir::IR_NONE {
                // the read is in the one block that reaches `cur`, by a goto
                if nc == 4 || self.fx.npred[cur as usize] != 1 {
                    return ir::IR_NONE;
                }
                let pb = self.fx.plist[self.fx.pstart[cur as usize] as usize];
                let pt = b.block(pb).term;
                if pt.kind != ir::TM_GOTO || pt.t0 != cur {
                    return ir::IR_NONE;
                }
                chain[nc] = cur;
                nc += 1;
                cur = pb;
                continue;
            }
            let rv = b.rvalue(b.stmt(sid).rvalue);
            if rv.kind != ir::RV_USE {
                return ir::IR_NONE;
            }
            let pl = self.in_place_read(b, rv.a);
            if pl == ir::IR_NONE {
                let o = b.operand(rv.a);
                if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
                    return ir::IR_NONE;
                }
                x = self.fx.whole_local(b, o.data);
                if x == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                continue;
            }
            let mut pr: [u32; 3] = [[0] = ir::IR_NONE];
            self.read_bases(b, pl, &mut pr);
            let bb = b.block(cur);
            if !self.no_write_since(b, sid + 1, bb.stmt_start + bb.stmt_len, &pr) {
                return ir::IR_NONE;
            }
            for c in 0..nc {
                let cb = b.block(chain[c]);
                if !self.no_write_since(b, cb.stmt_start, cb.stmt_start + cb.stmt_len, &pr) {
                    return ir::IR_NONE;
                }
            }
            return pl;
        }
        return ir::IR_NONE;
    }

    // Do statements `lo..hi` write no memory and none of the locals `pr`?
    const fn no_write_since(self: &Self, b: &ir::CoreBody, lo: u32, hi: u32, pr: &[u32; 3]) bool {
        for k in lo..hi {
            let s = b.stmt(k);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            let wp = b.place(s.place);
            if wp.proj_len != 0 || wp.base == pr[0] || wp.base == pr[1] {
                return false;
            }
        }
        return true;
    }

    /// Guard widening. Block `blk` ends in a panic guard on local `cl` (comparison `cb`, unproven)
    /// whose survivor needs `index < len`. Lookahead along the survivor for later guards
    /// `root + k < len` over the same root and the same length that panic alike, separated only by
    /// statements `widen_step` accepts. On a hit the guard's comparison becomes
    /// `IN_GROUP_FITS(index, len, width)` over the widest offset and keeps its panic: a member that
    /// would fail panics with the same panic, only before pure statements. The true edge then
    /// proves every member, which folds. Returns the number of members.
    /// Its steps are proved by the lemmas at the end of the file: `bc_group_fits`.
    fn try_widen(self: &mut Self, b: &mut ir::CoreBody, blk: u32, cl: u32, cb: &CmpBind) u32 {
        let sid = self.def_in(b, blk, cl);
        if sid == ir::IR_NONE || self.local_reads(b, cl) != 1 {
            return 0; // the branch must be the comparison's only reader
        }
        let mut iop = ir::IR_NONE;
        let mut lop = ir::IR_NONE;
        let mut surv = ir::IR_NONE;
        let mut doom = ir::IR_NONE;
        let mut len_b = false;
        if !self.guard_shape(b, blk, sid, &mut iop, &mut lop, &mut surv, &mut doom, &mut len_b) {
            return 0;
        }
        let ik = pick(len_b, cb.a, cb.b);
        let lk = pick(len_b, cb.b, cb.a);
        // a fresh window: no table of an earlier one (of this body or another) may answer for this one
        self.cstamp += 1;
        self.la_dest.clear();
        self.la_off.clear();
        self.ll_dest.clear();
        self.ll_pl.clear();
        self.rf_dest.clear();
        self.rf_pl.clear();
        // the length read in place, directly or by a copy this block made
        let mut lread = self.in_place_read(b, lop);
        let lo = b.operand(lop);
        if lread == ir::IR_NONE && (lo.kind == ir::OP_COPY || lo.kind == ir::OP_MOVE) && self.fx.whole_local(b, lo.data) != ir::IR_NONE {
            lread = self.block_read(b, blk, self.fx.whole_local(b, lo.data));
        }
        if !ik.is_local || !lk.is_const && !lk.is_local && lread == ir::IR_NONE {
            return 0;
        }
        let lb = pick(len_b, cb.b_lp, cb.a_lp);
        // the window keeps every local the length read depends on
        let mut pr: [u32; 3] = [[0] = ir::IR_NONE];
        if lread != ir::IR_NONE {
            self.read_bases(b, lread, &mut pr);
        }
        if lb.ok {
            pr[2] = self.lp_base(b, &lb);
        }
        let mut maxoff = ik.off;
        let mut members: u32 = 0;
        let mut cur = surv;
        self.wsized = false;
        let mut nst: u32 = 0;
        for _h in 0..16 {
            if cur == blk || self.fx.npred[cur as usize] != 1 {
                break;
            }
            let bb = b.block(cur);
            let mut clean = true;
            for si in 0..bb.stmt_len {
                nst += 1;
                let s2 = b.stmt(bb.stmt_start + si);
                if nst > 64 || !self.widen_step(b, &s2, &ik, &lk, &pr) {
                    clean = false;
                    break;
                }
            }
            if !clean {
                break;
            }
            let t2 = bb.term;
            if t2.kind == ir::TM_GOTO {
                cur = t2.t0;
                continue;
            }
            if t2.kind != ir::TM_SWITCH || t2.sw_len != 1 || t2.a == ir::IR_NONE || b.switch_pair(t2.sw_start as usize) >> 32 != 1 {
                break;
            }
            let o2 = b.operand(t2.a);
            if o2.kind != ir::OP_COPY && o2.kind != ir::OP_MOVE {
                break;
            }
            let c2 = self.fx.whole_local(b, o2.data);
            let sid2 = if c2 == ir::IR_NONE {
                ir::IR_NONE
            } else {
                self.def_in(b, cur, c2)
            };
            let mut iop2 = ir::IR_NONE;
            let mut lop2 = ir::IR_NONE;
            let mut surv2 = ir::IR_NONE;
            let mut doom2 = ir::IR_NONE;
            let mut len_b2 = false;
            if sid2 == ir::IR_NONE || !self.guard_shape(
                b,
                cur,
                sid2,
                &mut iop2,
                &mut lop2,
                &mut surv2,
                &mut doom2,
                &mut len_b2,
            ) || !self.same_panic(b, doom, doom2) {
                break;
            }
            // the member's index: an affine offset of the root
            let mut off2: i64 = 0;
            let o3 = b.operand(iop2);
            let mut x = ir::IR_NONE;
            if o3.kind == ir::OP_COPY || o3.kind == ir::OP_MOVE {
                x = self.fx.whole_local(b, o3.data);
            }
            if !self.root_off(b, x, iop2, &ik, &mut off2) || off2 < ik.off || !self.reach_ok(off2 - ik.off) {
                break;
            }
            // its length: the same value, or the same place read again (the window wrote no memory
            // and kept the place's base)
            let k3 = self.vkey_c(b, lop2);
            let lread2 = self.window_read(b, lop2);
            let same_len = lk.is_const && k3.is_const && k3.c == lk.c || lk.is_local && k3.is_local && k3.l == lk.l && k3.v == lk.v && k3.off == lk.off || lread != ir::IR_NONE && lread2 != ir::IR_NONE && self.same_read(
                b,
                lread,
                lread2,
            );
            if !same_len {
                break;
            }
            if off2 > maxoff {
                maxoff = off2;
            }
            members += 1;
            cur = surv2;
        }
        if members == 0 || maxoff <= ik.off {
            return 0;
        }
        // the comparison becomes IN_GROUP_FITS(index, len, width); true is the survivor
        let w = maxoff - ik.off + 1;
        let start = push_group_ops(b, iop, lop, w, Ast::builtin(BuiltinType::BT_USIZE));
        let rid = b.stmt(sid).rvalue as usize;
        let tgt = b.rvalue(rid as u32).target;
        b.set_rv(rid as u32, ir::rv(ir::RV_INTRINSIC, start, 3, ir::IN_GROUP_FITS, tgt));
        let mut t = b.block(blk).term;
        t.t0 = doom;
        b.set_switch_pair(t.sw_start as usize, 1u64 << 32 | surv as u64);
        b.set_term(blk, t);
        self.cmpof.set(
            cl as usize,
            CmpBind {
                a: ik,
                b: lk,
                a_lp: lenbind_none(),
                b_lp: lb,
                le: false,
                my_v: cb.my_v,
                ok: true,
                w: w,
                ao: ir::IR_NONE,
                bo: ir::IR_NONE,
            },
        );
        return members;
    }
    /// DropCtx emits.
    /// At join `j` of two forward edges from the branch of its immediate dominator `d` on `a < b`
    /// (or `a <= b`): a local each side copies, `a` on the true side and `b` on the false one, is
    /// their minimum (`l <= a`, `l <= b`); swapped, their maximum.
    fn phi_facts(self: &mut Self, b: &ir::CoreBody, j: u32, d: u32) {
        let t = b.block(d).term;
        let tt9 = bool_target(b, &t, true);
        let ft9 = bool_target(b, &t, false);
        if self.fx.fwd[j as usize] != 2 || self.fx.npred[j as usize] != 2 || tt9 == ir::IR_NONE || ft9 == ir::IR_NONE {
            return;
        }
        let ck = self.vkey(b, t.a);
        if !ck.is_local || ck.off != 0 {
            return;
        }
        let cb = *self.cmpof.at(ck.l as usize);
        if !cb.ok || cb.my_v != ck.v || cb.w != 0 || !cb.a.is_local || !cb.b.is_local {
            return;
        }
        // each predecessor's chain of one-predecessor blocks back to its side's first block
        let p0 = self.fx.plist[self.fx.pstart[j as usize] as usize];
        let p1 = self.fx.plist[self.fx.pstart[j as usize] as usize + 1];
        let pt = pick(self.side_of(p0, tt9), p0, p1);
        let pf = pick(pt == p0, p1, p0);
        if !self.side_of(pt, tt9) || !self.side_of(pf, ft9) {
            return;
        }
        // the locals the true side's chain writes, from its last block back
        let mut x = pt;
        for _g in 0..SIDE_MAX {
            let bt = b.block(x);
            for si in 0..bt.stmt_len {
                let s9 = b.stmt(bt.stmt_start + si);
                if s9.kind == ir::ST_ASSIGN {
                    self.phi_local(&cb, pt, pf, self.fx.whole_local(b, s9.place));
                }
            }
            if x == tt9 {
                break;
            }
            x = self.fx.plist[self.fx.pstart[x as usize] as usize];
        }
    }

    /// The minimum (maximum) rule of `phi_facts` for local `l`, written on the sides ending in `pt`
    /// (true) and `pf` (false) of comparison `cb`.
    fn phi_local(self: &mut Self, cb: &CmpBind, pt: u32, pf: u32, l: u32) {
        if l == ir::IR_NONE {
            return;
        }
        // the last copy into `l` on each side
        let kt = self.side_copy(pt, l);
        let kf = self.side_copy(pf, l);
        if !kt.is_local || !kf.is_local {
            return;
        }
        let lj = fx::VKey { is_const: false, c: 0, is_local: true, l: l, v: self.fx.ver(l), off: 0 };
        if same_key(&kt, &cb.a) && same_key(&kf, &cb.b) {
            self.stmt_fact(1, &lj, &cb.a, &cb.a_lp);
            self.stmt_fact(1, &lj, &cb.b, &cb.b_lp);
        } else if same_key(&kt, &cb.b) && same_key(&kf, &cb.a) {
            let nlp = lenbind_none();
            self.stmt_fact(1, &cb.a, &lj, &nlp);
            self.stmt_fact(1, &cb.b, &lj, &nlp);
        }
    }

    /// `x + y` (operands `xo`, `yo`, either order) bounded by either:
    /// 1. `x < d` / `x <= d` (`x < d + 1`) where `d = a - y` (`diffof`) is exact (overflow traps, or
    ///    `y <= a`), giving `x + y < a` (`strict = true`) or `x + y <= a` (`strict = false`); or
    /// 2. unsigned `x <= m` (`m = const_hi <= 63`) and `y + k <= a` (`k > m`) or `y + k < a`
    ///    (`k >= m`) where `y + k` does not wrap (`sum_ok`), giving `x + y < a` (`strict = true`),
    ///    or `y + m <= a` giving `x + y <= a` (`strict = false`).
    /// Its steps are proved by `bc_window`, `bc_window_strict`, and `bc_window_off`.
    fn window_fact(self: &Self, b: &ir::CoreBody, xo: u32, yo: u32, strict: &mut bool, out_lp: &mut LenBind) fx::VKey {
        *strict = false;
        *out_lp = lenbind_none();
        let nf = self.facts.len();
        if nf == 0 {
            return fx::vkey_none();
        }
        let mut best_a = fx::vkey_none();
        let mut best_lp = lenbind_none();
        for side in 0..2u32 {
            let xk = self.vkey(
                b,
                if side == 0 {
                    xo
                } else {
                    yo
                },
            );
            let yk = self.vkey(
                b,
                if side == 0 {
                    yo
                } else {
                    xo
                },
            );
            if !xk.is_local || !yk.is_local || xk.off != 0 {
                continue;
            }
            let yb = if yk.off == 0 {
                *self.diffof.at(yk.l as usize)
            } else {
                DiffBind { a: fx::vkey_none(), b: fx::vkey_none(), my_v: 0, ok: false }
            };
            let yb_ok = yb.ok && yb.my_v == yk.v && yb.b.is_local && yb.b.off == 0;
            let mut has_yoff = false;
            for i in 0..nf {
                let f = *self.facts.at(i);
                if !f.iconst && f.il == yk.l && f.iv == yk.v && f.ioff > 0 && f.ioff <= 64 && f.ln_off == 0 && (f.ln_ok || f.lp_ok) {
                    has_yoff = true;
                }
                if f.iconst || f.il != xk.l || f.iv != xk.v || f.ioff != 0 || !f.ln_ok {
                    continue;
                }
                let is_strict = f.kind == 0 && f.ln_off == 0;
                if !is_strict && !(f.kind == 1 && f.ln_off == 0 || f.kind == 0 && f.ln_off == 1) {
                    continue;
                }
                let db = *self.diffof.at(f.ln_l as usize);
                if db.ok && db.my_v == f.ln_v && same_key(&db.b, &yk) {
                    let alp = if db.a.off == 0 && self.fx.ver(db.a.l) == db.a.v {
                        self.len_place_of(db.a.l)
                    } else {
                        lenbind_none()
                    };
                    if self.traps || self.fold_proved(b, &db.b, &db.a, &alp, true) {
                        if is_strict {
                            *strict = true;
                            *out_lp = alp;
                            return db.a;
                        }
                        if !best_a.is_local && !best_lp.ok {
                            best_a = db.a;
                            best_lp = alp;
                        }
                    }
                }
                if yb_ok && yb.b.l == f.ln_l && yb.b.v == f.ln_v {
                    let alp = if yb.a.off == 0 && self.fx.ver(yb.a.l) == yb.a.v {
                        self.len_place_of(yb.a.l)
                    } else {
                        lenbind_none()
                    };
                    if self.traps || self.fold_proved(b, &yb.b, &yb.a, &alp, true) {
                        if is_strict {
                            *strict = true;
                            *out_lp = alp;
                            return yb.a;
                        }
                        if !best_a.is_local && !best_lp.ok {
                            best_a = yb.a;
                            best_lp = alp;
                        }
                    }
                }
            }
            if has_yoff && yk.off == 0 && self.uns_ty(b, b.local(xk.l).ty) && self.uns_ty(b, b.local(yk.l).ty) {
                let m = self.const_hi(b, xk.l, xk.v, 0, 1);
                if m >= 0 && m <= 63 {
                    for i in 0..nf {
                        let f = *self.facts.at(i);
                        if f.iconst || f.il != yk.l || f.iv != yk.v || f.ioff <= 0 || f.ioff > 64 || f.ln_off != 0 || !f.ln_ok && !f.lp_ok {
                            continue;
                        }
                        let is_strict = f.kind == 1 && f.ioff > m || f.kind == 0 && f.ioff >= m;
                        if !is_strict && !(f.kind == 1 && f.ioff == m) {
                            continue;
                        }
                        if !self.sum_ok(b, yk.l, yk.v, f.ioff) {
                            continue;
                        }
                        let lp = if f.lp_ok {
                            fact_lp(&f)
                        } else if f.ln_ok && self.fx.ver(f.ln_l) == f.ln_v {
                            self.len_place_of(f.ln_l)
                        } else {
                            lenbind_none()
                        };
                        let ka = if f.ln_ok {
                            fx::VKey { is_const: false, c: 0, is_local: true, l: f.ln_l, v: f.ln_v, off: 0 }
                        } else {
                            fx::vkey_none()
                        };
                        if is_strict {
                            *strict = true;
                            *out_lp = lp;
                            return ka;
                        }
                        if !best_a.is_local && !best_lp.ok {
                            best_a = ka;
                            best_lp = lp;
                        }
                    }
                }
            }
        }
        *out_lp = best_lp;
        return best_a;
    }

    /// Is `rv` (a binary operation) the midpoint `m = lo + (x - lo) / c` (`c >= 2`, or `>> c` with
    /// `c >= 1`) or `m = (lo + x) / c` (or `>> c`; `sym`: `lo` and `x` may swap) of unsigned `lo`
    /// and `x`, its parts defined once in statements `s0 ..` of its block before its own `sid`, with
    /// no write of `lo` or `x` from the first part on? Where `lo <= x` holds, `m <= x`, and where
    /// `lo < x`, `m < x` (a wrapped sum is below `x` too).
    /// Its steps are proved by the lemmas at the end of the file: `bc_mid_div`, `bc_mid_shr`, `bc_mid_sum`.
    fn mid_shape(
        self: &Self,
        b: &ir::CoreBody,
        s0: u32,
        sid: u32,
        rv: &ir::Rvalue,
        lo: &mut u32,
        x: &mut u32,
        sym: &mut bool,
    ) bool {
        if rv.kind != ir::RV_BINARY || !self.uns_ty(b, rv.target) {
            return false;
        }
        let mut first = ir::IR_NONE;
        if fx::norm_op(rv.c) == tt::TokenType::Plus as u8 {
            for side in 0..2u32 {
                let a = self.op_local(
                    b,
                    if side == 0 {
                        rv.a
                    } else {
                        rv.b
                    },
                );
                let qs = self.part_def(
                    b,
                    self.op_local(
                        b,
                        if side == 0 {
                            rv.b
                        } else {
                            rv.a
                        },
                    ),
                    s0,
                    sid,
                );
                if a == ir::IR_NONE || qs == ir::IR_NONE {
                    continue;
                }
                let qrv = b.rvalue(b.stmt(qs).rvalue);
                let ds = if self.halves(b, &qrv) {
                    self.part_def(b, self.op_local(b, qrv.a), s0, qs)
                } else {
                    ir::IR_NONE
                };
                if ds == ir::IR_NONE {
                    continue;
                }
                let drv = b.rvalue(b.stmt(ds).rvalue);
                if drv.kind == ir::RV_BINARY && fx::norm_op(drv.c) == tt::TokenType::Minus as u8 && self.op_local(
                    b,
                    drv.b,
                ) == a {
                    *lo = a;
                    *x = self.op_local(b, drv.a);
                    *sym = false;
                    first = ds;
                    break;
                }
            }
        } else if self.halves(b, rv) {
            let ss = self.part_def(b, self.op_local(b, rv.a), s0, sid);
            if ss != ir::IR_NONE {
                let srv = b.rvalue(b.stmt(ss).rvalue);
                if srv.kind == ir::RV_BINARY && fx::norm_op(srv.c) == tt::TokenType::Plus as u8 {
                    *lo = self.op_local(b, srv.a);
                    *x = self.op_local(b, srv.b);
                    *sym = true;
                    first = ss;
                }
            }
        }
        if first == ir::IR_NONE || *lo == ir::IR_NONE || *x == ir::IR_NONE || *lo == *x || self.fx.exposed[(*lo) as usize] || self.fx.exposed[(*x) as usize] || !self.uns_ty(
            b,
            b.local(*lo).ty,
        ) || !self.uns_ty(b, b.local(*x).ty) {
            return false;
        }
        for k in first..sid {
            let s9 = b.stmt(k);
            let w = if s9.kind == ir::ST_ASSIGN {
                b.place(s9.place).base
            } else {
                s9.a
            };
            if w == *lo || w == *x {
                return false;
            }
        }
        return true;
    }

    /// Does binary `rv` divide by a constant of 2 or more, or shift right by 1 or more?
    const fn halves(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        if rv.kind != ir::RV_BINARY {
            return false;
        }
        let op = fx::norm_op(rv.c);
        let c = b.operand(rv.b);
        if c.kind != ir::OP_CONST || b.constant(c.data).kind != ir::CK_INT {
            return false;
        }
        let v = b.constant(c.data).val;
        return op == tt::TokenType::Slash as u8 && v >= 2 || op == tt::TokenType::RightShift as u8 && v >= 1 && v < 64;
    }

    /// The one definition of local `l` when it is a statement in `s0 .. before`, else IR_NONE.
    const fn part_def(self: &Self, b: &ir::CoreBody, l: u32, s0: u32, before: u32) u32 {
        if l == ir::IR_NONE || l as usize >= self.fx.def1.len() {
            return ir::IR_NONE;
        }
        let d = self.fx.def1[l as usize];
        if d == ir::IR_NONE || d < s0 || d >= before || b.stmt(d).kind != ir::ST_ASSIGN {
            return ir::IR_NONE;
        }
        return d;
    }

    /// A local `x` the loop writes once, `x = m`, with `m` a midpoint of `x` and `lo` (`mid_shape`) in
    /// a block `M` outside nested loops that the staying edge `stay` of exit test `e` (`x rel lo`, `rel`
    /// `>` or `>=`, compared in `e`) dominates, and whose write of `x` and every write of `lo` come
    /// after it (in blocks `M` strictly dominates): each iteration's `M` reads the `x` and `lo` its test
    /// read, so `m <= x`, and `x` stays at most its entry value (a counter stepping down).
    fn mid_try(self: &mut Self, b: &ir::CoreBody, e: u32, stay: u32, rel: u8, cs: u32, io: u32, yo: u32) {
        let x = self.op_local(b, io);
        let lo = self.op_local(b, yo);
        let st = self.iv_stamp;
        if x == ir::IR_NONE || lo == ir::IR_NONE || self.ivs.len() >= IV_MAX || self.ivw_s[x as usize] != st || self.ivw_n[x as usize] != 1 || rel != tt::TokenType::GreaterThan as u8 && rel != tt::TokenType::GreaterThanEqual as u8 {
            return;
        }
        let eb = b.block(e);
        if cs < eb.stmt_start || cs >= eb.stmt_start + eb.stmt_len {
            return;
        }
        let ws = self.ivw_i[x as usize];
        let wb = self.ivw_b[x as usize];
        let wrv = b.rvalue(b.stmt(ws).rvalue);
        let m = if wrv.kind == ir::RV_USE {
            self.op_local(b, wrv.a)
        } else {
            ir::IR_NONE
        };
        if m == ir::IR_NONE || m as usize >= self.fx.def1.len() || self.fx.def1[m as usize] == ir::IR_NONE {
            return;
        }
        let ms = self.fx.def1[m as usize];
        let mut mb = ir::IR_NONE;
        for q in 0..self.fx.lblocks.len() {
            let y = self.fx.lblocks[q];
            let yb = b.block(y);
            if ms >= yb.stmt_start && ms < yb.stmt_start + yb.stmt_len {
                mb = y;
                break;
            }
        }
        if mb == ir::IR_NONE || self.ivin[mb as usize] == st || self.ivin[wb as usize] == st || !self.fx.dominates(
            stay,
            mb,
        ) || !(mb != wb && self.fx.dominates(mb, wb) || mb == wb && ms < ws) {
            return;
        }
        if self.ivw_s[lo as usize] == st && (self.ivw_n[lo as usize] != 1 || self.ivw_b[lo as usize] == mb || !self.fx.dominates(
            mb,
            self.ivw_b[lo as usize],
        )) {
            return;
        }
        let mut l2 = ir::IR_NONE;
        let mut x2 = ir::IR_NONE;
        let mut sym = false;
        let mrv = b.rvalue(b.stmt(ms).rvalue);
        if !self.mid_shape(b, b.block(mb).stmt_start, ms, &mrv, &mut l2, &mut x2, &mut sym) || !(l2 == lo && x2 == x || sym && l2 == x && x2 == lo) {
            return;
        }
        let ek = self.vkey(b, io); // the value on entry (not yet bumped)
        self.ivs.push(
            IvCand {
                yk: fx::vkey_none(),
                ek: ek,
                ylp: lenbind_none(),
                yop: ir::IR_NONE,
                l: x,
                step: -1,
                after: false,
                up: false,
            },
        );
    }

    /// Is block `p` side target `s` or reached from it through blocks of one predecessor (at most
    /// SIDE_MAX)?
    const fn side_of(self: &Self, p: u32, s: u32) bool {
        let mut x = p;
        for _g in 0..SIDE_MAX {
            if x == s {
                return true;
            }
            if self.fx.npred[x as usize] != 1 {
                return false;
            }
            x = self.fx.plist[self.fx.pstart[x as usize] as usize];
        }
        return x == s;
    }

    /// The source key of the last copy into local `l` the walk recorded in a block of the chain of
    /// one-predecessor blocks ending in `p` (at most SIDE_MAX blocks back), or none.
    const fn side_copy(self: &Self, p: u32, l: u32) fx::VKey {
        let mut x = p;
        for _g in 0..SIDE_MAX {
            if self.cp1b[l as usize] == x {
                return self.cp1[l as usize];
            }
            if self.cp2b[l as usize] == x {
                return self.cp2[l as usize];
            }
            if self.fx.npred[x as usize] != 1 {
                break;
            }
            x = self.fx.plist[self.fx.pstart[x as usize] as usize];
        }
        return fx::vkey_none();
    }

    /// Find the counters of the loop at header `h` (its blocks in `fx.lblocks`, versions not yet
    /// bumped) into `ivs`: an unsigned local whose one write in the loop is `l = l + 1` (or `l - 1`),
    /// outside every nested loop, and an exit test outside them that compares it with a constant or
    /// a value the loop does not write, whose staying edge, of one predecessor, keeps it below
    /// (`stay_rel`: `<` or `!=` for a step up, `>` or `!= 0` for a step down). Before the step, the
    /// staying edge dominates the step and the step every back edge; after it (a step up), the step
    /// dominates the test and the staying edge every back edge.
    /// Its steps are proved by the lemmas at the end of the file: `bc_iv_up`, `bc_iv_down`.
    fn iv_scan(self: &mut Self, b: &mut ir::CoreBody, h: u32) {
        self.ivs.clear();
        self.ivb.clear();
        self.ivm_list.clear();
        let nlb = self.fx.lblocks.len();
        if self.no_iv || nlb > IV_BLOCKS_MAX {
            return;
        }
        self.fx.build_doms(b);
        if !self.fx.dom_ok {
            return;
        }
        self.iv_stamp += 1;
        let st = self.iv_stamp;
        // the loop's whole-local writes; a call's destination counts as two
        for q in 0..nlb {
            let x = self.fx.lblocks[q];
            let bb = b.block(x);
            for si in 0..bb.stmt_len {
                let s9 = b.stmt(bb.stmt_start + si);
                if s9.kind == ir::ST_ASSIGN {
                    self.iv_write(b, s9.place, 1, x, bb.stmt_start + si);
                    self.iv_bound_write(b, s9.place, s9.rvalue);
                }
            }
            if bb.term.kind == ir::TM_CALL {
                for k in 0..bb.term.dests_len {
                    self.iv_write(b, b.dest_arg((bb.term.dests_start + k) as usize), 2, x, 0);
                }
            }
        }
        // the blocks of nested loops: back from each inner back edge's source to its header
        for k in 0..self.fx.backs.len() {
            let e9 = self.fx.backs[k];
            let g = (e9 & 0xFFFFFFFFu64) as u32;
            if g == h || self.fx.lmark[g as usize] != self.fx.lstamp {
                continue;
            }
            self.ivin.set(g as usize, st);
            self.fx.dstk.clear();
            self.fx.dstk.push((e9 >> 32) as u32);
            for _s in 0..nlb {
                if self.fx.dstk.len() == 0 {
                    break;
                }
                let x = self.fx.dstk.pop().unwrap();
                if self.ivin[x as usize] == st || self.fx.lmark[x as usize] != self.fx.lstamp {
                    continue;
                }
                self.ivin.set(x as usize, st);
                for pk in self.fx.pstart[x as usize]..self.fx.pstart[x as usize + 1] {
                    self.fx.dstk.push(self.fx.plist[pk as usize]);
                }
            }
        }
        // locals every write bounds by one value the loop leaves
        for i in 0..self.ivm_list.len() {
            let l = self.ivm_list[i];
            let nk = self.ivm_k[l as usize];
            if self.ivm_bad[l as usize] || self.ivm_n[l as usize] != self.ivw_n[l as usize] || self.fx.exposed[l as usize] || self.ivb.len() >= IV_MAX || self.ivw_s[nk.l as usize] == st || self.fx.exposed[nk.l as usize] {
                continue;
            }
            let ek = self.fx.local_key(l);
            let nlp = self.len_place_of(nk.l);
            let strict = self.ivm_strict[l as usize];
            if self.fold_proved(b, &ek, &nk, &nlp, !strict) {
                self.ivb.push(IvBound { nk: nk, l: l, strict: strict });
            }
        }
        for q in 0..nlb {
            let e = self.fx.lblocks[q];
            let t = b.block(e).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 || t.a == ir::IR_NONE || b.switch_pair(t.sw_start as usize) >> 32 != 1 || self.ivin[e as usize] == st {
                continue;
            }
            let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let in_t = self.fx.lmark[tt9 as usize] == self.fx.lstamp;
            if in_t == (self.fx.lmark[t.t0 as usize] == self.fx.lstamp) {
                continue; // no edge leaves the loop, or none stays
            }
            let stay = pick(in_t, tt9, t.t0);
            let c = self.op_local(b, t.a);
            if c == ir::IR_NONE || self.fx.npred[stay as usize] != 1 || c as usize >= self.fx.def1.len() || self.fx.def1[c as usize] == ir::IR_NONE {
                continue;
            }
            let rv = b.rvalue(b.stmt(self.fx.def1[c as usize]).rvalue);
            if rv.kind != ir::RV_BINARY || rv.c < tt::TokenType::EqualEqual as u8 || rv.c > tt::TokenType::GreaterThanEqual as u8 {
                continue;
            }
            for side in 0..2u32 {
                let io = pick(side == 0, rv.a, rv.b);
                let yo = pick(side == 0, rv.b, rv.a);
                self.iv_try(b, h, e, stay, stay_rel(rv.c, side, in_t), io, yo);
                self.mid_try(b, e, stay, stay_rel(rv.c, side, in_t), self.fx.def1[c as usize], io, yo);
            }
        }
    }

    /// Record the bound a loop write `pl = rv` gives an unsigned local (`x % n`: below `n`, `x & m`:
    /// at most `m`, through one temporary): one value for every write, else none.
    /// Its steps are proved by the lemmas at the end of the file: `bc_iv_bound`.
    fn iv_bound_write(self: &mut Self, b: &ir::CoreBody, pl: u32, rvid: u32) {
        let d = self.fx.whole_local(b, pl);
        if d == ir::IR_NONE || !self.uns_ty(b, b.local(d).ty) {
            return;
        }
        let mut rv = b.rvalue(rvid);
        if rv.kind == ir::RV_USE {
            let t = self.op_local(b, rv.a);
            if t != ir::IR_NONE && t as usize < self.fx.def1.len() && self.fx.def1[t as usize] != ir::IR_NONE {
                rv = b.rvalue(b.stmt(self.fx.def1[t as usize]).rvalue);
            }
        }
        let op = fx::norm_op(rv.c);
        let strict = op == tt::TokenType::Percent as u8;
        let nk = if rv.kind == ir::RV_BINARY && (strict || op == tt::TokenType::Ampersand as u8) {
            self.vkey(b, rv.b)
        } else {
            fx::vkey_none()
        };
        let st = self.iv_stamp;
        if self.ivm_s[d as usize] != st {
            self.ivm_s.set(d as usize, st);
            self.ivm_k.set(d as usize, nk);
            self.ivm_n.set(d as usize, 0);
            self.ivm_strict.set(d as usize, strict);
            self.ivm_bad.set(d as usize, !nk.is_local);
            if self.ivm_list.len() < IV_BLOCKS_MAX {
                self.ivm_list.push(d);
            } else {
                self.ivm_bad.set(d as usize, true);
            }
        } else if !same_key(&self.ivm_k[d as usize], &nk) || self.ivm_strict[d as usize] != strict {
            self.ivm_bad.set(d as usize, true);
        }
        self.ivm_n.set(d as usize, self.ivm_n[d as usize] + 1);
    }

    /// Record a whole write of place `pl` (`n` writes) in the loop `iv_scan` reads.
    const fn iv_write(self: &mut Self, b: &ir::CoreBody, pl: u32, n: u32, blk: u32, sid: u32) {
        let d = self.fx.whole_local(b, pl);
        if d == ir::IR_NONE {
            return;
        }
        if self.ivw_s[d as usize] != self.iv_stamp {
            self.ivw_s.set(d as usize, self.iv_stamp);
            self.ivw_n.set(d as usize, 0);
        }
        self.ivw_n.set(d as usize, self.ivw_n[d as usize] + n);
        self.ivw_b.set(d as usize, blk);
        self.ivw_i.set(d as usize, sid);
    }

    /// A counter read by operand `io` of exit test `e` (staying edge `stay`, which keeps `io rel yo`).
    fn iv_try(self: &mut Self, b: &mut ir::CoreBody, h: u32, e: u32, stay: u32, rel: u8, io: u32, yo: u32) {
        let mut l = self.op_local(b, io);
        let st = self.iv_stamp;
        // `t = l + d` in the test's block, `t < y`: the test reads the counter at offset `d`
        let mut dd: i64 = 0;
        if l != ir::IR_NONE && l as usize < self.fx.def1.len() && self.fx.def1[l as usize] != ir::IR_NONE {
            // its block in the loop, outside nested loops, dominates the test: each iteration reads
            // the counter there before its one write, which the staying edge dominates
            let ts = self.fx.def1[l as usize];
            let mut tb = ir::IR_NONE;
            for q in 0..self.fx.lblocks.len() {
                let y = self.fx.lblocks[q];
                let yb = b.block(y);
                if ts >= yb.stmt_start && ts < yb.stmt_start + yb.stmt_len {
                    tb = y;
                    break;
                }
            }
            let trv = b.rvalue(b.stmt(ts).rvalue);
            if tb != ir::IR_NONE && self.ivin[tb as usize] != st && self.fx.dominates(tb, e) && trv.kind == ir::RV_BINARY && fx::norm_op(
                trv.c,
            ) == tt::TokenType::Plus as u8 {
                let x = self.op_local(b, trv.a);
                let dk = self.vkey(b, trv.b);
                if x != ir::IR_NONE && x != l && dk.is_const && dk.c >= 1 && dk.c <= 64 && self.ivw_s[x as usize] == st {
                    l = x;
                    dd = dk.c;
                }
            }
        }
        if l == ir::IR_NONE || self.ivs.len() >= IV_MAX || self.ivw_s[l as usize] != st || self.ivw_n[l as usize] != 1 || self.fx.exposed[l as usize] || !self.uns_ty(
            b,
            b.local(l).ty,
        ) {
            return;
        }
        let ib = self.ivw_b[l as usize];
        let mut srv = b.rvalue(b.stmt(self.ivw_i[l as usize]).rvalue);
        if srv.kind == ir::RV_USE {
            // `t = l + 1; l = t`: the step through a temporary written once
            let t = self.op_local(b, srv.a);
            if t != ir::IR_NONE && t as usize < self.fx.def1.len() && self.fx.def1[t as usize] != ir::IR_NONE {
                srv = b.rvalue(b.stmt(self.fx.def1[t as usize]).rvalue);
            }
        }
        if self.ivin[ib as usize] == st || srv.kind != ir::RV_BINARY || self.op_local(b, srv.a) != l {
            return;
        }
        let one = b.operand(srv.b);
        if one.kind != ir::OP_CONST || b.constant(one.data).kind != ir::CK_INT {
            return;
        }
        // a step of `k` (up, the test before it): `l + d < y` with `d >= k - 1`, or `l + d <= y` with
        // `d >= k`, leaves `l + k <= y`
        let k = b.constant(one.data).val;
        let wide = k != 1 || dd != 0;
        if wide && (k < 1 || k > 64 || srv.c != tt::TokenType::Plus as u8 && srv.c != tt::TokenType::PlusEqual as u8 || !(rel == tt::TokenType::LessThan as u8 && dd >= k - 1 || rel == tt::TokenType::LessThanEqual as u8 && dd >= k)) {
            return;
        }
        if !wide && k != 1 {
            return;
        }
        let step: i64 = if srv.c == tt::TokenType::Plus as u8 || srv.c == tt::TokenType::PlusEqual as u8 {
            1
        } else if srv.c == tt::TokenType::Minus as u8 || srv.c == tt::TokenType::MinusEqual as u8 {
            -1
        } else {
            0
        };
        // the bound: a constant, a local the loop does not write, or a place the loop reads into a
        // local each iteration (whether the loop leaves it, `iv_facts` checks)
        let mut yk = self.vkey(b, yo);
        let yl = self.op_local(b, yo);
        let mut ylp = lenbind_none();
        let mut yopid = ir::IR_NONE;
        if !yk.is_const && (yl == ir::IR_NONE || !yk.is_local || self.ivw_s[yl as usize] == st || self.fx.exposed[yl as usize]) {
            // through at most one more copy the loop makes
            let mut x = yl;
            let mut pop = ir::IR_NONE;
            for _g in 0..2 {
                if x == ir::IR_NONE || self.ivw_s[x as usize] != st || self.ivw_n[x as usize] != 1 || self.fx.exposed[x as usize] {
                    return;
                }
                let yrv = b.rvalue(b.stmt(self.ivw_i[x as usize]).rvalue);
                let yop = b.operand(yrv.a);
                if yrv.kind != ir::RV_USE || yop.kind != ir::OP_COPY && yop.kind != ir::OP_MOVE {
                    return;
                }
                if b.place(yop.data).proj_len != 0 {
                    pop = yrv.a;
                    break;
                }
                x = self.fx.whole_local(b, yop.data);
            }
            if pop == ir::IR_NONE {
                return;
            }
            ylp = self.oper_len_lp(b, pop);
            if !ylp.ok {
                return;
            }
            yopid = pop;
            yk = fx::vkey_none();
        }
        let before = self.fx.dominates(stay, ib) && self.dominates_latches(ib, h);
        let after = step == 1 && self.fx.dominates(ib, e) && self.dominates_latches(stay, h);
        let ne = rel == tt::TokenType::BangEqual as u8;
        let ok = if step == 1 {
            (before || after) && (rel == tt::TokenType::LessThan as u8 || ne && before || wide && before && rel == tt::TokenType::LessThanEqual as u8)
        } else if step == -1 {
            before && (rel == tt::TokenType::GreaterThan as u8 || ne && yk.is_const && yk.c == 0)
        } else {
            false
        };
        if !ok {
            return;
        }
        let ek = self.fx.local_key(l); // the counter's value on entry (not yet bumped)
        let mut up = false;
        if step == 1 {
            let nlp = lenbind_none();
            up = ek.is_const && yk.is_const && ek.c >= 0 && (ek.c < yk.c || !after && ek.c == yk.c) || ek.is_const && ek.c == 0 && !after || self.fold_proved(
                b,
                &ek,
                &yk,
                if ylp.ok {
                    &ylp
                } else {
                    &nlp
                },
                !after,
            );
        }
        if wide {
            // `l <= y` holds on entry and `l + d` does not wrap: overflow traps, or `y` is a constant,
            // or a length of elements of a nonzero size (at most isize::MAX, which `l` stays below)
            let ylp2 = if ylp.ok {
                ylp
            } else if yk.is_local && yk.off == 0 {
                self.len_place_of(yk.l)
            } else {
                lenbind_none()
            };
            if !before || !up || !(self.traps || yk.is_const && yk.c >= 0 && yk.c <= CMAX || ylp2.ok && self.sized_view(
                b,
                ylp2.pl,
            )) {
                return;
            }
        }
        self.ivs.push(
            IvCand { yk: yk, ek: ek, ylp: ylp, yop: yopid, l: l, step: step, after: after && !before, up: up },
        );
    }

    /// Does block `x` dominate every back edge's source into header `h`?
    const fn dominates_latches(self: &Self, x: u32, h: u32) bool {
        for k in 0..self.fx.backs.len() {
            let e9 = self.fx.backs[k];
            if (e9 & 0xFFFFFFFFu64) as u32 == h && !self.fx.dominates(x, (e9 >> 32) as u32) {
                return false;
            }
        }
        return true;
    }

    /// The facts each counter `iv_scan` found holds at its header, over its fresh version: a step up
    /// keeps `entry <= l` and, where the entry meets it, `l <= y` (`l < y` with the test after the
    /// step); a step down keeps `l <= entry`.
    fn iv_facts(self: &mut Self, b: &mut ir::CoreBody) {
        if self.fx.lkilled {
            return;
        }
        for i in 0..self.ivb.len() {
            let c = self.ivb[i];
            let lh = fx::VKey { is_const: false, c: 0, is_local: true, l: c.l, v: self.fx.ver(c.l), off: 0 };
            let nlp = self.len_place_of(c.nk.l);
            let kind: u8 = pick(c.strict, 0, 1);
            self.stmt_fact(kind, &lh, &c.nk, &nlp);
        }
        for i in 0..self.ivs.len() {
            let c = self.ivs[i];
            let lh = fx::VKey { is_const: false, c: 0, is_local: true, l: c.l, v: self.fx.ver(c.l), off: 0 };
            if c.step == 1 {
                if c.ek.is_local || c.ek.is_const && c.ek.c > 0 && c.ek.c <= CMAX {
                    self.push_fact(key_fact(1, &c.ek, &lh));
                }
                let kind: u8 = pick(c.after, 0, 1);
                if c.up && c.yk.is_local {
                    self.push_fact(key_fact(kind, &lh, &c.yk));
                } else if c.up && c.ylp.ok {
                    // a place the loop's bumps left as it was on entry
                    let now = self.oper_len_lp(b, c.yop);
                    if self.lp_same(b, &now, &c.ylp) {
                        let none = fx::vkey_none();
                        let mut f = key_fact(kind, &lh, &none);
                        f.lp_ok = true;
                        f.lp = now.pl;
                        f.lp_hg = now.hg;
                        f.lp_bg = now.bg;
                        f.lp_pg = now.pg;
                        f.lp_fg = now.fg;
                        f.lp_xv = now.xv;
                        self.push_fact(f);
                    }
                }
            } else if c.ek.is_local {
                // `l <= n`, and by the place `n` read when it holds a length
                let mut f = key_fact(1, &lh, &c.ek);
                let lp = if c.ek.off == 0 && self.fx.ver(c.ek.l) == c.ek.v {
                    self.len_place_of(c.ek.l)
                } else {
                    lenbind_none()
                };
                if lp.ok {
                    f.lp_ok = true;
                    f.lp = lp.pl;
                    f.lp_hg = lp.hg;
                    f.lp_bg = lp.bg;
                    f.lp_pg = lp.pg;
                    f.lp_fg = lp.fg;
                    f.lp_xv = lp.xv;
                }
                self.push_fact(f);
            } else if c.ek.is_const && c.ek.c >= 0 && c.ek.c <= CMAX {
                self.push_fact(key_fact(1, &lh, &c.ek));
            }
        }
    }

    /// Push the facts an edge on which condition operand `opid` has value `val` gives, from
    /// `in_facts[st0]` on: an order (`a < b`, `a <= b`) or its negation, an equality as two `<=`
    /// facts, a disequality as a strict bound (`0 < x` for an unsigned `x != 0`, `a < b` where
    /// `a <= b` holds), and `!c` as `c` with the other value.
    /// Its steps are proved by the lemmas at the end of the file: `bc_cond`.
    fn cond_facts(self: &mut Self, b: &ir::CoreBody, opid: u32, val: bool, st0: usize, depth: u32) {
        let ck = self.vkey(b, opid);
        self.cond_key_facts(b, &ck, val, st0, depth);
    }

    /// `cond_facts` for the condition's value key `ck`.
    /// Its steps are proved by the lemmas at the end of the file: `bc_rem_align`.
    fn cond_key_facts(self: &mut Self, b: &ir::CoreBody, ck: &fx::VKey, val: bool, st0: usize, depth: u32) {
        if !ck.is_local || ck.off != 0 {
            return;
        }
        let cb = *self.cmpof.at(ck.l as usize);
        if cb.ok && cb.my_v == ck.v {
            if !val {
                // `!(a < b)` is `b <= a`, `!(a <= b)` is `b < a`
                if cb.w == 0 && (cb.b.is_const || cb.b.is_local) && (cb.a.is_local && self.int_local(b, cb.a.l) || !cb.a.is_local && cb.a_lp.ok || cb.a.is_const) {
                    self.edge_fact(!cb.le, cb.b, cb.a, cb.a_lp, st0);
                } else if cb.w == 0 && !cb.b.is_const && !cb.b.is_local && cb.b_lp.ok && (cb.a.is_local || cb.a_lp.ok || cb.a.is_const) {
                    self.place_fact(!cb.le, &cb.b_lp, &cb.a, &cb.a_lp, st0);
                }
            } else if cb.w > 0 && cb.a.is_local && (cb.b.is_local || cb.b_lp.ok) {
                // a widened guard: every member offset is below the length
                for k in 0..cb.w {
                    let mut ak = cb.a;
                    ak.off = cb.a.off + k;
                    self.edge_fact(false, ak, cb.b, cb.b_lp, st0);
                }
            } else if cb.w == 0 && !cb.a.is_const && !cb.a.is_local && cb.a_lp.ok && (cb.b.is_local || cb.b_lp.ok || cb.b.is_const) {
                self.place_fact(cb.le, &cb.a_lp, &cb.b, &cb.b_lp, st0);
            } else if cb.w == 0 && (cb.a.is_const || cb.a.is_local) && (cb.b.is_local || cb.b_lp.ok || cb.b.is_const) {
                self.edge_fact(cb.le, cb.a, cb.b, cb.b_lp, st0); // the length place, captured at the comparison
                if cb.b.is_local && cb.b.off == 0 {
                    // `x < lim` with `lim = IN_CHUNK(i, e)`: also `x < e`
                    for ci in 0..self.chunks.len() {
                        let ch = self.chunks[ci];
                        if ch.l == cb.b.l && ch.my_v == cb.b.v && ch.e.is_local {
                            self.edge_fact(cb.le, cb.a, ch.e, ch.e_lp, st0);
                        }
                    }
                }
            }
            return;
        }
        let eb = *self.eqof.at(ck.l as usize);
        if eb.ok && eb.my_v == ck.v {
            if val != eb.ne {
                if (eb.a.is_const || eb.a.is_local) && (eb.b.is_local || eb.b_lp.ok || eb.b.is_const) {
                    self.edge_fact(true, eb.a, eb.b, eb.b_lp, st0);
                } else if !eb.a.is_const && !eb.a.is_local && eb.a_lp.ok && (eb.b.is_local || eb.b_lp.ok || eb.b.is_const) {
                    self.place_fact(true, &eb.a_lp, &eb.b, &eb.b_lp, st0);
                }
                if (eb.b.is_const || eb.b.is_local) && (eb.a.is_local || eb.a_lp.ok || eb.a.is_const) {
                    self.edge_fact(true, eb.b, eb.a, eb.a_lp, st0);
                } else if !eb.b.is_const && !eb.b.is_local && eb.b_lp.ok && (eb.a.is_local || eb.a_lp.ok || eb.a.is_const) {
                    self.place_fact(true, &eb.b_lp, &eb.a, &eb.a_lp, st0);
                }
            } else if eb.uns && eb.b.is_const && eb.b.c == 0 && (eb.a.is_local || eb.a_lp.ok) {
                self.edge_fact(false, eb.b, eb.a, eb.a_lp, st0);
            } else if eb.uns && eb.a.is_const && eb.a.c == 0 && (eb.b.is_local || eb.b_lp.ok) {
                self.edge_fact(false, eb.a, eb.b, eb.b_lp, st0);
            } else if eb.a.is_local && eb.b.is_local && self.fold_proved(b, &eb.a, &eb.b, &eb.b_lp, true) {
                self.edge_fact(false, eb.a, eb.b, eb.b_lp, st0);
            } else if eb.a.is_local && eb.b.is_local && self.fold_proved(b, &eb.b, &eb.a, &eb.a_lp, true) {
                self.edge_fact(false, eb.b, eb.a, eb.a_lp, st0);
            }
            return;
        }
        if depth == 0 && ck.l as usize < self.fx.def1.len() && self.fx.def1[ck.l as usize] != ir::IR_NONE {
            let rv = b.rvalue(b.stmt(self.fx.def1[ck.l as usize]).rvalue);
            if rv.kind == ir::RV_UNARY && rv.b == tt::TokenType::Bang as u32 {
                self.cond_facts(b, rv.a, !val, st0, 1);
            }
        }
    }

    // Push the true-edge fact of comparison `cb` with its right side read as `rk` (length place
    // `lp`; a value key only when `rk` is a local), within the edge's fact budget (the edge's facts
    // start at `st0`).
    fn edge_fact(self: &mut Self, le: bool, ik: fx::VKey, rk: fx::VKey, lp: LenBind, st0: usize) {
        if self.in_facts.len() - st0 >= MAX_EDGE_FACTS || ik.is_const && rk.is_const {
            return;
        }
        self.in_facts.push(key_fact_lp(le as u8, &ik, &rk, &lp));
    }

    /// The short-circuit join `j` of `a && b` (`pol` true; `a || b` with `pol` false) entered from
    /// `blk` (which computed `t = b`): `j` (and the single-predecessor gotos after it) only copy `t`
    /// and branch on it, and every other predecessor enters `j` on the `!pol` edge of a branch on
    /// `t`. Then the branch's `pol` successor runs only after `blk` with `b == pol`: returns that
    /// successor (one predecessor, not yet filled) and sets `*tl` to `t`; IR_NONE else.
    fn and_join(self: &Self, b: &ir::CoreBody, blk: u32, j: u32, tl: &mut u32, pol: bool) u32 {
        if self.fx.fwd[j as usize] < 2 || self.fx.npred[j as usize] != self.fx.fwd[j as usize] {
            return ir::IR_NONE;
        }
        // the chain j -> k1 -> .. -> the branch block, through single-predecessor gotos
        let mut chain: [u32; 4] = [[0] = ir::IR_NONE];
        let mut nc: usize = 0;
        let mut cur = j;
        let mut found = false;
        for _h in 0..4 {
            chain[nc] = cur;
            nc += 1;
            let ct = b.block(cur).term;
            if ct.kind != ir::TM_GOTO {
                found = true;
                break;
            }
            if self.fx.npred[ct.t0 as usize] != 1 {
                return ir::IR_NONE;
            }
            cur = ct.t0;
        }
        if !found {
            return ir::IR_NONE;
        }
        let jt = b.block(cur).term;
        let tt9 = bool_target(b, &jt, pol);
        if tt9 == ir::IR_NONE || self.fx.npred[tt9 as usize] != 1 || self.in_set[tt9 as usize] {
            return ir::IR_NONE;
        }
        let op = b.operand(jt.a);
        if op.kind == ir::OP_CONST {
            return ir::IR_NONE;
        }
        let mut u = self.fx.whole_local(b, op.data);
        if u == ir::IR_NONE {
            return ir::IR_NONE;
        }
        // back through the chain's copies; it writes no projected place and nothing but copies
        let mut ci = nc;
        while ci > 0 {
            ci -= 1;
            let jb = b.block(chain[ci]);
            let mut si = jb.stmt_len;
            while si > 0 {
                si -= 1;
                let st = b.stmt(jb.stmt_start + si);
                if st.kind == ir::ST_STORAGE_LIVE || st.kind == ir::ST_STORAGE_DEAD && st.a != u {
                    continue;
                }
                if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    return ir::IR_NONE;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind != ir::RV_USE {
                    return ir::IR_NONE;
                }
                if b.place(st.place).base != u {
                    continue; // another local's copy
                }
                let so = b.operand(rv.a);
                if so.kind == ir::OP_CONST || self.fx.whole_local(b, so.data) == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                u = self.fx.whole_local(b, so.data);
            }
        }
        // the chain must not write the branched-on local `u` itself
        for c2 in 0..nc {
            let jb = b.block(chain[c2]);
            for k in 0..jb.stmt_len {
                let st = b.stmt(jb.stmt_start + k);
                if st.kind == ir::ST_ASSIGN && b.place(st.place).base == u {
                    return ir::IR_NONE;
                }
            }
        }
        let fx9 = &self.fx;
        let mut n9 = 0;
        for k in fx9.pstart[j as usize]..fx9.pstart[j as usize + 1] {
            let p = fx9.plist[k as usize];
            if p == blk {
                n9 += 1;
                continue;
            }
            let pt = b.block(p).term;
            if bool_target(b, &pt, !pol) != j || bool_target(b, &pt, pol) == j {
                return ir::IR_NONE;
            }
            let po = b.operand(pt.a);
            if po.kind == ir::OP_CONST || self.fx.whole_local(b, po.data) != u {
                return ir::IR_NONE;
            }
        }
        if n9 != 1 {
            return ir::IR_NONE; // `blk` reaches the join once, by its goto
        }
        *tl = u;
        return tt9;
    }

    /// Do the facts at the end of `blk` flow into successor `s`: its only forward predecessor edge,
    /// not yet filled?
    const fn flows(self: &Self, blk: u32, s: u32) bool {
        return !self.in_set[s as usize] && self.fx.fwd[s as usize] == 1 && self.fx.rpo_of[blk as usize] < self.fx.rpo_of[s as usize];
    }

    /// Reset every per-body table for a fresh body; capacity persists across the bodies one
    /// DropCtx emits.
    fn begin_body(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, scan_doom: bool) {
        let nl = b.locals_len();
        let nb = b.blocks_len();
        self.fx.begin(b, pkg);
        // the per-local bindings carry over: each names the version it was made at, below the floor
        // of every later body
        self.chunks.clear();
        self.lreads.clear();
        while self.lenof.len() < nl {
            self.lenof.push(lenbind_none());
            self.viewof.push(viewbind_none());
            self.cmpof.push(
                CmpBind {
                    a: fx::vkey_none(),
                    b: fx::vkey_none(),
                    a_lp: lenbind_none(),
                    b_lp: lenbind_none(),
                    le: false,
                    my_v: 0,
                    ok: false,
                    w: 0,
                    ao: ir::IR_NONE,
                    bo: ir::IR_NONE,
                },
            );
            self.remof.push(RemBind { x: fx::vkey_none(), x_lp: lenbind_none(), c: 0, my_v: 0, ok: false });
            self.diffof.push(DiffBind { a: fx::vkey_none(), b: fx::vkey_none(), my_v: 0, ok: false });
            self.eqof.push(
                EqBind {
                    a: fx::vkey_none(),
                    b: fx::vkey_none(),
                    a_lp: lenbind_none(),
                    b_lp: lenbind_none(),
                    my_v: 0,
                    ne: false,
                    uns: false,
                    ok: false,
                },
            );
            self.alof.push(AlBind { st: 0, my_v: 0 });
            self.ivw_s.push(0);
            self.ivw_n.push(0);
            self.ivw_b.push(0);
            self.ivw_i.push(0);
            self.ivm_s.push(0);
            self.ivm_k.push(fx::vkey_none());
            self.ivm_n.push(0);
            self.ivm_bad.push(false);
            self.ivm_strict.push(false);
            self.cp1.push(fx::vkey_none());
            self.cp2.push(fx::vkey_none());
            self.cp1b.push(ir::IR_NONE);
            self.cp2b.push(ir::IR_NONE);
        }
        self.facts.clear();
        self.in_facts.clear();
        self.in_start.clear();
        self.in_start.resize_default(nb);
        self.in_len.clear();
        self.in_len.resize_default(nb);
        self.in_set.clear();
        self.in_set.resize_default(nb);
        self.out_start.clear();
        self.out_start.resize_default(nb);
        self.out_len.clear();
        self.out_len.resize_default(nb);
        self.out_set.clear();
        self.out_set.resize_default(nb);
        self.jdom.clear();
        self.jdom.resize_default(nb);
        // the panic shape of each two-way branch's targets, the only blocks it is asked of
        self.pvals.clear();
        self.doom.clear();
        self.doom.resize_default(nb);
        if scan_doom {
            for x in 0..nb {
                let t = &b.block_ref(x as u32).term;
                if t.kind == ir::TM_SWITCH && t.sw_len == 1 && t.a != ir::IR_NONE {
                    let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
                    let d1 = self.doom_scan(b, tt9);
                    let d0 = self.doom_scan(b, t.t0);
                    self.doom.set(tt9 as usize, d1);
                    self.doom.set(t.t0 as usize, d0);
                }
            }
        }
        while self.ivin.len() < nb {
            self.ivin.push(0);
        }
        for l in 0..nl {
            self.cp1b.set(l, ir::IR_NONE);
            self.cp2b.set(l, ir::IR_NONE);
        }
        if !self.no_join {
            for i in 1..self.fx.rpo.len() {
                let x = self.fx.rpo[i] as usize;
                if self.fx.fwd[x] >= 2 && self.fx.idom[x] != ir::IR_NONE {
                    self.jdom.set(self.fx.idom[x] as usize, true);
                }
            }
        }
        self.total_facts = 0;
        self.limited = false;
        self.cwritten.clear();
        self.cwritten.resize_default(nl);
        self.cstamp = 0;
    }

    /// Record that local `l` (its current version) holds the length its binding names.
    fn note_read(self: &mut Self, l: u32) {
        if !self.iwant {
            return; // only an interval proof reads them
        }
        if self.lreads.len() >= LREADS_MAX {
            let _ = self.lreads.remove(0);
        }
        self.lreads.push(LRead { lb: *self.lenof.at(l as usize), l: l, v: self.fx.ver(l) });
    }

    /// Solve the integer facts now when a check with length operand `lop` could use them: its
    /// length is a fixed array's or a constant, or a length compared with a constant, or an alignment
    /// is bound.
    /// The scratch then holds the facts at the current statement.
    fn ints_for(self: &mut Self, b: &ir::CoreBody, lop: u32) bool {
        if self.fx.ion {
            return true;
        }
        if !self.iwant || self.itried {
            return false;
        }
        let mut go = self.ialign || self.fx.fixed_len(b, lop) || self.fx.const_ge2(b, lop);
        if !go {
            let lp = self.lop_place(b, lop);
            for i in 0..self.clens.len() {
                if lp.ok && self.lp_same(b, &self.clens[i], &lp) {
                    go = true;
                    break;
                }
            }
        }
        if !go {
            return false;
        }
        self.itried = true;
        self.fx.solve(b);
        if self.fx.ion {
            self.fx.ireplay(b, self.cur_blk, self.cur_sid);
        }
        return self.fx.ion;
    }

    /// Prove `x < len` (`strict`) or `x <= len` from the solved interval of `x` and of an earlier
    /// read of the same length (same place, same generations, its local unchanged).
    /// The length place length operand `lop` reads: through its local, or in place as a guard's
    /// length operand (`glp`).
    const fn lop_place(self: &Self, b: &ir::CoreBody, lop: u32) LenBind {
        let lk = self.vkey(b, lop);
        if lk.is_local && lk.off == 0 {
            return self.len_place_of(lk.l);
        }
        if !lk.is_local && !lk.is_const {
            return self.glp;
        }
        return lenbind_none();
    }

    /// Do the solved integer facts prove `x < len` (`strict`) or `x <= len`: the interval of `x` against the
    /// least value of a local that holds the length operand `lop` reads?
    /// Its steps are proved by the lemmas at the end of the file: `bc_ints`.
    fn int_len_bound(self: &Self, b: &ir::CoreBody, xop: u32, lop: u32, strict: bool) bool {
        let mut xw: u32 = 0;
        let mut xs = false;
        let x = self.fx.ival(b, xop, &mut xw, &mut xs);
        if xw == 0 || xs || x.hn {
            return false;
        }
        let lp = self.lop_place(b, lop);
        if !lp.ok {
            return false;
        }
        for i in 0..self.lreads.len() {
            let r = self.lreads[i];
            if self.fx.ver(r.l) != r.v || !self.lp_same(b, &r.lb, &lp) {
                continue;
            }
            let f = self.fx.ilocal(r.l);
            if !f.ln && (x.hi < f.lo || !strict && x.hi == f.lo) {
                return true;
            }
        }
        return false;
    }

    /// Two reads of one value: the same key, or the same length place at the same generations.
    fn same_value(self: &Self, b: &ir::CoreBody, x: &fx::VKey, xlp: &LenBind, a: &fx::VKey, alp: &LenBind) bool {
        if x.is_local && a.is_local && x.l == a.l && x.v == a.v && x.off == a.off {
            return true;
        }
        return xlp.ok && alp.ok && self.lp_same(b, xlp, alp);
    }

    /// Process statement `stm` (index `si` of block `bb`): prove its check, record what it binds,
    /// and apply its effect to the versions and the integer facts.
    /// Its steps are proved by the lemmas at the end of the file: `bc_rem_align`.
    fn statement(
        self: &mut Self,
        b: &mut ir::CoreBody,
        bb: &ir::BasicBlock,
        si: u32,
        st: &mut BceStats,
        check_only: bool,
        err: &mut str<'static>,
    ) {
        let sid = (bb.stmt_start + si) as usize;
        let stm = b.stmt(sid as u32);
        if stm.kind != ir::ST_ASSIGN {
            self.fx.apply_stmt(b, &stm);
            self.fx.istep(b, sid);
            return;
        }
        let rid = stm.rvalue as usize;
        let rv = b.rvalue(rid as u32);
        let dest = self.fx.whole_local(b, stm.place);
        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN) {
            let iop = b.oper_arg(rv.a as usize);
            let lop = b.oper_arg((rv.a + 1) as usize);
            let wo = b.operand(b.oper_arg((rv.a + 2) as usize));
            let ik = self.vkey(b, iop);
            if rv.item.node == ir::CHECK_VEC {
                // A vector access's own check, provable like an element check of its last lane.
                let mut reason: u8 = BR_UNKNOWN_INDEX;
                let mut proven = false;
                if wo.kind == ir::OP_CONST {
                    let wc = b.constant(wo.data);
                    proven = wc.kind == ir::CK_INT && wc.val > 0 && self.prove_group(b, iop, lop, wc.val, &mut reason);
                }
                if check_only {
                    if rv.c == ir::IN_BOUNDS_GROUP_PROVEN && !proven && rv.item.module != ir::CHECK_PROVER {
                        *err = "bce: unprovable IN_BOUNDS_GROUP_PROVEN";
                    }
                } else {
                    st.total += 1;
                    if proven || rv.c == ir::IN_BOUNDS_GROUP_PROVEN && rv.item.module == ir::CHECK_PROVER {
                        st.removed += 1;
                        b.set_rv_c(rid as u32, ir::IN_BOUNDS_GROUP_PROVEN);
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_ELIMINATED, "group", "");
                        }
                    } else {
                        st.reasons[reason as usize] = st.reasons[reason as usize] + 1;
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_KEPT, "group", optr::bce_reason(reason));
                        }
                    }
                }
            }
            if ik.is_local && wo.kind == ir::OP_CONST {
                let wc = b.constant(wo.data);
                // Each element's fact when the group is small; a wider vector access records its last
                // lane only, which proves the same access again.
                let mut k0 = wc.val;
                if wc.val <= 8 {
                    k0 = 0;
                } else if rv.item.node == ir::CHECK_VEC {
                    k0 = wc.val - 1;
                }
                if wc.kind == ir::CK_INT && wc.val > 0 {
                    for k in k0..wc.val {
                        let mut ikk = ik;
                        ikk.off = ik.off + k;
                        self.fact_from_check(b, 0, ikk, lop);
                    }
                }
            }
        } else if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN) {
            let iop = b.oper_arg(rv.a as usize);
            let lop = b.oper_arg((rv.a + 1) as usize);
            let mut reason: u8 = BR_UNKNOWN_INDEX;
            let proven = self.prove_elem(b, iop, lop, &mut reason);
            if check_only {
                if rv.c == ir::IN_BOUNDS_PROVEN && !proven && rv.item.module != ir::CHECK_PROVER {
                    *err = "bce: unprovable IN_BOUNDS_PROVEN";
                }
            } else {
                st.total += 1;
                if proven || rv.c == ir::IN_BOUNDS_PROVEN && rv.item.module == ir::CHECK_PROVER {
                    st.removed += 1;
                    b.set_rv_c(rid as u32, ir::IN_BOUNDS_PROVEN);
                    if self.rep != null {
                        self.report_check(b, stm.span, optr::ST_ELIMINATED, "element", "");
                    }
                } else {
                    let mut grouped: u32 = 0;
                    // A lane check keeps its own trap text: it never joins a group.
                    if rv.c == ir::IN_BOUNDS && rv.item.node != ir::CHECK_LANES {
                        grouped = self.try_coalesce(b, bb, si, rid, iop, lop);
                    }
                    if grouped != 0 {
                        st.coalesced += grouped;
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_COALESCED, "element", "");
                        }
                    } else {
                        st.reasons[reason as usize] = st.reasons[reason as usize] + 1;
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_KEPT, "element", optr::bce_reason(reason));
                        }
                    }
                }
            }
            // success establishes idx < len for later identical sites
            let ik = self.vkey(b, iop);
            self.fact_from_check(b, 0, ik, lop);
        } else if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS_PROVEN) {
            let sop = b.oper_arg(rv.a as usize);
            let eop = b.oper_arg((rv.a + 1) as usize);
            let lop = b.oper_arg((rv.a + 2) as usize);
            let mut reason: u8 = BR_UNKNOWN_INDEX;
            let proven = self.prove_range(b, sop, eop, lop, &mut reason);
            if check_only {
                if rv.c == ir::IN_RANGE_BOUNDS_PROVEN && !proven && rv.item.module != ir::CHECK_PROVER {
                    *err = "bce: unprovable IN_RANGE_BOUNDS_PROVEN";
                }
            } else {
                st.ranges_total += 1;
                if proven || rv.c == ir::IN_RANGE_BOUNDS_PROVEN && rv.item.module == ir::CHECK_PROVER {
                    st.ranges_removed += 1;
                    b.set_rv_c(rid as u32, ir::IN_RANGE_BOUNDS_PROVEN);
                    if self.rep != null {
                        self.report_check(b, stm.span, optr::ST_ELIMINATED, "range", "");
                    }
                } else {
                    st.reasons[reason as usize] = st.reasons[reason as usize] + 1;
                    if self.rep != null {
                        self.report_check(b, stm.span, optr::ST_KEPT, "range", optr::bce_reason(reason));
                    }
                }
            }
            // success establishes end <= len
            let ek = self.vkey(b, eop);
            self.fact_from_check(b, 1, ek, lop);
        }
        // what the statement binds, read before its write
        let usz = rv.target == Ast::builtin(BuiltinType::BT_USIZE);
        let op9 = tt::TokenType::Percent as u8;
        let mut ck = fx::vkey_none(); // chunk end / comparison or remainder left side
        let mut ck2 = fx::vkey_none(); // comparison right side
        let mut lp1 = lenbind_none();
        let mut lp2 = lenbind_none();
        let mut le = false;
        let mut gw: i64 = 0; // an IN_GROUP_FITS width
        let mut cao = ir::IR_NONE; // a comparison's canonical operands
        let mut cbo = ir::IR_NONE;
        let is_cmp = rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::LessThan as u8 || rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8);
        let is_eq = !self.no_eq && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::EqualEqual as u8 || rv.c == tt::TokenType::BangEqual as u8) && self.int_ty(
            b,
            b.operand(rv.a).ty,
        );
        // the alignment pattern `a - a % c` exists only in a body with a remainder by a constant
        let is_rem = self.fx.grem && rv.kind == ir::RV_BINARY && (rv.c == op9 || rv.c == tt::TokenType::PercentEqual as u8) && usz;
        let is_sub = self.fx.grem && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Minus as u8 || rv.c == tt::TokenType::MinusEqual as u8) && usz;
        let mut flp = lenbind_none();
        let mut vlp = lenbind_none();
        // `d = a % n`, `a / c`, `a >> c`, `a & m` over unsigned values: bounded by a side
        let rop = fx::norm_op(rv.c);
        let is_bnd = !self.no_bnd && dest != ir::IR_NONE && rv.kind == ir::RV_BINARY && (rop == op9 || rop == tt::TokenType::Slash as u8 || rop == tt::TokenType::RightShift as u8 || rop == tt::TokenType::Ampersand as u8 || rop == tt::TokenType::Minus as u8 && b.operand(
            rv.b,
        ).kind != ir::OP_CONST) && self.uns_ty(b, rv.target);
        let mut bk1 = fx::vkey_none();
        let mut bk2 = fx::vkey_none();
        let mut blp1 = lenbind_none();
        let mut blp2 = lenbind_none();
        // a midpoint of `lo` and `x` is below `x` where `lo < x` (at most `x` where `lo <= x`)
        let mut mid_k: u8 = 2;
        let mut mid_x = fx::vkey_none();
        let mut mlo = ir::IR_NONE;
        let mut mx = ir::IR_NONE;
        let mut msym = false;
        if !self.no_bnd && dest != ir::IR_NONE && self.mid_shape(
            b,
            bb.stmt_start,
            sid as u32,
            &rv,
            &mut mlo,
            &mut mx,
            &mut msym,
        ) {
            for side in 0..2u32 {
                let lk9 = self.fx.local_key(
                    if side == 0 {
                        mlo
                    } else {
                        mx
                    },
                );
                let xk9 = self.fx.local_key(
                    if side == 0 {
                        mx
                    } else {
                        mlo
                    },
                );
                let xlp9 = if xk9.is_local && xk9.off == 0 {
                    self.len_place_of(xk9.l)
                } else {
                    lenbind_none()
                };
                if lk9.is_const || lk9.is_local {
                    if self.fold_proved(b, &lk9, &xk9, &xlp9, false) {
                        mid_k = 0;
                    } else if self.fold_proved(b, &lk9, &xk9, &xlp9, true) {
                        mid_k = 1;
                    }
                }
                if mid_k != 2 {
                    mid_x = xk9;
                    break;
                }
                if !msym {
                    break;
                }
            }
        }
        // `x + b` with `x < a - b` / `x <= a - b`, or `x <= m` with `b + k <= a` (`k > m`)
        let mut win_strict = false;
        let mut win_lp = lenbind_none();
        let win_a = if !self.no_bnd && dest != ir::IR_NONE && rv.kind == ir::RV_BINARY && rop == tt::TokenType::Plus as u8 && self.uns_ty(
            b,
            rv.target,
        ) {
            self.window_fact(b, rv.a, rv.b, &mut win_strict, &mut win_lp)
        } else {
            fx::vkey_none()
        };
        if is_bnd {
            bk1 = self.vkey(b, rv.a);
            bk2 = self.vkey(b, rv.b);
            blp1 = self.oper_len_lp(b, rv.a);
            blp2 = self.oper_len_lp(b, rv.b);
        }
        if dest != ir::IR_NONE {
            if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_CHUNK {
                let eop = b.oper_arg((rv.a + 1) as usize);
                ck = self.vkey(b, eop);
                lp1 = self.oper_len_lp(b, eop);
            } else if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_GROUP_FITS {
                let lop = b.oper_arg((rv.a + 1) as usize);
                let wo = b.operand(b.oper_arg((rv.a + 2) as usize));
                if wo.kind == ir::OP_CONST && b.constant(wo.data).kind == ir::CK_INT {
                    ck = self.vkey(b, b.oper_arg(rv.a as usize));
                    ck2 = self.vkey(b, lop);
                    lp2 = self.oper_len_lp(b, lop);
                    gw = b.constant(wo.data).val;
                }
            } else if is_cmp {
                // canonical form: > and >= swap operands (a > b == b < a; a >= b == b <= a)
                let swap = rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
                let aop = pick(swap, rv.b, rv.a);
                let bop = pick(swap, rv.a, rv.b);
                ck = self.vkey(b, aop);
                ck2 = self.vkey(b, bop);
                cao = aop;
                cbo = bop;
                lp1 = self.oper_len_lp(b, aop);
                lp2 = self.oper_len_lp(b, bop);
                if self.iwant && self.clens.len() < LREADS_MAX {
                    if lp1.ok && self.fx.const_ge2(b, bop) {
                        self.clens.push(lp1);
                    } else if lp2.ok && self.fx.const_ge2(b, aop) {
                        self.clens.push(lp2);
                    }
                }
                le = rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
            } else if is_eq {
                ck = self.vkey(b, rv.a);
                ck2 = self.vkey(b, rv.b);
                lp1 = self.oper_len_lp(b, rv.a);
                lp2 = self.oper_len_lp(b, rv.b);
            } else if is_rem || is_sub {
                ck = self.vkey(b, rv.a);
                ck2 = self.vkey(b, rv.b);
                lp1 = self.oper_len_lp(b, rv.a);
            } else if rv.kind == ir::RV_USE {
                // a direct `[r, deref, .len]` read of a prelude view is a length capture: the
                // inlined std `len()` body reads the field where the call read the method
                let op = b.operand(rv.a);
                if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.fx.whole_local(b, op.data) == ir::IR_NONE {
                    flp = self.oper_len_lp(b, rv.a);
                }
            } else if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT {
                // An inlined prelude view getter (`as_slice`/`as_mut_slice`/`as_str`) lowers to a
                // struct literal whose `.len` field reads the receiver's length.
                let lop = cap::view_len_operand(unsafe &*self.fx.pkg, b, &rv);
                if lop != ir::IR_NONE {
                    vlp = self.oper_len_lp(b, lop);
                }
            }
        }
        // a copy's source key, for the joins its block reaches (`phi_facts`)
        let cpk = if dest != ir::IR_NONE && (rv.kind == ir::RV_USE || self.fx.widen_cast(b, &rv)) {
            self.vkey(b, rv.a)
        } else {
            fx::vkey_none()
        };
        // the write
        self.fx.apply_stmt(b, &stm);
        self.fx.istep(b, sid);
        if dest == ir::IR_NONE {
            return;
        }
        let dv = self.fx.ver(dest);
        if flp.ok {
            self.place_read(b, &flp, dest, dv);
        }
        let mut cpk2 = cpk;
        if !cpk2.is_local && !cpk2.is_const && rv.kind == ir::RV_BINARY {
            // an affine step (`j = n - 1`) is a copy of its source at an offset
            let rk = self.fx.local_key(dest);
            if rk.is_local && rk.l != dest {
                cpk2 = rk;
            }
        }
        self.note_copy(dest, &cpk2); // another write records no source
        if self.fx.cast_prev != ir::IR_NONE {
            self.rename_facts(self.fx.cast_prev, self.fx.cast_prev_v, dest, dv);
        }
        if win_a.is_local || win_lp.ok {
            let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
            let alp = if win_lp.ok {
                win_lp
            } else if win_a.is_local && win_a.off == 0 {
                self.len_place_of(win_a.l)
            } else {
                lenbind_none()
            };
            self.stmt_fact(pick(win_strict, 0u8, 1u8), &dk, &win_a, &alp);
        }
        if mid_k != 2 && (mid_x.is_local || mid_x.is_const) {
            let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
            let xlp = if mid_x.is_local && mid_x.off == 0 {
                self.len_place_of(mid_x.l)
            } else {
                lenbind_none()
            };
            self.stmt_fact(mid_k, &dk, &mid_x, &xlp);
        }
        if is_bnd {
            let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
            if rop == op9 {
                self.stmt_fact(0, &dk, &bk2, &blp2); // a remainder by zero traps
            } else if rop == tt::TokenType::Minus as u8 {
                // `a - b` is at most `a` where it does not wrap: an overflow traps, or `b <= a`
                if self.traps || self.fold_proved(b, &bk2, &bk1, &blp1, true) {
                    self.stmt_fact(1, &dk, &bk1, &blp1);
                }
                if bk1.is_local && bk2.is_local {
                    self.diffof.set(dest as usize, DiffBind { a: bk1, b: bk2, my_v: dv, ok: true });
                }
            } else {
                // `a / c` (`c >= 2`) and `a >> c` (`c >= 1`) lie below a positive `a`
                let shrink = (rop == tt::TokenType::Slash as u8 && bk2.is_const && bk2.c >= 2 || rop == tt::TokenType::RightShift as u8 && bk2.is_const && bk2.c >= 1) && (bk1.is_const && bk1.c >= 1 || bk1.is_local && bk1.off == 0 && self.lower_of(
                    b,
                    bk1.l,
                    bk1.v,
                ) >= 1);
                let kind: u8 = pick(shrink, 0, 1);
                self.stmt_fact(kind, &dk, &bk1, &blp1);
                if rop == tt::TokenType::Ampersand as u8 {
                    self.stmt_fact(1, &dk, &bk2, &blp2);
                }
            }
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_CHUNK {
            self.chunks.push(ChunkBind { e: ck, e_lp: lp1, l: dest, my_v: dv });
        } else if rv.kind == ir::RV_LEN {
            self.lenof.set(dest as usize, self.view_len_capture(b, rv.a, dv));
            self.note_read(dest);
        } else if is_cmp || gw > 0 {
            self.cmpof.set(
                dest as usize,
                CmpBind { a: ck, b: ck2, a_lp: lp1, b_lp: lp2, le: le, my_v: dv, ok: true, w: gw, ao: cao, bo: cbo },
            );
        } else if is_eq {
            let uns = self.uns_ty(b, b.operand(rv.a).ty);
            self.eqof.set(
                dest as usize,
                EqBind {
                    a: ck,
                    b: ck2,
                    a_lp: lp1,
                    b_lp: lp2,
                    my_v: dv,
                    ne: rv.c == tt::TokenType::BangEqual as u8,
                    uns: uns,
                    ok: true,
                },
            );
        } else if is_rem {
            if ck2.is_const && ck2.c > 0 {
                self.remof.set(dest as usize, RemBind { x: ck, x_lp: lp1, c: ck2.c, my_v: dv, ok: true });
            }
        } else if is_sub {
            // `d = a - a % c`: d <= a and d is a multiple of c
            if ck2.is_local && ck2.off == 0 && ck.is_local {
                let rb = *self.remof.at(ck2.l as usize);
                if rb.ok && rb.my_v == ck2.v && self.same_value(b, &rb.x, &rb.x_lp, &ck, &lp1) {
                    self.alof.set(dest as usize, AlBind { st: rb.c as u64, my_v: dv });
                    self.ialign = true;
                    let mut lp = lenbind_none();
                    if ck.off == 0 {
                        lp = lp1;
                    }
                    let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
                    self.push_fact(key_fact_lp(1, &dk, &ck, &lp));
                }
            }
        } else if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT {
            if vlp.ok {
                self.viewof.set(
                    dest as usize,
                    ViewBind { lb: vlp, my_v: dv, my_pg: self.fx.pgen[dest as usize], ok: true },
                );
            }
        } else if rv.kind == ir::RV_USE {
            if flp.ok {
                self.lenof.set(dest as usize, lenbind_at(flp, dv));
                self.note_read(dest);
                return;
            }
            let op = b.operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let srcl = self.fx.whole_local(b, op.data);
                if srcl != ir::IR_NONE {
                    // a copy of a length keeps its place identity
                    let slb = self.len_place_of(srcl);
                    if slb.ok {
                        self.lenof.set(dest as usize, lenbind_at(slb, dv));
                        self.note_read(dest);
                    }
                    if srcl != dest {
                        let sdb = *self.diffof.at(srcl as usize);
                        if sdb.ok && sdb.my_v == self.fx.ver(srcl) {
                            self.diffof.set(dest as usize, DiffBind { a: sdb.a, b: sdb.b, my_v: dv, ok: true });
                        }
                    }
                }
            }
        }
    }
}

pub(package) fn stats_line(st: &BceStats, out: &mut String) {
    out.push_str("bce total ");
    out.push_u64(st.total);
    out.push_str(" removed ");
    out.push_u64(st.removed);
    out.push_str(" ranges ");
    out.push_u64(st.ranges_total);
    out.push_str(" ranges_removed ");
    out.push_u64(st.ranges_removed);
    out.push_str(" coalesced ");
    out.push_u64(st.coalesced);
    out.push_str(" folded ");
    out.push_u64(st.folded);
    out.push_str(" sig_kept ");
    out.push_u64(st.sig_kept);
    out.push_str(" reasons");
    for i in 0..BR_COUNT {
        out.push_str(" ");
        out.push_u64(st.reasons[i]);
    }
}

/// Run BCE over one final elaborated body, rewriting provable checks to their PROVEN twins.
/// `z` is the emission-lifetime state pooled in the caller's DropCtx; every per-body table is
/// reset here. `check_only` re-proves instead: a PROVEN operation this pass cannot re-prove is
/// a compiler error (the SC_CORE_IR development verification), returned as a non-empty reason.
pub(package) fn run(b: &mut ir::CoreBody, pkg: &loader::Package, z: &mut Bce, st: &mut BceStats, check_only: bool) str<
    'static
> {
    if z.off {
        return "";
    }
    let nb = b.blocks_len();
    if nb == 0 {
        return "";
    }
    z.fx.pkg = pkg;
    z.lay.pkg = pkg;
    z.lay_used = false;
    z.init_sbk(pkg);
    z.traps = pkg.bc_value(BC_OVERFLOW_CHECKS) != 0;
    // most bodies carry no provable checks at all: skip every allocation for them
    let mut checks = false;
    let mut has_len = b.entry_ranges.len() != 0 || b.entry_rels.len() != 0;
    for i in 0..b.rvalues_len() {
        let k = b.rvalue_ref(i as u32);
        if k.kind == ir::RV_INTRINSIC && ir::is_check(k.c) {
            checks = true;
            break;
        }
        if k.kind == ir::RV_LEN {
            has_len = true;
        }
    }
    let mut any_panic = false;
    let mut has_arr_sbk = false;
    let mut has_branch = false;
    let mut sbk_cnt: u32 = 0;
    let has_entry_facts = has_len;
    for i in 0..nb {
        let t = &b.block_ref(i as u32).term;
        if t.kind == ir::TM_SWITCH {
            has_branch = true;
            continue;
        }
        if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
            continue;
        }
        if !checks && !any_panic && z.callee_noreturn(t.callee) {
            any_panic = true;
        }
        if t.intr == ir::CI_NONE && t.args_len >= 1 && t.args_len <= 3 && (t.args_len != 1 || !has_len) && (t.callee.node & NODE_BODY) == 0 && t.callee.module as usize < z.sbk_mod_off.len() && z.sbk_mod_off[t.callee.module as usize] != u32::MAX {
            let sk = z.sbk_of(t.callee, t.args_len);
            if sk == 255 {
                has_len = true;
            } else if t.args_len >= 2 && t.proved != ir::CP_BOUNDS {
                if sk == ir::SBK_ARR_ELEM_PTR || sk == ir::SBK_ARR_SET {
                    has_arr_sbk = true;
                } else if sk == ir::SBK_ELEM_PTR || sk == ir::SBK_STR_BYTE_AT || sk == ir::SBK_ELEM_SET || sk == ir::SBK_SLICE_SET || sk == ir::SBK_STR_SLICE {
                    sbk_cnt += 1;
                }
            }
        }
    }
    if !checks && !any_panic && !has_arr_sbk && sbk_cnt == 1 && !has_len && has_branch {
        for i in 0..b.rvalues_len() {
            let k = b.rvalue_ref(i as u32);
            if k.kind == ir::RV_USE {
                let op = b.operand(k.a);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    let p = b.place(op.data);
                    if p.proj_len != 0 {
                        let last = b.proj(p.proj_start + p.proj_len - 1);
                        if last.kind == ir::PJ_FIELD && last.data != ir::PJ_UNION_FIELD {
                            let vt = if p.proj_len == 1 {
                                b.local(p.base).ty
                            } else {
                                b.proj(p.proj_start + p.proj_len - 2).ty
                            };
                            if z.fx.is_prelude_field(b, vt, last.sub, "len") {
                                has_len = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    let has_sbk = has_arr_sbk || sbk_cnt >= 2 || sbk_cnt == 1 && has_len && (has_branch || has_entry_facts);
    if !checks && !any_panic && !has_sbk {
        return "";
    }

    z.begin_body(b, pkg, checks || any_panic);
    z.rep_fn.clear();
    z.rep_batch.truncate(0);
    // the integer facts serve the checks and the panic guards, solved on demand: a body without a
    // length comparison they can use allocates no solver state; a guard against a constant of 2 or
    // more (an inlined `Array::index`) seeds them
    if checks || any_panic {
        for i in 0..nb {
            if z.fold_site(b, i as u32) {
                let ck = z.fx.vkey(b, b.block(i as u32).term.a);
                if ck.is_local && ck.off == 0 && ck.l as usize < z.fx.def1.len() && z.fx.def1[ck.l as usize] != ir::IR_NONE {
                    let rv = b.rvalue(b.stmt(z.fx.def1[ck.l as usize]).rvalue);
                    if rv.kind == ir::RV_BINARY && (z.fx.const_ge2(b, rv.a) || z.fx.const_ge2(b, rv.b)) {
                        z.fx.gmark.set(ck.l as usize, z.fx.gstamp);
                        z.fx.gcount += 1;
                    }
                }
            }
        }
        z.iwant = !z.no_int && z.fx.want_ints(b);
    } else {
        z.iwant = false;
    }
    z.itried = false;
    z.ialign = false;
    z.clens.clear();
    z.reads.clear();
    let mut err: str<'static> = "";
    // Only a check or a fold candidate gets a result, and facts flow only forward: the walk ends
    // with the last block in reverse postorder that holds one. The SC_CORE_IR re-proof walks every
    // block, its folded sites included.
    let mut end = z.fx.rpo.len();
    while !check_only && end > 0 && end - 1 != z.fx.clast as usize && !z.fold_site(b, z.fx.rpo[end - 1]) && !z.sbk_site(
        b,
        z.fx.rpo[end - 1],
    ) {
        end -= 1;
    }
    for bi in 0..end {
        let blk = z.fx.rpo[bi] as usize;
        z.facts.clear();
        let mut jphi = ir::IR_NONE; // a join's immediate dominator
        let mut cur_start: u32 = 0;
        let mut cur_len: u32 = 0;
        let mut has_slice = true;
        if z.in_set[blk] {
            cur_start = z.in_start[blk];
            cur_len = z.in_len[blk];
            let s0 = cur_start as usize;
            z.facts.extend_from_slice(z.in_facts.as_slice()[s0..s0 + cur_len as usize]);
        } else if z.fx.fwd[blk] >= 2 && z.fx.idom[blk] != ir::IR_NONE && z.out_set[z.fx.idom[blk] as usize] {
            let d = z.fx.idom[blk] as usize;
            cur_start = z.out_start[d];
            cur_len = z.out_len[d];
            let s0 = cur_start as usize;
            z.facts.extend_from_slice(z.in_facts.as_slice()[s0..s0 + cur_len as usize]);
            jphi = d as u32;
        }
        z.fx.enter_block(blk as u32);
        if jphi != ir::IR_NONE && !z.no_phi {
            z.phi_facts(b, blk as u32, jphi);
        }
        if z.fx.is_header(blk as u32) {
            // the loop's counters, read with their entry keys before the loop's writes are bumped
            z.fx.loop_scan(blk as u32);
            z.iv_scan(b, blk as u32);
            z.fx.loop_bump(b);
            z.iv_facts(b);
        }
        z.fx.ienter(b, blk as u32);
        let bb = b.block(blk as u32);
        z.cur_blk = blk as u32;
        for si in 0..bb.stmt_len {
            z.cur_sid = bb.stmt_start + si;
            z.statement(b, &bb, si, st, check_only, &mut err);
        }
        // terminator: panic-guard folding, then effects, then fact propagation
        let mut t = bb.term;
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 && b.switch_pair(t.sw_start as usize) >> 32 == 1 && t.a != ir::IR_NONE {
            let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let ft9 = t.t0;
            let ck = z.vkey(b, t.a);
            if ck.is_local && ck.off == 0 {
                let cb = *z.cmpof.at(ck.l as usize);
                if cb.ok && cb.my_v == ck.v && cb.w == 0 {
                    // the condition is a canonical `a OP b`; a proof of it (or of its negation)
                    // whose doomed successor is a pure panic shape folds the branch away
                    let mut dir: u32 = 0;
                    // only a branch with a panic on one side folds or widens: no proof else
                    if check_only || z.no_fold || !z.doomed_panic(ft9) && !z.doomed_panic(tt9) {
                        // no fold here: skip the proof
                    } else if z.fold_proved(b, &cb.a, &cb.b, &cb.b_lp, cb.le) {
                        dir = 1; // always true
                    } else if z.fold_proved(b, &cb.b, &cb.a, &cb.a_lp, !cb.le) {
                        dir = 2; // always false (the negation swaps sides and flips strictness)
                    } else if cb.ao != ir::IR_NONE {
                        // A strict comparison an element check's proof shows (the aligned strides, the
                        // solved intervals): `a < b`, or for `a <= b` its negation `b < a`.
                        let mut why: u8 = 0;
                        z.glp = pick(cb.le, cb.a_lp, cb.b_lp);
                        if !cb.le && z.prove_elem(b, cb.ao, cb.bo, &mut why) {
                            dir = 1;
                        } else if cb.le && z.prove_elem(b, cb.bo, cb.ao, &mut why) {
                            dir = 2;
                        }
                        z.glp = lenbind_none();
                    }
                    if dir != 0 {
                        z.fold_to(b, blk as u32, &mut t, dir, st);
                    } else if !check_only && !z.no_fold && !z.no_widen {
                        let n9 = z.try_widen(b, blk as u32, ck.l, &cb);
                        if n9 != 0 {
                            st.coalesced += n9;
                            t = b.block(blk as u32).term;
                        }
                    }
                } else if !check_only && !z.no_fold && !z.no_eq {
                    // an equality guard: false where one side is below the other
                    let eb = *z.eqof.at(ck.l as usize);
                    if eb.ok && eb.my_v == ck.v {
                        let dir = if z.doomed_panic(ft9) && z.eq_always(b, &eb, true) {
                            1u32
                        } else if z.doomed_panic(tt9) && z.eq_always(b, &eb, false) {
                            2u32
                        } else {
                            0u32
                        };
                        if dir != 0 {
                            z.fold_to(b, blk as u32, &mut t, dir, st);
                        }
                    }
                }
            }
        } else if check_only && t.kind == ir::TM_GOTO && (t.args_len == 1 || t.args_len == 2) && t.a != ir::IR_NONE {
            // SC_CORE_IR re-proof of a folded site
            let ck = z.vkey(b, t.a);
            let mut ok9 = false;
            if ck.is_local && ck.off == 0 {
                let cb = *z.cmpof.at(ck.l as usize);
                let eb = *z.eqof.at(ck.l as usize);
                if eb.ok && eb.my_v == ck.v {
                    ok9 = z.eq_always(b, &eb, t.args_len == 1);
                } else if cb.ok && cb.my_v == ck.v {
                    ok9 = if t.args_len == 1 {
                        z.fold_proved(b, &cb.a, &cb.b, &cb.b_lp, cb.le)
                    } else {
                        z.fold_proved(b, &cb.b, &cb.a, &cb.a_lp, !cb.le)
                    };
                    let mut why: u8 = 0;
                    if !ok9 && cb.ao != ir::IR_NONE {
                        z.glp = pick(cb.le, cb.a_lp, cb.b_lp);
                        ok9 = if t.args_len == 1 {
                            !cb.le && z.prove_elem(b, cb.ao, cb.bo, &mut why)
                        } else {
                            cb.le && z.prove_elem(b, cb.bo, cb.ao, &mut why)
                        };
                        z.glp = lenbind_none();
                    }
                }
            }
            if !ok9 {
                err = "bce: unprovable fold";
            }
        }
        if has_sbk || sbk_cnt != 0 {
            z.check_sbk_call(b, blk as u32, &mut t, check_only);
        }
        let mut recv = ir::IR_NONE;
        let is_len = t.kind == ir::TM_CALL && t.intr == ir::CI_NONE && fx::is_prelude_len_call(pkg, b, &t);
        let view_kind = if !is_len && t.kind == ir::TM_CALL && t.intr == ir::CI_NONE {
            fx::is_prelude_view_call(pkg, b, &t)
        } else {
            fx::VIEW_NONE
        };
        let pure = is_len || view_kind == fx::VIEW_SHARED;
        if is_len {
            recv = z.len_call_receiver(b, &t);
        }
        let mut v_lb = lenbind_none();
        if view_kind != fx::VIEW_NONE {
            let vrecv = z.len_call_receiver(b, &t);
            if vrecv != ir::IR_NONE {
                v_lb = z.view_len_capture(b, vrecv, 0);
            }
        }
        if z.fx.apply_term(b, &t, pure) && !check_only {
            st.sig_kept += 1;
        }
        if t.kind == ir::TM_CALL {
            let none = fx::vkey_none();
            for k in 0..t.dests_len {
                let dl = z.fx.whole_local(b, b.dest_arg((t.dests_start + k) as usize));
                if dl != ir::IR_NONE {
                    z.note_copy(dl, &none); // a call's result is no copy
                }
            }
        }
        if recv != ir::IR_NONE {
            let dl = z.fx.whole_local(b, b.dest_arg(t.dests_start as usize));
            if dl != ir::IR_NONE {
                z.lenof.set(dl as usize, z.view_len_capture(b, recv, z.fx.ver(dl)));
                z.note_read(dl);
            }
        } else if v_lb.ok {
            let dl = z.fx.whole_local(b, b.dest_arg(t.dests_start as usize));
            if dl != ir::IR_NONE {
                z.viewof.set(
                    dl as usize,
                    ViewBind { lb: v_lb, my_v: z.fx.ver(dl), my_pg: z.fx.pgen[dl as usize], ok: true },
                );
            }
        }
        z.fx.leave_block(blk as u32);
        if z.facts.len() as u32 != cur_len {
            has_slice = false;
        }
        if z.jdom[blk] {
            if !has_slice {
                cur_start = z.in_facts.len() as u32;
                z.in_facts.extend_copy(&z.facts);
                cur_len = z.facts.len() as u32;
                has_slice = true;
            }
            z.out_start.set(blk, cur_start);
            z.out_len.set(blk, cur_len);
            z.out_set.set(blk, true);
        }
        // facts flow along the edge into a block with one forward predecessor (a switch on a literal
        // has its live edge only: `ir::const_switch_edge`)
        let mut succ0 = ir::IR_NONE;
        let mut succ_true = ir::IR_NONE;
        let mut ce = ir::IR_NONE; // the live target of a switch on a literal
        if t.kind == ir::TM_SWITCH {
            let k = ir::const_switch_edge(b, blk as u32);
            if k != ir::IR_NONE {
                ce = if k < t.sw_len {
                    (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32
                } else {
                    t.t0
                };
            }
        }
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT {
            succ0 = t.t0;
        } else if t.kind == ir::TM_SWITCH {
            succ0 = t.t0;
            succ_true = bool_target(b, &t, true);
            if succ_true == t.t0 {
                // `switch t [0 -> f] otherwise x`: the shared edge is the true one
                succ0 = bool_target(b, &t, false);
            }
        }
        if succ0 != ir::IR_NONE && (ce == ir::IR_NONE || ce == succ0) && z.flows(blk as u32, succ0) {
            if succ_true != ir::IR_NONE || t.kind == ir::TM_ASSERT && !z.no_eq {
                let st0 = z.in_facts.len();
                z.in_facts.extend_copy(&z.facts);
                // a branch condition on its false edge, an assertion's on success
                if succ_true != ir::IR_NONE {
                    z.cond_facts(b, t.a, false, st0, 0);
                } else {
                    z.cond_facts(b, t.a, true, st0, 0);
                }
                if z.in_facts.len() == st0 + z.facts.len() {
                    if has_slice {
                        z.in_facts.truncate_copy(st0);
                    } else {
                        cur_start = st0 as u32;
                        cur_len = z.facts.len() as u32;
                        has_slice = true;
                    }
                    z.in_start.set(succ0 as usize, cur_start);
                    z.in_len.set(succ0 as usize, cur_len);
                } else {
                    z.in_start.set(succ0 as usize, st0 as u32);
                    z.in_len.set(succ0 as usize, (z.in_facts.len() - st0) as u32);
                }
            } else {
                if !has_slice {
                    cur_start = z.in_facts.len() as u32;
                    z.in_facts.extend_copy(&z.facts);
                    cur_len = z.facts.len() as u32;
                    has_slice = true;
                }
                z.in_start.set(succ0 as usize, cur_start);
                z.in_len.set(succ0 as usize, cur_len);
            }
            z.in_set.set(succ0 as usize, true);
        }
        if succ_true != ir::IR_NONE && (ce == ir::IR_NONE || ce == succ_true) && z.flows(blk as u32, succ_true) {
            let st0 = z.in_facts.len();
            z.in_facts.extend_copy(&z.facts);
            let st_i = succ_true as usize;
            // the branch condition itself, on its true edge
            z.cond_facts(b, t.a, true, st0, 0);
            if z.in_facts.len() == st0 + z.facts.len() {
                if has_slice {
                    z.in_facts.truncate_copy(st0);
                } else {
                    cur_start = st0 as u32;
                    cur_len = z.facts.len() as u32;
                    has_slice = true;
                }
                z.in_start.set(st_i, cur_start);
                z.in_len.set(st_i, cur_len);
            } else {
                z.in_start.set(st_i, st0 as u32);
                z.in_len.set(st_i, (z.in_facts.len() - st0) as u32);
            }
            z.in_set.set(st_i, true);
        }
        // `a && b`: the join's true edge is reachable with a true condition from this block only
        // (`a || b`: its false edge with a false one)
        let mut tl = ir::IR_NONE;
        let mut pol = true;
        let mut tj = if t.kind == ir::TM_GOTO {
            z.and_join(b, blk as u32, t.t0, &mut tl, true)
        } else {
            ir::IR_NONE
        };
        if tj == ir::IR_NONE && t.kind == ir::TM_GOTO && !z.no_eq {
            pol = false;
            tj = z.and_join(b, blk as u32, t.t0, &mut tl, false);
        }
        if tj != ir::IR_NONE {
            let st0 = z.in_facts.len();
            z.in_facts.extend_copy(&z.facts);
            let tr = z.fx.copy_root(tl);
            let ck = fx::VKey { is_const: false, c: 0, is_local: true, l: tr, v: z.fx.ver(tr), off: 0 };
            z.cond_key_facts(b, &ck, pol, st0, 0);
            if z.in_facts.len() == st0 + z.facts.len() {
                if has_slice {
                    z.in_facts.truncate_copy(st0);
                } else {
                    cur_start = st0 as u32;
                    cur_len = z.facts.len() as u32;
                    has_slice = true;
                }
                z.in_start.set(tj as usize, cur_start);
                z.in_len.set(tj as usize, cur_len);
            } else {
                z.in_start.set(tj as usize, st0 as u32);
                z.in_len.set(tj as usize, (z.in_facts.len() - st0) as u32);
            }
            z.in_set.set(tj as usize, true);
        }
    }
    if !check_only && z.rep != null && z.rep_batch.len() != 0 {
        unsafe (*z.rep).push_batch(&mut z.rep_batch);
    }
    return err;
}

// ---- The bounds-check rules, proved ----------------------------------------------------------------------

// Each lemma states one arithmetic step of the rules above, for every value it covers; the build proves it.
// A key `(l, v) + off` is the exact sum where the rule reads it (`sum_ok`), so the steps are over `int`; the
// steps that keep a sum from wrapping are over the type's mask `m`. A rule's comment names its lemmas.

// `fold_proved`, `le_len`, `prove_elem`, `prove_aligned`: two facts chain (`i < n`, `n <= len`), each over a value
// at an offset.
lemma bc_chain(x: int, y: int, z: int, a: int, b: int)
    requires x + a <= y && y + b <= z
    ensures x + a + b <= z
{}

// `offset_lt`: a fact `x + fo + fneed <= y + flo` gives `x + io + need <= y + lo` where
// `io - fo + need - fneed <= lo - flo` (one value or one length place on the right).
lemma bc_offset(x: int, y: int, fo: int, fneed: int, flo: int, io: int, need: int, lo: int)
    requires x + fo + fneed <= y + flo && io - fo + need - fneed <= lo - flo
    ensures x + io + need <= y + lo
{}

// `const_hi`, `const_lt`: a constant bound `x + ioff <= c` bounds `x + off` by `c - ioff + off`; a bound `hi`
// with `hi + need <= lo` and `lo <= y` gives `x + need <= y`.
lemma bc_const(x: int, ioff: int, c: int, off: int, need: int, lo: int, y: int)
    requires x + ioff <= c
    ensures x + off <= c - ioff + off
    ensures !(c - ioff + off + need <= lo && lo <= y) || x + off + need <= y
{}

// `const_hi`: a value of stride `st` and phase `ph` at most `hx` is at most the greatest value of its phase
// there: `hx - (hx - ph) % st`.
lemma bc_stride(x: int, q: int, st: int, ph: int, hx: int)
    requires st >= 1 && 0 <= ph && ph < st && q >= 0 && x == q * st + ph && x <= hx
    ensures x <= hx - (hx - ph) % st
{
    let d = hx - ph;
    arith::div_mod(d, st);
    let qq = d / st;
    if q > qq {
        arith::mul_le(qq + 1, q, st);
    }
    arith::mul_le(q, qq, st);
}

// `nowrap`: a step down by at most the least value, or up by at most the room above the greatest, stays in
// the type; a value at most a length of elements of a nonzero size (at most `isize::MAX`) has room for 64;
// strict bounds `x + k < y` for every `k < off` leave `x + off <= y`.
lemma bc_nowrap(x: int, lo: int, hi: int, d: int, m: int)
    requires lo <= x && x <= hi && 0 <= lo && hi <= m
    ensures !(0 <= d && d <= lo) || 0 <= x - d
    ensures !(0 <= d && hi <= m - d) || x + d <= m
{}

// `nowrap`: the length case.
lemma bc_nowrap_len(x: int, n: int, d: int, m: int)
    requires x <= n && n <= m / 2 && 0 <= d && d <= 64 && m >= 255
    ensures x + d <= m
{}

// `nowrap`: the strict-bounds case, by the last one (`x + off - 1 < y`).
lemma bc_nowrap_strict(x: int, y: int, off: int, m: int)
    requires off >= 1 && x + off - 1 < y && y <= m
    ensures x + off <= m
{}

// `narrow_below`: an unsigned value of `w0` bits (at most `2^w0 - 1`) is below a length of at least `2^w0`.
lemma bc_narrow(x: int, w0: nat, len: int)
    requires 0 <= x && x < arith::pow2(w0) && arith::pow2(w0) <= len
    ensures x < len
{}

// `prove_group`: a last lane `start + w - 1` below the length (`w` at least 1) leaves `start <= len` and
// `w <= len - start`; so do intervals with `start <= len.lo - w`.
lemma bc_group(s: int, w: int, len: int, sh: int, ll: int)
    requires 0 <= s && w >= 1
    ensures !(s + w - 1 < len) || s <= len && w <= len - s
    ensures !(s <= sh && ll <= len && w <= ll && sh <= ll - w) || s <= len && w <= len - s
{}

// `int_le`, `int_len_bound`, `prove_range`: intervals `x <= xh` and `yl <= y` with `xh < yl` (`<=`) order the
// values; a signed value of a non-negative interval is its unsigned one.
lemma bc_ints(x: int, xh: int, y: int, yl: int)
    requires x <= xh && yl <= y
    ensures !(xh < yl) || x < y
    ensures !(xh <= yl) || x <= y
{}

// `prove_aligned`: `l` and `y` of one phase `ph` of stride `a`, `l < y`: `l + c < y` for every `c < a`.
lemma bc_aligned(l: int, y: int, q1: int, q2: int, a: int, ph: int, c: int)
    requires a >= 1 && l == q1 * a + ph && y == q2 * a + ph && l < y && 0 <= c && c < a
    ensures l + c < y
{
    if q1 >= q2 {
        arith::mul_le(q2, q1, a);
    }
    arith::mul_le(q1 + 1, q2, a);
}

// `prove_aligned`: a value of stride `a * s` and phase `p` has stride `a` (the strides' common divisor) and
// phase `p % a`.
lemma bc_phase(l: int, i: int, a: int, s: int, p: int)
    requires a >= 1 && p >= 0 && l == i * (a * s) + p
    ensures l == (i * s + p / a) * a + p % a
{
    arith::div_mod(p, a);
}

// `quiet_step`, `reach_ok`: past a first member `x + o < n` (an index below its length), `x + o + d` stays in
// the type for `d <= 1`, and for `d < 8` where `n` is at most `isize::MAX`.
lemma bc_reach(x: int, o: int, n: int, d: int, m: int)
    requires x + o < n && n <= m && 0 <= d && (d <= 1 || n <= m / 2 && d < 8) && m >= 255
    ensures x + o + d <= m
{}

// `window_fact`: `x <= a - y` with `y <= a` gives `x + y <= a`, so the sum does not wrap.
lemma bc_window(x: int, y: int, a: int)
    requires 0 <= y && y <= a && x <= a - y
    ensures x + y <= a
{}

// `mid_shape`: a midpoint `lo + (x - lo) / c` (`c` at least 2) is at most `x` where `lo <= x`, below it where
// `lo < x`.
lemma bc_mid_div(lo: int, x: int, c: int)
    requires 0 <= lo && lo <= x && c >= 2
    ensures lo + (x - lo) / c <= x
    ensures !(lo < x) || lo + (x - lo) / c < x
{
    arith::div_mod(x - lo, c);
    arith::mul_le(2, c, (x - lo) / c);
}

// `mid_shape`: a midpoint `lo + ((x - lo) >> c)` (`c` at least 1) likewise.
lemma bc_mid_shr(lo: u64, x: u64, c: u64)
    requires lo <= x && c >= 1 && c < 64
    ensures lo + (x - lo >> c) <= x
    ensures !(lo < x) || lo + (x - lo >> c) < x
{}

// `mid_shape`: a midpoint `(lo + x) / c` of the wrapped sum (`c` at least 2) likewise: a sum that wraps is
// below `x`.
lemma bc_mid_sum(lo: int, x: int, c: int, m: int)
    requires 0 <= lo && lo <= x && x <= m && c >= 2
    ensures (lo + x) % (m + 1) / c <= x
    ensures !(lo < x) || (lo + x) % (m + 1) / c < x
{
    let s = lo + x;
    let mm = m + 1;
    if s <= m {
        arith::mod_unique(s, 0, s, mm);
    } else {
        arith::mod_unique(s, 1, s - mm, mm);
    }
    let r = s % mm;
    arith::div_mod(r, c);
    arith::mul_le(2, c, r / c);
}

// `iv_scan`: a step `k` up from a test `l + d < y` with `d >= k - 1` (or `l + d <= y` with `d >= k`) leaves
// `l + k <= y`: by induction over the iterations, `entry <= l <= y` at the header where the entry meets it.
lemma bc_iv_up(l: int, d: int, k: int, y: int, e: int)
    requires e <= l && k >= 1 && (l + d < y && d >= k - 1 || l + d <= y && d >= k)
    ensures e <= l + k && l + k <= y
{}

// `iv_scan`: a step down by 1 past a test `l > lo` (or `l != 0`, unsigned) does not wrap and keeps
// `l <= entry`.
lemma bc_iv_down(l: int, lo: int, e: int)
    requires 0 <= lo && l <= e && (l > lo || l != 0 && l >= 0)
    ensures 0 <= l - 1 && l - 1 <= e
{}

// `iv_bound_write`: a write `x % n` (`n` at least 1) is below `n`; `x & m` is at most `m`.
lemma bc_iv_bound(x: u64, n: u64, m: u64)
    requires n >= 1
    ensures x % n < n && (x & m) <= m
{}

// `cond_facts`: the false edge of `a < b` gives `b <= a`; an equality two `<=`; `x != 0` for an unsigned `x`
// gives `0 < x`; `a != b` where `a <= b` gives `a < b`.
lemma bc_cond(a: int, b: int)
    ensures a < b || b <= a
    ensures !(a == b) || a <= b && b <= a
    ensures !(a != b && a <= b) || a < b
    ensures !(0 <= a && a != 0) || 0 < a
{}

// `statement`, `cond_key_facts`: `l = x % c` (`c` at least 1) gives `x - l <= x`, a multiple of `c`; `IN_CHUNK`'s
// `l <= e` passes a bound `i < l` on to `e`.
lemma bc_rem_align(x: int, c: int, i: int, e: int)
    requires x >= 0 && c >= 1
    ensures x - x % c <= x && x - x % c == x / c * c
    ensures !(i < x % c && x % c <= e) || i < e
{
    arith::div_mod(x, c);
}

// `try_widen`: `IN_GROUP_FITS(a, b, w)` true gives `a + k < b` for every `k < w` (from `a + w <= b`).
lemma bc_group_fits(a: int, b: int, w: int, k: int)
    requires a + w <= b && 0 <= k && k < w
    ensures a + k < b
{}

// Affine scaled index from division: `i < num / d` with `1 <= a <= d` gives `a * i + r < num` for `0 <= r < a`.
lemma bc_mul_div(i: int, a: int, d: int, num: int, r: int)
    requires 0 <= i && 1 <= a && a <= d && 0 <= num && i < num / d && 0 <= r && r < a
    ensures 0 <= a * i + r && a * i + r < num
{
    arith::div_mod(num, d);
    arith::mul_le(i + 1, num / d, d);
    arith::mul_le(a, d, i + 1);
}

// Affine scaled index with offset: `i < (len - b) / d` with `1 <= a <= d` and `0 <= b <= len` gives
// `a * i + r < len` for `0 <= r < a + b`.
lemma bc_mul_div_off(i: int, a: int, d: int, len: int, b: int, r: int)
    requires 0 <= i && 1 <= a && a <= d && 0 <= b && b <= len && i < (len - b) / d && 0 <= r && r < a + b
    ensures 0 <= a * i + r && a * i + r < len
{
    let num = len - b;
    arith::div_mod(num, d);
    arith::mul_le(i + 1, num / d, d);
    arith::mul_le(a, d, i + 1);
}

// Affine scaled index from product bound: `i < n` and `a * n <= len` gives `a * i + r < len` for `0 <= r < a`.
lemma bc_mul_bound(i: int, n: int, a: int, len: int, r: int)
    requires 0 <= i && i < n && 1 <= a && a * n <= len && 0 <= r && r < a
    ensures 0 <= a * i + r && a * i + r < len
{
    arith::mul_le(i + 1, n, a);
}

// Quotient scaled back down: `(n / a) * a <= n`.
lemma bc_div_mul_le(n: int, a: int)
    requires 0 <= n && 1 <= a
    ensures 0 <= n / a * a && n / a * a <= n
{
    arith::div_mod(n, a);
}

// Unsigned shift-right then shift-left never exceeds the original value.
lemma bc_shr_shl_le(n: u64, k: u64)
    requires k < 64
    ensures n >> k << k <= n
{}

// Unsigned shift-scaled index: `i < (n >> k)` and `r < (1 << k)` implies `(i << k) + r < n` with no wrap.
lemma bc_shr_mul(i: u64, n: u64, k: u64, r: u64)
    requires k >= 1 && k < 64 && i < n >> k && r < 1u64 << k
    ensures i << k <= ~0u64 - r && (i << k) + r < n
{
    let q = n >> k;
    bc_shr_shl_le(n, k);
    assert(i + 1 <= q);
    assert(i + 1 << k <= q << k);
}

// Strict unsigned subtraction: `1 <= b <= a` gives `0 <= a - b < a`.
lemma bc_sub_strict(a: int, b: int)
    requires 1 <= b && b <= a
    ensures 0 <= a - b && a - b < a
{}

// Relative subslice offset: `0 <= lo <= i` preserves `<` and `<=` against `hi - lo`.
lemma bc_sub_diff(i: int, lo: int, hi: int)
    requires 0 <= lo && lo <= i
    ensures !(i < hi) || 0 <= i - lo && i - lo < hi - lo
    ensures !(i <= hi) || 0 <= i - lo && i - lo <= hi - lo
{}

// Same-base difference: `(x + oa) - (x + ob) == oa - ob`.
lemma bc_same_base_sub(x: int, oa: int, ob: int)
    requires oa >= ob
    ensures x + oa - (x + ob) == oa - ob && x + oa - (x + ob) >= 0
{}

// Strict window addition: `x < a - y` with `0 <= y <= a` gives `x + y < a` without wrap.
lemma bc_window_strict(x: int, y: int, a: int)
    requires 0 <= y && y <= a && x < a - y
    ensures x + y < a
{}

// Non-unit countdown IV: stepping down by `k >= 1` past `l >= k` (or `l > k - 1`) stays in `[0, e]`.
lemma bc_iv_down_k(l: int, k: int, lo: int, e: int)
    requires k >= 1 && l <= e && (l >= lo && lo >= k || l > lo && lo >= k - 1)
    ensures 0 <= l - k && l - k < l && l - k <= e
{}

// Non-unit step-up IV wrap-safety: `l < y <= m - k + 1` keeps `l + k` in `[e, m]`.
lemma bc_iv_up_nowrap(l: int, k: int, y: int, e: int, m: int)
    requires 0 <= e && e <= l && l < y && k >= 1 && y <= m - k + 1
    ensures e <= l + k && l + k <= m
{}

// Monotonicity of unsigned right shift against a constant upper bound.
lemma bc_shr_hi(x: u64, hi: u64, c: u64)
    requires x <= hi && c < 64
    ensures x >> c <= hi >> c
{}

// Monotonicity of non-negative division against a constant upper bound.
lemma bc_div_hi(x: int, hi: int, c: int)
    requires 0 <= x && x <= hi && c >= 1
    ensures 0 <= x / c && x / c <= hi / c
{
    arith::div_mod(x, c);
    arith::div_mod(hi, c);
    if x / c > hi / c {
        arith::mul_le(hi / c + 1, x / c, c);
    }
}

// Unsigned narrowing truncation never exceeds the source value: `x % 2^w <= x`.
lemma bc_narrow_uns(x: int, w: nat)
    requires 0 <= x
    ensures 0 <= x % arith::pow2(w) && x % arith::pow2(w) <= x
{
    let p = arith::pow2(w);
    arith::pow2_pos(w);
    arith::div_mod(x, p);
}

// Signed cast of an unsigned length: if `0 <= i` and `i < (l as Signed<w>)` (or `<=`), then `i < l` (`<= l`).
lemma bc_signed_cast_bound(l: int, i: int, w: nat)
    requires 0 <= l && w >= 1 && 0 <= i
    ensures !(i < if l % arith::pow2(w) < arith::pow2(w - 1) {
        l % arith::pow2(w)
    } else {
        l % arith::pow2(w) - arith::pow2(w)
    }) || i < l
    ensures !(i <= if l % arith::pow2(w) < arith::pow2(w - 1) {
        l % arith::pow2(w)
    } else {
        l % arith::pow2(w) - arith::pow2(w)
    }) || i <= l
{
    let p = arith::pow2(w);
    arith::pow2_pos(w);
    arith::div_mod(l, p);
}

// Non-negative signed IV stepping up by 1 under `l < y <= smax` stays non-negative and within `smax`.
lemma bc_signed_iv_up(l: int, y: int, e: int, smax: int)
    requires 0 <= e && e <= l && l < y && y <= smax
    ensures 0 <= l + 1 && e <= l + 1 && l + 1 <= y && l + 1 <= smax
{}

// `phi_facts`: two-branch min and max joins (covering both local and constant operands).
lemma bc_phi_minmax(a: int, b: int, r: int)
    ensures !(a < b && r == a || !(a < b) && r == b) || r <= a && r <= b
    ensures !(a <= b && r == a || !(a <= b) && r == b) || r <= a && r <= b
    ensures !(a < b && r == b || !(a < b) && r == a) || a <= r && b <= r
    ensures !(a <= b && r == b || !(a <= b) && r == a) || a <= r && b <= r
{}

// `phi_facts`: one-sided clamp join (`if x >= b { x = w }` or `if x < b { x = w }`).
lemma bc_phi_clamp(x: int, w: int, b: int, r: int)
    ensures !(x < b && r == x || !(x < b) && r == w && w < b) || r < b
    ensures !(x <= b && r == x || !(x <= b) && r == w && w <= b) || r <= b
    ensures !(b <= x && r == x || !(b <= x) && r == w && b <= w) || b <= r
{}

// `cond_key_facts`: boolean conjunction true and disjunction false decompose to both sides.
lemma bc_cond_bool(a: bool, b: bool)
    ensures !(a && b) || a && b
    ensures !!(a || b) || !a && !b
{}

// Exhaustive switch arms `0..k` on a non-negative scrutinee imply `k <= x` on the default arm.
lemma bc_switch_default(x: int, k: int)
    requires 0 <= x && k >= 1 && forall v in 0..k { x != v }
    ensures k <= x
{}

// Dominated prior check (`x < len` and `j <= x`) and transitive subslice chain (`lo <= i < hi <= len`).
lemma bc_dominance_prior(lo: int, i: int, hi: int, len: int)
    ensures !(i <= hi && hi < len) || i < len
    ensures !(lo <= i && i < hi && hi <= len) || i < len && lo <= len
{}

// Unsigned division/remainder safety: a divisor of at least 1 is non-zero.
lemma bc_div_uns(b: int)
    requires b >= 1
    ensures b != 0
{}

// Signed division/remainder safety: `b >= 1`, `b <= -2`, or `b != 0 && a > smin` avoids both `/ 0` and `MIN / -1`.
lemma bc_div_signed(a: int, b: int, smin: int)
    requires smin < 0
    ensures !(b >= 1) || b != 0 && !(a == smin && b == -1)
    ensures !(b <= -2) || b != 0 && !(a == smin && b == -1)
    ensures !(b != 0 && a > smin) || b != 0 && !(a == smin && b == -1)
{}

// Shift-count safety: `0 <= c <= hi < bits` implies `0 <= c < bits`.
lemma bc_shift_safe(c: int, hi: int, bits: int)
    requires 0 <= c && c <= hi && hi < bits
    ensures 0 <= c && c < bits
{}

// Unsigned addition overflow safety from upper bounds `a <= ah`, `b <= bh`, `ah <= m - bh`.
lemma bc_add_uns_safe(a: int, b: int, ah: int, bh: int, m: int)
    requires 0 <= a && a <= ah && 0 <= b && b <= bh && ah <= m - bh
    ensures 0 <= a + b && a + b <= m
{}

// Unit step overflow safety for signed or unsigned integers: `lo <= a < y <= hi` gives `lo <= a + 1 <= hi`,
// and `lo <= y < a <= hi` gives `lo <= a - 1 <= hi`.
lemma bc_step_safe(a: int, y: int, lo: int, hi: int)
    ensures !(lo <= a && a < y && y <= hi) || lo <= a + 1 && a + 1 <= hi
    ensures !(lo <= y && y < a && a <= hi) || lo <= a - 1 && a - 1 <= hi
{}

// Unsigned subtraction underflow safety: `0 <= b <= a <= m` keeps `a - b` in `[0, m]`.
lemma bc_sub_uns_safe(a: int, b: int, m: int)
    requires 0 <= b && b <= a && a <= m
    ensures 0 <= a - b && a - b <= m
{}

// Unsigned multiplication overflow safety: `a <= ah`, `b <= bh`, and `bh == 0 || ah <= m / bh` keeps `a * b <= m`.
lemma bc_mul_uns_safe(a: int, b: int, ah: int, bh: int, m: int)
    requires 0 <= a && a <= ah && 0 <= b && b <= bh && m >= 0 && (bh == 0 || ah <= m / bh)
    ensures 0 <= a * b && a * b <= m
{
    if bh > 0 {
        arith::div_mod(m, bh);
        arith::mul_le(a, ah, b);
        arith::mul_le(b, bh, ah);
        arith::mul_le(ah, m / bh, bh);
    }
}

// Signed interval arithmetic overflow safety for `+`, `-`, and `*` (four-corner product envelope).
lemma bc_signed_arith_safe(a: int, b: int, al: int, ah: int, bl: int, bh: int, smin: int, smax: int)
    requires al <= a && a <= ah && bl <= b && b <= bh
    ensures !(smin <= al + bl && ah + bh <= smax) || smin <= a + b && a + b <= smax
    ensures !(smin <= al - bh && ah - bl <= smax) || smin <= a - b && a - b <= smax
    ensures !(smin <= al * bl && al * bl <= smax && smin <= al * bh && al * bh <= smax && smin <= ah * bl && ah * bl <= smax && smin <= ah * bh && ah * bh <= smax) || smin <= a * b && a * b <= smax
{
    if b >= 0 {
        arith::mul_le(al, a, b);
        arith::mul_le(a, ah, b);
        if al >= 0 {
            arith::mul_le(bl, b, al);
        } else {
            arith::mul_le(b, bh, 0 - al);
        }
        if ah >= 0 {
            arith::mul_le(b, bh, ah);
        } else {
            arith::mul_le(bl, b, 0 - ah);
        }
    } else {
        arith::mul_le(al, a, 0 - b);
        arith::mul_le(a, ah, 0 - b);
        if ah >= 0 {
            arith::mul_le(bl, b, ah);
        } else {
            arith::mul_le(b, bh, 0 - ah);
        }
        if al >= 0 {
            arith::mul_le(b, bh, al);
        } else {
            arith::mul_le(bl, b, 0 - al);
        }
    }
}

// Immutable `const` item integer literal resolves to its exact value (`const_item_val`).
lemma bc_const_item(x: int, c: int, off: int)
    requires x == c
    ensures x + off == c + off
{}

// Induction variable starting at a multiple of `stride` and stepping by `stride` stays a multiple (`iv_facts`).
lemma bc_iv_stride(init: int, q: int, stride: int, n: int)
    requires stride >= 2 && init >= 0 && init % stride == 0 && q == init / stride && n >= 0
    ensures init == q * stride && init + n * stride == (q + n) * stride
{
    arith::div_mod(init, stride);
}

// Aligned unsigned step loop cannot wrap (`iv_try`): `i % k == 0 && y % k == 0 && i < y ==> i + k <= y`.
lemma bc_iv_aligned_nowrap(i: u64, y: u64, k: u64)
    requires k >= 2 && i % k == 0 && y % k == 0 && i < y
    ensures i <= u64::MAX - k && i + k <= y
{
    let qi = i / k;
    let qy = y / k;
    assert(qi * k == i);
    assert(qy * k == y);
    assert(qi < qy);
    assert(qi + 1 <= qy);
    assert((qi + 1) * k <= qy * k);
}

// Forward join intersection of invariant facts (`join_intersect` Case A): a bound holding on both
// predecessors holds after the join; weakening `<` + `<=` yields `<=`.
lemma bc_join_intersect(c: bool, x: int, y: int)
    requires (c ==> x < y) && (!c ==> x <= y)
    ensures x <= y
{}

// Forward join intersection of merged-local facts (`join_intersect` Case B): if every arm assigns
// a value `< y` (or `<= y`) to `x` against an arm-invariant bound `y`, the merged value satisfies it.
lemma bc_join_merged_local(c: bool, x1: int, x2: int, y: int)
    requires x1 < y && x2 < y
    ensures if c {
        x1
    } else {
        x2
    } < y
{}

// Forward join intersection of merged-local constant bounds (`join_intersect` Case C):
// if arm 1 bounds `x1 <= c1` and arm 2 bounds `x2 <= c2`, the merged value satisfies `x <= max(c1, c2)`.
lemma bc_join_const_max(c: bool, x1: int, x2: int, c1: int, c2: int)
    requires x1 <= c1 && x2 <= c2
    ensures if c {
        x1
    } else {
        x2
    } <= if c1 >= c2 {
        c1
    } else {
        c2
    }
{}

// Shift-bound dominance (`statement`): after a checked shift of width `w` succeeds, the shift count
// satisfies `0 <= s < w`, so indexing an array of length `>= w` is in bounds.
lemma bc_shift_dom_bound(s: int, w: int, len: int)
    requires 0 <= s && s < w && w <= len
    ensures 0 <= s && s < len
{}

// Exact unsigned narrowing cast (`statement`): if `0 <= x < 2^dw`, truncating `x` to `dw` bits
// preserves its exact value (`x % 2^dw == x`).
lemma bc_trunc_exact_bound(x: int, mod_w: int)
    requires 0 <= x && x < mod_w
    ensures x % mod_w == x
{}

// Proved `requires` entry-range import (`import_entry_ranges`): `lo <= x <= hi` bounds `x`.
lemma bc_entry_range(x: int, lo: int, hi: int, len: int)
    requires lo <= x && x <= hi && hi < len
    ensures lo <= x && x < len
{}

// Conditional guarded counter (`iv_scan`, `iv_try`): incrementing `l` by 1 only inside a `l < y`
// guard preserves `entry <= l <= y` at header and exits.
lemma bc_iv_cond_up(entry: int, l: int, y: int, inc: bool)
    requires entry <= l && l <= y && (inc ==> l < y)
    ensures entry <= if inc {
        l + 1
    } else {
        l
    } && if inc {
        l + 1
    } else {
        l
    } <= y
{}

// Slow counter / write cursor (`iv_scan`, `iv_facts`): incrementing `w` by 1 at most once per
// iteration while `m < y` preserves `w <= m <= y`.
lemma bc_slow_iv_le(w: int, m: int, y: int, inc: bool)
    requires 0 <= w && w <= m && m < y
    ensures if inc {
        w + 1
    } else {
        w
    } <= m + 1 && if inc {
        w + 1
    } else {
        w
    } <= y
{}

// Bounded-offset window addition (`window_fact`): `0 <= x <= m` with `y + k <= a` (`k > m`) or
// `y + k < a` (`k >= m`) gives `x + y < a`.
lemma bc_window_off(x: int, y: int, a: int, m: int, k: int)
    requires 0 <= x && 0 <= y
    ensures !(x <= m && (k > m && y + k <= a || k >= m && y + k < a)) || x + y < a
{}
