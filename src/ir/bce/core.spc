// Bounds-check elimination state, facts, and core check provers.
import ir::bce::pass as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import ir::facts as fx;
import ir::layout as lay;
import module::loader as loader;
import stdlib;
import utils::opt_report as optr;

/// Retained-check reason indices into `BceStats.reasons` (report order).
pub(package) const BR_UNKNOWN_INDEX: u8 = 0;
pub(package) const BR_UNKNOWN_LENGTH: u8 = 1;
pub(package) const BR_OVERFLOW_UNKNOWN: u8 = 2;
pub(package) const BR_JOIN_LOST_FACT: u8 = 3;
pub(package) const BR_RESOURCE_LIMIT: u8 = 4;
pub(package) const BR_WIDENED: u8 = 5; /// index interval lost to loop-header widening
pub(package) const BR_COUNT: usize = 6;

/// Per-body bounds-check elimination counters: checks seen/eliminated/coalesced, folded branches, and `BR_*` failure tallies.
pub(package) struct BceStats {
    pub(package) total: u32,
    pub(package) removed: u32,
    pub(package) ranges_total: u32,
    pub(package) ranges_removed: u32,
    pub(package) coalesced: u32,
    pub(package) folded: u32,
    pub(package) sig_kept: u32,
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

/// Branch-derived or established inequality (`kind == 0`: `idx < len`; `kind == 1`: `idx <= len`).
/// Fields are ordered by descending size (8, 4, 1 bytes) to eliminate interior padding.
pub(package) struct Fact {
    pub(package) ic: i64,
    pub(package) ioff: i64,
    pub(package) ln_off: i64,
    pub(package) lc: i64,
    pub(package) il: u32,
    pub(package) iv: u32,
    pub(package) ln_l: u32,
    pub(package) ln_v: u32,
    pub(package) lp: u32,
    pub(package) lp_hg: u32,
    pub(package) lp_bg: u32,
    pub(package) lp_pg: u32,
    pub(package) lp_fg: u32,
    pub(package) lp_xv: u32,
    pub(package) ip: u32,
    pub(package) kind: u8,
    pub(package) iconst: bool,
    pub(package) ln_ok: bool,
    pub(package) lp_ok: bool,
    pub(package) lconst: bool,
}

pub(module) const MAX_EDGE_FACTS: usize = 96;
pub(module) const CMAX: i64 = 1i64 << 40;
const CMIN: i64 = 0 - CMAX;
pub(module) const IV_BLOCKS_MAX: usize = 512;
pub(module) const IV_MAX: usize = 8;
pub(module) const SIDE_MAX: u32 = 8;
const PVALS_MAX: usize = 64;
const MAX_TOTAL_FACTS: usize = 16384;

/// Per-local length binding stamped with its owner local's version (`my_v`) so redefinitions
/// invalidate without sweeping; `fg` is compared only for heap-resident places.
pub(package) struct LenBind {
    pub(package) pl: u32,
    pub(package) hg: u32,
    pub(package) bg: u32,
    pub(package) pg: u32,
    pub(package) fg: u32,
    pub(package) xv: u32,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}
/// Version-stamped ordered comparison `dest(my_v) = (a < b)` (or `<=` when `le`), or `IN_GROUP_FITS` width `w`.
pub(package) struct CmpBind {
    pub(package) a: fx::VKey,
    pub(package) b: fx::VKey,
    pub(package) a_lp: LenBind,
    pub(package) b_lp: LenBind,
    pub(package) le: bool,
    pub(package) my_v: u32,
    pub(package) ok: bool,
    pub(package) w: i64, // > 0 for `IN_GROUP_FITS` width check
    pub(package) ao: u32, // raw operand `a` for fallback `prove_elem`
    pub(package) bo: u32, // raw operand `b` for fallback `prove_elem`
}

/// Version-stamped equality/inequality comparison `dest(my_v) = (a == b)` (or `!=` when `ne`).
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

/// Version-stamped unsigned difference `dest(my_v) = a - b` used to deduce `i + b <= a` window bounds.
pub(package) struct DiffBind {
    pub(package) a: fx::VKey,
    pub(package) b: fx::VKey,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}

/// Loop-header induction bound `l < nk` (or `l <= nk` when `!strict`) proven invariant for a single loop.
pub(package) struct IvBound {
    pub(package) nk: fx::VKey,
    pub(package) l: u32,
    pub(package) strict: bool,
}

/// Candidate monotonic induction variable `l` stepped by `step` (`+1` or `-1`) against upper bound `yk`/`ylp`.
pub(package) struct IvCand {
    pub(package) yk: fx::VKey,
    pub(package) ek: fx::VKey, // pre-loop initial value key of `l`
    pub(package) ylp: LenBind,
    pub(package) yop: u32,
    pub(package) l: u32,
    pub(package) step: i64,
    pub(package) after: bool, // step occurs before the loop exit check
    pub(package) up: bool, // pre-loop initial value proven <= bound
}

/// Recorded `IN_CHUNK` result `l(my_v) <= e` linking chunk sub-lengths back to the outer slice length.
pub(package) struct ChunkBind {
    pub(package) e: fx::VKey,
    pub(package) e_lp: LenBind,
    pub(package) l: u32,
    pub(package) my_v: u32,
}

/// Version-stamped remainder `dest(my_v) = x % c` used to recognize aligned loop limits `x - (x % c)`.
pub(package) struct RemBind {
    pub(package) x: fx::VKey,
    pub(package) x_lp: LenBind,
    pub(package) c: i64,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}

/// Version-stamped alignment stride `dest(my_v) % st == 0` for `x - (x % st)` expressions.
pub(package) struct AlBind {
    pub(package) st: u64,
    pub(package) my_v: u32,
}

/// Cached length-place read `l(v)` bound to `LenBind`, enabling cross-statement length matching.
pub(package) struct LRead {
    pub(package) lb: LenBind,
    pub(package) l: u32,
    pub(package) v: u32,
}
pub(module) const LREADS_MAX: usize = 16;

/// Version- and place-generation-stamped slice/view aggregate binding mapping a view local to its source `LenBind`.
pub(package) struct ViewBind {
    pub(package) lb: LenBind,
    pub(package) my_v: u32,
    pub(package) my_pg: u32,
    pub(package) ok: bool,
}

/// Emission-lifetime BCE state pooled per worker in `DropCtx`; `run` resets per-body tables while
/// preserving vector capacities and flat `sbk_*` std-method caches across bodies.
pub(package) struct Bce {
    pub(package) fx: fx::Facts,
    pub(package) lenof: Vector<LenBind>,
    pub(package) viewof: Vector<ViewBind>,
    pub(package) glp: LenBind,
    pub(package) reads: Vector<u32>,
    pub(package) cmpof: Vector<CmpBind>,
    pub(package) remof: Vector<RemBind>,
    pub(package) diffof: Vector<DiffBind>,
    pub(package) eqof: Vector<EqBind>,
    pub(package) alof: Vector<AlBind>,
    pub(package) chunks: Vector<ChunkBind>,
    pub(package) lreads: Vector<LRead>,
    pub(package) iwant: bool,
    pub(package) itried: bool,
    pub(package) ialign: bool,
    pub(package) clens: Vector<LenBind>,
    pub(package) cur_blk: u32,
    pub(package) cur_sid: u32,
    pub(package) facts: Vector<Fact>,
    pub(package) in_facts: Vector<Fact>,
    pub(package) in_start: Vector<u32>,
    pub(package) in_len: Vector<u32>,
    pub(package) in_set: Vector<bool>,
    pub(package) out_start: Vector<u32>,
    pub(package) out_len: Vector<u32>,
    pub(package) out_set: Vector<bool>,
    pub(package) jdom: Vector<bool>,
    pub(package) doom: Vector<bool>,
    pub(package) pvals: Vector<LenBind>,
    pub(package) total_facts: usize,
    pub(package) limited: bool,
    pub(package) off: bool,
    pub(package) no_fold: bool,
    pub(package) no_widen: bool,
    pub(package) no_int: bool,
    pub(package) no_join: bool,
    pub(package) no_eq: bool,
    pub(package) no_off: bool,
    pub(package) no_iv: bool,
    pub(package) no_bnd: bool,
    pub(package) no_phi: bool,
    pub(package) traps: bool,
    pub(package) cp1: Vector<fx::VKey>,
    pub(package) cp2: Vector<fx::VKey>,
    pub(package) cp1b: Vector<u32>,
    pub(package) cp2b: Vector<u32>,
    pub(package) ivs: Vector<IvCand>,
    pub(package) ivw_s: Vector<u32>,
    pub(package) ivw_n: Vector<u32>,
    pub(package) ivw_b: Vector<u32>,
    pub(package) ivw_i: Vector<u32>,
    pub(package) ivin: Vector<u32>,
    pub(package) iv_stamp: u32,
    pub(package) ivm_s: Vector<u32>,
    pub(package) ivm_k: Vector<fx::VKey>,
    pub(package) ivm_n: Vector<u32>,
    pub(package) ivm_bad: Vector<bool>,
    pub(package) ivm_strict: Vector<bool>,
    pub(package) ivm_list: Vector<u32>,
    pub(package) ivb: Vector<IvBound>,
    pub(package) cwritten: Vector<u32>,
    pub(package) cstamp: u32,
    pub(package) la_dest: Vector<u32>,
    pub(package) la_off: Vector<i64>,
    pub(package) ll_dest: Vector<u32>,
    pub(package) ll_pl: Vector<u32>,
    pub(package) rf_dest: Vector<u32>,
    pub(package) rf_pl: Vector<u32>,
    pub(package) wsized: bool,
    pub(package) lay: lay::Svc,
    pub(package) lay_used: bool,
    pub(package) rep: *const optr::Report,
    pub(package) rep_fn: String,
    pub(package) rep_batch: Vector<optr::Entry>,
    pub(package) sbk_pkg: *const loader::Package,
    pub(package) sbk_mod_off: Vector<u32>,
    pub(package) sbk_mod_len: Vector<u32>,
    pub(package) sbk_flat: Vector<u8>,
}

pub(module) const fn stay_rel(op: u8, side: u32, stay: bool) u8 {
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

pub(module) const fn same_key(a: &fx::VKey, b: &fx::VKey) bool {
    if a.is_const || b.is_const {
        return a.is_const && b.is_const && a.c == b.c;
    }
    return a.is_local && b.is_local && a.l == b.l && a.v == b.v && a.off == b.off;
}

pub(module) const fn key_fact_lp(kind: u8, ik: &fx::VKey, lk: &fx::VKey, lp: &LenBind) Fact {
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

pub(module) const fn key_fact(kind: u8, ik: &fx::VKey, lk: &fx::VKey) Fact {
    let lp = lenbind_none();
    return key_fact_lp(kind, ik, lk, &lp);
}

pub(module) const fn bool_target(b: &ir::CoreBody, t: &ir::Terminator, v: bool) u32 {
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

pub(module) const fn fact_lp(f: &Fact) LenBind {
    return LenBind { pl: f.lp, hg: f.lp_hg, bg: f.lp_bg, pg: f.lp_pg, fg: f.lp_fg, xv: f.lp_xv, my_v: 0, ok: f.lp_ok };
}

pub(module) const fn lenbind_none() LenBind {
    return LenBind { pl: 0, hg: 0, bg: 0, pg: 0, fg: 0, xv: ir::IR_NONE, my_v: 0, ok: false };
}

pub(module) const fn lenbind_at(lb: LenBind, my_v: u32) LenBind {
    let mut x = lb;
    x.my_v = my_v;
    return x;
}

pub(module) const fn viewbind_none() ViewBind {
    return ViewBind { lb: lenbind_none(), my_v: 0, my_pg: 0, ok: false };
}

extend Bce {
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

    pub(module) fn report_check(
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

    pub(module) fn lp_same(self: &Self, b: &ir::CoreBody, x: &LenBind, y: &LenBind) bool {
        return (x.hg == y.hg || !self.fx.reachable(b, x.pl)) && x.bg == y.bg && (self.fx.places_eq(b, x.pl, y.pl) || x.xv != ir::IR_NONE && x.xv == y.xv && self.fx.places_eq_index(
            b,
            x.pl,
            y.pl,
        )) && self.fx.path_alive(b, x.pl, x.pg, y.pg) && (x.fg == y.fg || !self.fx.resident(b, x.pl));
    }

    pub(module) const fn vkey(self: &Self, b: &ir::CoreBody, opid: u32) fx::VKey {
        return self.fx.vkey(b, opid);
    }

    pub(module) const fn vkey_c(self: &Self, b: &ir::CoreBody, opid: u32) fx::VKey {
        return self.fx.vkey_w(b, opid, &self.cwritten, self.cstamp, true);
    }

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

    pub(module) const fn array_extent(self: &Self, b: &ir::CoreBody, lk: &fx::VKey) fx::VKey {
        if lk.is_local && lk.off == 0 {
            let cl = self.const_len_of(b, lk.l);
            if cl > 0 && cl <= CMAX {
                return fx::VKey { is_const: true, c: cl, is_local: false, l: 0, v: 0, off: 0 };
            }
        }
        return *lk;
    }

    pub(module) const fn len_place_of(self: &Self, l: u32) LenBind {
        let lb = *self.lenof.at(l as usize);
        if lb.ok && lb.my_v == self.fx.ver(l) {
            return lb;
        }
        return lenbind_none();
    }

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

    pub(module) const fn view_len_capture(self: &Self, b: &ir::CoreBody, pl: u32, my_v: u32) LenBind {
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

    pub(module) fn oper_len_lp(self: &mut Self, b: &mut ir::CoreBody, opid: u32) LenBind {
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
            if !self.int_ty(b, last.ty) {
                return lenbind_none();
            }
            return self.len_capture(b, op.data, 0);
        }
        if p.proj_len != 2 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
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

    pub(module) fn fold_proved(
        self: &Self,
        b: &ir::CoreBody,
        ik: &fx::VKey,
        lk: &fx::VKey,
        l_lp: &LenBind,
        need_le: bool,
    ) bool {
        if !ik.is_const && !ik.is_local {
            return false;
        }
        if need_le && ik.is_const && ik.c == 0 && lk.is_local && lk.off == 0 {
            let t = b.local(lk.l).ty;
            if t != TYPE_NONE {
                let y = *self.fx.p().module_ast_const(b.module).type_at(t);
                if y.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y.builtin()) {
                    return true;
                }
            }
        }
        if ik.is_const && ik.c >= 0 && ik.c <= CMAX && lk.is_local && self.sum_ok(b, lk.l, lk.v, lk.off) {
            let lo = self.lower_of(b, lk.l, lk.v);
            if lo > CMIN && lo + lk.off >= ik.c + pick(need_le, 0i64, 1i64) {
                return true;
            }
        }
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
                continue;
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

    pub(module) fn const_hi(self: &Self, b: &ir::CoreBody, l: u32, v: u32, off: i64, hops: u32) i64 {
        let mut hi = CMAX + 1;
        let mut hx = CMAX + 1;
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

    fn const_lt(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, lk: &fx::VKey, l_lp: &LenBind, le: bool) bool {
        if !ik.is_local {
            return false;
        }
        let hi = self.const_hi(b, ik.l, ik.v, ik.off, 1);
        if hi > CMAX || !self.uns_ty(b, b.local(ik.l).ty) && self.lower_of(b, ik.l, ik.v) + ik.off < 0 {
            return false;
        }
        let need: i64 = pick(le, 0, 1);
        if lk.is_const {
            return hi + need <= lk.c;
        }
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

    fn offset_lt(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, lk: &fx::VKey, l_lp: &LenBind, le: bool) bool {
        if !ik.is_local {
            return false;
        }
        let need: i64 = if le {
            0
        } else {
            1
        };
        if lk.is_local && lk.l == ik.l && lk.v == ik.v {
            return ik.off + need <= lk.off && self.sum_ok(b, ik.l, ik.v, ik.off) && self.sum_ok(b, lk.l, lk.v, lk.off);
        }
        if !self.sum_ok(b, ik.l, ik.v, ik.off) || lk.is_local && !self.sum_ok(b, lk.l, lk.v, lk.off) {
            return false;
        }
        if lk.off == 0 && l_lp.ok && ik.off + need <= 0 {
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
            let mut gap: i64 = 0;
            let flp = fact_lp(&f);
            if lk.is_local && f.ln_ok && f.ln_l == lk.l && f.ln_v == lk.v {
                gap = lk.off - f.ln_off;
            } else if !(lk.off == 0 && f.ln_off == 0 && f.lp_ok && l_lp.ok && self.lp_same(b, l_lp, &flp)) {
                continue;
            }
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

    pub(module) fn sum_ok(self: &Self, b: &ir::CoreBody, l: u32, v: u32, off: i64) bool {
        return self.traps || self.nowrap(b, l, v, off);
    }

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
        if self.fx.ion && self.fx.ver(l) == v && self.uns_ty(b, b.local(l).ty) {
            let it = self.fx.ilocal(l);
            if !it.ln && !it.hn && it.hi <= ~0u64 - off as u64 {
                return true;
            }
        }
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

    pub(module) fn sized_view(self: &Self, b: &ir::CoreBody, pl: u32) bool {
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

    pub(module) fn lower_of(self: &Self, b: &ir::CoreBody, l: u32, v: u32) i64 {
        let uns = self.uns_ty(b, b.local(l).ty);
        let mut lo = pick(uns, 0i64, CMIN);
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

    pub(module) fn callee_noreturn(self: &Self, d: DefId) bool {
        let pk = self.fx.p();
        if d.node == NODE_NONE || d.module as usize >= pk.modules.len() || !pk.modules.at(d.module as usize).has_ast {
            return false;
        }
        return pk.module_ast_const(d.module).attr_of(d.node, AttrKind::ATTR_NORETURN) != null;
    }

    pub(module) const fn doomed_panic(self: &Self, blk0: u32) bool {
        return self.doom[blk0 as usize];
    }

    pub(module) fn doom_scan(self: &Self, b: &ir::CoreBody, blk0: u32) bool {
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
                    return false;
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

    pub(module) const fn fold_site(self: &Self, b: &ir::CoreBody, blk: u32) bool {
        let t = &b.block(blk).term;
        if t.kind != ir::TM_SWITCH || t.sw_len != 1 || t.a == ir::IR_NONE || b.switch_pair(t.sw_start as usize) >> 32 != 1 {
            return false;
        }
        return self.doomed_panic((b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32) || self.doomed_panic(t.t0);
    }

    pub(module) const fn fold_to(
        self: &Self,
        b: &mut ir::CoreBody,
        blk: u32,
        t: &mut ir::Terminator,
        dir: u32,
        st: &mut BceStats,
    ) {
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

    pub(module) fn eq_always(self: &Self, b: &ir::CoreBody, eb: &EqBind, v: bool) bool {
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

    pub(module) fn place_fact(self: &mut Self, le: bool, p: &LenBind, rk: &fx::VKey, rlp: &LenBind, st0: usize) {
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

    const fn lp_same_at(self: &Self, x: &LenBind, y: &LenBind) bool {
        return x.pl == y.pl && x.hg == y.hg && x.bg == y.bg && x.pg == y.pg && x.fg == y.fg && x.xv == y.xv;
    }

    pub(module) fn place_read(self: &mut Self, b: &ir::CoreBody, rp: &LenBind, d: u32, dv: u32) {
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

    pub(module) const fn note_copy(self: &mut Self, l: u32, k: &fx::VKey) {
        if self.cp1b[l as usize] == self.cur_blk {
            self.cp1.set(l as usize, *k);
            return;
        }
        self.cp2.set(l as usize, self.cp1[l as usize]);
        self.cp2b.set(l as usize, self.cp1b[l as usize]);
        self.cp1.set(l as usize, *k);
        self.cp1b.set(l as usize, self.cur_blk);
    }

    pub(module) fn rename_facts(self: &mut Self, l: u32, v: u32, d: u32, dv: u32) {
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

    pub(module) fn stmt_fact(self: &mut Self, kind: u8, ik: &fx::VKey, lk: &fx::VKey, lp: &LenBind) {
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

    pub(module) fn push_fact(self: &mut Self, f: Fact) {
        if self.facts.len() >= MAX_EDGE_FACTS || self.total_facts >= MAX_TOTAL_FACTS {
            self.limited = true;
            return;
        }
        self.total_facts += 1;
        self.facts.push(f);
    }

    pub(module) fn fact_from_check(self: &mut Self, b: &ir::CoreBody, kind: u8, ik: fx::VKey, lop: u32) {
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
        self.push_fact(key_fact_lp(kind, &ik, &lk, &lp));
    }

    const fn idx_matches(self: &Self, f: &Fact, ik: &fx::VKey, allow_smaller_const: bool) bool {
        if ik.is_const && f.iconst {
            if allow_smaller_const {
                return ik.c >= 0 && ik.c <= f.ic;
            }
            return ik.c == f.ic;
        }
        if ik.is_local && !f.iconst {
            return f.il == ik.l && f.iv == ik.v && f.ioff == ik.off;
        }
        return false;
    }

    fn len_matches(self: &mut Self, b: &ir::CoreBody, f: &Fact, lop: u32) bool {
        let lk = self.vkey(b, lop);
        if lk.is_local && f.ln_ok && f.ln_l == lk.l && f.ln_v == lk.v && f.ln_off == lk.off {
            return true;
        }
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
        if !lk.is_local && !lk.is_const && self.glp.ok && f.lp_ok {
            let flp = fact_lp(f);
            if self.lp_same(b, &self.glp, &flp) {
                return true;
            }
        }
        return false;
    }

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

    pub(module) const fn int_local(self: &Self, b: &ir::CoreBody, l: u32) bool {
        return self.int_ty(b, b.local(l).ty);
    }

    pub(module) const fn op_local(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        return self.fx.whole_local(b, op.data);
    }

    pub(module) const fn uns_ty(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_int_width(y.builtin(), false) != 0 && bt_is_unsigned(y.builtin());
    }

    pub(module) const fn int_ty(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_int_width(y.builtin(), false) != 0;
    }

    pub(module) fn prove_elem(self: &mut Self, b: &ir::CoreBody, iop: u32, lop: u32, reason: &mut u8) bool {
        let ik = self.vkey(b, iop);
        let lk = self.vkey(b, lop);
        if ik.is_const && lk.is_const {
            if ik.c >= 0 && lk.c >= 0 && ik.c < lk.c {
                return true;
            }
            *reason = BR_OVERFLOW_UNKNOWN;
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
            let llp = self.lop_place(b, lop);
            if self.offset_lt(b, &ik, &lk, &llp, false) {
                return true;
            }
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
            let ck = self.array_extent(b, &lk);
            if ck.is_const && (self.narrow_below(b, &ik, ck.c) || self.const_lt(b, &ik, &ck, &llp, false)) {
                return true;
            }
        }
        if self.prove_aligned(b, &ik, lop) {
            return true;
        }
        if !self.ints_for(b, lop) {} else if self.int_le(b, iop, lop, true) {
            return true;
        } else if self.int_len_bound(b, iop, lop, true) {
            return true;
        } else if self.prove_aligned(b, &ik, lop) {
            return true;
        } else if !self.no_off {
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

    pub(module) fn narrow_below(self: &Self, b: &ir::CoreBody, ik: &fx::VKey, len: i64) bool {
        if !ik.is_local || ik.off != 0 {
            return false;
        }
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

    pub(module) fn prove_group(self: &mut Self, b: &ir::CoreBody, iop: u32, lop: u32, w: i64, reason: &mut u8) bool {
        let mut ik = self.vkey(b, iop);
        let lk = self.vkey(b, lop);
        if ik.is_const && lk.is_const {
            return ik.c >= 0 && lk.c >= 0 && ik.c <= lk.c && w <= lk.c - ik.c;
        }
        if !ik.is_local {
            return false;
        }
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

    pub(module) fn prove_range(self: &mut Self, b: &ir::CoreBody, sop: u32, eop: u32, lop: u32, reason: &mut u8) bool {
        let sk = self.vkey(b, sop);
        let ek = self.vkey(b, eop);
        let lk = self.vkey(b, lop);
        let mut e_le_l = false;
        if ek.is_local && lk.is_local && ek.l == lk.l && ek.v == lk.v && ek.off == lk.off {
            e_le_l = true;
        } else if ek.is_const && lk.is_const && ek.c >= 0 && ek.c <= lk.c {
            e_le_l = true;
        } else if ek.is_local && lk.is_local && ek.off == 0 && lk.off == 0 {
            let ep = self.len_place_of(ek.l);
            let lp = self.len_place_of(lk.l);
            if ep.ok && lp.ok && self.lp_same(b, &ep, &lp) {
                e_le_l = true;
            }
        } else if ek.is_const && lk.is_local && lk.off == 0 {
            let cl = self.const_len_of(b, lk.l);
            if cl >= 0 && ek.c >= 0 && ek.c <= cl {
                e_le_l = true;
            }
        }
        if !e_le_l {
            for i in 0..self.facts.len() {
                let f = *self.facts.at(i);
                if f.kind == 1 && self.idx_matches(&f, &ek, true) && self.len_matches(b, &f, lop) {
                    e_le_l = true;
                    break;
                }
            }
        }
        if !e_le_l {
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

    fn int_widened(self: &Self, b: &ir::CoreBody, iop: u32) bool {
        let mut w: u32 = 0;
        let mut sg = false;
        let f = self.fx.ival(b, iop, &mut w, &mut sg);
        return w != 0 && f.wid;
    }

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
            *ph = f.lo;
            if f.ln {
                *st = 1;
            }
            return;
        }
        *ph = f.ph;
    }

    fn prove_aligned(self: &mut Self, b: &ir::CoreBody, ik: &fx::VKey, lop: u32) bool {
        if !ik.is_local || ik.off < 0 {
            return false;
        }
        for i in 0..self.facts.len() {
            let f1 = *self.facts.at(i);
            if f1.iconst || f1.il != ik.l || f1.iv != ik.v || f1.ioff != 0 || !f1.ln_ok || f1.ln_off != 0 {
                continue;
            }
            let mut need_strict = false;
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
}
