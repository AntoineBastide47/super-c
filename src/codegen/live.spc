// Single-pass liveness, layout, folding, register-segment planning, and stack-slot coloring for
// native backends (TPDE-style, Schwarz/Kamm/Engelke 2025). Consumes a reducible LIR `Body`
// (checked by `lir::verify`, so `rpo[t] <= rpo[s]` iff back edge) and produces contiguous-loop /
// rare-last block layout, per-value live ranges, folded-op flags, `assign` register segments,
// and `place_slots` non-overlapping stack offsets.

import lir::ir as *;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;

/// Target-enabled instruction-folding bitmask flags (`Live.fold_ops`).
pub(package) const FOLD_CMP: u64 = 1;
pub(package) const FOLD_TST: u64 = 2;
pub(package) const FOLD_MADD: u64 = 4;
pub(package) const FOLD_UBFX: u64 = 8;
pub(package) const FOLD_ROT: u64 = 16;
pub(package) const FOLD_ROT_NARROW: u64 = 32;
pub(package) const FOLD_LEA: u64 = 64;
pub(package) const FOLD_CCMP: u64 = 128;
pub(package) const FOLD_SHAMT: u64 = 256;
pub(package) const FOLD_CSEL: u64 = 512;
pub(package) const FOLD_MULL: u64 = 1024;
pub(package) const FOLD_SHOP: u64 = 2048;
pub(package) const FOLD_FCMP: u64 = 4096;
pub(package) const FOLD_BLEN: u64 = 8192;
pub(package) const FOLD_SINC: u64 = 274877906944;
pub(package) const FOLD_WIDEN: u64 = 549755813888;
pub(package) const FOLD_SINK: u64 = 1099511627776;
pub(package) const FOLD_SHAMT_EXT: u64 = 2199023255552;
pub(package) const FOLD_RMW: u64 = 4398046511104;
pub(package) const FOLD_VSINK: u64 = 8796093022208;
pub(package) const FOLD_CARRY: u64 = 16384;
pub(package) const FOLD_FSEL: u64 = 32768;
pub(package) const FOLD_NOT: u64 = 65536;
pub(package) const FOLD_ANDN: u64 = 72057594037927936;
pub(package) const FOLD_BLS: u64 = 144115188075855872;
pub(package) const FOLD_MOVBE: u64 = 288230376151711744;
pub(package) const FOLD_LD3: u64 = 576460752303423488;
pub(package) const FOLD_PRED: u64 = 1152921504606846976;
pub(package) const FOLD_ZLANE: u64 = 4611686018427387904;
pub(package) const FOLD_XBFX: u64 = 131072;
pub(package) const FOLD_BFI: u64 = 262144;
pub(package) const FOLD_XIDX: u64 = 524288;
pub(package) const FOLD_LDOP: u64 = 1048576;
pub(package) const FOLD_ANY: u64 = 2097152;
pub(package) const FOLD_ANY_WIDE: u64 = 4194304;
pub(package) const FOLD_VMLA: u64 = 8388608;
pub(package) const FOLD_VSHIMM: u64 = 16777216;
pub(package) const FOLD_VSHIMM_WIDE: u64 = 33554432;
pub(package) const FOLD_VSHIMM_ALL: u64 = 67108864;
pub(package) const FOLD_XADDR: u64 = 134217728;
pub(package) const FOLD_BRCONJ: u64 = 268435456;
pub(package) const FOLD_VWADD: u64 = 536870912;
pub(package) const FOLD_TRUNC: u64 = 1073741824;
pub(package) const FOLD_TRUNC_ONCE: u64 = 4503599627370496;
pub(package) const FOLD_ADC: u64 = 2147483648;
pub(package) const FOLD_LANE: u64 = 4294967296;
pub(package) const FOLD_LANE_MUL: u64 = 8589934592;
pub(package) const FOLD_ZSHL: u64 = 17179869184;
pub(package) const FOLD_FREE_ZEXT: u64 = 68719476736;
pub(package) const FOLD_VSAD: u64 = 34359738368;
pub(package) const FOLD_LANE_PAIR: u64 = 137438953472;
pub(package) const FOLD_LANE0: u64 = 17592186044416;
pub(package) const FOLD_XBFX_EXT: u64 = 35184372088832;
pub(package) const FOLD_VLDOP: u64 = 70368744177664;
pub(package) const FOLD_ANY_BITS: u64 = 140737488355328;
pub(package) const FOLD_VCMEM: u64 = 281474976710656;
pub(package) const FOLD_VMUL: u64 = 562949953421312;
pub(package) const FOLD_ADDSUB: u64 = 1125899906842624;
pub(package) const FOLD_XUSE: u64 = 9007199254740992;
pub(package) const FOLD_ADDSUB_WIDE: u64 = 2251799813685248;
pub(package) const FOLD_VIEW: u64 = 18014398509481984;
pub(package) const FOLD_ZX32: u64 = 9223372036854775808;
pub(package) const FOLD_FJOIN: u64 = 36028797018963968;
pub(package) const FOLD_PAIR: u64 = 2305843009213693952;
pub(package) const CARRY_NONE: u8 = 0;
pub(package) const CARRY_LO: u8 = 1;
pub(package) const CARRY_PART: u8 = 2;
pub(package) const CARRY_ADC: u8 = 3;
pub(package) const CARRY_ADCS: u8 = 4;
pub(package) const CARRY_JOIN: u8 = 5;
pub(package) const CARRY_GAP: u8 = 6;
pub(package) const MASK_DEPTH: u32 = 8;
const LDOP_REACH: u32 = 32;
const LD3_REACH: u32 = 64;
pub(package) const WARM_CALLS: u32 = 4;
pub(package) const WARM_SIZE: u32 = 4096;

pub(package) const CS_NONE: u8 = 0;
pub(package) const CS_INC: u8 = 1;
pub(package) const CS_NEG: u8 = 2;
pub(package) const CS_NOT: u8 = 3;
const CCMP_MAX: u8 = 8;
const FOLD_DEPTH: u32 = 2 * CCMP_MAX as u32 + 2;
const SINK_DEPTH: u32 = 4;

pub(package) const fn free_conv(op: u8) bool {
    return op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST;
}

const FREQ_ENTRY: u64 = 1u64 << 20;
const FREQ_LOOP: u64 = 8;
const FREQ_SPLIT: u64 = 15;
const FREQ_MAX: u64 = 1u64 << 40;

pub(package) const WANT_CALLEE: u8 = 1;
pub(package) const WANT_SCRATCH: u8 = 2;
pub(package) const WANT_V: u8 = 4;
pub(package) const WANT_UPPER: u8 = 8;
pub(package) const WANT_WHOLE: u8 = 16;
pub(package) const WANT_REMAT: u8 = 32;

/// Per-block home-register count caps by class (`xc`/`xs`/`xj` GP callee/caller/joint; `vc`/`vs`/`vj`/`vu` FP).
pub(package) struct Caps {
    pub(package) xc: u32,
    pub(package) xs: u32,
    pub(package) xj: u32,
    pub(package) vc: u32,
    pub(package) vs: u32,
    pub(package) vj: u32,
    pub(package) vu: u32,
}

extend Caps as Copy {}

/// Reusable per-body analysis and register-segment plan shared across `a64gen`, `x64gen`, and `wasmgen`.
pub(package) struct Live {
    pub(package) order: Vector<u32>,
    pub(package) pos: Vector<u32>,
    pub(package) npred: Vector<u32>,
    pub(package) inner: Vector<u32>,
    pub(package) lend: Vector<u32>,
    pub(package) parent: Vector<u32>,
    pub(package) rare: Vector<bool>,
    pub(package) after: Vector<bool>,
    pub(package) def_blk: Vector<u32>,
    pub(package) pat: Vector<u32>,
    pub(package) preds: Vector<u32>,
    pub(package) ua: Vector<u32>,
    pub(package) un: Vector<u32>,
    pub(package) uv: Vector<Value>,
    pub(package) next: Vector<u32>,
    use_next: Vector<u32>,
    pub(package) end: Vector<u32>,
    pub(package) uses: Vector<u32>,
    pub(package) last: Vector<u32>,
    sole: Vector<u32>,
    rlast: Vector<u32>,
    op_at: Vector<u32>,
    by_op: Vector<u32>,
    op_cur: Vector<u32>,
    scan: Vector<u32>,
    iblk: Vector<u32>,
    iblk_ok: bool,
    iblk_asc: bool,
    ep_read: Vector<u32>,
    ep_gen: u32,
    ep_head: u32,
    ep_seen: Vector<bool>,
    ep_min: Vector<u32>,
    ep_min_ok: bool,
    past_id: Vector<u32>,
    past_in: Vector<u64>,
    past_def: Vector<u64>,
    past_w: u32,
    past_ok: bool,
    wpos: Vector<u32>,
    wn: Vector<u32>,
    pub(package) flag_of: Vector<u32>,
    pub(package) flag_inst: Vector<u32>,
    pub(package) clob_at: Vector<u32>,
    pub(package) clob_inst: Vector<u32>,
    pub(package) clob_mask: Vector<u64>,
    pub(package) bool_p: Vector<bool>,
    pub(package) late: Vector<u64>,
    pub(package) fold_max: u32,
    pub(package) pred_all: bool,
    pub(package) evex_bcst: bool,
    pub(package) pred_max: u32,
    pub(package) fold: Vector<bool>,
    pub(package) pfold: Vector<bool>,
    pub(package) xtrunc: Vector<bool>,
    pub(package) view: Vector<Value>,
    pub(package) wide: Vector<bool>,
    pub(package) sunk: Vector<bool>,
    pub(package) carry: Vector<u8>,
    pub(package) conj: Vector<u8>,
    pub(package) relay: Vector<u32>,
    pub(package) relayed: Vector<u64>,
    pub(package) slot_al: Vector<u32>,
    pub(package) slot_end: Vector<u32>,
    pub(package) spans: Spans,
    pub(package) relay_lo: Vector<u32>,
    pub(package) fold_ops: u64,
    pub(package) rmw_sym_inc: bool,
    pub(package) three: bool,
    pub(package) two: bool,
    pub(package) mem_params: u64,
    pub(package) ret_regs: u32,
    pub(package) ext_args: bool,
    pub(package) lane_narrow: bool,
    pub(package) in_place: bool,
    cnd: Vector<u32>,
    andu: Vector<u32>,
    xuse: Vector<u8>,
    pub(package) base: Vector<u32>,
    pub(package) freq: Vector<u64>,
    fmass: Vector<u64>,
    fby: Vector<u32>,
    fedges: Vector<u32>,
    start: Vector<u32>,
    stop: Vector<u32>,
    wt: Vector<u64>,
    au: Vector<u32>,
    cand: Vector<u64>,
    cnt: Vector<u32>,
    pub(package) seg_x: Vector<u32>, /// value index owned by each segment
    pub(package) seg_a: Vector<u32>, /// first layout position of each segment
    pub(package) seg_b: Vector<u32>, /// last layout position of each segment (inclusive)
    pub(package) sin_at: Vector<u32>, /// CSR offsets into `sin` per layout position (`len == order.len() + 1`)
    pub(package) sin: Vector<u32>, /// active segment indices per layout position (`gpool` true)
    pub(package) segd: Vector<bool>,
    pub(package) seg_mem: Vector<bool>, /// true when segmented value also requires a stack home outside its segments
    pub(package) seg_past: Vector<bool>,
    pub(package) seg_sink: Vector<bool>,
    pub(package) sunk_at: Vector<u32>,
    pub(package) sunk_ed: Vector<u32>,
    pub(package) sunk_s: Vector<u32>,
    pub(package) seg_r: Vector<u8>, /// assigned physical register per segment
    pub(package) bmask: Vector<u64>, /// per layout position: physical registers owned by plan segments (no temporaries)
    pub(package) solo: Vector<u64>, /// per layout position: `bmask` regs owned by one value and unwritten by outgoing edges
    multi: Vector<u64>,
    edge_busy: Vector<u64>,
    pub(package) rhint: Vector<u8>,
    pub(package) ch_at: Vector<u32>,
    pub(package) ch_val: Vector<u64>,
    pub(package) ch_pairs: Vector<u64>,
    pub(package) ch_freqs: Vector<u64>,
    pub(package) ch_cnt: Vector<u32>,
    pub(package) ch_cur: Vector<u32>,
    pub(package) cover: Vector<u32>,
    pub(package) part_in: Vector<u8>,
    pub(package) part_quiet: u64,
    pub(package) quiet_out: u64,
    pub(package) vseg: Vector<u32>,
    pub(package) vnext: Vector<u32>,
    sgen: u32,
    lgen: u32,
    lcache_x: u32,
    save: u64,
    thru: Vector<u64>,
    part: Vector<u64>,
    add_ok: Vector<u64>,
    part_any: Vector<u64>,
    pred_ec: Vector<u64>,
    pred_ec_ok: bool,
    lblk: Vector<u32>,
    lin: Vector<u32>,
    lout: Vector<u32>,
    lrd: Vector<u32>,
    lsel: Vector<u32>,
    lix: Vector<u32>,
    llo: Vector<u32>,
    lhi: Vector<u32>,
    lav: Vector<u64>,
    lnow: Vector<u64>,
    lcomp: Vector<u32>,
    lgain: Vector<u64>,
    lcost: Vector<u64>,
    lbad: Vector<bool>,
    lkeep: Vector<bool>,
    lbest: Vector<bool>,
    sul: Vector<u32>,
    hq: Vector<u64>,
    cs_defer: Vector<u32>,
    kw: Vector<u64>,
    kc: Vector<u32>,
    arr_of: Vector<u64>,
    arr_hi: Vector<u32>,
    pub(package) rhead: Vector<u32>,
    pub(package) rnext: Vector<u32>,
    emark: Vector<u32>,
    egen: u32,
    pub(package) greedy: bool,
    evict_cnt: Vector<u8>,
    seg_wt: Vector<u64>,
    seg_span: Vector<u32>,
    seg_loop: Vector<bool>,
    seg_lo: Vector<u32>,
    seg_hi: Vector<u32>,
    sp_at: Vector<u32>,
    sp_len: Vector<u32>,
    sp_q: Vector<u32>,
    sp_lo: Vector<u32>,
    sp_hi: Vector<u32>,
    rcount: Vector<u32>,
    requeue: Vector<u32>,
    ev_k: Vector<u32>,
    sp_ec: Vector<u64>,
    sp_bad: Vector<bool>,
    sp_ok: Vector<bool>,
    sp_keep2: Vector<bool>,
    sp_act: Vector<u32>,
    sp_sat: Vector<u32>,
    sp_succs: Vector<u32>,
    sp_pat: Vector<u32>,
    sp_preds: Vector<u32>,
    sp_pec: Vector<u64>,
    sp_ext_ec: Vector<u64>,
    sp_ext_bad: Vector<bool>,
    sp_late: Vector<u32>,
    sp_no_loop: Vector<bool>,
    lay_fdeg: Vector<u32>,
    lay_slot: Vector<u32>,
    lay_heaps: Vector<Vector<u64>>,
    ev: Vector<u32>,
    evb: Vector<u32>,
    rsig: Vector<u64>,
    rtop: Vector<u64>,
    rdone: Vector<u64>,
    pub(package) cfirst: Vector<u32>,
    pub(package) rcall: Vector<u32>,
    pub(package) rat: Vector<u32>,
    pub(package) clast: Vector<u32>,
    pub(package) vfirst: Vector<u32>,
    pub(package) vlast: Vector<u32>,
    pub(package) ccount: Vector<u32>,
    pub(package) wcount: Vector<u32>,
    pub(package) wfirst: Vector<u32>,
    pub(package) wlast: Vector<u32>,
    scand: Vector<bool>,
    smark: Vector<u32>,
    su_at: Vector<u32>,
    su: Vector<u32>,
    pub(package) gpool: Vector<bool>,
    pub(package) seg_at: Vector<u32>,
    kept: Vector<bool>,
    pub(package) jcap: Vector<u32>,
    pub(package) tcap: Vector<u32>,
    pub(package) scap: Vector<u32>,
    pub(package) vjcap: Vector<u32>,
    pub(package) avoid: u64,
    rr_gp: u8,
    rr_fp: u8,
    pub(package) rpo: Vector<u32>,
    succ: Vector<u32>,
    stack: Vector<u32>,
    work: Vector<u32>,
    pub(package) count: Vector<u32>,
    keys: Vector<u64>,
    rd: Vector<Value>,
    ru: Vector<Value>,
    tmp_seen: Vector<bool>,
    tmp_b1: Vector<bool>,
    tmp_b2: Vector<bool>,
    tmp_u32a: Vector<u32>,
    tmp_u32b: Vector<u32>,
    tmp_u32c: Vector<u32>,
    tmp_u64: Vector<u64>,
    tmp_out: Vector<u32>,
    tmp_es: Vector<u32>,
    rare_best: Vector<u32>,
    rare_sp: Vector<u32>,
}

extend Live {
    pub(package) const fn new() Live {
        return Live { ret_regs: NONE, save: SAVE_COST, ep_head: NONE, lcache_x: NONE };
    }

    pub(package) const fn vix(self: &Self, b: &Body, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return b.insts.len() as u32 + (v & ~VPARAM);
        }
        if (v & VFLAG) != 0 {
            return self.flag_of[(v & ~VFLAG) as usize];
        }
        if v as usize < self.view.len() && self.view[v as usize] != VNONE {
            let r = self.view[v as usize];
            if (r & VFLAG) != 0 {
                return self.flag_of[(r & ~VFLAG) as usize];
            }
            return ast::pick((r & VPARAM) != 0, b.insts.len() as u32 + (r & ~VPARAM), r);
        }
        return v;
    }

    pub(package) const fn wide_at(self: &Self, x: u32) bool {
        return x as usize < self.wide.len() && self.wide[x as usize];
    }

    pub(package) const fn arg(self: &Self, b: &Body, ed: u32, j: u32) Value {
        return self.seen(b.edge_arg(ed, j));
    }

    pub(package) const fn seen(self: &Self, v: Value) Value {
        return if (v & (VPARAM | VFLAG)) == 0 && v as usize < self.view.len() && self.view[v as usize] != VNONE {
            self.view[v as usize]
        } else {
            v
        };
    }

    pub(package) const fn continues(self: &Self, b: &Body, q: u32) bool {
        if q == 0 {
            return true;
        }
        let k = self.order[q as usize];
        if self.npred[k as usize] != 1 {
            return false;
        }
        let pb = b.blocks[self.order[q as usize - 1] as usize];
        let t = b.insts[(pb.start + pb.len - 1) as usize];
        let ne = edge_count(t);
        for e in 0..ne {
            if b.edge_target(edge_of(b, t, e)) == k {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn reads(self: &Self, x: u32) u32 {
        return self.uses[x as usize] - self.wn[x as usize];
    }

    pub(package) fn run(self: &mut Self, b: &Body) {
        self.analyze(b);
        self.relayout(b);
    }

    pub(package) fn analyze(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        fill(&mut self.npred, nb, 0);
        fill(&mut self.rpo, nb, NONE);
        fill(&mut self.inner, nb, NONE);
        fill(&mut self.parent, nb, NONE);
        self.reverse_postorder(b);
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let t = b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                self.npred[b.edge_target(self.succ[e]) as usize] += 1;
            }
        }
        self.rare_blocks(b);
        self.loops(b);
        self.frequencies(b);
        self.def_blocks(b, b.insts.len() + b.params.len());
        self.folds(b);
        self.bool_params(b);
        self.clob_at.truncate(0);
    }

    fn bool_params(self: &mut Self, b: &Body) {
        let np = b.params.len();
        fill(&mut self.bool_p, np, false);
        if np == 0 {
            return;
        }
        let e0 = b.blocks[0].param_len as usize;
        for q in 0..e0 {
            self.bool_p[q] = q < 64 && (b.bools >> q as u64 & 1) != 0;
        }
        let mut any = false;
        for p in e0..np {
            if b.params[p] == T_I8 {
                self.bool_p[p] = true;
                any = true;
            }
        }
        if !any {
            return;
        }
        self.work.truncate(0);
        for k in 0..b.blocks.len() {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                let ed = self.succ[e];
                let sb = b.blocks[b.edge_target(ed) as usize];
                for q in 0..sb.param_len as u32 {
                    let p = (sb.param_start + q) as usize;
                    if !self.bool_p[p] {
                        continue;
                    }
                    let a = b.edge_arg(ed, q);
                    if a == (VPARAM | p as u32) {
                        continue;
                    }
                    if (a & VPARAM) != 0 {
                        let ap = (a & ~VPARAM) as usize;
                        if !self.bool_p[ap] {
                            self.bool_p[p] = false;
                        } else {
                            self.work.push(p as u32);
                            self.work.push(ap as u32);
                        }
                    } else {
                        let c01 = (a & VFLAG) == 0 && a != VNONE && b.insts[a as usize].op == O_ICONST && b.insts[a as usize].b == 0 && b.insts[a as usize].a <= 1;
                        if !c01 && !zero_one(b, a, ZO_DEPTH) {
                            self.bool_p[p] = false;
                        }
                    }
                }
            }
        }
        let nw = self.work.len();
        if nw == 0 {
            return;
        }
        for _ in 0..np {
            let mut changed = false;
            let mut i: usize = 0;
            while i < nw {
                let p = self.work[i] as usize;
                let ap = self.work[i + 1] as usize;
                if self.bool_p[p] && !self.bool_p[ap] {
                    self.bool_p[p] = false;
                    changed = true;
                }
                i += 2;
            }
            if !changed {
                break;
            }
        }
    }

    fn def_blocks(self: &mut Self, b: &Body, n: usize)
        panics if true
        ensures self.def_blk.view().len() == n as int
    {
        fill(&mut self.def_blk, n, NONE);
        let ni = b.insts.len();
        for k in 0..b.blocks.len()
            invariant self.def_blk.view().len() == n as int
        {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len
                invariant self.def_blk.view().len() == n as int
            {
                self.def_blk[i as usize] = k as u32;
            }
            for q in 0..bk.param_len as u32
                invariant self.def_blk.view().len() == n as int
            {
                self.def_blk[ni + (bk.param_start + q) as usize] = k as u32;
            }
        }
    }

    pub(package) fn relayout(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        fill(&mut self.lend, nb, 0);
        fill(&mut self.pos, nb, NONE);
        self.layout(b);
        self.late_edges(b);
        self.ranges(b);
    }

    pub(package) fn layout_only(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        fill(&mut self.lend, nb, 0);
        fill(&mut self.pos, nb, NONE);
        self.layout(b);
        self.late.truncate(0);
        self.end.truncate(0);
        let ni = b.insts.len();
        let n = ni + b.params.len();
        fill(&mut self.uses, n, 0);
        let mut us = replace(&mut self.ru, Vector::<u32>::new());
        for p in 0..self.order.len() {
            let bk = b.blocks[self.order[p] as usize];
            for i in bk.start..bk.start + bk.len {
                self.uses_at(b, i, &mut us);
                for u in 0..us.len() {
                    let v = us[u];
                    if (v & VFLAG) == 0 {
                        let x = if (v & VPARAM) != 0 {
                            ni + (v & ~VPARAM) as usize
                        } else {
                            v as usize
                        };
                        if x < n {
                            self.uses[x] += 1;
                        }
                    }
                }
            }
        }
        self.ru = us;
    }

    fn late_edges(self: &mut Self, b: &Body) {
        self.late.truncate(0);
        let np = self.order.len();
        let mut close = Vector::<u32>::with_capacity(np + 1);
        fill(&mut close, np + 1, NONE);
        for q0 in 0..np {
            let q = np - 1 - q0;
            let h = self.order[q];
            close[q] = close[q + 1];
            if self.inner[h as usize] == h {
                close[q] = close[q].min(self.lend[h as usize]);
            }
        }
        for q in 0..np {
            let p = self.order[q];
            if self.rare[p as usize] || close[q + 1] == NONE {
                continue;
            }
            let t = term(b, p);
            let ne = jb_edges(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                let j = b.edge_target(ed);
                let pj = self.pos[j as usize];
                if b.edge_nargs(ed) == 0 || pj == NONE || pj <= q as u32 || self.rare[j as usize] || close[q + 1] >= pj || ne == 2 && b.edge_target(
                    edge_of(b, t, 1 - e),
                ) == j {
                    continue;
                }
                let mut ok = true;
                for a in 0..b.edge_nargs(ed) {
                    let v = b.edge_arg(ed, a);
                    ok = ok && (v & (VPARAM | VFLAG)) == 0 && (b.insts[v as usize].op == O_ICONST || b.insts[v as usize].op == O_FCONST);
                }
                let mut other = false;
                for x in self.pat[j as usize]..self.pat[j as usize + 1] {
                    let pq = self.pos[self.preds[x as usize] as usize];
                    other = other || pq != NONE && pq > q as u32 && pq < pj && close[pq as usize + 1] >= pj;
                }
                if ok && other {
                    self.late.push(p as u64 << 32 | ed as u64);
                }
            }
        }
    }

    pub(package) const fn late_target(self: &Self, b: &Body, k: u32) u32 {
        for q in 0..self.late.len() {
            if (self.late[q] >> 32) as u32 == k {
                return b.edge_target(self.late[q] as u32);
            }
        }
        return NONE;
    }

    pub(package) const fn late_index(self: &Self, k: u32, e: u32) u32 {
        let key = k as u64 << 32 | e as u64;
        for q in 0..self.late.len() {
            if self.late[q] == key {
                return q as u32;
            }
        }
        return NONE;
    }

    const fn ext_index(self: &Self, b: &Body, v: Value) bool
        panics if true
        ensures |r| !r || v as int < b.insts.view().len() && v as int < self.pfold.view().len()
    {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.count[v as usize] != 1 || self.pfold[v as usize] {
            return false;
        }
        let t = b.insts[v as usize];
        if t.op != O_ZEXT && t.op != O_SEXT || t.ty != T_I64 {
            return false;
        }
        let ft = b.type_of(t.a);
        if ft == T_I32 {
            return true;
        }
        if !self.ext_args || t.op != O_ZEXT || ft != T_I8 && ft != T_I16 || (t.a & VPARAM) == 0 {
            return false;
        }
        let k = (t.a & ~VPARAM) as usize;
        let np = b.pool[b.sig as usize] as usize;
        return k < np && b.blocks[0].param_start == 0 && (b.pool[b.sig as usize + 3 + k] & (SIG_SEXT | AGG)) == 0;
    }

    fn select_incs(self: &mut Self, b: &Body) {
        if (self.fold_ops & FOLD_SINC) == 0 {
            return;
        }
        self.scan_ops([O_SELECT]);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            if t.op != O_SELECT || t.ty != T_I32 && t.ty != T_I64 {
                continue;
            }
            let s = inc_side(b, t);
            let x = ast::pick(s == 1, t.b, t.c);
            if s != 0 && self.count[x as usize] == 1 && !self.pfold[x as usize] {
                self.pfold[x as usize] = true;
            }
        }
    }

    fn sinks(self: &mut Self, b: &Body) {
        if (self.fold_ops & FOLD_SINK) == 0 {
            return;
        }
        let mut moved = Vector::<Value>::new();
        let mut us = Vector::<Value>::new();
        for k in 0..b.blocks.len() {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for s in bk.start..bk.start + bk.len {
                let st = b.insts[s as usize];
                moved.truncate(0);
                if st.op == O_STORE {
                    self.sink(b, st.b, bk.start, s, &mut moved);
                } else if (st.op == O_SUB || st.op >= O_SHL && st.op <= O_ASHR || st.op == O_ADD || st.op == O_MUL || st.op >= O_AND && st.op <= O_XOR) && (is_int(
                    st.ty,
                ) || is_vec(st.ty) && (self.fold_ops & FOLD_VSINK) != 0 && (st.op < O_SHL || st.op > O_ASHR)) && st.ty != T_I128 && !self.pfold[s as usize] && self.stays(
                    b,
                    st.a,
                ) {
                    let sb = if st.op >= O_SHL && st.op <= O_ASHR {
                        shift_amount(b, &self.pfold, st.b)
                    } else {
                        self.read_of(b, st.b)
                    };
                    self.sink(b, sb, bk.start, s, &mut moved);
                } else if (st.op == O_SEXT || st.op == O_ZEXT && st.ty == T_I64) && !self.pfold[s as usize] && narrow_load(
                    b,
                    st.a,
                ) {
                    self.sink(b, st.a, bk.start, s, &mut moved);
                } else if st.op == O_SELECT && is_int(st.ty) && st.ty != T_I128 {
                    self.sink(b, st.b, bk.start, s, &mut moved);
                    self.sink(b, st.c, bk.start, s, &mut moved);
                    if (st.a & (VPARAM | VFLAG)) == 0 && self.pfold[st.a as usize] && b.insts[st.a as usize].op == O_ICMP {
                        let c = b.insts[st.a as usize];
                        self.sink(b, c.a, bk.start, s, &mut moved);
                        self.sink(b, c.b, bk.start, s, &mut moved);
                    }
                }
                if (self.fold_ops & FOLD_WIDEN) != 0 {
                    each_use(b, st, &mut us);
                    for q in 0..us.len() {
                        let x = us[q];
                        if is_inst(x) && self.pfold[x as usize] && (b.insts[x as usize].op == O_SEXT || b.insts[x as usize].op == O_ZEXT) && narrow_load(
                            b,
                            b.insts[x as usize].a,
                        ) {
                            self.sink(b, b.insts[x as usize].a, bk.start, s, &mut moved);
                        }
                    }
                }
                if moved.len() != 0 && self.fold_count(b, s, &mut us) > FOLD_DEPTH {
                    for q in 0..moved.len() {
                        self.pfold[moved[q] as usize] = false;
                        self.sunk[moved[q] as usize] = false;
                    }
                }
            }
        }
    }

    fn sink(self: &mut Self, b: &Body, v: Value, lo: u32, s: u32, moved: &mut Vector<Value>) {
        if self.sinkable(b, v, lo, s, SINK_DEPTH) {
            self.mark_sunk(b, v, lo, moved);
        }
    }

    fn mark_sunk(self: &mut Self, b: &Body, v: Value, lo: u32, moved: &mut Vector<Value>) {
        self.pfold[v as usize] = true;
        self.sunk[v as usize] = true;
        moved.push(v);
        let t = b.insts[v as usize];
        let ob = ast::pick(t.op == O_LOAD, VNONE, t.b);
        let oc = ast::pick(t.op == O_SELECT, t.c, VNONE);
        for o in [t.a, ob, oc] {
            if o != VNONE && !self.fixed(b, o, lo) {
                self.mark_sunk(b, o, lo, moved);
            }
        }
    }

    fn fold_count(self: &Self, b: &Body, s: u32, us: &mut Vector<Value>) u32 {
        each_use(b, b.insts[s as usize], us);
        let mut n: u32 = 0;
        let mut u: usize = 0;
        while u < us.len() && n <= FOLD_DEPTH {
            let v = us[u];
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || !self.pfold[v as usize] {
                u += 1;
                continue;
            }
            n += 1;
            let p = b.insts[v as usize];
            us.swap_remove(u);
            if p.op == O_SPLAT && is_inst(p.a) && self.pfold[p.a as usize] {
                us.push(p.a);
            } else if p.op == O_VOP {
                for q in 0..p.b {
                    us.push(b.pool[(p.a + q) as usize]);
                }
            } else if p.op != O_SPLAT && p.op != O_WCONST {
                us.push(p.a);
                if p.b != VNONE && p.op != O_LOAD {
                    us.push(p.b);
                }
                if p.op == O_SELECT {
                    us.push(p.c);
                }
            }
        }
        return n;
    }

    fn sinkable(self: &Self, b: &Body, v: Value, lo: u32, s: u32, depth: u32) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || v < lo || v >= s || self.count[v as usize] != 1 || self.pfold[v as usize] || self.carry.len() != 0 && self.carry[v as usize] != CARRY_NONE {
            return false;
        }
        let t = b.insts[v as usize];
        let fl = t.ty == T_F32 || t.ty == T_F64;
        let n = type_bytes(t.ty, 8);
        let vec = is_vec(t.ty) && (self.fold_ops & FOLD_VSINK) != 0 && (n == 4 || n == 8 || n == 16);
        if !is_int(t.ty) && !fl && !vec && !(t.op == O_PTRADD && t.ty == T_PTR) || t.ty == T_I128 {
            return false;
        }
        let deep = depth > 1;
        if t.op == O_LOAD {
            if (t.aux & MEM_VOLATILE) != 0 || !self.fixed(b, t.a, lo) && !(deep && self.sinkable(
                b,
                t.a,
                lo,
                s,
                depth - 1,
            )) {
                return false;
            }
            for j in v + 1..s {
                if writes_memory(b.insts[j as usize]) {
                    return false;
                }
            }
            return true;
        }
        let un = t.op == O_NEG || t.op == O_NOT || t.op >= O_CLZ && t.op <= O_POPCNT || t.op == O_FNEG || t.op == O_FSQRT;
        let sel = t.op == O_SELECT;
        let cmp = t.op == O_ICMP && (is_int(b.type_of(t.a)) || b.type_of(t.a) == T_PTR) && b.type_of(t.a) != T_I128;
        let fop = t.op >= O_FADD && t.op <= O_FDIV;
        let pa = t.op == O_PTRADD;
        if fl && !fop && !sel && t.op != O_FNEG && t.op != O_FSQRT {
            return false;
        }
        if vec && !fop && t.op != O_FNEG && t.op != O_FSQRT && t.op != O_ADD && t.op != O_SUB && t.op != O_MUL && t.op != O_NEG && t.op != O_NOT && (t.op < O_AND || t.op > O_XOR) {
            return false;
        }
        if !un && !sel && !fop && !pa && !cmp && (t.op < O_ADD || t.op > O_ASHR || t.op >= O_SDIV && t.op <= O_UREM) {
            return false;
        }
        let ok_a = self.fixed(b, t.a, lo) || deep && self.sinkable(b, t.a, lo, s, depth - 1);
        let ok_b = un || pa && t.b == VNONE || self.fixed(b, t.b, lo) || deep && self.sinkable(b, t.b, lo, s, depth - 1);
        return ok_a && ok_b && (!sel || self.fixed(b, t.c, lo) || deep && self.sinkable(b, t.c, lo, s, depth - 1));
    }

    const fn read_of(self: &Self, b: &Body, v: Value) Value {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || !self.pfold[v as usize] || self.count[v as usize] != 1 {
            return v;
        }
        let t = b.insts[v as usize];
        return ast::pick(t.op == O_ZEXT || t.op == O_TRUNC, t.a, v);
    }

    const fn fixed(self: &Self, b: &Body, v: Value, lo: u32) bool {
        return self.stays(b, v) || (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v < lo;
    }

    const fn stays(self: &Self, b: &Body, v: Value) bool {
        if (v & VPARAM) != 0 {
            return (v & VFLAG) == 0;
        }
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        let op = b.insts[v as usize].op;
        return op == O_ICONST || op == O_SYMADDR || op == O_SLOTADDR || self.count[v as usize] > 1 || self.pfold[v as usize];
    }

    fn widenings(self: &mut Self, b: &Body) {
        if (self.fold_ops & FOLD_WIDEN) == 0 {
            return;
        }
        let mut us = Vector::<Value>::new();
        for k in 0..b.blocks.len() {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                each_use(b, b.insts[i as usize], &mut us);
                for q in 0..us.len() {
                    let x = us[q];
                    if (x & (VPARAM | VFLAG)) != 0 || x == VNONE || x < bk.start || x >= i || self.count[x as usize] != 1 || self.pfold[x as usize] {
                        continue;
                    }
                    let e = b.insts[x as usize];
                    if e.ty != T_I64 || e.op != O_ZEXT && e.op != O_SEXT {
                        continue;
                    }
                    let ft = b.type_of(e.a);
                    if e.op == O_ZEXT && (ft == T_I8 || ft == T_I16 || ft == T_I32) || ft == T_I32 {
                        self.pfold[x as usize] = true;
                    }
                }
            }
        }
    }

    fn count_exts(self: &mut Self, b: &Body) {
        if (self.fold_ops & FOLD_SHAMT_EXT) == 0 {
            return;
        }
        self.scan_ops([O_SHL, O_LSHR, O_ASHR]);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            if t.op < O_SHL || t.op > O_ASHR || !is_int(t.ty) || self.pfold[i] || !is_inst(t.b) || !self.pfold[t.b as usize] || b.insts[t.b as usize].op != O_AND {
                continue;
            }
            let z = b.insts[t.b as usize].a;
            if !is_inst(z) || self.pfold[z as usize] || self.count[z as usize] != 1 {
                continue;
            }
            let e = b.insts[z as usize];
            if e.op != O_ZEXT && e.op != O_SEXT && e.op != O_TRUNC {
                continue;
            }
            let sty = b.type_of(e.a);
            if !is_int(sty) || sty == T_I128 || is_inst(e.a) && (self.pfold[e.a as usize] || b.insts[e.a as usize].op == O_ICONST) {
                continue;
            }
            self.pfold[z as usize] = true;
        }
    }

    fn group_ops(self: &mut Self, b: &Body)
        panics if true
        ensures self.op_at.view().len() == 257 && self.by_op.view().len() == b.insts.view().len()
        ensures self.fold.view().len() == old(self.fold.view()).len() && self.pfold.view().len() == old(self.pfold.view()).len() && self.xtrunc.view().len() == old(self.xtrunc.view()).len() && self.sunk.view().len() == old(self.sunk.view()).len() && self.conj.view().len() == old(self.conj.view()).len() && self.carry.view().len() == old(self.carry.view()).len()
    {
        let ni = b.insts.len();
        self.iblk_ok = false;
        fill(&mut self.op_at, 257, 0);
        for i in 0..ni
            invariant self.op_at.view().len() == 257
            invariant self.fold.view().len() == old(self.fold.view()).len() && self.pfold.view().len() == old(self.pfold.view()).len() && self.xtrunc.view().len() == old(self.xtrunc.view()).len() && self.sunk.view().len() == old(self.sunk.view()).len() && self.conj.view().len() == old(self.conj.view()).len() && self.carry.view().len() == old(self.carry.view()).len()
        {
            self.op_at[b.insts[i].op as usize + 1] += 1;
        }
        for o in 0..256usize
            invariant self.op_at.view().len() == 257
            invariant self.fold.view().len() == old(self.fold.view()).len() && self.pfold.view().len() == old(self.pfold.view()).len() && self.xtrunc.view().len() == old(self.xtrunc.view()).len() && self.sunk.view().len() == old(self.sunk.view()).len() && self.conj.view().len() == old(self.conj.view()).len() && self.carry.view().len() == old(self.carry.view()).len()
        {
            self.op_at[o + 1] += self.op_at[o];
        }
        fill(&mut self.op_cur, 256, 0);
        fill(&mut self.by_op, ni, 0);
        for i in 0..ni
            invariant self.op_at.view().len() == 257 && self.by_op.view().len() == ni as int
            invariant self.fold.view().len() == old(self.fold.view()).len() && self.pfold.view().len() == old(self.pfold.view()).len() && self.xtrunc.view().len() == old(self.xtrunc.view()).len() && self.sunk.view().len() == old(self.sunk.view()).len() && self.conj.view().len() == old(self.conj.view()).len() && self.carry.view().len() == old(self.carry.view()).len()
        {
            let o = b.insts[i].op as usize;
            self.by_op[(self.op_at[o] + self.op_cur[o]) as usize] = i as u32;
            self.op_cur[o] += 1;
        }
    }

    fn block_ops(self: &mut Self, b: &Body, op: u8) {
        if !self.iblk_ok {
            self.iblk_ok = true;
            fill(&mut self.iblk, b.insts.len(), NONE);
            self.iblk_asc = true;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                self.iblk_asc = self.iblk_asc && (k == 0 || bk.start >= b.blocks[k - 1].start + b.blocks[k - 1].len);
                for i in bk.start..bk.start + bk.len {
                    self.iblk[i as usize] = k as u32;
                }
            }
        }
        self.scan.truncate(0);
        if self.iblk_asc {
            let o = op as usize;
            for j in self.op_at[o]..self.op_at[o + 1] {
                let i = self.by_op[j as usize];
                if self.iblk[i as usize] != NONE {
                    self.scan.push(i);
                }
            }
            return;
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                if b.insts[i as usize].op == op {
                    self.scan.push(i);
                }
            }
        }
    }

    fn scan_ops(self: &mut Self, ops: []u8)
        panics if true
        ensures self.op_at.view().len() == old(self.op_at.view()).len() && self.by_op.view().len() == old(self.by_op.view()).len()
        ensures self.fold.view().len() == old(self.fold.view()).len() && self.pfold.view().len() == old(self.pfold.view()).len()
        ensures self.count.view().len() == old(self.count.view()).len() && self.cnd.view().len() == old(self.cnd.view()).len()
        ensures self.andu.view().len() == old(self.andu.view()).len() && self.xtrunc.view().len() == old(self.xtrunc.view()).len()
        ensures self.sunk.view().len() == old(self.sunk.view()).len() && self.conj.view().len() == old(self.conj.view()).len()
        ensures self.carry.view().len() == old(self.carry.view()).len() && self.def_blk.view().len() == old(self.def_blk.view()).len()
    {
        self.scan.truncate(0);
        let mut nonempty: u32 = 0;
        for k in 0..ops.len() {
            let o = ops[k] as usize;
            let lo = self.op_at[o];
            let hi = self.op_at[o + 1];
            if lo < hi {
                nonempty += 1;
                for j in lo..hi {
                    self.scan.push(self.by_op[j as usize]);
                }
            }
        }
        if nonempty > 1 {
            self.scan.sort();
        }
    }

    fn shift_counts(self: &mut Self, b: &Body) {
        if (self.fold_ops & FOLD_SHAMT) == 0 {
            return;
        }
        self.scan_ops([O_SHL, O_LSHR, O_ASHR]);
        if self.scan.len() == 0 {
            return;
        }
        let ext_ok = (self.fold_ops & FOLD_SHAMT_EXT) != 0;
        let ni = b.insts.len();
        let mut sh_cnt = Vector::<u32>::new();
        sh_cnt.resize_default(ni);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            let bits = type_bits(t.ty, 8);
            if t.op < O_SHL || t.op > O_ASHR || !is_int(t.ty) || bits != 32 && bits != 64 || self.pfold[i] {
                continue;
            }
            let (m, ext) = self.unwrap_shift_mask(b, ext_ok, t.b);
            if !is_inst(m) || b.insts[m as usize].op != O_AND || self.pfold[m as usize] {
                continue;
            }
            let z = b.insts[m as usize].a;
            if is_inst(z) && self.pfold[z as usize] {
                let zt = b.insts[z as usize];
                let zty = b.type_of(zt.a);
                if zt.op != O_ZEXT && zt.op != O_SEXT && zt.op != O_TRUNC || !is_int(zty) || zty == T_I128 || is_inst(
                    zt.a,
                ) && self.pfold[zt.a as usize] {
                    continue;
                }
            }
            let k = int_const(b, b.insts[m as usize].b);
            if k != u64::MAX && (k & (bits - 1) as u64) == (bits - 1) as u64 {
                sh_cnt[m as usize] += 1;
                if ext != VNONE {
                    sh_cnt[ext as usize] += 1;
                }
            }
        }
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            let bits = type_bits(t.ty, 8);
            if t.op < O_SHL || t.op > O_ASHR || !is_int(t.ty) || bits != 32 && bits != 64 || self.pfold[i] {
                continue;
            }
            let (m, ext) = self.unwrap_shift_mask(b, ext_ok, t.b);
            if !is_inst(m) || b.insts[m as usize].op != O_AND {
                continue;
            }
            if sh_cnt[m as usize] != 0 && sh_cnt[m as usize] == self.count[m as usize] {
                self.pfold[m as usize] = true;
                if ext != VNONE && sh_cnt[ext as usize] == self.count[ext as usize] {
                    self.pfold[ext as usize] = true;
                }
            }
        }
    }

    // Identify target-enabled instruction folds (`pfold`, `fold`, `xtrunc`, `sunk`, `view`, `carry`)
    // before liveness and segment planning so folded producers do not reserve registers or extend
    // live ranges. Ordering matters: comparisons/vector idioms run before addressing folds and
    // memory-load folds (`FOLD_RMW`, `FOLD_LDOP`, `FOLD_MOVBE`, `FOLD_VCMEM`) that consult `pfold`.
    fn folds(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        self.fold.truncate(0);
        self.fold.resize_default(ni);
        self.pfold.truncate(0);
        self.pfold.resize_default(ni);
        self.xtrunc.truncate(0);
        self.xtrunc.resize_default(ni);
        self.sunk.truncate(0);
        self.sunk.resize_default(ni);
        self.view.truncate(0);
        self.wide.truncate(0);
        fill(&mut self.conj, ni, 0);
        fill(&mut self.carry, ni, CARRY_NONE);
        if self.fold_max == 0 && self.fold_ops == 0 {
            return;
        }
        self.group_ops(b);
        fill(&mut self.count, ni, 0);
        fill(&mut self.cnd, ni, 0);
        for i in 0..ni {
            let t = b.insts[i];
            each_use(b, t, &mut self.succ);
            for u in 0..self.succ.len() {
                let v = self.succ[u];
                if (v & (VPARAM | VFLAG)) == 0 {
                    self.count[v as usize] += 1;
                }
            }
            if (t.op == O_SELECT || t.op == O_BR) && (t.a & (VPARAM | VFLAG)) == 0 {
                self.cnd[t.a as usize] += 1;
            }
        }
        if self.fold_max == 0 && (self.fold_ops & ~(FOLD_ADC | FOLD_PAIR)) == 0 {
            if (self.fold_ops & FOLD_PAIR) != 0 {
                self.pair_parts(b);
            }
            if (self.fold_ops & FOLD_ADC) != 0 {
                self.carries(b);
            }
            return;
        }
        // Stage 1: mark comparison/flag folds (`O_ICMP`/`O_FCMP`) and bit-test (`O_AND` == 0) consumers.
        self.scan_ops([O_ICMP, O_FCMP]);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            let fc = (self.fold_ops & FOLD_FCMP) != 0 && t.op == O_FCMP && !is_vec(b.type_of(t.a)) && t.aux != C_ONE && t.aux != C_UEQ;
            self.pfold[i] = (self.fold_ops & FOLD_CMP) != 0 && (t.op == O_ICMP && b.type_of(t.a) != T_I128 || fc) && self.count[i] != 0 && self.cnd[i] == self.count[i];
        }
        fill(&mut self.cnd, ni, 0);
        self.scan_ops([O_ICMP]);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (t.a & (VPARAM | VFLAG)) == 0 && (b.insts[t.a as usize].op == O_AND || b.insts[t.a as usize].op == O_VOP) && int_const(
                b,
                t.b,
            ) == 0 {
                self.cnd[t.a as usize] += 1;
            }
        }
        if (self.fold_ops & FOLD_CCMP) != 0 && (self.fold_ops & FOLD_TST) != 0 {
            self.scan_ops([O_BR, O_SELECT]);
            for q in 0..self.scan.len() {
                let t = b.insts[self.scan[q] as usize];
                if (t.a & (VPARAM | VFLAG)) == 0 {
                    let a = b.insts[t.a as usize];
                    if a.op == O_AND && a.ty == T_I8 {
                        let m = int_const(b, a.b);
                        if m != 0 && (m & m - 1) == 0 && m >> 8 == 0 {
                            self.cnd[t.a as usize] += 1;
                        }
                    }
                }
            }
        }
        // Stage 2: vector idioms (rotates, FMA/MLA, lane extracts, addsub, SAD/widening) and scalar madd/rot/lea/ubfx.
        self.scan_ops(
            [O_ADD, O_SUB, O_AND, O_OR, O_XOR, O_VOP, O_SPLAT, O_FMUL, O_FADD, O_FSUB, O_FDIV, O_VSUMW, O_VSEL],
        );
        let mut masks = Vector::<Value>::new();
        let mut zeros = Vector::<Value>::new();
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            let mut accumulates = false;
            if (self.fold_ops & (FOLD_VMLA | FOLD_VSHIMM_ALL)) == (FOLD_VMLA | FOLD_VSHIMM_ALL) && (t.op == O_OR || t.op == O_ADD || t.op == O_XOR) && is_vec(
                t.ty,
            ) {
                let (rx, rk) = self.vrot_of(b, t);
                if rx != VNONE && rk != 0 {
                    self.pfold[t.a as usize] = true;
                    self.pfold[t.b as usize] = true;
                    accumulates = true;
                }
            }
            if !accumulates && (self.fold_ops & FOLD_VMLA) != 0 && (t.op == O_ADD || t.op == O_SUB) && is_vec(t.ty) {
                let mut p = self.vmla_mul(b, t);
                if p == VNONE && t.op == O_ADD {
                    p = self.vsra_shift(b, t);
                }
                if p != VNONE {
                    self.pfold[p as usize] = true;
                    accumulates = true;
                }
            }
            if (self.fold_ops & FOLD_LANE) != 0 && t.op == O_SPLAT && is_inst(t.a) && b.insts[t.a as usize].op == O_VEXTRACT && self.count[t.a as usize] == 1 {
                let vt = b.type_of(b.insts[t.a as usize].a);
                let eb = type_bytes(lane_type(vt), 8);
                let ok_w = eb == 4 || eb == 8 || self.lane_narrow && (eb == 1 || eb == 2);
                if ok_w && eb == type_bytes(lane_type(t.ty), 8) && (type_bytes(t.ty, 8) == 8 || type_bytes(t.ty, 8) == 16) && (type_bytes(
                    vt,
                    8,
                ) == 8 || type_bytes(vt, 8) == 16) {
                    self.pfold[t.a as usize] = true;
                }
            }
            if (self.fold_ops & FOLD_LANE_PAIR) != 0 && lane_pair(b, t) && self.count[t.a as usize] == 1 && self.count[t.b as usize] == 1 {
                self.pfold[t.a as usize] = true;
                self.pfold[t.b as usize] = true;
            }
            if (self.fold_ops & FOLD_LANE0) != 0 && (t.op == O_FADD || t.op == O_FSUB || t.op == O_FMUL || t.op == O_FDIV) && !is_vec(
                t.ty,
            ) {
                for side in 0..2u32 {
                    let x = ast::pick(side == 0, t.a, t.b);
                    if lane0_of(b, x) != VNONE && self.count[x as usize] == 1 && !self.pfold[x as usize] && b.insts[x as usize].ty == t.ty {
                        self.pfold[x as usize] = true;
                    }
                }
            }
            if (self.fold_ops & FOLD_ADDSUB) != 0 && t.op == O_VSEL {
                let (d, s) = self.addsub_parts(b, t);
                if d != VNONE {
                    self.pfold[d as usize] = true;
                    self.pfold[s as usize] = true;
                    masks.push(t.a);
                }
            }
            if t.op == O_VSUMW && zero_vec(b, t.a) {
                self.cnd[t.a as usize] += 1;
                zeros.push(t.a);
            }
            if (self.fold_ops & FOLD_VSAD) != 0 && t.op == O_VSUMW {
                let p = self.vsad_diff(b, t);
                if p != VNONE {
                    self.pfold[p as usize] = true;
                }
            }
            if (self.fold_ops & FOLD_VWADD) != 0 && t.op == O_ADD && is_vec(t.ty) && !accumulates {
                let p = self.vwadd_ext(b, t);
                if p != VNONE {
                    self.pfold[p as usize] = true;
                    self.pfold[b.insts[p as usize].a as usize] = true;
                }
            }
            if !is_int(t.ty) || t.ty == T_I128 {
                continue;
            }
            let bits = type_bits(t.ty, 8);
            if t.op == O_VOP && self.count[i] != 0 && self.cnd[i] == self.count[i] && self.any_fold(b, t) {
                self.pfold[i] = true;
            }
            if t.op == O_AND && (self.fold_ops & FOLD_TST) != 0 && self.count[i] != 0 && self.cnd[i] == self.count[i] {
                let m = int_const(b, t.b);
                self.pfold[i] = bits >= 32 || m != u64::MAX && m >> bits as u64 == 0;
            }
            let p = ast::pick(
                t.op == O_SUB || t.op == O_ADD && int_const(b, t.a) == u64::MAX && int_const(b, t.b) == u64::MAX,
                t.b,
                VNONE,
            );
            if (self.fold_ops & FOLD_MADD) != 0 && p != VNONE && (p & (VPARAM | VFLAG)) == 0 && b.insts[p as usize].op == O_MUL && self.count[p as usize] == 1 && int_const(
                b,
                t.a,
            ) == u64::MAX {
                self.pfold[p as usize] = true;
            } else if (self.fold_ops & FOLD_MADD) != 0 && p != VNONE && t.op == O_ADD && is_inst(t.a) && b.insts[t.a as usize].op == O_MUL && self.count[t.a as usize] == 1 {
                self.pfold[t.a as usize] = true;
            }
            if (self.fold_ops & FOLD_ROT) != 0 && (bits >= 32 || (self.fold_ops & FOLD_ROT_NARROW) != 0) {
                let rot = rotate_of(b, i as u32);
                let amt = rot.amt;
                if rot.x != VNONE && self.count[t.a as usize] == 1 && self.count[t.b as usize] == 1 {
                    self.pfold[t.a as usize] = true;
                    self.pfold[t.b as usize] = true;
                    let mut inside: u32 = 0;
                    let mut open = false;
                    let mut own = VNONE;
                    for q in 0..2u32 {
                        let sh = ast::pick(q == 0, t.a, t.b);
                        let s = b.insts[sh as usize].b;
                        let ext = amount_of(b, s) != s;
                        if ext && self.count[s as usize] == 1 {
                            self.pfold[s as usize] = true;
                        }
                        if amount_of(b, s) == amt {
                            own = s;
                        }
                        if amount_of(b, s) == amt && (!ext || self.pfold[s as usize]) {
                            inside += 1;
                        }
                        if amount_of(b, s) != amt && (!ext || self.pfold[s as usize]) {
                            open = true;
                        }
                    }
                    if amt != VNONE {
                        let sa = amount_of(b, b.insts[t.a as usize].b);
                        let mut v = if sa == amt {
                            amount_of(b, b.insts[t.b as usize].b)
                        } else {
                            sa
                        };
                        for _ in 0..3 {
                            if !open || v == amt || !is_inst(v) || self.count[v as usize] != 1 {
                                break;
                            }
                            let o = b.insts[v as usize].op;
                            if o != O_AND && o != O_SUB && o != O_NEG && o != O_TRUNC && o != O_ZEXT {
                                break;
                            }
                            self.pfold[v as usize] = true;
                            v = if o == O_SUB {
                                b.insts[v as usize].b
                            } else {
                                b.insts[v as usize].a
                            };
                        }
                        if v == amt {
                            inside += 1;
                        }
                        if own != amt && !self.pfold[own as usize] && self.count[own as usize] == 1 + (v == own) as u32 {
                            self.pfold[own as usize] = true;
                            inside += 1;
                        }
                        if is_inst(amt) && b.insts[amt as usize].op == O_AND && int_const(b, b.insts[amt as usize].b) == bits as u64 - 1 && self.count[amt as usize] == inside {
                            self.pfold[amt as usize] = true;
                        }
                    }
                    continue;
                }
            }
            if (self.fold_ops & FOLD_LEA) != 0 && (t.op == O_ADD || t.op == O_SUB || is_sum_or(b, t)) {
                let nq: u32 = ast::pick(t.op != O_SUB, 2, 0);
                for q in 0..nq {
                    let v = ast::pick(q == 0, t.b, t.a);
                    if lea_shift(b, v) == 0 || self.pfold[v as usize] || self.count[v as usize] != 1 {
                        continue;
                    }
                    self.pfold[v as usize] = true;
                    if lea_of(b, &self.pfold, i as u32).ok {
                        break;
                    }
                    self.pfold[v as usize] = false;
                }
                for q in 0..2u32 {
                    let v = ast::pick(q == 0, t.a, t.b);
                    if q == 1 && t.op == O_SUB || !is_inst(v) || self.pfold[v as usize] || self.count[v as usize] != 1 || b.insts[v as usize].op != O_ADD || b.insts[v as usize].ty != t.ty {
                        continue;
                    }
                    self.pfold[v as usize] = true;
                    if lea_of(b, &self.pfold, i as u32).ok {
                        break;
                    }
                    self.pfold[v as usize] = false;
                }
            }
            if (self.fold_ops & FOLD_UBFX) != 0 && t.op == O_AND && !self.pfold[i] && (t.a & (VPARAM | VFLAG)) == 0 {
                let s = b.insts[t.a as usize];
                let m = int_const(b, t.b);
                let k = if s.op == O_LSHR {
                    int_const(b, s.b)
                } else {
                    u64::MAX
                };
                if self.count[t.a as usize] == 1 && m != u64::MAX && m != 0 && (m & m + 1) == 0 && k < bits as u64 {
                    let w = (m + 1).trailing_zeros() as u64;
                    self.pfold[t.a as usize] = self.pfold[t.a as usize] || k + w <= bits as u64;
                }
            }
        }
        for q in 0..zeros.len() {
            let z = zeros[q] as usize;
            if self.cnd[z] == self.count[z] {
                self.pfold[z] = true;
            }
        }
        masks.sort();
        let mut k: usize = 0;
        while k < masks.len() {
            let mut e = k + 1;
            while e < masks.len() && masks[e] == masks[k] {
                e += 1;
            }
            if (e - k) as u32 == self.count[masks[k] as usize] {
                self.pfold[masks[k] as usize] = true;
            }
            k = e;
        }
        // Stage 3: predicated vector chains (`FOLD_PRED`), free zero-extension/truncation, and select-inc/widening.
        if (self.fold_ops & FOLD_PRED) != 0 {
            let pmax = ast::pick(self.pred_max != 0, self.pred_max, 16u32);
            let mut preds = Vector::<Value>::new();
            let mut zeros = Vector::<Value>::new();
            self.scan_ops([O_VOP]);
            for q in 0..self.scan.len() {
                let t = b.insts[self.scan[q] as usize];
                if (self.pred_all || (t.aux & VOP_PRED) != 0) && pred_mask_max(b, t, pmax).1 != VNONE {
                    preds.push(b.pool[(t.a + 1) as usize]);
                }
            }
            preds.sort();
            let mut k: usize = 0;
            while k < preds.len() {
                let mut e = k + 1;
                while e < preds.len() && preds[e] == preds[k] {
                    e += 1;
                }
                if (e - k) as u32 == self.count[preds[k] as usize] && self.pred_chain(b, preds[k], false) {
                    let _ = self.pred_chain(b, preds[k], true);
                }
                k = e;
            }
            let mut sels = Vector::<Value>::new();
            let mut done = NONE;
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let k = self.def_blk[i as usize];
                if k != done && self.pred_folded(b, b.insts[i as usize]) {
                    self.pred_sels(b, k, &mut sels);
                    done = k;
                }
            }
            sels.sort();
            k = 0;
            while k < sels.len() {
                let mut e = k + 1;
                while e < sels.len() && sels[e] == sels[k] {
                    e += 1;
                }
                self.pfold[sels[k] as usize] = (e - k) as u32 == self.count[sels[k] as usize];
                k = e;
            }
            for q in 0..self.scan.len() {
                let t = b.insts[self.scan[q] as usize];
                if self.pred_folded(b, t) && t.ty != T_NONE && zero_vec(b, b.pool[(t.a + 2) as usize]) {
                    zeros.push(b.pool[(t.a + 2) as usize]);
                }
            }
            zeros.sort();
            k = 0;
            while k < zeros.len() {
                let mut e = k + 1;
                while e < zeros.len() && zeros[e] == zeros[k] {
                    e += 1;
                }
                self.pfold[zeros[k] as usize] = (e - k) as u32 == self.count[zeros[k] as usize];
                k = e;
            }
        }
        if (self.fold_ops & FOLD_FREE_ZEXT) != 0 {
            fill(&mut self.cnd, ni, 0);
            fill(&mut self.andu, ni, 0);
            self.scan_ops([O_SELECT, O_AND]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op == O_SELECT && !is_vec(t.ty) {
                    if bounded_side(b, t.a, t.b, true) {
                        self.cnd[t.b as usize] += 1;
                    }
                    if bounded_side(b, t.a, t.c, false) {
                        self.cnd[t.c as usize] += 1;
                    }
                }
                if t.op == O_AND && (t.ty == T_I8 || t.ty == T_I16) && t.a != t.b {
                    for (x, y) in [(t.a, t.b), (t.b, t.a)] {
                        let trunc = (y & (VPARAM | VFLAG)) == 0 && y != VNONE && b.insts[y as usize].op == O_TRUNC;
                        if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && !trunc {
                            self.andu[x as usize] += 1;
                        }
                    }
                }
            }
            self.scan_ops([O_ZEXT, O_TRUNC]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op != O_ZEXT && t.op != O_TRUNC {
                    continue;
                }
                let ft = b.type_of(t.a);
                if t.op == O_ZEXT && (t.ty == T_I16 || t.ty == T_I32) && (ft == T_I8 || ft == T_I16) && ft != t.ty {
                    self.pfold[i] = true;
                }
                if t.op == O_TRUNC && (t.ty == T_I8 || t.ty == T_I16) && (ft == T_I16 || ft == T_I32) && ft != t.ty {
                    self.pfold[i] = self.count[i] != 0 && (self.cnd[i] == self.count[i] || self.andu[i] == self.count[i] || fits_low(
                        b,
                        t.a,
                        type_mask(t.ty),
                        FITS_DEPTH,
                    ));
                }
                if t.op == O_TRUNC && (t.ty == T_I8 || t.ty == T_I16) && ft == T_I64 {
                    self.pfold[i] = self.count[i] != 0 && self.andu[i] == self.count[i];
                }
            }
        }
        self.select_incs(b);
        self.widenings(b);
        if self.fold_max == 0 {
            self.shift_counts(b);
            self.count_exts(b);
            self.sinks(b);
            if (self.fold_ops & FOLD_VIEW) != 0 {
                self.views(b);
            }
            return;
        }
        // Stage 4: indexed addressing (`O_PTRADD` into `O_LOAD`/`O_STORE`) and multi-use address sharing.
        self.scan_ops([O_LOAD, O_STORE]);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            if t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || t.c != 0 || (t.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let p = b.insts[t.a as usize];
            let ty = if t.op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            };
            let n = type_bytes(ty, 8);
            let sc = scale_of(p);
            let reg = !is_vec(ty) && ty != T_I128 || n == 8 || n == 16;
            self.fold[i] = p.op == O_PTRADD && p.b != VNONE && p.c == 0 && self.count[t.a as usize] == 1 && reg && (sc == 1 || sc == n && n <= self.fold_max);
            if self.fold[i] {
                self.pfold[t.a as usize] = true;
                if (self.fold_ops & FOLD_XIDX) != 0 && self.ext_index(b, p.b) {
                    self.pfold[p.b as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_XIDX) != 0 {
            let mut any_m = false;
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if self.fold[i] || t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || t.c != 0 || (t.a & (VPARAM | VFLAG)) != 0 || t.op == O_STORE && t.b == t.a {
                    continue;
                }
                let pa = t.a as usize;
                let cnt = self.count[pa];
                if cnt < 2 || cnt > 4 || self.pfold[pa] {
                    continue;
                }
                let p = b.insts[pa];
                if p.op != O_PTRADD || p.b == VNONE || p.c != 0 {
                    continue;
                }
                let ty = if t.op == O_LOAD {
                    t.ty
                } else {
                    b.type_of(t.b)
                };
                let n = type_bytes(ty, 8);
                let sc = scale_of(p);
                let reg = !is_vec(ty) && ty != T_I128 || n == 8 || n == 16;
                if !reg || sc != 1 && (sc != n || n > self.fold_max) {
                    continue;
                }
                if !any_m {
                    fill(&mut self.cnd, ni, 0);
                    fill(&mut self.andu, ni, 0);
                    any_m = true;
                }
                self.cnd[pa] += 1;
                let pb = self.def_blk[pa];
                let ub = self.def_blk[i];
                if ub != pb {
                    if self.freq[ub as usize] > self.freq[pb as usize] {
                        self.andu[pa] |= 2;
                    } else {
                        self.andu[pa] |= 1;
                    }
                }
            }
            if any_m {
                for q in 0..self.scan.len() {
                    let i = self.scan[q] as usize;
                    let t = b.insts[i];
                    if self.fold[i] || t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || t.c != 0 || (t.a & (VPARAM | VFLAG)) != 0 || t.op == O_STORE && t.b == t.a {
                        continue;
                    }
                    let pa = t.a as usize;
                    if self.cnd[pa] != self.count[pa] || (self.andu[pa] & 2) != 0 {
                        continue;
                    }
                    if !self.pfold[pa] {
                        let p = b.insts[pa];
                        let pb = self.def_blk[pa];
                        let ext = self.ext_index(b, p.b);
                        let idx = if ext {
                            b.insts[p.b as usize].a
                        } else {
                            p.b
                        };
                        let ok = if (self.andu[pa] & 1) == 0 {
                            true
                        } else {
                            let a_shared = (p.a & (VPARAM | VFLAG)) != 0 || self.count[p.a as usize] > 1 || self.def_blk[p.a as usize] != pb;
                            let b_shared = (idx & (VPARAM | VFLAG)) != 0 || self.count[idx as usize] > 1 || self.def_blk[idx as usize] != pb;
                            a_shared && b_shared
                        };
                        if !ok {
                            self.cnd[pa] = 0;
                            continue;
                        }
                        self.pfold[pa] = true;
                        if ext {
                            self.pfold[p.b as usize] = true;
                        }
                    }
                    self.fold[i] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_XADDR) != 0 {
            self.fold_addrs(b);
        }
        if (self.fold_ops & FOLD_BLEN) != 0 {
            self.scan_ops([O_SUB, O_XOR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                let w = type_bits(t.ty, 8) as u64;
                let sub = t.op == O_SUB;
                let c = ast::pick(sub, t.b, t.a);
                if !sub && t.op != O_XOR || !is_int(t.ty) || w != 32 && w != 64 || (c & (VPARAM | VFLAG)) != 0 || c == VNONE {
                    continue;
                }
                let ci = b.insts[c as usize];
                let k = int_const(b, ast::pick(sub, t.a, t.b));
                if ci.op == O_CLZ && ci.ty == t.ty && self.count[c as usize] == 1 && !self.pfold[c as usize] && k == if sub {
                    w
                } else {
                    w - 1
                } {
                    self.pfold[c as usize] = true;
                }
            }
        }
        self.shift_counts(b);
        // Stage 5: ISA-specific ALU/bitfield folds (shifted ops, widening mul, csel, branch conjunction, not/bls/bfi).
        if (self.fold_ops & FOLD_SHOP) != 0 {
            self.scan_ops([O_ADD, O_SUB, O_AND, O_OR, O_XOR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                let bits = type_bits(t.ty, 8);
                let ops = t.op == O_ADD || t.op == O_SUB || t.op == O_AND || t.op == O_OR || t.op == O_XOR;
                if !ops || !is_int(t.ty) || bits != 32 && bits != 64 || self.pfold[i] || int_const(b, t.a) != u64::MAX || int_const(
                    b,
                    t.b,
                ) != u64::MAX {
                    continue;
                }
                let s = if self.shop_ok(b, t.b, bits) && !(is_inst(t.a) && self.pfold[t.a as usize]) {
                    t.b
                } else if t.op != O_SUB && self.shop_ok(b, t.a, bits) && !(is_inst(t.b) && self.pfold[t.b as usize]) {
                    t.a
                } else {
                    VNONE
                };
                if s != VNONE {
                    self.pfold[s as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_MULL) != 0 {
            self.scan_ops([O_MUL]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op != O_MUL || t.ty != T_I64 || self.pfold[i] || mull_ext(b, t) == 0 {
                    continue;
                }
                let k = is_const_val(b, t.b);
                if self.count[t.a as usize] == 1 && (k || self.count[t.b as usize] == 1) && !self.pfold[t.a as usize] && !self.pfold[t.b as usize] {
                    self.pfold[t.a as usize] = true;
                    self.pfold[t.b as usize] = !k;
                }
            }
        }
        if (self.fold_ops & FOLD_CSEL) != 0 {
            self.scan_ops([O_SELECT]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op != O_SELECT || !is_int(t.ty) || t.ty == T_I128 || is_vec(t.ty) {
                    continue;
                }
                if is_inst(t.b) && self.count[t.b as usize] == 1 && !self.pfold[t.b as usize] && (cs_kind(b, t.b, t.c) != CS_NONE || cs_base(
                    b,
                    t.b,
                ).0 != CS_NONE) {
                    self.pfold[t.b as usize] = true;
                } else if is_inst(t.c) && self.count[t.c as usize] == 1 && !self.pfold[t.c as usize] && (cs_kind(
                    b,
                    t.c,
                    t.b,
                ) != CS_NONE || cs_base(b, t.c).0 != CS_NONE) {
                    self.pfold[t.c as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_BRCONJ) != 0 {
            self.scan_ops([O_BR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op != O_BR || !is_inst(t.a) {
                    continue;
                }
                let c = b.insts[t.a as usize];
                if (c.op == O_AND || c.op == O_OR) && c.ty == T_I8 && self.count[t.a as usize] == 1 && !self.pfold[t.a as usize] && c.a != c.b && self.cmp_leaf(
                    b,
                    c.a,
                ) && self.cmp_leaf(b, c.b) {
                    self.pfold[t.a as usize] = true;
                    self.pfold[c.a as usize] = true;
                    self.pfold[c.b as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_CCMP) != 0 {
            self.conj_folds(b);
        }
        if (self.fold_ops & FOLD_FSEL) != 0 {
            fill(&mut self.cnd, ni, 0);
            self.scan_ops([O_SELECT]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op == O_SELECT && (t.ty == T_F32 || t.ty == T_F64) && is_inst(t.a) && b.insts[t.a as usize].op == O_FCMP && b.type_of(
                    b.insts[t.a as usize].a,
                ) == t.ty {
                    self.cnd[t.a as usize] += 1;
                }
            }
            self.scan_ops([O_FCMP]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op == O_FCMP && !is_vec(b.type_of(t.a)) && t.aux != C_ONE && t.aux != C_UEQ && self.count[i] != 0 && self.cnd[i] == self.count[i] {
                    self.pfold[i] = true;
                }
            }
        }
        if (self.fold_ops & (FOLD_NOT | FOLD_ANDN)) != 0 {
            let all = (self.fold_ops & FOLD_NOT) != 0;
            self.scan_ops([O_AND, O_OR, O_XOR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op != O_AND && (t.op != O_OR && t.op != O_XOR || !all) || !is_int(t.ty) || t.ty == T_I128 || self.pfold[i] {
                    continue;
                }
                for side in 0..2 {
                    let (s, o) = if side == 0 {
                        (t.b, t.a)
                    } else {
                        (t.a, t.b)
                    };
                    let x = inversion(b, s);
                    if x != VNONE && self.count[s as usize] == 1 && !self.pfold[s as usize] && !(is_inst(o) && self.pfold[o as usize]) && !(is_inst(
                        x,
                    ) && self.pfold[x as usize]) {
                        self.pfold[s as usize] = true;
                        break;
                    }
                }
            }
        }
        if (self.fold_ops & FOLD_BLS) != 0 {
            fill(&mut self.cnd, ni, 0);
            self.scan_ops([O_ICMP]);
            for q in 0..self.scan.len() {
                let t = b.insts[self.scan[q] as usize];
                if (t.aux == C_EQ || t.aux == C_NE) && is_inst(t.a) && b.insts[t.a as usize].op == O_AND && int_const(
                    b,
                    t.b,
                ) == 0 {
                    self.cnd[t.a as usize] += 1;
                }
            }
            self.scan_ops([O_AND, O_XOR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                let tested = t.op == O_AND && self.count[i] != 0 && self.cnd[i] == self.count[i];
                let (kind, s, x) = bls_parts(b, t);
                if kind != 0 && (!self.pfold[i] || tested) && !(is_inst(x) && self.pfold[x as usize]) {
                    self.cnd[s as usize] += 1;
                }
            }
            self.scan_ops([O_ADD, O_SUB, O_NEG]);
            for q in 0..self.scan.len() {
                let s = self.scan[q] as usize;
                if self.cnd[s] != 0 && self.cnd[s] == self.count[s] && !self.pfold[s] {
                    self.pfold[s] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_TRUNC) != 0 {
            fill(&mut self.cnd, ni, 0);
            fill(&mut self.andu, ni, 0);
            self.scan_ops([O_ICMP, O_ZEXT]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op == O_ZEXT {
                    if !is_vec(t.ty) && t.ty != T_I128 && is_inst(t.a) && b.insts[t.a as usize].op == O_TRUNC {
                        self.andu[t.a as usize] += 1;
                    }
                    continue;
                }
                if t.op != O_ICMP {
                    continue;
                }
                let ucmp = t.aux <= C_NE || t.aux >= C_ULT && t.aux <= C_UGE;
                for s in [t.a, t.b] {
                    if is_inst(s) && b.insts[s as usize].op == O_TRUNC {
                        self.cnd[s as usize] += 1;
                        if ucmp {
                            self.andu[s as usize] += 1;
                        }
                    }
                }
            }
            self.scan_ops([O_TRUNC]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                let bits = type_bits(t.ty, 8);
                if t.op != O_TRUNC || bits != 8 && bits != 16 || (t.a & VFLAG) != 0 || !is_int(b.type_of(t.a)) || b.type_of(
                    t.a,
                ) == T_I128 || self.count[i] == 0 || self.pfold[i] || is_inst(t.a) && self.pfold[t.a as usize] {
                    continue;
                }
                let mut ubfx = false;
                if (self.fold_ops & (FOLD_UBFX | FOLD_TRUNC_ONCE)) == (FOLD_UBFX | FOLD_TRUNC_ONCE) && self.andu[i] != 0 && is_inst(
                    t.a,
                ) && self.count[t.a as usize] == 1 {
                    let s = b.insts[t.a as usize];
                    let sbits = type_bits(s.ty, 8);
                    let k = if s.op == O_LSHR && (sbits == 16 || sbits == 32 || sbits == 64) && !(is_inst(s.a) && self.pfold[s.a as usize]) {
                        int_const(b, s.b)
                    } else {
                        u64::MAX
                    };
                    ubfx = k != u64::MAX && k > 0 && k + bits as u64 <= sbits as u64;
                }
                if ubfx {
                    self.xtrunc[i] = true;
                    self.pfold[t.a as usize] = true;
                } else if self.cnd[i] == self.count[i] {
                    if self.count[i] == 1 || (self.fold_ops & FOLD_TRUNC_ONCE) == 0 {
                        self.pfold[i] = true;
                    } else {
                        self.xtrunc[i] = true;
                    }
                } else if (self.fold_ops & FOLD_TRUNC_ONCE) != 0 && self.andu[i] >= 2 {
                    self.xtrunc[i] = true;
                }
            }
        }
        let ext_only = (self.fold_ops & FOLD_XBFX) == 0;
        if (self.fold_ops & (FOLD_XBFX | FOLD_XBFX_EXT)) != 0 {
            self.scan_ops([O_LSHR, O_ASHR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                let bits = type_bits(t.ty, 8);
                if t.op != O_LSHR && t.op != O_ASHR || !is_int(t.ty) || bits != 32 && bits != 64 || self.pfold[i] || !is_inst(
                    t.a,
                ) {
                    continue;
                }
                let s = b.insts[t.a as usize];
                let k = int_const(b, t.b);
                let l = if s.op == O_SHL {
                    int_const(b, s.b)
                } else {
                    u64::MAX
                };
                let w = (bits as u64).wrapping_sub(k);
                let ext = w == 8 || w == 16 || w == 32 && bits == 64;
                if l != u64::MAX && k != u64::MAX && l <= k && k < bits as u64 && (ext || !ext_only) && self.count[t.a as usize] == 1 && !self.pfold[t.a as usize] && !(is_inst(
                    s.a,
                ) && self.pfold[s.a as usize]) {
                    self.pfold[t.a as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_BFI) != 0 {
            self.scan_ops([O_OR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let f = bfi_of(b, b.insts[i]);
                if f.x == VNONE || self.pfold[i] {
                    continue;
                }
                let (ka, kb) = (f.keep, f.field);
                let kc = b.insts[kb as usize].a;
                let tr = f.trunc == VNONE || self.count[f.trunc as usize] == 1 && !self.pfold[f.trunc as usize];
                if tr && self.count[ka as usize] == 1 && self.count[kb as usize] == 1 && self.count[kc as usize] == 1 && !self.pfold[ka as usize] && !self.pfold[kc as usize] && !(is_inst(
                    f.x,
                ) && self.pfold[f.x as usize]) && !(is_inst(f.v) && self.pfold[f.v as usize]) {
                    self.pfold[ka as usize] = true;
                    self.pfold[kb as usize] = true;
                    self.pfold[kc as usize] = true;
                    if f.trunc != VNONE {
                        self.pfold[f.trunc as usize] = true;
                    }
                }
            }
        }
        if (self.fold_ops & FOLD_CARRY) != 0 {
            self.scan_ops([O_SELECT]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let s = carry_inc(b, &self.pfold, i as u32);
                if s != VNONE && self.count[s as usize] == 1 {
                    self.pfold[s as usize] = true;
                }
            }
        }
        // Stage 6: memory-operand folds (`RMW`, load-op, zero-lane, `movbe`, vector shift-imm, lane-mul, EVEX bcst, `ld3`).
        if (self.fold_ops & FOLD_RMW) != 0 {
            self.block_ops(b, O_STORE);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let bk = b.blocks[self.iblk[i as usize] as usize];
                let t = b.insts[i as usize];
                if self.fold[i as usize] || !is_inst(t.b) || (t.aux & MEM_VOLATILE) != 0 {
                    continue;
                }
                let v = t.b;
                let l = rmw_load(b, &self.pfold, t);
                if l == VNONE || self.fold[l as usize] || v < bk.start || self.count[v as usize] != 1 || self.count[l as usize] != 1 || l < bk.start {
                    continue;
                }
                if self.rmw_sym_inc {
                    let o = b.insts[v as usize];
                    let other = ast::pick(o.a == l, o.b, o.a);
                    if o.op != O_ADD || o.ty != T_I64 || !is_const_val(b, other) || const_val(b, other) >= 4096 || tbaa(
                        t,
                    ) != TBAA_COUNT as usize && (!is_inst(t.a) || b.insts[t.a as usize].op != O_SYMADDR) {
                        continue;
                    }
                }
                let mut clear = true;
                for j in l + 1..i {
                    clear = clear && !writes_mem(b.insts[j as usize]);
                }
                if clear {
                    self.pfold[l as usize] = true;
                    self.pfold[v as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_LDOP) != 0 {
            self.block_ops(b, O_LOAD);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let bk = b.blocks[self.iblk[i as usize] as usize];
                if self.ldop_user(b, i, bk.start + bk.len) {
                    self.pfold[i as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_ZLANE) != 0 {
            self.block_ops(b, O_LOAD);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let bk = b.blocks[self.iblk[i as usize] as usize];
                if self.zlane_user(b, i, bk.start + bk.len) {
                    self.pfold[i as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_MOVBE) != 0 {
            self.block_ops(b, O_BSWAP);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let t = b.insts[i as usize];
                let bits = type_bits(t.ty, 8);
                if is_vec(t.ty) || bits != 32 && bits != 64 || self.pfold[i as usize] || !is_inst(t.a) || t.a < b.blocks[self.iblk[i as usize] as usize].start {
                    continue;
                }
                let l = b.insts[t.a as usize];
                if l.op != O_LOAD || l.ty != t.ty || (l.aux & MEM_VOLATILE) != 0 || self.count[t.a as usize] != 1 || self.pfold[t.a as usize] || self.reg_param(
                    b,
                    l.a,
                ) {
                    continue;
                }
                let mut clean = true;
                for j in t.a + 1..i {
                    clean = clean && !writes_mem(b.insts[j as usize]);
                }
                if clean {
                    self.pfold[t.a as usize] = true;
                }
            }
            self.block_ops(b, O_STORE);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let st = b.insts[i as usize];
                let v = st.b;
                if !is_inst(v) || self.pfold[v as usize] || self.count[v as usize] != 1 || (st.aux & MEM_VOLATILE) != 0 {
                    continue;
                }
                let r = b.insts[v as usize];
                let bits = type_bits(r.ty, 8);
                if r.op == O_BSWAP && !is_vec(r.ty) && bits >= 16 && bits <= 64 && v >= b.blocks[self.iblk[i as usize] as usize].start && !(is_inst(
                    r.a,
                ) && self.pfold[r.a as usize]) {
                    self.pfold[v as usize] = true;
                }
            }
        }
        if (self.fold_ops & (FOLD_VSHIMM | FOLD_VSHIMM_ALL)) != 0 {
            fill(&mut self.cnd, ni, 0);
            self.scan_ops([O_SHL, O_LSHR, O_ASHR]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if self.vshimm(b, t) != NONE && t.a != t.b {
                    self.cnd[t.b as usize] += 1;
                }
            }
            self.scan_ops([O_SPLAT, O_WCONST]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let op = b.insts[i].op;
                if (op == O_SPLAT || op == O_WCONST) && self.count[i] != 0 && self.cnd[i] == self.count[i] {
                    self.pfold[i] = true;
                }
            }
            if (self.fold_ops & FOLD_VSHIMM_ALL) != 0 {
                self.scan_ops([O_TRUNC]);
                for q in 0..self.scan.len() {
                    let i = self.scan[q] as usize;
                    let t = b.insts[i];
                    if self.pfold[i] || !is_vec(t.ty) || type_bytes(t.ty, 8) != 8 {
                        continue;
                    }
                    let tl = lane_type(t.ty);
                    if !is_int(tl) || !is_inst(t.a) || self.count[t.a as usize] != 1 || self.pfold[t.a as usize] {
                        continue;
                    }
                    let sh = b.insts[t.a as usize];
                    if sh.op != O_LSHR || !is_vec(sh.ty) {
                        continue;
                    }
                    let fl = lane_type(sh.ty);
                    let tb = type_bytes(tl, 8);
                    if !is_int(fl) || type_bytes(fl, 8) != 2 * tb {
                        continue;
                    }
                    let k = self.vshimm(b, sh);
                    if k != NONE && k >= 1 && k <= tb * 8 {
                        self.pfold[t.a as usize] = true;
                    }
                }
            }
        }
        // `FOLD_LANE` (multi-use): a lane read (`O_VEXTRACT`) of an 8- or 16-byte register vector whose uses
        // are all `O_VINSERT` (element-to-element `INS`) or `O_SPLAT` (element broadcast `DUP`) of matching
        // lane width folds directly into every user without touching a GP register.
        if (self.fold_ops & FOLD_LANE) != 0 {
            fill(&mut self.cnd, ni, 0);
            self.scan_ops([O_VINSERT, O_SPLAT]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                let tb = type_bytes(t.ty, 8);
                if self.pfold[i] || tb != 8 && tb != 16 {
                    continue;
                }
                let ex = ast::pick(t.op == O_VINSERT, t.b, t.a);
                if !is_inst(ex) || self.pfold[ex as usize] || b.insts[ex as usize].op != O_VEXTRACT {
                    continue;
                }
                let e = b.insts[ex as usize];
                let vt = b.type_of(e.a);
                let vb = type_bytes(vt, 8);
                if !is_vec(vt) || vb != 8 && vb != 16 {
                    continue;
                }
                let eb = type_bytes(lane_type(vt), 8);
                let ok_w = eb == 4 || eb == 8 || self.lane_narrow && (eb == 1 || eb == 2);
                if !ok_w {
                    continue;
                }
                if t.op == O_VINSERT {
                    if lane_type(t.ty) == e.ty {
                        self.cnd[ex as usize] += 1;
                    }
                } else if eb == type_bytes(lane_type(t.ty), 8) {
                    self.cnd[ex as usize] += 1;
                }
            }
            self.block_ops(b, O_VEXTRACT);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                if !self.pfold[i] && self.count[i] != 0 && self.cnd[i] == self.count[i] {
                    self.pfold[i] = true;
                }
            }
        }
        // `FOLD_LANE_MUL`: float vector splats (of a folded lane extract or a scalar float) whose uses are
        // all 8- or 16-byte float `O_FMUL` or `SIMD_FMA` fold into indexed `fmul`/`fmla ...[k]`.
        if (self.fold_ops & FOLD_LANE_MUL) != 0 {
            fill(&mut self.cnd, ni, 0);
            self.scan_ops([O_FMUL, O_VOP]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if self.pfold[i] || !is_vec(t.ty) || !is_float(lane_type(t.ty)) || type_bytes(t.ty, 8) != 8 && type_bytes(
                    t.ty,
                    8,
                ) != 16 {
                    continue;
                }
                let (a, bv, acc) = if t.op == O_FMUL {
                    (t.a, t.b, VNONE)
                } else if (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_FMA as u32 && t.b == 3 {
                    (b.pool[t.a as usize], b.pool[t.a as usize + 1], b.pool[t.a as usize + 2])
                } else {
                    continue;
                };
                if a == bv {
                    continue;
                }
                let sp = if is_inst(bv) && b.insts[bv as usize].op == O_SPLAT && b.insts[bv as usize].ty == t.ty && acc != bv {
                    bv
                } else if is_inst(a) && b.insts[a as usize].op == O_SPLAT && b.insts[a as usize].ty == t.ty && acc != a {
                    a
                } else {
                    VNONE
                };
                if sp == VNONE || self.pfold[sp as usize] {
                    continue;
                }
                let other = ast::pick(sp == bv, a, bv);
                if is_inst(other) && self.pfold[other as usize] {
                    continue;
                }
                let sa = b.insts[sp as usize].a;
                if !is_inst(sa) || b.insts[sa as usize].op != O_FCONST && (!self.pfold[sa as usize] || b.insts[sa as usize].op == O_VEXTRACT) {
                    self.cnd[sp as usize] += 1;
                }
            }
            self.block_ops(b, O_SPLAT);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                if !self.pfold[i] && self.count[i] != 0 && self.cnd[i] == self.count[i] {
                    self.pfold[i] = true;
                }
            }
        }
        if self.evex_bcst {
            self.scan_ops([O_FADD, O_FSUB, O_FMUL, O_FDIV]);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                let t = b.insts[i as usize];
                if !is_vec(t.ty) || !is_float(lane_type(t.ty)) || type_bytes(t.ty, 8) != 64 || self.pfold[i as usize] || t.a == t.b {
                    continue;
                }
                let comm = t.op == O_FADD || t.op == O_FMUL;
                let sp = if is_inst(t.b) && b.insts[t.b as usize].op == O_SPLAT && self.count[t.b as usize] == 1 && !self.pfold[t.b as usize] {
                    t.b
                } else if comm && is_inst(t.a) && b.insts[t.a as usize].op == O_SPLAT && self.count[t.a as usize] == 1 && !self.pfold[t.a as usize] {
                    t.a
                } else {
                    VNONE
                };
                if sp == VNONE || self.iblk[sp as usize] != self.iblk[i as usize] || i - sp > LDOP_REACH {
                    continue;
                }
                let other = ast::pick(sp == t.b, t.a, t.b);
                if is_inst(other) && self.pfold[other as usize] {
                    continue;
                }
                let ld = b.insts[sp as usize].a;
                if !is_inst(ld) || !self.pfold[ld as usize] || b.insts[ld as usize].op != O_LOAD || self.iblk[ld as usize] != self.iblk[i as usize] {
                    continue;
                }
                let mut clean = true;
                for j in sp + 1..i {
                    if writes_mem(b.insts[j as usize]) {
                        clean = false;
                        break;
                    }
                }
                if clean {
                    self.pfold[sp as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_VCMEM) != 0 {
            fill(&mut self.cnd, ni, 0);
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if !is_vec(t.ty) || type_bytes(t.ty, 8) != 16 || !self.vop_mem(t, t.ty) || !is_inst(t.b) || t.a == t.b || t.b < bk.start || self.pfold[i as usize] || is_inst(
                        t.a,
                    ) && self.pfold[t.a as usize] {
                        continue;
                    }
                    if b.insts[t.b as usize].op == O_WCONST {
                        self.cnd[t.b as usize] += 1;
                    }
                }
            }
            self.scan_ops([O_WCONST]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                if b.insts[i].op == O_WCONST && type_bytes(b.insts[i].ty, 8) == 16 && self.count[i] != 0 && self.cnd[i] == self.count[i] && !self.pfold[i] {
                    self.pfold[i] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_PAIR) != 0 {
            self.pair_parts(b);
        }
        if (self.fold_ops & FOLD_ADC) != 0 {
            self.carries(b);
        }
        if (self.fold_ops & FOLD_ZSHL) != 0 {
            self.scan_ops([O_SHL]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let t = b.insts[i];
                if t.op != O_SHL || !is_int(t.ty) || t.ty == T_I128 || self.pfold[i] || !is_inst(t.a) {
                    continue;
                }
                let s = int_const(b, t.b);
                let z = b.insts[t.a as usize];
                if z.op != O_ZEXT || self.count[t.a as usize] != 1 || self.pfold[t.a as usize] || is_inst(z.a) && self.pfold[z.a as usize] {
                    continue;
                }
                if s != u64::MAX && type_bits(b.type_of(z.a), 8) as u64 + s >= type_bits(t.ty, 8) as u64 && s < type_bits(
                    t.ty,
                    8,
                ) as u64 {
                    self.pfold[t.a as usize] = true;
                }
            }
        }
        if (self.fold_ops & FOLD_XUSE) != 0 {
            self.ext_uses(b);
        }
        self.count_exts(b);
        self.sinks(b);
        if (self.fold_ops & FOLD_VIEW) != 0 {
            self.views(b);
        }
        if (self.fold_ops & FOLD_LD3) != 0 {
            self.block_ops(b, O_VOP);
            for q in 0..self.scan.len() {
                let i = self.scan[q];
                if self.pfold[i as usize] || self.ld3_field(b, i) == NONE {
                    continue;
                }
                let t = b.insts[i as usize];
                for o in 0..3u32 {
                    let v = b.pool[(t.a + o) as usize];
                    if self.pfold[v as usize] {
                        continue;
                    }
                    let mut k: u32 = 0;
                    let end = (b.blocks[self.iblk[v as usize] as usize].start + b.blocks[self.iblk[v as usize] as usize].len).min(
                        v + 1 + LD3_REACH,
                    );
                    for j in v + 1..end {
                        let u = b.insts[j as usize];
                        if u.op == O_VOP && !self.pfold[j as usize] && self.ld3_field(b, j) != NONE {
                            for w in 0..3u32 {
                                k += (b.pool[(u.a + w) as usize] == v) as u32;
                            }
                        }
                    }
                    if k == self.count[v as usize] {
                        self.pfold[v as usize] = true;
                    }
                }
            }
        }
    }

    pub(package) const fn ld3_field(self: &Self, b: &Body, i: u32) u32 {
        let t = b.insts[i as usize];
        if !self.iblk_ok || t.op != O_VOP || (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_SHUFFLE as u32 || t.b != 3 || t.c == VNONE || !is_vec(
            t.ty,
        ) {
            return NONE;
        }
        let nb = type_bytes(t.ty, 8);
        let n = lanes(t.ty);
        if nb != 8 && nb != 16 || nb == 8 && n == 1 || b.pool[t.c as usize] != n {
            return NONE;
        }
        let r = b.pool[(t.c + 1) as usize];
        if r > 2 {
            return NONE;
        }
        for m in 0..n {
            if b.pool[(t.c + 1 + m) as usize] != r + 3 * m {
                return NONE;
            }
        }
        let v0 = b.pool[t.a as usize];
        if !is_inst(v0) {
            return NONE;
        }
        let l0 = b.insts[v0 as usize];
        let mut first = v0;
        for o in 0..3u32 {
            let v = b.pool[(t.a + o) as usize];
            if !is_inst(v) || self.iblk[v as usize] != self.iblk[i as usize] {
                return NONE;
            }
            let l = b.insts[v as usize];
            if l.op != O_LOAD || l.ty != t.ty || (l.aux & MEM_VOLATILE) != 0 || l.a != l0.a || l.c as i32 != l0.c as i32 + (o * nb) as i32 {
                return NONE;
            }
            first = first.min(v);
        }
        if i - first > LD3_REACH {
            return NONE;
        }
        for j in first + 1..i {
            if writes_mem(b.insts[j as usize]) {
                return NONE;
            }
        }
        return r;
    }

    fn views(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let mut any = false;
        for i in 0..ni {
            let t = b.insts[i];
            let copy = t.op == O_PTRADD && t.b == VNONE && t.c == 0;
            let zx = t.op == O_ZEXT;
            if t.op != O_TRUNC && !free_conv(t.op) && !copy && !zx || t.a == VNONE || (t.a & VFLAG) != 0 && !zx || self.pfold[i] || self.xtrunc[i] || self.sunk[i] || self.carry[i] != CARRY_NONE {
                continue;
            }
            let (fb, tb) = (word_bits(b.type_of(t.a)), word_bits(t.ty));
            let vcast = t.op == O_BITCAST && is_vec(t.ty) && is_vec(b.type_of(t.a)) && type_bytes(t.ty, 8) == type_bytes(
                b.type_of(t.a),
                8,
            );
            if !vcast && (fb == 0 || tb == 0 || tb > fb != zx) {
                continue;
            }
            if zx && !self.zero_above(b, t.a, ZERO_DEPTH) {
                if !is_inst(t.a) {
                    continue;
                }
                let o = b.insts[t.a as usize].op;
                let op32 = (self.fold_ops & FOLD_ZX32) != 0 && b.type_of(t.a) == T_I32 && t.ty == T_I64 && (o == O_ADD || o == O_SUB || o == O_AND || o == O_OR || o == O_XOR) && self.def_blk[t.a as usize] == self.def_blk[i];
                if !op32 || self.sunk[t.a as usize] || self.carry[t.a as usize] != CARRY_NONE {
                    continue;
                }
            }
            let r = self.seen(t.a);
            if is_inst(r) {
                let o = b.insts[r as usize].op;
                if self.pfold[r as usize] || o == O_ICONST || o == O_FCONST || o == O_SLOTADDR || o == O_SYMADDR || o == O_WCONST {
                    continue;
                }
            }
            if !any {
                fill(&mut self.view, ni, VNONE);
                any = true;
            }
            self.view[i] = r;
        }
        if !any {
            return;
        }
        for i in 0..ni {
            let mut r = self.view[i];
            while r != VNONE && self.seen(r) != r {
                r = self.seen(r);
            }
            self.view[i] = r;
            if r != VNONE && b.insts[i].op == O_ZEXT && (r & (VPARAM | VFLAG)) == 0 {
                if self.wide.len() == 0 {
                    fill(&mut self.wide, ni, false);
                }
                self.wide[r as usize] = true;
            }
        }
    }

    const fn zero_above(self: &Self, b: &Body, v: Value, d: u32) bool {
        if (v & VFLAG) != 0 {
            return true;
        }
        if !is_inst(v) || self.sunk[v as usize] || self.carry[v as usize] != CARRY_NONE {
            return false;
        }
        let t = b.insts[v as usize];
        if t.op == O_LOAD {
            let bits = word_bits(t.ty);
            if bits < 64 && (self.reg_param(b, t.a) || result_load(b, v, self.ret_regs)) {
                return false;
            }
            return true;
        }
        if t.op == O_ICMP || t.op == O_FCMP || self.xtrunc[v as usize] {
            return true;
        }
        if t.op == O_ZEXT {
            if !self.ext_args || word_bits(t.ty) >= 64 {
                return true;
            }
            return d != 0 && self.zero_above(b, t.a, d - 1);
        }
        let bits = word_bits(t.ty);
        if d == 0 || bits == 0 || !is_int(t.ty) {
            return false;
        }
        if t.op == O_AND {
            let mut k: u64 = 0;
            if bits < 64 && (const_of(b, t.b, &mut k) || const_of(b, t.a, &mut k)) && k >> bits as u64 == 0 {
                return true;
            }
            return self.zero_above(b, t.a, d - 1) && self.zero_above(b, t.b, d - 1);
        }
        if t.op == O_OR || t.op == O_XOR {
            return self.zero_above(b, t.a, d - 1) && self.zero_above(b, t.b, d - 1);
        }
        if t.op == O_TRUNC && bits < 64 && is_inst(t.a) && !self.sunk[t.a as usize] && self.carry[t.a as usize] == CARRY_NONE {
            let s = b.insts[t.a as usize];
            let sbits = word_bits(s.ty);
            let mut k: u64 = 0;
            if s.op == O_LSHR && const_of(b, s.b, &mut k) && k < sbits as u64 && sbits as u64 - k <= bits as u64 && (sbits >= 32 || self.zero_above(
                b,
                s.a,
                d - 1,
            )) {
                return true;
            }
            if s.op == O_AND && sbits >= 32 && (const_of(b, s.b, &mut k) || const_of(b, s.a, &mut k)) && k >> bits as u64 == 0 {
                return true;
            }
        }
        let mut k: u64 = 0;
        if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || !const_of(b, t.b, &mut k) || k >= bits as u64 {
            return false;
        }
        if bits == 32 && k > 0 {
            return true;
        }
        if t.op == O_LSHR {
            return self.zero_above(b, t.a, d - 1);
        }
        if t.op == O_ASHR {
            return false;
        }
        return shl_fits(b, t, k) && !self.sunk[t.a as usize] && self.carry[t.a as usize] == CARRY_NONE;
    }

    pub(package) const fn param_zero_above(self: &Self, b: &Body, px: u32) bool {
        let ni = b.insts.len() as u32;
        if px < ni || px >= ni + b.params.len() as u32 {
            return false;
        }
        let k = self.def_blk[px as usize];
        if k == 0 || k == NONE {
            return false;
        }
        let bits = word_bits(b.params[(px - ni) as usize]);
        if bits == 0 || bits >= 32 {
            return false;
        }
        let j = px - ni - b.blocks[k as usize].param_start;
        let pv = VPARAM | px - ni;
        let mut any = false;
        for i in self.pat[k as usize]..self.pat[k as usize + 1] {
            let p = self.preds[i as usize];
            if self.pos[p as usize] == NONE {
                continue;
            }
            let t = term(b, p);
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != k || j >= b.edge_nargs(ed) {
                    continue;
                }
                any = true;
                let raw = b.edge_arg(ed, j);
                let av = self.seen(raw);
                if raw == pv || av == pv || (av & VFLAG) != 0 {
                    continue;
                }
                let mut kv: u64 = 0;
                if const_of(b, av, &mut kv) && kv >> bits as u64 == 0 {
                    continue;
                }
                if self.zero_above(b, raw, ZERO_DEPTH) {
                    continue;
                }
                let abits = word_bits(b.type_of(av));
                if av == raw || abits == 0 || abits > bits || !self.zero_above(b, av, ZERO_DEPTH) {
                    return false;
                }
            }
        }
        return any;
    }

    fn ext_uses(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        self.scan_ops([O_ZEXT, O_SEXT]);
        if self.scan.len() == 0 {
            return;
        }
        fill(&mut self.xuse, ni, 0);
        let mut any = false;
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            if (t.op == O_ZEXT || t.op == O_SEXT) && t.ty == T_I64 && b.type_of(t.a) == T_I32 && !self.pfold[i] && self.count[i] != 0 && !(is_inst(
                t.a,
            ) && self.pfold[t.a as usize]) {
                self.xuse[i] = 1;
                any = true;
            }
        }
        if !any {
            return;
        }
        for i in 0..ni {
            let t = b.insts[i];
            if t.op != O_AND && t.op != O_OR {
                continue;
            }
            if is_inst(t.a) && b.insts[t.a as usize].op == O_ICMP {
                self.xuse[t.a as usize] = 4;
            }
            if is_inst(t.b) && b.insts[t.b as usize].op == O_ICMP {
                self.xuse[t.b as usize] = 4;
            }
        }
        for i in 0..ni {
            let t = b.insts[i];
            each_use(b, t, &mut self.succ);
            for u in 0..self.succ.len() {
                let v = self.succ[u];
                if !is_inst(v) || self.xuse[v as usize] != 1 {
                    continue;
                }
                let o = ast::pick(t.a == v, t.b, t.a);
                let cmp = t.op == O_ICMP && self.xuse[i] == 0 && t.a != t.b && o != VNONE && !(is_inst(o) && (b.insts[o as usize].op == O_ICONST || self.pfold[o as usize] || self.xuse[o as usize] != 0));
                let index = t.op == O_PTRADD && t.b == v && t.a != v;
                let addsub = (t.op == O_ADD && t.a != t.b || t.op == O_SUB && t.b == v && t.a != v) && !self.pfold[i] && t.ty == T_I64 && self.xuse[i] == 0 && o != VNONE && !(is_inst(
                    o,
                ) && (b.insts[o as usize].op == O_ICONST || self.pfold[o as usize] || self.xuse[o as usize] != 0));
                if !cmp && !index && !addsub {
                    self.xuse[v as usize] = 2;
                }
            }
        }
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            if self.xuse[i] == 1 {
                self.pfold[i] = true;
            }
        }
    }

    pub(package) const fn vshimm(self: &Self, b: &Body, t: Inst) u32 {
        if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || !is_vec(t.ty) {
            return NONE;
        }
        let eb = type_bytes(lane_type(t.ty), 8);
        let nb = type_bytes(t.ty, 8);
        let ok = if (self.fold_ops & FOLD_VSHIMM_ALL) != 0 {
            (nb == 8 || nb == 16) && !(nb == 8 && eb == 8)
        } else {
            (self.fold_ops & FOLD_VSHIMM) != 0 && eb >= 2 && !(t.op == O_ASHR && eb == 8) && (nb == 16 || nb == 32 && (self.fold_ops & FOLD_VSHIMM_WIDE) != 0)
        };
        return if ok {
            vec_shift_amount(b, t)
        } else {
            NONE
        };
    }

    const fn ldop_user(self: &Self, b: &Body, i: u32, end: u32) bool {
        let t = b.insts[i as usize];
        if (self.fold_ops & FOLD_VLDOP) != 0 && t.op == O_LOAD && is_vec(t.ty) {
            return self.vldop_user(b, i, end);
        }
        if t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 || !(is_int(t.ty) || is_float(t.ty)) || t.ty == T_I128 || self.count[i as usize] > 2 || self.pfold[i as usize] || self.reg_param(
            b,
            t.a,
        ) || result_load(b, i, self.ret_regs) {
            return false;
        }
        if self.count[i as usize] == 2 {
            return self.wide_load(b, i, end);
        }
        let mut u = i + 1;
        while u < end && u <= i + LDOP_REACH {
            let x = b.insts[u as usize];
            let alu = x.op == O_ADD || x.op == O_SUB || x.op == O_AND || x.op == O_OR || x.op == O_XOR || x.op == O_MUL;
            let fp = is_float(t.ty) && (x.op >= O_FADD && x.op <= O_FDIV && x.b == i || (self.fold_ops & FOLD_VLDOP) != 0 && x.op == O_SPLAT && x.a == i && (type_bytes(
                x.ty,
                8,
            ) == 32 || type_bytes(x.ty, 8) == 64));
            let br_i8 = t.ty == T_I8 && (x.op == O_BR && x.a == i || x.op == O_SELECT && x.a == i && x.b != i && x.c != i);
            if fp || br_i8 || !is_float(t.ty) && (x.op == O_ICMP || alu) && (x.a == i || x.b == i) {
                break;
            }
            if writes_mem(x) {
                return false;
            }
            u += 1;
        }
        if u == end || u > i + LDOP_REACH {
            return false;
        }
        let x = b.insts[u as usize];
        if t.ty == T_I8 && x.op == O_BR && x.a == i {
            for e in [x.b, x.c] {
                for q in 0..b.edge_nargs(e) {
                    if self.arg(b, e, q) == i {
                        return false;
                    }
                }
            }
            return true;
        }
        if t.ty == T_I8 && x.op == O_SELECT && x.a == i && x.b != i && x.c != i {
            return !self.pfold[u as usize];
        }
        let o = ast::pick(x.a == i, x.b, x.a);
        if is_inst(o) && self.pfold[o as usize] || x.op == O_MUL && (is_const_val(b, o) || o == i) {
            return false;
        }
        if is_float(t.ty) {
            return !self.pfold[u as usize];
        }
        if x.op != O_ICMP {
            let st = b.insts[u as usize + 1];
            let back = u == i + 1 && st.op == O_STORE && st.b == u && st.a == t.a && st.c == t.c;
            return !self.pfold[u as usize] && type_bits(t.ty, 8) >= 32 && (x.op != O_SUB || x.b == i) && !back;
        }
        if !self.pfold[u as usize] {
            return true;
        }
        if self.count[u as usize] != 1 {
            return false;
        }
        for w in u + 1..end {
            let y = b.insts[w as usize];
            if y.op == O_SELECT && y.a == u {
                let side = is_inst(y.b) && self.pfold[y.b as usize] || is_inst(y.c) && self.pfold[y.c as usize];
                let order = x.aux == C_ULT || x.aux == C_UGT || x.aux == C_ULE || x.aux == C_UGE;
                let wide = type_bits(t.ty, 8) >= 32;
                return !(side && order && wide);
            }
            if y.op == O_BR && y.a == u {
                return true;
            }
            if writes_mem(y) {
                return false;
            }
        }
        return false;
    }

    const fn zlane_user(self: &Self, b: &Body, i: u32, end: u32) bool {
        let t = b.insts[i as usize];
        let n = type_bytes(t.ty, 8);
        if t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 || !(is_int(t.ty) || is_float(t.ty)) || n != 4 && n != 8 || self.count[i as usize] != 1 || self.pfold[i as usize] || self.reg_param(
            b,
            t.a,
        ) || result_load(b, i, self.ret_regs) {
            return false;
        }
        let mut u = i + 1;
        while u < end && u <= i + LDOP_REACH {
            let x = b.insts[u as usize];
            if x.op == O_VINSERT && x.b == i {
                return x.aux == 0 && type_bytes(x.ty, 8) == 16 && lane_type(x.ty) == t.ty && zero_vec(b, x.a) && !self.pfold[u as usize];
            }
            if writes_mem(x) {
                return false;
            }
            u += 1;
        }
        return false;
    }

    const fn wide_load(self: &Self, b: &Body, i: u32, end: u32) bool {
        if b.insts[i as usize].ty != T_I64 {
            return false;
        }
        let mut lo = false;
        let mut hi = false;
        let mut other = VNONE;
        let mut u = i + 1;
        while u < end && u <= i + LDOP_REACH && !(lo && hi) {
            let x = b.insts[u as usize];
            if writes_mem(x) {
                return false;
            }
            let prod = x.op == O_MUL || x.op == O_MULHU || x.op == O_MULHS;
            if prod && (x.a == i || x.b == i) {
                let o = ast::pick(x.a == i, x.b, x.a);
                if x.ty != T_I64 || o == i || other != VNONE && o != other || is_inst(o) && self.pfold[o as usize] || self.pfold[u as usize] {
                    return false;
                }
                other = o;
                if x.op == O_MUL && !lo {
                    lo = true;
                } else if x.op != O_MUL && !hi {
                    hi = true;
                } else {
                    return false;
                }
            }
            u += 1;
        }
        return lo && hi;
    }

    const fn vop_mem(self: &Self, x: Inst, ty: u8) bool {
        let fl = x.op >= O_FADD && x.op <= O_FDIV && is_float(lane_type(ty));
        let int = (x.op == O_ADD || x.op == O_SUB || x.op == O_AND || x.op == O_OR || x.op == O_XOR) && !is_float(
            lane_type(ty),
        );
        let mul = x.op == O_MUL && (self.fold_ops & FOLD_VMUL) != 0 && is_int(lane_type(ty)) && type_bytes(
            lane_type(ty),
            8,
        ) == 4;
        return (fl || int || mul) && x.ty == ty;
    }

    const fn vldop_user(self: &Self, b: &Body, i: u32, end: u32) bool {
        let t = b.insts[i as usize];
        let n = type_bytes(t.ty, 8);
        if (t.aux & MEM_VOLATILE) != 0 || n != 16 && n != 32 || self.count[i as usize] != 1 || self.pfold[i as usize] || self.reg_param(
            b,
            t.a,
        ) || result_load(b, i, self.ret_regs) {
            return false;
        }
        let mut u = i + 1;
        while u < end && u <= i + LDOP_REACH {
            let x = b.insts[u as usize];
            if x.op == O_BITCAST && self.count[u as usize] == 0 {
                u += 1;
                continue;
            }
            if x.op == O_VCMP && (x.a == i || x.b == i) {
                let o = ast::pick(x.b == i, x.a, x.b);
                return n == 32 && vcmp_second(x, t.ty, x.a == i) && o != i && !self.pfold[u as usize] && !(is_inst(o) && self.pfold[o as usize]);
            }
            if self.vop_mem(x, t.ty) && (x.a == i || x.b == i) {
                let comm = (x.op == O_ADD || x.op == O_AND || x.op == O_OR || x.op == O_XOR) && !is_float(
                    lane_type(t.ty),
                );
                let o = ast::pick(x.b == i, x.a, x.b);
                return (x.b == i || comm) && o != i && !self.pfold[u as usize] && !(is_inst(o) && self.pfold[o as usize]);
            }
            if writes_mem(x) {
                return false;
            }
            u += 1;
        }
        return false;
    }

    pub(package) const fn uses_of(self: &Self, i: u32) Slice<Value> {
        let a = self.ua[i as usize] as usize;
        return self.uv[a..a + self.un[i as usize] as usize];
    }

    pub(package) const fn advance(self: &mut Self, b: &Body, i: u32) {
        let a = self.ua[i as usize];
        for u in a..a + self.un[i as usize] {
            let x = self.vix(b, self.uv[u as usize]);
            self.next[x as usize] = self.use_next[u as usize];
        }
    }

    pub(package) fn back_param(self: &Self, b: &Body, t: Inst, v: Value, pos: u32) u32 {
        let ne = jb_edges(t);
        for e in 0..ne {
            let x = edge_of(b, t, e);
            let tk = b.edge_target(x);
            if self.pos[tk as usize] > pos {
                continue;
            }
            let tb = b.blocks[tk as usize];
            for q in 0..b.edge_nargs(x) {
                if self.arg(b, x, q) != v {
                    continue;
                }
                let px = b.insts.len() as u32 + tb.param_start + q;
                if ne == 2 {
                    let ob = b.edge_target(edge_of(b, t, 1 - e));
                    let o = self.pos[ob as usize];
                    if self.lend[tk as usize] == NONE || self.in_loop(tk, ob) || o != NONE && self.end[px as usize] >= o && reads_before(
                        self,
                        b,
                        ob,
                        tk,
                        VPARAM | px - b.insts.len() as u32,
                        &self.pos,
                        self.end[px as usize],
                    ) {
                        return NONE;
                    }
                }
                return px;
            }
        }
        return NONE;
    }

    /// Mark shrink-wrap framed region (`self.after`): every block reachable from `framed` plus
    /// enclosing loops so no warm block enters and leaves a frame inside a loop.
    pub(package) fn set_after(self: &mut Self, b: &Body, framed: &Vector<bool>) {
        let nb = b.blocks.len();
        let mut root = replace(&mut self.tmp_u32a, Vector::<u32>::new());
        let mut es = replace(&mut self.tmp_es, Vector::<u32>::new());
        let mut fr = replace(&mut self.tmp_b1, Vector::<bool>::new());
        let mut looped = replace(&mut self.tmp_b2, Vector::<bool>::new());
        let mut seen = replace(&mut self.tmp_seen, Vector::<bool>::new());
        let mut work = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        defer {
            self.tmp_u32a = root;
            self.tmp_es = es;
            self.tmp_b1 = fr;
            self.tmp_b2 = looped;
            self.tmp_seen = seen;
            self.tmp_u32b = work;
        }
        root.truncate(0);
        for k in 0..nb {
            root.push(k as u32);
        }
        es.truncate(0);
        for k in 0..nb {
            if !self.rare[k] {
                continue;
            }
            let bk = b.blocks[k];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
            for e in 0..es.len() {
                let s = b.edge_target(es[e]);
                if self.rare[s as usize] {
                    let x = find_root(&mut root, k as u32);
                    let y = find_root(&mut root, s);
                    if x != y {
                        root[x.max(y) as usize] = x.min(y);
                    }
                }
            }
        }
        fill(&mut fr, nb, false);
        for k in 0..nb {
            if framed[k] {
                fr[find_root(&mut root, k as u32) as usize] = true;
            }
        }
        fill(&mut looped, nb, false);
        for k in 0..nb {
            if framed[k] && !self.rare[k] && self.inner[k] != NONE {
                looped[self.outermost(k as u32) as usize] = true;
            }
        }
        self.after.truncate(0);
        for k in 0..nb {
            self.after.push(
                self.rare[k] && fr[find_root(&mut root, k as u32) as usize] || framed[k] || self.inner[k] != NONE && looped[self.outermost(
                    k as u32,
                ) as usize],
            );
        }
        fill(&mut seen, nb, false);
        work.truncate(0);
        if nb != 0 && !self.after[0] {
            seen[0] = true;
            work.push(0);
        }
        while let Some(k) = work.pop() {
            let bk = b.blocks[k as usize];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
            for e in 0..es.len() {
                let s = b.edge_target(es[e]) as usize;
                if !seen[s] && !self.after[s] {
                    seen[s] = true;
                    work.push(s as u32);
                }
            }
        }
        for k in 0..nb {
            if self.rpo[k] != NONE && !seen[k] {
                self.after[k] = true;
            }
        }
    }

    const fn outermost(self: &Self, k: u32) u32 {
        let mut h = self.inner[k as usize];
        while self.parent[h as usize] != NONE {
            h = self.parent[h as usize];
        }
        return h;
    }

    pub(package) fn lives_across(self: &mut Self, p: &Package, b: &Body, d: u32, i: u32) u32 {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let pd = self.pos[d as usize];
        let res = if (b.pool[b.sig as usize + 2] & AGG) != 0 {
            ni + b.blocks[0].param_start + b.pool[b.sig as usize]
        } else {
            NONE
        };
        let mut n: u32 = 0;
        for x in 0..self.end.len() as u32 {
            let k = self.def_blk[x as usize];
            if x == i || x == res || k == NONE || self.pos[k as usize] == NONE || x < ni && remat_inst(p, b, x) {
                continue;
            }
            let before = if k == d {
                x >= ni && x < nv || x < i || x >= nv && (x - nv) as usize < self.flag_inst.len() && self.flag_inst[(x - nv) as usize] < i
            } else {
                self.pos[k as usize] < pd
            };
            let v = self.val_of(b, x);
            if v != VNONE && before && (self.end[x as usize] > pd || self.end[x as usize] == pd && self.reads_after(
                b,
                d,
                i,
                v,
            )) {
                n += 1;
            }
        }
        return n;
    }

    pub(package) const fn around_cost(self: &Self, d: u32, n: u32, per: u32) u64 {
        return self.freq[d as usize] * 2 * ((n + per - 1) / per) as u64;
    }

    pub(package) fn after_into(self: &mut Self, b: &Body) u64 {
        if self.after[0] {
            return FREQ_MAX;
        }
        return self.after_edges(b, false, false);
    }

    pub(package) fn after_out(self: &mut Self, b: &Body) u64 {
        return self.after_edges(b, true, false);
    }

    pub(package) fn after_out_for(self: &mut Self, b: &Body, width: u32) u64 {
        return self.after_edges(b, true, width == 1);
    }

    fn after_edges(self: &mut Self, b: &Body, leave: bool, skip_pure_exit: bool) u64 {
        let mut into: u64 = 0;
        for p in 0..b.blocks.len() {
            if self.rpo[p] == NONE || self.after[p] != leave {
                continue;
            }
            let bk = b.blocks[p];
            let tm = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(tm, &mut self.fedges);
            let mut total: u64 = 0;
            for e in 0..self.fedges.len() {
                total += self.edge_weight(tm, e, b.edge_target(self.fedges[e]));
            }
            for e in 0..self.fedges.len() {
                let t = b.edge_target(self.fedges[e]);
                if self.after[t as usize] == leave {
                    continue;
                }
                if skip_pure_exit {
                    let tbk = b.blocks[t as usize];
                    if tbk.len >= 1 && tbk.len <= 8 {
                        let ttm = b.insts[(tbk.start + tbk.len - 1) as usize];
                        if ttm.op == O_RET || ttm.op == O_UNREACHABLE {
                            continue;
                        }
                    }
                }
                let mut share = self.freq[p] * self.edge_weight(tm, e, t) / total;
                let mut h = self.inner[p];
                while h != NONE && !self.in_loop(h, t) {
                    share /= FREQ_LOOP;
                    h = self.parent[h as usize];
                }
                into += share;
            }
        }
        return into;
    }

    pub(package) const fn frame_pays(self: &Self, into: u64, around: u64) bool {
        return 3 * into + around < ast::pick(around != 0, 4u64, 2u64) * FREQ_ENTRY;
    }

    pub(package) const fn frame_keeps(self: &Self, into: u64, out: u64, n: u32, per: u32) bool {
        let saves = 2 * ((n + per - 1) / per) as u64;
        return (3 + saves + n as u64) * into + (2 + n as u64) * out < (2 + saves) * FREQ_ENTRY;
    }

    pub(package) const fn frame_half(self: &Self, into: u64, out: u64) bool {
        return 2 * into + out <= FREQ_ENTRY;
    }

    pub(package) const fn frame_half_for(self: &Self, into: u64, out: u64, width: u32) bool {
        return 2 * into + out <= FREQ_ENTRY || width == 1 && out == 0 && 10 * into <= 9 * FREQ_ENTRY;
    }

    pub(package) fn reads_after(self: &mut Self, b: &Body, k: u32, i: u32, v: Value) bool {
        let bk = b.blocks[k as usize];
        let mut out = replace(&mut self.rd, Vector::<Value>::new());
        let mut found = false;
        for j in i + 1..bk.start + bk.len {
            self.uses_at(b, j, &mut out);
            for u in 0..out.len() {
                found = found || out[u] == v;
            }
            if found {
                break;
            }
        }
        self.rd = out;
        return found;
    }

    pub(package) fn slot_partner(self: &Self, b: &Body, m: u32, px: u32) bool {
        let d = self.def_blk[m as usize];
        let h = self.def_blk[px as usize];
        if self.sole[px as usize] != m || d == NONE || h == NONE || self.pos[d as usize] == NONE || self.pos[h as usize] == NONE {
            return false;
        }
        let ph = self.pos[h as usize];
        let mut l = self.inner[d as usize];
        while l != NONE {
            if ph < self.pos[l as usize] || ph > self.lend[l as usize] {
                return false;
            }
            l = self.parent[l as usize];
        }
        let ni = b.insts.len() as u32;
        let q = px - ni - b.blocks[h as usize].param_start;
        let lo = self.pos[d as usize];
        let hi = self.end[m as usize];
        let mut live = Vector::<bool>::new();
        for p in lo..hi + 1 {
            let t = term(b, self.order[p as usize]);
            let mut other = false;
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                let j = b.edge_target(ed);
                if j == h {
                    other = other || self.arg(b, ed, q) != m;
                    continue;
                }
                let jt = term(b, j);
                if jt.op != O_JMP || b.edge_target(jt.a) != h {
                    continue;
                }
                let jb = b.blocks[j as usize];
                let a = self.arg(b, jt.a, q);
                other = other || (a & VPARAM) != 0 && (a & ~VPARAM) >= jb.param_start && (a & ~VPARAM) < jb.param_start + jb.param_len as u32 && self.arg(
                    b,
                    ed,
                    (a & ~VPARAM) - jb.param_start,
                ) != m;
            }
            if !other {
                continue;
            }
            if live.len() == 0 {
                self.live_into(b, m, d, lo, hi, &mut live);
            }
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                let sp = self.pos[b.edge_target(ed) as usize];
                if sp >= lo && sp <= hi && live[(sp - lo) as usize] {
                    return false;
                }
                for a in 0..b.edge_nargs(ed) {
                    if self.arg(b, ed, a) == m {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    pub(package) fn live_in(self: &Self, b: &Body, x: u32, k: u32) bool {
        let d = self.def_blk[x as usize];
        if d == NONE || d == k || self.pos[d as usize] == NONE || self.pos[k as usize] == NONE {
            return false;
        }
        let lo = self.pos[d as usize];
        let hi = self.end[x as usize];
        let p = self.pos[k as usize];
        if p < lo || p > hi {
            return false;
        }
        let v = self.val_of(b, x);
        if v == VNONE {
            return false;
        }
        let mut out = Vector::<bool>::new();
        self.live_into(b, v, d, lo, hi, &mut out);
        return out[(p - lo) as usize];
    }

    fn live_into(self: &Self, b: &Body, m: u32, d: u32, lo: u32, hi: u32, out: &mut Vector<bool>) {
        let n = (hi - lo + 1) as usize;
        let mut reads = Vector::<bool>::with_capacity(n);
        for p in lo..hi + 1 {
            let bk = b.blocks[self.order[p as usize] as usize];
            let mut r = false;
            for i in bk.start..bk.start + bk.len {
                let us = self.uses_of(i);
                for u in 0..us.len() {
                    r = r || us[u] == m;
                }
            }
            reads.push(r);
        }
        self.live_spread(b, d, lo, hi, &reads, out);
    }

    fn live_spread(self: &Self, b: &Body, d: u32, lo: u32, hi: u32, reads: &Vector<bool>, out: &mut Vector<bool>) {
        let n = (hi - lo + 1) as usize;
        fill(out, n, false);
        let mut changed = true;
        let mut passes: usize = 0;
        while changed && passes <= n {
            changed = false;
            passes += 1;
            for k in 0..n {
                let p = hi - k as u32;
                let blk = self.order[p as usize];
                if blk == d || out[n - 1 - k] {
                    continue;
                }
                let mut l = reads[n - 1 - k];
                let t = term(b, blk);
                for e in 0..edge_count(t) {
                    let sp = self.pos[b.edge_target(edge_of(b, t, e)) as usize];
                    l = l || sp >= lo && sp <= hi && out[(sp - lo) as usize];
                }
                if l {
                    out[n - 1 - k] = true;
                    changed = true;
                }
            }
        }
    }

    const fn fold_addrs(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let mut any_m = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for j in bk.start..bk.start + bk.len {
                let pa = self.addr_of(b, j);
                if pa == NONE || self.fold[j as usize] {
                    continue;
                }
                let p = b.insts[pa as usize];
                if p.op != O_PTRADD || p.b == VNONE || p.c != 0 || scale_of(p) != 1 && scale_of(p) != 2 && scale_of(p) != 4 && scale_of(
                    p,
                ) != 8 || self.pfold[pa as usize] || self.count[pa as usize] == 0 {
                    continue;
                }
                if !any_m {
                    fill(&mut self.cnd, ni, 0);
                    fill(&mut self.andu, ni, 0);
                    any_m = true;
                }
                self.cnd[pa as usize] += 1;
                let pb = self.def_blk[pa as usize];
                let ub = k as u32;
                if ub != pb {
                    if self.freq[ub as usize] > self.freq[pb as usize] {
                        self.andu[pa as usize] |= 2;
                    } else {
                        self.andu[pa as usize] |= 1;
                    }
                }
            }
        }
        if !any_m {
            return;
        }
        for j in 0..ni {
            if self.fold[j] {
                continue;
            }
            let pa = self.addr_of(b, j as u32);
            if pa == NONE {
                continue;
            }
            let cnt = self.count[pa as usize];
            if self.cnd[pa as usize] != cnt || (self.andu[pa as usize] & 2) != 0 {
                continue;
            }
            if !self.pfold[pa as usize] {
                let p = b.insts[pa as usize];
                let pb = self.def_blk[pa as usize];
                let cross = (self.andu[pa as usize] & 1) != 0;
                let ok = if !cross {
                    true
                } else if cnt > 4 {
                    false
                } else {
                    let va = self.seen(p.a);
                    let mut vb = self.seen(p.b);
                    if is_inst(vb) && b.insts[vb as usize].op == O_ZEXT && b.type_of(b.insts[vb as usize].a) == T_I32 && b.insts[vb as usize].ty == T_I64 {
                        let za = b.insts[vb as usize].a;
                        let op32 = (self.fold_ops & FOLD_ZX32) != 0 && is_inst(za) && self.def_blk[za as usize] == self.def_blk[vb as usize] && (b.insts[za as usize].op == O_ADD || b.insts[za as usize].op == O_SUB || b.insts[za as usize].op == O_AND || b.insts[za as usize].op == O_OR || b.insts[za as usize].op == O_XOR);
                        if self.zero_above(b, za, ZERO_DEPTH) || op32 {
                            vb = za;
                        }
                    }
                    let a_shared = (va & (VPARAM | VFLAG)) != 0 || self.count[va as usize] > 1 || self.def_blk[va as usize] != pb;
                    let b_shared = (vb & (VPARAM | VFLAG)) != 0 || self.count[vb as usize] > 1 || self.def_blk[vb as usize] != pb;
                    a_shared && b_shared
                };
                if !ok {
                    self.cnd[pa as usize] = 0;
                    continue;
                }
                self.pfold[pa as usize] = true;
            }
            self.fold[j] = true;
        }
    }

    const fn addr_of(self: &Self, b: &Body, j: u32) u32 {
        let t = b.insts[j as usize];
        if t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || (t.a & (VPARAM | VFLAG)) != 0 || t.op == O_STORE && t.b == t.a {
            return NONE;
        }
        let ty = if t.op == O_LOAD {
            t.ty
        } else {
            b.type_of(t.b)
        };
        let n = type_bytes(ty, 8);
        return ast::pick(is_vec(ty) && n != 8 && n != 16 || ty == T_I128, NONE, t.a);
    }

    pub(package) const fn zero_param(self: &Self, b: &Body, v: Value) bool {
        if (v & VPARAM) == 0 {
            return false;
        }
        let k = self.def_blk[self.vix(b, v) as usize];
        if k == 0 {
            return false;
        }
        let q = (v & ~VPARAM) - b.blocks[k as usize].param_start;
        for j in self.pat[k as usize]..self.pat[k as usize + 1] {
            let pb = b.blocks[self.preds[j as usize] as usize];
            let t = b.insts[(pb.start + pb.len - 1) as usize];
            let ne = edge_count(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                let mut c: u64 = 0;
                if b.edge_target(ed) == k && !const_of(b, self.arg(b, ed, q), &mut c) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) const fn relays_slot(self: &Self, b: &Body, s: u32) bool {
        for q in 0..self.relayed.len() {
            if b.insts[b.insts[(self.relayed[q] & 0xFFFFFFFF) as usize].a as usize].a == s {
                return true;
            }
        }
        return false;
    }

    /// Assign aligned stack offsets (`off`) for live LIR slots starting at `at`, reusing bytes across
    /// non-interfering non-escaped slots via single-block interval or multi-block graph coloring (`spans`).
    /// Returns the new frame top offset.
    pub(package) fn place_slots(self: &mut Self, pk: &Package, b: &Body, at: u32, off: &mut Vector<u32>) u32 {
        let ns = b.slots.len();
        let ni = b.insts.len();
        fill(&mut self.slot_end, ns, NONE);
        let sp = &mut self.spans;
        sp.multi_colored = false;
        fill(off, ns, 0);
        let share = ns > 1;
        // Phase 1: propagate `O_SLOTADDR`/`O_PTRADD` provenance, mark escapes, and record per-slot access windows.
        if share {
            fill(&mut sp.of, ni, NONE);
            fill(&mut sp.pos, ni, NONE);
            fill(&mut sp.blk, ns, NONE);
            fill(&mut sp.first, ns, NONE);
            fill(&mut sp.last, ns, 0);
            fill(&mut sp.own, ns, false);
            fill(&mut sp.esc, ns, false);
            const OF_BOTH: u32 = NONE - 1;
            for j in 0..ni {
                let t0 = b.insts[j];
                if t0.op == O_SLOTADDR {
                    sp.of[j] = t0.a;
                }
            }
            for _ in 0..ni + 1 {
                let mut chg = false;
                for j in 0..ni {
                    let t0 = b.insts[j];
                    if sp.of[j] == OF_BOTH {
                        continue;
                    }
                    if t0.op == O_PTRADD || t0.op == O_BITCAST && t0.ty == T_PTR {
                        if is_inst(t0.a) {
                            let sa = sp.of[t0.a as usize];
                            if sa != NONE && sa != sp.of[j] {
                                sp.of[j] = sa;
                                chg = true;
                            }
                        }
                    } else if t0.op == O_SELECT && t0.ty == T_PTR {
                        let sb = if is_inst(t0.b) {
                            sp.of[t0.b as usize]
                        } else {
                            NONE
                        };
                        let sc = if is_inst(t0.c) {
                            sp.of[t0.c as usize]
                        } else {
                            NONE
                        };
                        let mut ns0 = NONE;
                        if sb == OF_BOTH || sc == OF_BOTH {
                            ns0 = OF_BOTH;
                        } else if sb != NONE && sc != NONE {
                            ns0 = ast::pick(sb == sc, sb, OF_BOTH);
                        } else if sb != NONE {
                            ns0 = sb;
                        } else if sc != NONE {
                            ns0 = sc;
                        }
                        if ns0 != NONE && ns0 != sp.of[j] {
                            sp.of[j] = ns0;
                            chg = true;
                        }
                    }
                }
                if !chg {
                    break;
                }
            }
            for j in 0..ni {
                if sp.of[j] == OF_BOTH {
                    sp.of[j] = NONE;
                }
            }
            let mut i = ni;
            while i > 0 {
                i -= 1;
                if sp.pos[i] == NONE {
                    sp.pos[i] = i as u32;
                }
                let t = b.insts[i];
                let op = t.op;
                let pass_ptr = (op == O_SELECT || op == O_BITCAST) && t.ty == T_PTR && sp.of[i] != NONE;
                let pass_sys = op == O_SYS && sys_no_escape_ptr(t.aux);
                let other = op != O_SLOTADDR && op != O_PTRADD && op != O_LOAD && op != O_STORE && op != O_MEMCPY && op != O_MEMSET && op != O_CALL && op != O_CALLIND && !pass_ptr && !pass_sys;
                each_use(b, t, &mut sp.us);
                for q in 0..sp.us.len() {
                    let v = sp.us[q];
                    if is_inst(v) && (self.pfold[v as usize] || self.sunk[v as usize]) && (sp.pos[v as usize] == NONE || sp.pos[v as usize] < sp.pos[i]) {
                        sp.pos[v as usize] = sp.pos[i];
                    }
                    if other {
                        sp.escape(v);
                    }
                }
            }
            for k in 0..b.blocks.len() {
                if k < self.rpo.len() && self.rpo[k] == NONE || k < self.pos.len() && self.pos[k] == NONE {
                    continue;
                }
                let bk = b.blocks[k];
                for j in bk.start..bk.start + bk.len {
                    let t = b.insts[j as usize];
                    let p = sp.pos[j as usize];
                    let cross = p < bk.start || p >= bk.start + bk.len;
                    let kb = ast::pick(!cross, k as u32, SPAN_BLOCKS);
                    if t.op == O_PTRADD {
                        sp.escape(t.b);
                    } else if t.op == O_SELECT && t.ty == T_PTR {
                        sp.escape(t.a);
                    } else if t.op == O_LOAD {
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, false);
                        }
                        if wide_vec(t.ty) {
                            let has_end = j as usize < self.end.len() && j as usize < self.last.len();
                            let l = if has_end {
                                self.last[j as usize]
                            } else {
                                0
                            };
                            if has_end && !cross && self.end[j as usize] == self.pos[k] && l != 0 {
                                sp.access(t.a, kb, sp.pos[l as usize], false);
                            } else {
                                sp.escape(t.a);
                            }
                        }
                    } else if t.op == O_STORE {
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, true);
                        }
                        sp.escape(t.b);
                        if !cross && is_inst(t.b) && into_store(b, t.b) == j {
                            sp.access(t.a, kb, sp.pos[t.b as usize], true);
                        }
                    } else if t.op == O_MEMCPY || t.op == O_MEMSET {
                        if t.op == O_MEMCPY && !cross {
                            sp.access(t.b, kb, p, false);
                        } else {
                            sp.escape(t.b);
                        }
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, true);
                        }
                        sp.escape(t.c);
                    } else if t.op == O_SYS && sys_no_escape_ptr(t.aux) {
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, sys_write_bytes(t.aux) != 0);
                        }
                        if t.b != VNONE {
                            sp.escape(t.b);
                        }
                        if t.c != VNONE {
                            sp.escape(t.c);
                        }
                    } else if t.op == O_CALL || t.op == O_CALLIND {
                        let esc = if t.op == O_CALL {
                            pk.syms[b.syms[t.a as usize] as usize].esc
                        } else {
                            sp.escape(t.a);
                            ~0u64
                        };
                        let np = b.pool[t.b as usize];
                        let sret = (b.pool[t.b as usize + 2] & AGG) != 0;
                        for q in 0..t.aux as u32 {
                            let v = b.pool[(t.c + q) as usize];
                            if !cross && q < np && ((b.pool[(t.b + 3 + q) as usize] & AGG) != 0 || q < 64 && (esc >> q as u64 & 1) == 0) {
                                sp.access(v, kb, p, false);
                            } else if !cross && q == np && sret {
                                sp.access(v, kb, p, true);
                            } else {
                                sp.escape(v);
                            }
                        }
                    }
                }
            }
            let nb = b.blocks.len();
            if nb > 1 && nb <= 2048 && ns <= 256 && self.rpo.len() == nb && self.pos.len() == nb {
                let mut n_multi: u32 = 0;
                let mut n_col: u32 = 0;
                for k in 0..ns {
                    if self.slot_al[k] != 0 && !sp.esc[k] && sp.blk[k] != NONE {
                        n_col += 1;
                        if sp.blk[k] == SPAN_BLOCKS {
                            n_multi += 1;
                        }
                    }
                }
                if n_multi != 0 && n_col > 1 {
                    return self.color_multi_slots(pk, b, at, off);
                }
            }
        }
        // Phase 2: place small dedicated slots first, pack single-block reusable slots by start-pos sweep, then large dedicated slots.
        let mut end = at;
        sp.order.truncate(0);
        let mut has_large_ded = false;
        for k in 0..ns {
            let al = self.slot_al[k];
            if al == 0 {
                continue;
            }
            if !share || sp.own[k] || sp.blk[k] == NONE || sp.blk[k] == SPAN_BLOCKS {
                if b.slots[k].size <= 64 {
                    end = end + al - 1 & ~(al - 1);
                    off[k] = end;
                    end += b.slots[k].size;
                } else {
                    has_large_ded = true;
                }
            } else {
                sp.order.push(sp.first[k] as u64 << 32 | k as u64);
            }
        }
        let base = end;
        let mut top = end;
        sp.order.sort();
        let mut blk = NONE;
        for e in 0..sp.order.len() {
            let k = (sp.order[e] as u32) as usize;
            if sp.blk[k] != blk {
                blk = sp.blk[k];
                sp.live.truncate(0);
            }
            let first = sp.first[k];
            let mut w: usize = 0;
            for q in 0..sp.live.len() {
                if (sp.live[q] >> 32) as u32 >= first {
                    sp.live.set(w, sp.live[q]);
                    w += 1;
                }
            }
            sp.live.truncate(w);
            let al = self.slot_al[k];
            let size = b.slots[k].size;
            let mut o = base + al - 1 & ~(al - 1);
            for _ in 0..sp.live.len() + 1 {
                let mut moved = false;
                for q in 0..sp.live.len() {
                    let lk = (sp.live[q] as u32) as usize;
                    if o < off[lk] + b.slots[lk].size && off[lk] < o + size {
                        o = off[lk] + b.slots[lk].size + al - 1 & ~(al - 1);
                        moved = true;
                    }
                }
                if !moved {
                    break;
                }
            }
            off[k] = o;
            top = top.max(o + size);
            sp.live.push(sp.last[k] as u64 << 32 | k as u64);
            self.slot_end.set(k, sp.last[k]);
        }
        if has_large_ded {
            for k in 0..ns {
                let al = self.slot_al[k];
                if al == 0 || b.slots[k].size <= 64 {
                    continue;
                }
                if !share || sp.own[k] || sp.blk[k] == NONE || sp.blk[k] == SPAN_BLOCKS {
                    top = top + al - 1 & ~(al - 1);
                    off[k] = top;
                    top += b.slots[k].size;
                }
            }
        }
        return top;
    }

    // Multi-block stack-slot graph colorer invoked by `place_slots` when unescaped slots span
    // multiple blocks (`nb <= 2048`, `ns <= 256`). Computes forward `born` and backward `need`
    // bitvector dataflow to build an exact interference matrix (`sp.interf`), then greedily packs
    // slots (small-before-large, largest/most-aligned first within each tier) into aligned offsets.
    fn color_multi_slots(self: &mut Self, pk: &Package, b: &Body, at: u32, off: &mut Vector<u32>) u32 {
        let ns = b.slots.len();
        let nb = b.blocks.len();
        let sp = &mut self.spans;
        sp.multi_colored = true;
        let mut end = at;
        fill(&mut sp.c_id, ns, NONE);
        sp.c_slot.truncate(0);
        let mut has_large_ded = false;
        for k in 0..ns {
            let al = self.slot_al[k];
            if al == 0 {
                continue;
            }
            if sp.esc[k] || sp.blk[k] == NONE {
                if b.slots[k].size <= 64 {
                    end = end + al - 1 & ~(al - 1);
                    off[k] = end;
                    end += b.slots[k].size;
                } else {
                    has_large_ded = true;
                }
            } else {
                sp.c_id[k] = sp.c_slot.len() as u32;
                sp.c_slot.push(k as u32);
            }
        }
        let base = end;
        let m = sp.c_slot.len();
        let wcnt = (m + 63) / 64;
        let tw = nb * wcnt;
        fill(&mut sp.rpo_blk, nb, NONE);
        for k in 0..nb {
            let r = self.rpo[k];
            if r != NONE && self.pos[k] != NONE && r as usize < nb {
                sp.rpo_blk[r as usize] = k as u32;
            }
        }
        fill(&mut sp.has_write, tw, 0);
        fill(&mut sp.up_read, tw, 0);
        fill(&mut sp.kill, tw, 0);
        fill(&mut sp.t_seen, m, NONE);
        fill(&mut sp.t_lo, m, NONE);
        fill(&mut sp.t_hi, m, 0);
        fill(&mut sp.blk_at, nb + 1, 0);
        sp.blk_s.truncate(0);
        sp.blk_lo.truncate(0);
        sp.blk_hi.truncate(0);

        // Phase 1: collect per-block slot read/write/full-kill summaries and local `[t_lo, t_hi]` intervals.
        let mut wmask = Vector::<u64>::new();
        fill(&mut wmask, m, 0);
        for k in 0..nb {
            sp.blk_at[k] = sp.blk_s.len() as u32;
            if self.rpo[k] == NONE || self.pos[k] == NONE {
                continue;
            }
            let kb = k * wcnt;
            let bk = b.blocks[k];
            sp.touched.truncate(0);
            for j in bk.start..bk.start + bk.len {
                let t = b.insts[j as usize];
                let p = sp.pos[j as usize];
                if t.op == O_LOAD {
                    let s = if is_inst(t.a) {
                        sp.of[t.a as usize]
                    } else {
                        NONE
                    };
                    let mut covered = false;
                    if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR {
                        let ci = sp.c_id[s as usize];
                        let off_b = (t.c as i32) as i64;
                        let sz_b = type_bytes(t.ty, pk.ptr_bytes) as i64;
                        if ci != NONE && sp.t_seen[ci as usize] == k as u32 && off_b >= 0 && sz_b > 0 && off_b + sz_b <= 64 {
                            let rm: u64 = if sz_b == 64 {
                                ~0u64
                            } else {
                                (1u64 << sz_b as u64) - 1 << off_b as u64
                            };
                            covered = (wmask[ci as usize] & rm) == rm;
                        }
                    }
                    sp.note_col(t.a, k as u32, kb, p, !covered, false, false);
                    if wide_vec(t.ty) && j as usize < self.end.len() && j as usize < self.last.len() {
                        let l = self.last[j as usize];
                        if self.end[j as usize] == self.pos[k] && l != 0 {
                            sp.note_col(t.a, k as u32, kb, sp.pos[l as usize], !covered, false, false);
                        }
                    }
                } else if t.op == O_STORE {
                    let s = if is_inst(t.a) {
                        sp.of[t.a as usize]
                    } else {
                        NONE
                    };
                    let sz_b = type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
                    let mut fk = s != NONE && b.insts[t.a as usize].op == O_SLOTADDR && t.c == 0 && sz_b >= b.slots[s as usize].size as i64;
                    if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR {
                        let ci = sp.c_id[s as usize];
                        let off_b = (t.c as i32) as i64;
                        let ssz = b.slots[s as usize].size as i64;
                        if ci != NONE && off_b >= 0 && sz_b > 0 && off_b + sz_b <= 64 {
                            if sp.t_seen[ci as usize] != k as u32 {
                                wmask[ci as usize] = 0;
                            }
                            let wm: u64 = if sz_b == 64 {
                                ~0u64
                            } else {
                                (1u64 << sz_b as u64) - 1 << off_b as u64
                            };
                            wmask[ci as usize] |= wm;
                            if ssz > 0 && ssz <= 64 {
                                let full: u64 = if ssz == 64 {
                                    ~0u64
                                } else {
                                    (1u64 << ssz as u64) - 1
                                };
                                fk = fk || (wmask[ci as usize] & full) == full;
                            }
                        }
                    }
                    sp.note_col(t.a, k as u32, kb, p, false, true, fk);
                    if is_inst(t.b) && into_store(b, t.b) == j {
                        sp.note_col(t.a, k as u32, kb, sp.pos[t.b as usize], false, true, fk);
                    }
                } else if t.op == O_MEMCPY || t.op == O_MEMSET {
                    if t.op == O_MEMCPY {
                        sp.note_col(t.b, k as u32, kb, p, true, false, false);
                    }
                    let s = if is_inst(t.a) {
                        sp.of[t.a as usize]
                    } else {
                        NONE
                    };
                    let mut fk = false;
                    if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR && is_inst(t.c) {
                        let ci_inst = b.insts[t.c as usize];
                        if ci_inst.op == O_ICONST && ci_inst.ty != T_I128 {
                            let n = ci_inst.a as u64 | ci_inst.b as u64 << 32;
                            let ssz = b.slots[s as usize].size as u64;
                            fk = n >= ssz;
                            let ci = sp.c_id[s as usize];
                            if ci != NONE && n > 0 {
                                if sp.t_seen[ci as usize] != k as u32 {
                                    wmask[ci as usize] = 0;
                                }
                                let cl = n.min(64);
                                let wm: u64 = if cl == 64 {
                                    ~0u64
                                } else {
                                    (1u64 << cl) - 1
                                };
                                wmask[ci as usize] |= wm;
                                if ssz > 0 && ssz <= 64 {
                                    let full: u64 = if ssz == 64 {
                                        ~0u64
                                    } else {
                                        (1u64 << ssz) - 1
                                    };
                                    fk = fk || (wmask[ci as usize] & full) == full;
                                }
                            }
                        }
                    }
                    sp.note_col(t.a, k as u32, kb, p, false, true, fk);
                } else if t.op == O_SYS && sys_no_escape_ptr(t.aux) {
                    let wb = sys_write_bytes(t.aux) as u64;
                    if wb != 0 {
                        let s = if is_inst(t.a) {
                            sp.of[t.a as usize]
                        } else {
                            NONE
                        };
                        let mut fk = false;
                        if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR {
                            let ssz = b.slots[s as usize].size as u64;
                            fk = wb >= ssz;
                            let ci = sp.c_id[s as usize];
                            if ci != NONE {
                                if sp.t_seen[ci as usize] != k as u32 {
                                    wmask[ci as usize] = 0;
                                }
                                let cl = wb.min(64);
                                let wm: u64 = if cl == 64 {
                                    ~0u64
                                } else {
                                    (1u64 << cl) - 1
                                };
                                wmask[ci as usize] |= wm;
                                if ssz > 0 && ssz <= 64 {
                                    let full: u64 = if ssz == 64 {
                                        ~0u64
                                    } else {
                                        (1u64 << ssz) - 1
                                    };
                                    fk = fk || (wmask[ci as usize] & full) == full;
                                }
                            }
                        }
                        sp.note_col(t.a, k as u32, kb, p, false, true, fk);
                    } else {
                        sp.note_col(t.a, k as u32, kb, p, true, false, false);
                    }
                } else if t.op == O_CALL || t.op == O_CALLIND {
                    let esc = if t.op == O_CALL {
                        pk.syms[b.syms[t.a as usize] as usize].esc
                    } else {
                        ~0u64
                    };
                    let np = b.pool[t.b as usize];
                    let rt = b.pool[t.b as usize + 2];
                    let sret = (rt & AGG) != 0;
                    for q in 0..t.aux as u32 {
                        let v = b.pool[(t.c + q) as usize];
                        if q < np && (b.pool[(t.b + 3 + q) as usize] & AGG) != 0 {
                            sp.note_col(v, k as u32, kb, p, true, false, false);
                        } else if q < np && q < 64 && (esc >> q as u64 & 1) == 0 {
                            sp.note_col(v, k as u32, kb, p, true, true, false);
                        } else if q == np && sret {
                            let s = if is_inst(v) {
                                sp.of[v as usize]
                            } else {
                                NONE
                            };
                            let fk = s != NONE && b.insts[v as usize].op == O_SLOTADDR && b.pool[(rt & ~AGG) as usize] >= b.slots[s as usize].size;
                            if fk {
                                let ci = sp.c_id[s as usize];
                                if ci != NONE {
                                    wmask[ci as usize] = ~0u64;
                                }
                            }
                            sp.note_col(v, k as u32, kb, p, false, true, fk);
                        }
                    }
                }
            }
            for q in 0..sp.touched.len() {
                let ci = sp.touched[q] as usize;
                wmask[ci] = 0;
                sp.blk_s.push(ci as u32);
                sp.blk_lo.push(sp.t_lo[ci]);
                sp.blk_hi.push(sp.t_hi[ci]);
            }
        }
        sp.blk_at[nb] = sp.blk_s.len() as u32;

        // Phase 2: forward `born` fixpoint (seeding entry for any upward-exposed uninitialized read) and backward `need` fixpoint.
        fill(&mut sp.born_in, tw, 0);
        fill(&mut sp.born_out, tw, 0);
        for _ in 0..nb + 2 {
            let mut changed = false;
            for r in 0..nb {
                let k = sp.rpo_blk[r];
                if k == NONE {
                    continue;
                }
                let kb = k as usize * wcnt;
                let p0 = self.pat[k as usize] as usize;
                let p1 = self.pat[k as usize + 1] as usize;
                for w in 0..wcnt {
                    let mut bi: u64 = 0;
                    for pi in p0..p1 {
                        let pr = self.preds[pi] as usize;
                        if self.rpo[pr] != NONE && self.pos[pr] != NONE {
                            bi |= sp.born_out[pr * wcnt + w];
                        }
                    }
                    let bo = bi | sp.has_write[kb + w];
                    if bi != sp.born_in[kb + w] || bo != sp.born_out[kb + w] {
                        sp.born_in[kb + w] = bi;
                        sp.born_out[kb + w] = bo;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut uninit = false;
        for w in 0..wcnt {
            let mut mask: u64 = 0;
            for r in 0..nb {
                let k = sp.rpo_blk[r];
                if k != NONE {
                    let kb = k as usize * wcnt + w;
                    mask |= sp.up_read[kb] & ~sp.born_in[kb];
                }
            }
            if mask != 0 {
                sp.born_in[w] |= mask;
                sp.born_out[w] |= mask;
                uninit = true;
            }
        }
        if uninit {
            for _ in 0..nb + 2 {
                let mut changed = false;
                for r in 0..nb {
                    let k = sp.rpo_blk[r];
                    if k == NONE {
                        continue;
                    }
                    let kb = k as usize * wcnt;
                    let p0 = self.pat[k as usize] as usize;
                    let p1 = self.pat[k as usize + 1] as usize;
                    for w in 0..wcnt {
                        let mut bi = if k == 0 {
                            sp.born_in[w]
                        } else {
                            0u64
                        };
                        for pi in p0..p1 {
                            let pr = self.preds[pi] as usize;
                            if self.rpo[pr] != NONE && self.pos[pr] != NONE {
                                bi |= sp.born_out[pr * wcnt + w];
                            }
                        }
                        let bo = bi | sp.has_write[kb + w];
                        if bi != sp.born_in[kb + w] || bo != sp.born_out[kb + w] {
                            sp.born_in[kb + w] = bi;
                            sp.born_out[kb + w] = bo;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }

        fill(&mut sp.need_in, tw, 0);
        fill(&mut sp.need_out, tw, 0);
        for _ in 0..nb + 2 {
            let mut changed = false;
            let mut r = nb;
            while r > 0 {
                r -= 1;
                let k = sp.rpo_blk[r];
                if k == NONE {
                    continue;
                }
                let kb = k as usize * wcnt;
                let bk = b.blocks[k as usize];
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut sp.es);
                for w in 0..wcnt {
                    let mut no: u64 = 0;
                    for e in 0..sp.es.len() {
                        let s = b.edge_target(sp.es[e]) as usize;
                        if self.rpo[s] != NONE && self.pos[s] != NONE {
                            no |= sp.need_in[s * wcnt + w];
                        }
                    }
                    let ni = sp.up_read[kb + w] | no & ~sp.kill[kb + w];
                    if ni != sp.need_in[kb + w] || no != sp.need_out[kb + w] {
                        sp.need_in[kb + w] = ni;
                        sp.need_out[kb + w] = no;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        for ci in 0..m {
            let s = sp.c_slot[ci] as usize;
            if sp.blk[s] != SPAN_BLOCKS && !sp.own[s] {
                self.slot_end[s] = sp.last[s];
            }
        }

        // Phase 3: construct symmetric slot interference matrix (`born & need` at block boundaries and intra-block overlaps).
        fill(&mut sp.interf, m * wcnt, 0);
        for r in 0..nb {
            let k = sp.rpo_blk[r];
            if k == NONE {
                continue;
            }
            let kb = k as usize * wcnt;
            let a0 = sp.blk_at[k as usize] as usize;
            let a1 = sp.blk_at[k as usize + 1] as usize;
            if wcnt == 1 {
                let li = sp.born_in[kb] & sp.need_in[kb];
                if (li & li.wrapping_sub(1)) != 0 {
                    let mut ml = li;
                    while ml != 0 {
                        let ci = ml.trailing_zeros();
                        ml &= ml - 1;
                        sp.interf[ci] |= li;
                    }
                }
                let lo = sp.born_out[kb] & sp.need_out[kb];
                if (lo & lo.wrapping_sub(1)) != 0 {
                    let mut mo = lo;
                    while mo != 0 {
                        let ci = mo.trailing_zeros();
                        mo &= mo - 1;
                        sp.interf[ci] |= lo;
                    }
                }
            } else {
                for w in 0..wcnt {
                    let li = sp.born_in[kb + w] & sp.need_in[kb + w];
                    let lo = sp.born_out[kb + w] & sp.need_out[kb + w];
                    let mut ml = li;
                    while ml != 0 {
                        let bit_i = ml.trailing_zeros();
                        ml &= ml - 1;
                        let ci = w * 64 + bit_i;
                        for w2 in 0..wcnt {
                            let li2 = sp.born_in[kb + w2] & sp.need_in[kb + w2];
                            sp.interf[ci * wcnt + w2] |= li2;
                        }
                    }
                    let mut mo = lo;
                    while mo != 0 {
                        let bit_i = mo.trailing_zeros();
                        mo &= mo - 1;
                        let ci = w * 64 + bit_i;
                        for w2 in 0..wcnt {
                            let lo2 = sp.born_out[kb + w2] & sp.need_out[kb + w2];
                            sp.interf[ci * wcnt + w2] |= lo2;
                        }
                    }
                }
            }
            for i in a0..a1 {
                let ca = sp.blk_s[i] as usize;
                let wa = ca >> 6;
                let ba = 1u64 << (ca & 63) as u64;
                let a_in = (sp.born_in[kb + wa] & sp.need_in[kb + wa] & ba) != 0;
                let a_out = (sp.born_out[kb + wa] & sp.need_out[kb + wa] & ba) != 0;
                let alo = ast::pick(a_in, 0u32, sp.blk_lo[i]);
                let ahi = ast::pick(a_out, u32::MAX, sp.blk_hi[i]);
                for w2 in 0..wcnt {
                    let th = sp.born_in[kb + w2] & sp.need_in[kb + w2] & sp.born_out[kb + w2] & sp.need_out[kb + w2];
                    if th != 0 {
                        sp.interf[ca * wcnt + w2] |= th;
                        let mut mt = th;
                        while mt != 0 {
                            let bit_j = mt.trailing_zeros();
                            mt &= mt - 1;
                            let cb = w2 * 64 + bit_j;
                            sp.interf[cb * wcnt + wa] |= ba;
                        }
                    }
                }
                for j in i + 1..a1 {
                    let cb = sp.blk_s[j] as usize;
                    let wb = cb >> 6;
                    let bb = 1u64 << (cb & 63) as u64;
                    let b_in = (sp.born_in[kb + wb] & sp.need_in[kb + wb] & bb) != 0;
                    let b_out = (sp.born_out[kb + wb] & sp.need_out[kb + wb] & bb) != 0;
                    let blo = ast::pick(b_in, 0u32, sp.blk_lo[j]);
                    let bhi = ast::pick(b_out, u32::MAX, sp.blk_hi[j]);
                    if alo <= bhi && blo <= ahi {
                        sp.interf[ca * wcnt + wb] |= bb;
                        sp.interf[cb * wcnt + wa] |= ba;
                    }
                }
            }
        }

        // Phase 4: greedily place colored slots at lowest non-overlapping aligned offsets, followed by large dedicated slots.
        sp.order.truncate(0);
        for ci in 0..m {
            let s = sp.c_slot[ci] as usize;
            let big: u64 = if b.slots[s].size > 64 {
                1u64 << 63
            } else {
                0u64
            };
            let sz_inv = (~b.slots[s].size & 0x7FFFFFFF) as u64;
            let al_inv = (~self.slot_al[s] & 0xFFFF) as u64;
            sp.order.push(big | sz_inv << 32 | al_inv << 16 | ci as u64);
        }
        sp.order.sort();
        sp.placed.truncate(0);
        let mut top = base;
        for q in 0..sp.order.len() {
            let ci = (sp.order[q] & 0xFFFF) as usize;
            let s = sp.c_slot[ci] as usize;
            let al = self.slot_al[s];
            let size = b.slots[s].size;
            let mut o = base + al - 1 & ~(al - 1);
            for _ in 0..sp.placed.len() + 1 {
                let mut moved = false;
                for p in 0..sp.placed.len() {
                    let cj = sp.placed[p] as usize;
                    if (sp.interf[ci * wcnt + (cj >> 6)] >> (cj & 63) as u64 & 1) == 0 {
                        continue;
                    }
                    let sj = sp.c_slot[cj] as usize;
                    let oj = off[sj];
                    let sj_sz = b.slots[sj].size;
                    if o < oj + sj_sz && oj < o + size {
                        o = oj + sj_sz + al - 1 & ~(al - 1);
                        moved = true;
                    }
                }
                if !moved {
                    break;
                }
            }
            off[s] = o;
            top = top.max(o + size);
            sp.placed.push(ci as u32);
        }
        if has_large_ded {
            for k in 0..ns {
                let al = self.slot_al[k];
                if al == 0 || b.slots[k].size <= 64 {
                    continue;
                }
                if sp.esc[k] || sp.blk[k] == NONE {
                    top = top + al - 1 & ~(al - 1);
                    off[k] = top;
                    top += b.slots[k].size;
                }
            }
        }
        return top;
    }

    pub(package) fn uses_at(self: &Self, b: &Body, i: u32, out: &mut Vector<Value>) {
        if self.pfold[i as usize] || self.relay.len() != 0 && self.relay[i as usize] != NONE || self.seen(i) != i {
            out.truncate(0);
            return;
        }
        each_use(b, b.insts[i as usize], out);
        let mut u: usize = 0;
        let mut n: u32 = 0;
        while u < out.len() {
            let v = self.seen(out[u]);
            out[u] = v;
            if (v & (VPARAM | VFLAG)) != 0 || !self.pfold[v as usize] {
                u += 1;
                continue;
            }
            n += 1;
            assert(n <= FOLD_DEPTH, "live: more folded instructions in one use than FOLD_DEPTH");
            let p = b.insts[v as usize];
            out.swap_remove(u);
            if p.op == O_SPLAT && (is_inst(p.a) && self.pfold[p.a as usize] || (self.fold_ops & FOLD_LANE_MUL) != 0 && is_float(
                lane_type(p.ty),
            )) {
                out.push(p.a);
            } else if p.op == O_SPLAT || p.op == O_WCONST {} else {
                lv::uses_into(b, p, out);
            }
        }
        let (lo, hi) = self.relayed_of(i);
        for q in lo..hi {
            out.push(self.seen(b.insts[(self.relayed[q as usize] & 0xFFFFFFFF) as usize].b));
        }
    }

    pub(package) const fn relayed_of(self: &Self, i: u32) (u32, u32) {
        if self.relay_lo.len() == 0 || self.relay_lo[i as usize] == NONE {
            return (0, 0);
        }
        let lo = self.relay_lo[i as usize];
        let mut hi = lo;
        while hi as usize < self.relayed.len() && (self.relayed[hi as usize] >> 32) as u32 == i {
            hi += 1;
        }
        return (lo, hi);
    }

    fn conj_folds(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        fill(&mut self.cnd, ni, 0);
        self.scan_ops([O_SELECT, O_BR]);
        for q in 0..self.scan.len() {
            let t = b.insts[self.scan[q] as usize];
            if (t.a & (VPARAM | VFLAG)) == 0 {
                self.cnd[t.a as usize] += 1;
            }
        }
        self.scan_ops([O_AND, O_OR]);
        for q in 0..self.scan.len() {
            let i = self.scan[q] as usize;
            let t = b.insts[i];
            if t.ty != T_I8 || self.pfold[i] || self.count[i] == 0 {
                continue;
            }
            let mut na = self.conj_part(b, t.a);
            let mut nb = self.conj_part(b, t.b);
            let leaf_a = na == 1 && b.insts[t.a as usize].op == O_ICMP;
            let leaf_b = nb == 1 && b.insts[t.b as usize].op == O_ICMP;
            if na == 0 && leaf_b && self.tst_leaf(b, t.a) {
                na = 1;
            } else if nb == 0 && leaf_a && self.tst_leaf(b, t.b) {
                nb = 1;
            }
            if na == 0 || nb == 0 || !leaf_a && !leaf_b || na + nb > CCMP_MAX {
                let (p, y) = if na != 0 {
                    (t.a, t.b)
                } else {
                    (t.b, t.a)
                };
                if (self.fold_ops & FOLD_FJOIN) != 0 && na + nb != 0 && zero_one(b, y, ZO_DEPTH) {
                    self.pfold[p as usize] = true;
                }
                continue;
            }
            self.conj[i] = na + nb;
            self.pfold[t.a as usize] = true;
            self.pfold[t.b as usize] = true;
            self.pfold[i] = self.cnd[i] == self.count[i];
        }
    }

    pub(package) const fn join_part(self: &Self, b: &Body, i: u32) Value {
        let t = b.insts[i as usize];
        if (self.fold_ops & FOLD_FJOIN) == 0 || t.op != O_AND && t.op != O_OR || t.ty != T_I8 || self.pfold[i as usize] || self.conj[i as usize] != 0 {
            return VNONE;
        }
        if self.flag_part(b, t.a) {
            return t.a;
        }
        return ast::pick(self.flag_part(b, t.b), t.b, VNONE);
    }

    const fn flag_part(self: &Self, b: &Body, v: Value) bool {
        return is_inst(v) && self.pfold[v as usize] && (b.insts[v as usize].op == O_ICMP || self.conj[v as usize] != 0);
    }

    const fn cmp_leaf(self: &Self, b: &Body, v: Value) bool {
        if !is_inst(v) || b.insts[v as usize].op != O_ICMP || self.count[v as usize] != 1 || self.pfold[v as usize] {
            return false;
        }
        let ty = b.type_of(b.insts[v as usize].a);
        return is_int(ty) && ty != T_I128 || ty == T_PTR;
    }

    pub(package) const fn addsub_parts(self: &Self, b: &Body, t: Inst) (Value, Value)
        panics if true
        ensures |r| r.0 == VNONE || r.0 as int < b.insts.view().len() && r.1 as int < b.insts.view().len()
    {
        let nb = type_bytes(t.ty, 8);
        if t.op != O_VSEL || !is_float(lane_type(t.ty)) || nb != 16 && (nb != 32 || (self.fold_ops & FOLD_ADDSUB_WIDE) == 0) || !is_inst(
            t.a,
        ) || !is_inst(t.b) || !is_inst(t.c) || self.count[t.b as usize] != 1 || self.count[t.c as usize] != 1 {
            return (VNONE, VNONE);
        }
        let d = b.insts[t.b as usize];
        let s = b.insts[t.c as usize];
        let m = b.insts[t.a as usize];
        if d.op != O_FSUB || s.op != O_FADD || d.a != s.a || d.b != s.b || d.ty != t.ty || s.ty != t.ty || m.op != O_WCONST || m.b != nb / 8 {
            return (VNONE, VNONE);
        }
        let eight = type_bytes(lane_type(t.ty), 8) == 8;
        for q in 0..m.b {
            let want = if eight {
                ast::pick(q % 2 == 0, ~0u64, 0u64)
            } else {
                0x00000000FFFFFFFF
            };
            if b.words[(m.a + q) as usize] != want {
                return (VNONE, VNONE);
            }
        }
        return (t.b, t.c);
    }

    pub(package) const fn vmla_mul(self: &Self, b: &Body, t: Inst) Value
        panics if true
        ensures |r| r == VNONE || r as int < b.insts.view().len()
    {
        let lt = lane_type(t.ty);
        let nb = type_bytes(t.ty, 8);
        if !is_int(lt) || nb != 8 && nb != 16 || t.a == t.b {
            return VNONE;
        }
        let narrow = type_bytes(lt, 8) < 8;
        let sides: u32 = ast::pick(t.op == O_ADD, 2, 1);
        for s in 0..sides {
            let v = ast::pick(s == 0, t.b, t.a);
            if (v & (VPARAM | VFLAG)) == 0 && v != VNONE {
                let iv = b.insts[v as usize];
                if (iv.op == O_MUL && narrow || iv.op == O_VMULW && nb == 16) && iv.ty == t.ty && self.count[v as usize] == 1 {
                    return v;
                }
            }
        }
        return VNONE;
    }

    pub(package) const fn vsra_shift(self: &Self, b: &Body, t: Inst) Value
        panics if true
        ensures |r| r == VNONE || r as int < b.insts.view().len()
    {
        if t.a == t.b {
            return VNONE;
        }
        for s in 0..2u32 {
            let v = ast::pick(s == 0, t.b, t.a);
            if is_inst(v) {
                let iv = b.insts[v as usize];
                if (iv.op == O_LSHR || iv.op == O_ASHR) && iv.ty == t.ty && self.count[v as usize] == 1 {
                    let sh = self.vshimm(b, iv);
                    if sh != NONE && sh != 0 {
                        return v;
                    }
                }
            }
        }
        return VNONE;
    }

    pub(package) const fn vrot_of(self: &Self, b: &Body, t: Inst) (Value, u32) {
        if t.a == t.b || !is_inst(t.a) || !is_inst(t.b) || !is_vec(t.ty) {
            return (VNONE, 0);
        }
        let nb = type_bytes(t.ty, 8);
        let eb = type_bytes(lane_type(t.ty), 8);
        if nb != 16 && nb != 8 || eb < 2 || nb == 8 && eb == 8 {
            return (VNONE, 0);
        }
        if self.count[t.a as usize] != 1 || self.count[t.b as usize] != 1 {
            return (VNONE, 0);
        }
        let ia = b.insts[t.a as usize];
        let ib = b.insts[t.b as usize];
        let (shr, shl) = if ia.op == O_LSHR && ib.op == O_SHL {
            (ia, ib)
        } else if ib.op == O_LSHR && ia.op == O_SHL {
            (ib, ia)
        } else {
            return (VNONE, 0);
        };
        if shr.ty != t.ty || shl.ty != t.ty || shr.a != shl.a || shr.a == VNONE || (shr.a & VFLAG) != 0 {
            return (VNONE, 0);
        }
        if is_inst(shr.a) && self.pfold[shr.a as usize] {
            return (VNONE, 0);
        }
        let bits = 8 * eb;
        let kr = self.vshimm(b, shr);
        let kl = self.vshimm(b, shl);
        if kr == NONE || kl == NONE || kr == 0 || kr >= bits || kr + kl != bits {
            return (VNONE, 0);
        }
        return (shr.a, kr);
    }

    pub(package) const fn vsad_diff(self: &Self, b: &Body, t: Inst) Value
        panics if true
        ensures |r| r == VNONE || r as int < b.insts.view().len()
    {
        let v = t.b;
        if type_bytes(lane_type(t.ty), 8) != 8 || (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.count[v as usize] != 1 {
            return VNONE;
        }
        let d = b.insts[v as usize];
        let code = (core::OP_SIMD + core::SIMD_ABS_DIFF as u32) as u16;
        return ast::pick(d.op == O_VOP && d.aux == code && d.b == 2 && type_bytes(lane_type(d.ty), 8) == 1, v, VNONE);
    }

    pub(package) const fn vwadd_ext(self: &Self, b: &Body, t: Inst) Value
        panics if true
        ensures |r| r == VNONE || r as int < b.insts.view().len()
    {
        let lt = lane_type(t.ty);
        if !is_int(lt) || type_bytes(lt, 8) < 2 || type_bytes(t.ty, 8) != 16 {
            return VNONE;
        }
        if self.zero_zip(b, lt, t.b) && t.b != t.a {
            return t.b;
        }
        return ast::pick(self.zero_zip(b, lt, t.a) && t.a != t.b, t.a, VNONE);
    }

    const fn zero_zip(self: &Self, b: &Body, lt: u8, v: Value) bool
        panics if true
        ensures |r| !r || v as int < b.insts.view().len()
    {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.count[v as usize] != 1 || b.insts[v as usize].op != O_BITCAST {
            return false;
        }
        let z = b.insts[v as usize].a;
        if (z & (VPARAM | VFLAG)) != 0 || z == VNONE || self.count[z as usize] != 1 {
            return false;
        }
        let zt = b.insts[z as usize];
        return (zt.op == O_VZIPLO || zt.op == O_VZIPHI) && type_bytes(zt.ty, 8) == 16 && 2 * type_bytes(
            lane_type(zt.ty),
            8,
        ) == type_bytes(lt, 8) && zero_vec(b, zt.b) && zt.a != zt.b;
    }

    fn any_fold(self: &Self, b: &Body, t: Inst) bool {
        if (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_REDUCE_OR as u32 || t.b != 1 {
            return false;
        }
        let v = b.pool[t.a as usize];
        let nb = type_bytes(b.type_of(v), 8);
        let f = if nb == 16 {
            FOLD_ANY
        } else if nb == 32 {
            FOLD_ANY_WIDE
        } else {
            0
        };
        if lane_mask(b, v, MASK_DEPTH) {
            return (self.fold_ops & f) != 0;
        }
        return (self.fold_ops & FOLD_ANY_BITS) != 0 && is_int(lane_type(b.type_of(v))) && (nb == 16 || (self.fold_ops & f) != 0);
    }

    const fn pred_folded(self: &Self, b: &Body, t: Inst) bool {
        let pmax = ast::pick(self.pred_max != 0, self.pred_max, 16u32);
        if t.op != O_VOP || !self.pred_all && (t.aux & VOP_PRED) == 0 || pred_mask_max(b, t, pmax).1 == VNONE {
            return false;
        }
        let m = b.pool[(t.a + 1) as usize];
        return is_inst(m) && self.pfold[m as usize];
    }

    const fn pred_sels(self: &Self, b: &Body, k: u32, out: &mut Vector<Value>) {
        let pmax = ast::pick(self.pred_max != 0, self.pred_max, 16u32);
        let bk = b.blocks[k as usize];
        let mut key: (u16, Value, Value) = (C_COUNT, VNONE, VNONE);
        for j in bk.start..bk.start + bk.len {
            let t = b.insts[j as usize];
            if t.op == O_CALL || t.op == O_CALLIND || t.op == O_ASM {
                key = (C_COUNT, VNONE, VNONE);
            } else if self.pred_folded(b, t) {
                key = pred_mask_max(b, t, pmax);
            } else if t.op == O_VSEL && is_inst(t.a) && key.0 != C_COUNT {
                let c = b.insts[t.a as usize];
                if c.op == O_VCMP && c.aux == key.0 && c.a == key.1 && c.b == key.2 {
                    out.push(t.a);
                }
            }
        }
    }

    const fn pred_chain(self: &mut Self, b: &Body, m: Value, mark: bool) bool {
        let mut x = m;
        for _ in 0..8 {
            if x != m && self.count[x as usize] != 1 {
                return false;
            }
            if mark {
                self.pfold[x as usize] = true;
            }
            let t = b.insts[x as usize];
            if t.op == O_AND {
                if mark && is_inst(t.b) && self.count[t.b as usize] == 1 {
                    self.pfold[t.b as usize] = true;
                }
                return true;
            }
            if t.op == O_VOP && (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_REDUCE_ADD as u32 {
                return true;
            }
            x = ast::pick(t.op == O_VOP, b.pool[t.a as usize], t.a);
        }
        return false;
    }

    const fn tst_leaf(self: &Self, b: &Body, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.count[v as usize] != 1 || self.pfold[v as usize] {
            return false;
        }
        let t = b.insts[v as usize];
        return t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (t.a & (VPARAM | VFLAG)) == 0 && self.pfold[t.a as usize] && b.insts[t.a as usize].op == O_AND;
    }

    const fn shop_ok(self: &Self, b: &Body, s: Value, bits: u32) bool {
        if !is_inst(s) || self.pfold[s as usize] || self.count[s as usize] != 1 {
            return false;
        }
        let t = b.insts[s as usize];
        return t.op >= O_SHL && t.op <= O_ASHR && type_bits(t.ty, 8) == bits && int_const(b, t.b) < bits as u64;
    }

    const fn conj_part(self: &Self, b: &Body, v: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.count[v as usize] != 1 || self.pfold[v as usize] {
            return 0;
        }
        let t = b.insts[v as usize];
        if self.conj[v as usize] != 0 {
            return self.conj[v as usize];
        }
        if t.op != O_ICMP {
            return 0;
        }
        let ty = b.type_of(t.a);
        if !is_int(ty) && ty != T_PTR || ty == T_I128 {
            return 0;
        }
        let folded = (t.a & (VPARAM | VFLAG)) == 0 && self.pfold[t.a as usize] || t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && self.pfold[t.b as usize];
        return ast::pick(folded, 0, 1);
    }

    fn reverse_postorder(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let mut seen = replace(&mut self.tmp_seen, Vector::<bool>::new());
        defer {
            self.tmp_seen = seen;
        }
        fill(&mut seen, nb, false);
        self.work.truncate(0);
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let x = self.stack.pop().unwrap();
            let k = x >> 1;
            if (x & 1) != 0 {
                self.work.push(k);
                continue;
            }
            if seen[k as usize] {
                continue;
            }
            seen[k as usize] = true;
            self.stack.push(k << 1 | 1);
            let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            let flip = t.op == O_BR && t.aux as u32 > BR_ODDS / 2 + 1;
            let n = self.succ.len();
            for q in 0..n {
                let e = ast::pick(flip, q, n - 1 - q);
                let s = b.edge_target(self.succ[e]);
                if !seen[s as usize] {
                    self.stack.push(s << 1);
                }
            }
        }
        let n = self.work.len() as u32;
        for i in 0..self.work.len() {
            self.rpo[self.work[i] as usize] = n - 1 - i as u32;
        }
    }

    fn loops(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let mut start = replace(&mut self.pat, Vector::<u32>::new());
        start.truncate(0);
        let mut acc: u32 = 0;
        for k in 0..nb {
            start.push(acc);
            acc += self.npred[k];
        }
        start.push(acc);
        let mut fillp = replace(&mut self.tmp_u32a, Vector::<u32>::new());
        let mut hdrs = replace(&mut self.tmp_u64, Vector::<u64>::new());
        let mut mark = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        defer {
            self.tmp_u32a = fillp;
            self.tmp_u64 = hdrs;
            self.tmp_u32b = mark;
        }
        fillp.truncate(0);
        fillp.extend_copy(&start);
        let mut preds = replace(&mut self.preds, Vector::<u32>::new());
        fill(&mut preds, acc as usize, 0);
        hdrs.truncate(0);
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let t = b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                preds[fillp[s as usize] as usize] = k as u32;
                fillp[s as usize] += 1;
                if self.rpo[s as usize] <= self.rpo[k] {
                    hdrs.push(self.rpo[s as usize] as u64 << 32 | s as u64);
                }
            }
        }
        hdrs.sort();
        hdrs.dedup();
        fill(&mut mark, nb, NONE);
        let mut i = hdrs.len();
        while i > 0 {
            i -= 1;
            let h = hdrs[i] as u32;
            self.stack.truncate(0);
            mark[h as usize] = h;
            for q in start[h as usize]..start[h as usize + 1] {
                let p = preds[q as usize];
                if self.rpo[p as usize] >= self.rpo[h as usize] && mark[p as usize] != h {
                    mark[p as usize] = h;
                    self.stack.push(p);
                }
            }
            if self.inner[h as usize] == NONE {
                self.inner[h as usize] = h;
            }
            while self.stack.len() != 0 {
                let x = self.stack.pop().unwrap();
                if self.inner[x as usize] == NONE {
                    self.inner[x as usize] = h;
                } else if self.inner[x as usize] == x && self.parent[x as usize] == NONE && x != h {
                    self.parent[x as usize] = h;
                }
                for q in start[x as usize]..start[x as usize + 1] {
                    let p = preds[q as usize];
                    if self.rpo[p as usize] != NONE && mark[p as usize] != h {
                        mark[p as usize] = h;
                        self.stack.push(p);
                    }
                }
            }
        }
        self.pat = start;
        self.preds = preds;
    }

    fn rare_blocks(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.rare.truncate(0);
        let marked = (b.blocks[0].flags & BLOCK_RARE) != 0 || self.in_place;
        if marked {
            fill(&mut self.rare, nb, false);
            return;
        }
        let mut any_rare = false;
        for k in 0..nb {
            if self.rpo[k] != NONE && (b.blocks[k].flags & BLOCK_RARE) != 0 {
                any_rare = true;
                break;
            }
        }
        if !any_rare {
            fill(&mut self.rare, nb, false);
            return;
        }
        for k in 0..nb {
            self.rare.push(self.rpo[k] != NONE);
        }
        self.rare[0] = false;
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let k = self.stack.pop().unwrap();
            let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                if self.rare[s as usize] && (b.blocks[s as usize].flags & BLOCK_RARE) == 0 {
                    self.rare[s as usize] = false;
                    self.stack.push(s);
                }
            }
        }
    }

    const fn layout_cold(self: &Self, b: &Body, k: u32, pgo_trace: bool) bool {
        if self.in_place || k == 0 {
            return false;
        }
        let bk = b.blocks[k as usize];
        if (bk.flags & BLOCK_COLD) != 0 {
            return true;
        }
        if pgo_trace {
            return b.counts[k as usize] == 0;
        }
        if bk.len != 0 {
            let op = b.insts[(bk.start + bk.len - 1) as usize].op;
            return op == O_PANIC || op == O_UNREACHABLE;
        }
        return false;
    }

    const fn layout_key(self: &Self, b: &Body, k: u32, pgo_trace: bool, pgo_shift: u32) u64 {
        let rkey = 0xFFFFFFu64 - self.rpo[k as usize].min(0xFFFFFF) as u64;
        if self.in_place {
            return rkey;
        }
        let hot: u64 = ast::pick(self.layout_cold(b, k, pgo_trace), 0u64, 1u64);
        let max_f: u64 = (1u64 << 38) - 1;
        let fscore: u64 = if pgo_trace {
            let c = b.counts[k as usize];
            if c == 0 {
                0u64
            } else {
                (c >> pgo_shift as u64).max(1).min(max_f)
            }
        } else {
            (self.freq[k as usize] >> 2).min(max_f)
        };
        let bk = b.blocks[k as usize];
        let not_ret: u64 = if bk.len != 0 && b.insts[(bk.start + bk.len - 1) as usize].op == O_RET {
            0u64
        } else {
            1u64
        };
        return hot << 63 | fscore << 25 | not_ret << 24 | rkey;
    }

    fn layout_place(
        self: &mut Self,
        b: &Body,
        u: u32,
        nb: usize,
        pgo_trace: bool,
        pgo_shift: u32,
        placed: &mut Vector<bool>,
    ) {
        placed[u as usize] = true;
        self.order.push(u);
        let bu = b.blocks[u as usize];
        if bu.len == 0 {
            return;
        }
        let tu = b.insts[(bu.start + bu.len - 1) as usize];
        b.succ_edges(tu, &mut self.fedges);
        let urpo = self.rpo[u as usize];
        for e in 0..self.fedges.len() {
            let v = b.edge_target(self.fedges[e]);
            if v as usize >= nb || self.rpo[v as usize] == NONE || self.rare[v as usize] || self.rpo[v as usize] <= urpo {
                continue;
            }
            if self.lay_fdeg[v as usize] > 0 {
                self.lay_fdeg[v as usize] -= 1;
                if self.lay_fdeg[v as usize] == 0 && !placed[v as usize] {
                    let sv = if self.inner[v as usize] == v {
                        self.parent[v as usize]
                    } else {
                        self.inner[v as usize]
                    };
                    let slot = if sv == NONE {
                        0u32
                    } else {
                        self.lay_slot[sv as usize]
                    };
                    if slot != NONE {
                        let key = self.layout_key(b, v, pgo_trace, pgo_shift);
                        heap_push(self.lay_heaps.index_mut(slot as usize), key);
                    }
                }
            }
        }
    }

    // Compute final linear block layout `order` and inverse map `pos` from RPO, loop nesting, and
    // PGO/static edge weights. Uses a scoped-loop priority queue to keep each loop contiguous while
    // following hot fallthrough edges, hoists early returns before loops, splices rare blocks at
    // their enclosing warm loop's end, and sinks shrink-wrap `after` blocks to the function tail.
    fn layout(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.keys.truncate(0);
        for k in 0..nb {
            if self.rpo[k] != NONE && !self.rare[k] {
                self.keys.push(self.rpo[k] as u64 << 32 | k as u64);
            }
        }
        let warm_n = self.keys.len();
        self.order.truncate(0);
        let mut placed = replace(&mut self.tmp_seen, Vector::<bool>::new());
        defer {
            self.tmp_seen = placed;
        }
        fill(&mut placed, nb, false);
        let pgo_trace = b.counts.len() == nb && nb != 0 && b.counts[0] != 0;
        let mut pgo_shift: u32 = 0;
        if pgo_trace {
            let mut max_c: u64 = 0;
            for i in 0..warm_n {
                let c = b.counts[(self.keys[i] as u32) as usize];
                if c > max_c {
                    max_c = c;
                }
            }
            while pgo_shift < 27 && max_c >> pgo_shift as u64 >= 1u64 << 38 {
                pgo_shift += 1;
            }
        }
        // Phase 1: place warm blocks via nested loop-scope heaps, preferring hot fallthrough successors.
        if warm_n != 0 && nb < 0x1000000 {
            fill(&mut self.lay_fdeg, nb, 0);
            for i in 0..warm_n {
                let u = self.keys[i] as u32;
                let bu = b.blocks[u as usize];
                if bu.len == 0 {
                    continue;
                }
                let tu = b.insts[(bu.start + bu.len - 1) as usize];
                b.succ_edges(tu, &mut self.fedges);
                let urpo = self.rpo[u as usize];
                for e in 0..self.fedges.len() {
                    let v = b.edge_target(self.fedges[e]);
                    if v as usize < nb && self.rpo[v as usize] != NONE && !self.rare[v as usize] && self.rpo[v as usize] > urpo {
                        self.lay_fdeg[v as usize] += 1;
                    }
                }
            }
            fill(&mut self.lay_slot, nb, NONE);
            let mut scopes = replace(&mut self.tmp_u32a, Vector::<u32>::new());
            defer {
                self.tmp_u32a = scopes;
            }
            scopes.truncate(0);
            scopes.push(NONE);
            if self.lay_heaps.len() == 0 {
                self.lay_heaps.push(Vector::<u64>::new());
            } else {
                self.lay_heaps.index_mut(0).truncate(0);
            }
            if self.rpo[0] != NONE && !self.rare[0] {
                if self.inner[0] == 0 {
                    scopes.push(0);
                    self.lay_slot[0] = 1;
                    if self.lay_heaps.len() <= 1 {
                        self.lay_heaps.push(Vector::<u64>::new());
                    } else {
                        self.lay_heaps.index_mut(1).truncate(0);
                    }
                }
                self.layout_place(b, 0, nb, pgo_trace, pgo_shift, &mut placed);
            }
            for i in 0..warm_n {
                let k = self.keys[i] as u32;
                if placed[k as usize] || self.lay_fdeg[k as usize] != 0 {
                    continue;
                }
                let sv = if self.inner[k as usize] == k {
                    self.parent[k as usize]
                } else {
                    self.inner[k as usize]
                };
                if sv == NONE {
                    let key = self.layout_key(b, k, pgo_trace, pgo_shift);
                    heap_push(self.lay_heaps.index_mut(0), key);
                }
            }
            let mut prev_blk = if self.order.len() != 0 {
                self.order[self.order.len() - 1]
            } else {
                NONE
            };
            let max_it = 4 * warm_n + 4;
            for _ in 0..max_it {
                if scopes.len() == 0 {
                    break;
                }
                let top = scopes.len() - 1;
                let l = scopes[top];
                if !self.in_place && prev_blk != NONE {
                    let pb = b.blocks[prev_blk as usize];
                    if pb.len != 0 {
                        let tm = b.insts[(pb.start + pb.len - 1) as usize];
                        b.succ_edges(tm, &mut self.fedges);
                        let ne = self.fedges.len();
                        if ne != 0 {
                            let h0 = self.inner[prev_blk as usize];
                            let mut ns: u64 = 0;
                            let mut nx: u64 = 0;
                            let mut total: u64 = 0;
                            if !pgo_trace {
                                let (s0, e0) = self.loop_exit_counts(b, prev_blk, tm);
                                ns = s0;
                                nx = e0;
                                for e in 0..ne {
                                    let t = b.edge_target(self.fedges[e]);
                                    total += self.loop_edge_weight(tm, e, t, h0, ns, nx);
                                }
                            }
                            let mut max_ew: u64 = 0;
                            for e in 0..ne {
                                let t = b.edge_target(self.fedges[e]);
                                if t as usize >= nb || placed[t as usize] || self.rare[t as usize] || self.rpo[t as usize] == NONE {
                                    continue;
                                }
                                let same_l = self.inner[t as usize] == l || self.inner[t as usize] == t && self.parent[t as usize] == l;
                                if !same_l || self.layout_cold(b, t, pgo_trace) {
                                    continue;
                                }
                                let ew = if pgo_trace {
                                    if ne == 1 {
                                        b.counts[prev_blk as usize]
                                    } else if self.npred[t as usize] <= 1 {
                                        b.counts[t as usize]
                                    } else {
                                        b.counts[prev_blk as usize].min(b.counts[t as usize])
                                    }
                                } else {
                                    self.freq[prev_blk as usize] * self.loop_edge_weight(tm, e, t, h0, ns, nx) / total.max(
                                        1,
                                    )
                                };
                                if ew > max_ew {
                                    max_ew = ew;
                                }
                            }
                            let mut best_t = NONE;
                            let mut best_ew: u64 = 0;
                            let mut best_key: u64 = 0;
                            for e in 0..ne {
                                let t = b.edge_target(self.fedges[e]);
                                if t as usize >= nb || placed[t as usize] || self.rare[t as usize] || self.rpo[t as usize] == NONE || self.lay_fdeg[t as usize] != 0 {
                                    continue;
                                }
                                let same_l = self.inner[t as usize] == l || self.inner[t as usize] == t && self.parent[t as usize] == l;
                                if !same_l || self.layout_cold(b, t, pgo_trace) {
                                    continue;
                                }
                                let ew = if pgo_trace {
                                    if ne == 1 {
                                        b.counts[prev_blk as usize]
                                    } else if self.npred[t as usize] <= 1 {
                                        b.counts[t as usize]
                                    } else {
                                        b.counts[prev_blk as usize].min(b.counts[t as usize])
                                    }
                                } else {
                                    self.freq[prev_blk as usize] * self.loop_edge_weight(tm, e, t, h0, ns, nx) / total.max(
                                        1,
                                    )
                                };
                                if max_ew > 0 && ew * 4 <= max_ew {
                                    continue;
                                }
                                let key = self.layout_key(b, t, pgo_trace, pgo_shift);
                                if best_t == NONE || ew > best_ew || ew == best_ew && key > best_key {
                                    best_t = t;
                                    best_ew = ew;
                                    best_key = key;
                                }
                            }
                            if best_t != NONE {
                                if self.inner[best_t as usize] == best_t && l != best_t {
                                    let idx = scopes.len() as u32;
                                    scopes.push(best_t);
                                    self.lay_slot[best_t as usize] = idx;
                                    if self.lay_heaps.len() <= idx as usize {
                                        self.lay_heaps.push(Vector::<u64>::new());
                                    } else {
                                        self.lay_heaps.index_mut(idx as usize).truncate(0);
                                    }
                                }
                                self.layout_place(b, best_t, nb, pgo_trace, pgo_shift, &mut placed);
                                prev_blk = best_t;
                                continue;
                            }
                        }
                    }
                }
                if self.lay_heaps[top].len() == 0 {
                    let _ = scopes.pop();
                    if l != NONE {
                        self.lay_slot[l as usize] = NONE;
                    }
                    continue;
                }
                let entry = heap_pop(self.lay_heaps.index_mut(top));
                let r = (0xFFFFFFu64 - (entry & 0xFFFFFFu64)) as usize;
                let k = self.fby[r];
                if k == NONE || placed[k as usize] {
                    continue;
                }
                if self.inner[k as usize] == k && l != k {
                    let idx = scopes.len() as u32;
                    scopes.push(k);
                    self.lay_slot[k as usize] = idx;
                    if self.lay_heaps.len() <= idx as usize {
                        self.lay_heaps.push(Vector::<u64>::new());
                    } else {
                        self.lay_heaps.index_mut(idx as usize).truncate(0);
                    }
                }
                self.layout_place(b, k, nb, pgo_trace, pgo_shift, &mut placed);
                prev_blk = k;
            }
        }
        if self.order.len() < warm_n {
            self.keys.sort();
            for i in 0..warm_n {
                let k = self.keys[i] as u32;
                if !placed[k as usize] {
                    placed[k as usize] = true;
                    self.order.push(k);
                }
            }
        }
        // Phase 2: hoist early returns, splice rare blocks after their enclosing warm loop, and push `after` blocks last.
        self.early_returns(b);
        self.loop_ends();
        self.keys.truncate(0);
        for k in 0..nb {
            if self.rare[k] {
                self.keys.push(self.rpo[k] as u64 << 32 | k as u64);
            }
        }
        self.keys.sort();
        let mut tail = replace(&mut self.tmp_u64, Vector::<u64>::new());
        let mut out = replace(&mut self.tmp_out, Vector::<u32>::new());
        defer {
            self.tmp_u64 = tail;
            self.tmp_out = out;
        }
        tail.truncate(0);
        for j in 0..self.keys.len() {
            let h = self.warm_loop(self.keys[j] as u32);
            if h != NONE {
                tail.push(self.lend[h as usize] as u64 << 32 | j as u64);
            }
        }
        tail.sort();
        let warm = self.order.len();
        out.truncate(0);
        let mut t: usize = 0;
        for i in 0..warm {
            out.push(self.order[i]);
            while t < tail.len() && (tail[t] >> 32) as usize == i {
                out.push(self.keys[(tail[t] as u32) as usize] as u32);
                t += 1;
            }
        }
        for j in 0..self.keys.len() {
            if self.warm_loop(self.keys[j] as u32) == NONE {
                out.push(self.keys[j] as u32);
            }
        }
        if self.after.len() == nb {
            let mut atail = replace(&mut self.tmp_u32b, Vector::<u32>::new());
            defer {
                self.tmp_u32b = atail;
            }
            atail.truncate(0);
            let mut j: usize = 0;
            for i in 0..out.len() {
                if self.after[out[i] as usize] {
                    atail.push(out[i]);
                } else {
                    out[j] = out[i];
                    j += 1;
                }
            }
            out.truncate(j);
            out.extend_copy(&atail);
        }
        out = replace(&mut self.order, out);
        for i in 0..self.order.len() {
            self.pos[self.order[i] as usize] = i as u32;
        }
        fill(&mut self.lend, nb, 0);
        self.loop_ends();
    }

    fn early_returns(self: &mut Self, b: &Body) {
        let n = self.order.len();
        let nb = b.blocks.len();
        for i in 0..n {
            self.pos[self.order[i] as usize] = i as u32;
        }
        let mut next = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        let mut mv = replace(&mut self.tmp_u64, Vector::<u64>::new());
        defer {
            self.tmp_u32b = next;
            self.tmp_u64 = mv;
        }
        fill(&mut next, n + 1, 0);
        next[n] = n as u32;
        for r in 0..n {
            let i = n - 1 - r;
            let h = self.order[i];
            next[i] = if self.inner[h as usize] == h && self.parent[h as usize] == NONE {
                i as u32
            } else {
                next[i + 1]
            };
        }
        mv.truncate(0);
        for j in 0..n {
            let k = self.order[j];
            if self.inner[k as usize] != NONE || term(b, k).op != O_RET || self.pat[k as usize] + 1 != self.pat[k as usize + 1] || !self.enters_with(
                b,
                k,
            ) {
                continue;
            }
            let mut last: u32 = 0;
            for q in self.pat[k as usize]..self.pat[k as usize + 1] {
                let pp = self.pos[self.preds[q as usize] as usize];
                last = if pp == NONE {
                    n as u32
                } else {
                    last.max(pp)
                };
            }
            let h = if last < n as u32 {
                next[last as usize + 1]
            } else {
                n as u32
            };
            if h < j as u32 {
                mv.push(last as u64 + 1 << 32 | j as u64);
            }
        }
        fill(&mut self.pos, nb, NONE);
        if mv.len() == 0 {
            return;
        }
        mv.sort();
        let mut out = replace(&mut self.tmp_out, Vector::<u32>::new());
        let mut gone = replace(&mut self.tmp_b1, Vector::<bool>::new());
        defer {
            self.tmp_out = out;
            self.tmp_b1 = gone;
        }
        out.truncate(0);
        let mut m: usize = 0;
        fill(&mut gone, n, false);
        for q in 0..mv.len() {
            gone[(mv[q] as u32) as usize] = true;
        }
        for i in 0..n {
            while m < mv.len() && (mv[m] >> 32) as usize == i {
                out.push(self.order[(mv[m] as u32) as usize]);
                m += 1;
            }
            if !gone[i] {
                out.push(self.order[i]);
            }
        }
        out = replace(&mut self.order, out);
    }

    fn enters_with(self: &mut Self, b: &Body, k: u32) bool {
        let p = self.preds[self.pat[k as usize] as usize];
        let mut es = replace(&mut self.tmp_es, Vector::<u32>::new());
        defer {
            self.tmp_es = es;
        }
        b.succ_edges(term(b, p), &mut es);
        let bk = b.blocks[k as usize];
        for e in 0..es.len() {
            let h = b.edge_target(es[e]);
            if self.inner[h as usize] != h {
                continue;
            }
            for a in 0..b.edge_nargs(es[e]) {
                let v = self.arg(b, es[e], a);
                if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && (b.insts[v as usize].op == O_ICONST || b.insts[v as usize].op == O_FCONST) {
                    return false;
                }
            }
            for a in 0..b.edge_nargs(es[e]) {
                let v = self.arg(b, es[e], a);
                for i in bk.start..bk.start + bk.len {
                    each_use(b, b.insts[i as usize], &mut self.succ);
                    for u in 0..self.succ.len() {
                        if self.succ[u] == v {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    const fn warm_loop(self: &Self, k: u32) u32 {
        let mut h = self.inner[k as usize];
        while h != NONE && self.rare[h as usize] {
            h = self.parent[h as usize];
        }
        return h;
    }

    const fn loop_ends(self: &mut Self) {
        for i in 0..self.order.len() {
            let k = self.order[i];
            let mut h = self.inner[k as usize];
            while h != NONE {
                if self.lend[h as usize] < i as u32 {
                    self.lend[h as usize] = i as u32;
                }
                h = self.parent[h as usize];
            }
        }
    }

    /// Compute per-value use counts, frequency weights (`wt`), layout-order live ends (`end`),
    /// instruction operand CSR (`ua`/`un`/`uv`), and reverse next-use chains (`use_next`/`next`).
    /// Must run after `folds` and `layout`; appends synthetic flag values (`VFLAG`) past block params.
    pub(package) fn ranges(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        fill(&mut self.flag_of, ni, NONE);
        let mut nf: u32 = 0;
        self.work.truncate(0);
        let mut checked = false;
        for k in 0..ni {
            checked = checked || op_form(b.insts[k].op) == F_OVF;
        }
        let scan = ast::pick(checked, ni, 0);
        for k in 0..scan {
            let t = b.insts[k];
            each_use(b, t, &mut self.succ);
            for u in 0..self.succ.len() {
                let v = self.succ[u];
                if (v & (VPARAM | VFLAG)) == VFLAG && self.flag_of[(v & ~VFLAG) as usize] == NONE {
                    self.flag_of[(v & ~VFLAG) as usize] = nv as u32 + nf;
                    self.work.push(v & ~VFLAG);
                    nf += 1;
                }
            }
        }
        let n = nv + nf as usize;
        self.def_blocks(b, n);
        fill(&mut self.end, n, 0);
        fill(&mut self.uses, n, 0);
        fill(&mut self.last, n, 0);
        fill(&mut self.sole, n, NONE);
        fill(&mut self.rlast, n, NONE);
        fill(&mut self.ep_read, nv, 0);
        self.ep_gen = 0;
        self.ep_head = NONE;
        self.ep_min_ok = false;
        self.past_ok = false;
        fill(&mut self.wpos, n, NONE);
        fill(&mut self.wn, n, 0);
        self.flag_inst.truncate(0);
        for f in 0..nf as usize {
            self.flag_inst.push(self.work[f]);
            self.def_blk[nv + f] = self.def_blk[self.work[f] as usize];
        }
        if nf != 0 && self.view.len() == ni {
            if self.wide.len() > ni {
                self.wide.truncate(ni);
            }
            for k in 0..ni {
                let r = self.view[k];
                if r != VNONE && b.insts[k].op == O_ZEXT && (r & VFLAG) != 0 {
                    let fx = self.flag_of[(r & ~VFLAG) as usize];
                    if fx != NONE {
                        if self.wide.len() < n {
                            self.wide.resize_default(n);
                        }
                        self.wide[fx as usize] = true;
                    }
                }
            }
        }
        for v in 0..n {
            if self.def_blk[v] != NONE && self.pos[self.def_blk[v] as usize] != NONE {
                self.end[v] = self.pos[self.def_blk[v] as usize];
            }
        }
        let mut kept = replace(&mut self.kept, Vector::<bool>::new());
        fill(&mut kept, n, false);
        fill(&mut self.ua, ni, 0);
        fill(&mut self.un, ni, 0);
        self.uv.truncate(0);
        let np = self.order.len();
        fill(&mut self.au, n, 0);
        fill(&mut self.wt, n, 0);
        let mut us = replace(&mut self.ru, Vector::<u32>::new());
        // Phase 1: sweep blocks in layout order to record uses, loop-extended live ends, and edge-param weights.
        for p in 0..np {
            let k = self.order[p];
            let bk = b.blocks[k as usize];
            let f = self.freq[k as usize];
            for i in bk.start..bk.start + bk.len {
                self.wt[i as usize] += f;
                self.uses_at(b, i, &mut us);
                self.ua[i as usize] = self.uv.len() as u32;
                self.un[i as usize] = us.len() as u32;
                self.uv.extend_copy(&us);
                for u in 0..us.len() {
                    let x = self.vix(b, us[u]);
                    self.uses[x as usize] += 1;
                    self.wt[x as usize] += f;
                    self.au[x as usize] += 1;
                    if i > self.last[x as usize] {
                        self.last[x as usize] = i;
                    }
                    self.rlast[x as usize] = p as u32;
                    if x as usize >= ni && x as usize < nv && self.sole[x as usize] != i {
                        self.sole[x as usize] = ast::pick(self.sole[x as usize] == NONE, i, READERS);
                    }
                    let mut e = p as u32;
                    let dp = self.pos[self.def_blk[x as usize] as usize];
                    let mut h = self.inner[k as usize];
                    while h != NONE && !(self.pos[h as usize] <= dp && dp <= self.lend[h as usize]) {
                        e = self.lend[h as usize];
                        h = self.parent[h as usize];
                        kept[x as usize] = true;
                    }
                    if e > self.end[x as usize] {
                        self.end[x as usize] = e;
                    }
                }
            }
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            let ne = self.succ.len();
            let mut has_params = false;
            for e in 0..ne {
                if b.blocks[b.edge_target(self.succ[e]) as usize].param_len != 0 {
                    has_params = true;
                    break;
                }
            }
            if has_params {
                let mut ns: u64 = 0;
                let mut nx: u64 = 0;
                let mut total: u64 = 0;
                let h0 = self.inner[k as usize];
                if ne > 1 {
                    self.fedges.truncate(0);
                    self.fedges.extend_copy(&self.succ);
                    let (s0, e0) = self.loop_exit_counts(b, k, t);
                    ns = s0;
                    nx = e0;
                    for e in 0..ne {
                        total += self.loop_edge_weight(t, e, b.edge_target(self.succ[e]), h0, ns, nx);
                    }
                }
                for e in 0..ne {
                    let ed = self.succ[e];
                    let tk = b.edge_target(ed);
                    let sb = b.blocks[tk as usize];
                    if sb.param_len == 0 {
                        continue;
                    }
                    let mut ef = f;
                    if ne > 1 {
                        ef = f * self.loop_edge_weight(t, e, tk, h0, ns, nx) / total.max(1);
                        let mut h = if ns != 0 && !self.rare[tk as usize] && !self.in_loop(h0, tk) {
                            self.parent[h0 as usize]
                        } else {
                            h0
                        };
                        while h != NONE && !self.in_loop(h, tk) {
                            ef /= FREQ_LOOP;
                            h = self.parent[h as usize];
                        }
                    }
                    for q in 0..sb.param_len as u32 {
                        let pv = VPARAM | sb.param_start + q;
                        let x = ni + (sb.param_start + q) as usize;
                        let a = self.seen(b.pool[(ed + 2 + q) as usize]);
                        self.uses[x] += 1;
                        self.wn[x] += 1;
                        if a == pv {
                            if self.wt[x] >= f {
                                self.wt[x] -= f;
                            }
                        } else {
                            self.wt[x] += ef;
                            if ef < f && a != VNONE && ((a & (VPARAM | VFLAG)) != 0 || !self.pfold[a as usize]) {
                                let ax = self.vix(b, a) as usize;
                                if self.wt[ax] >= f - ef {
                                    self.wt[ax] -= f - ef;
                                }
                            }
                        }
                        self.au[x] += 1;
                        if self.wpos[x] == NONE || p as u32 > self.wpos[x] {
                            self.wpos[x] = p as u32;
                        }
                        if p as u32 > self.end[x] {
                            self.end[x] = p as u32;
                        }
                    }
                }
            }
        }
        // Phase 2: fold rare-block entry demand and build backward next-use ordinal chains for eviction heuristics.
        self.ru = us;
        self.rare_entries(b, &mut kept);
        fill(&mut self.next, n, NONE);
        fill(&mut self.use_next, self.uv.len(), NONE);
        let mut ordinal = ni as u32;
        for q in 0..self.order.len() {
            let bk = b.blocks[self.order[self.order.len() - 1 - q] as usize];
            for j in 0..bk.len {
                let i = bk.start + bk.len - 1 - j;
                ordinal -= 1;
                let a = self.ua[i as usize];
                let nu = self.un[i as usize];
                for r in 0..nu {
                    let u = (a + nu - 1 - r) as usize;
                    let x = self.vix(b, self.uv[u]) as usize;
                    self.use_next[u] = self.next[x];
                    self.next[x] = ordinal;
                }
            }
        }
        for x in 0..n {
            if kept[x] {
                self.uses[x] += 1;
            }
        }
        self.kept = kept;
    }

    pub(package) const fn runs(self: &Self, k: u32, unit: u32) u32 {
        return (self.freq[k as usize] / (FREQ_ENTRY / unit as u64)).min(0xFFFFFFFF) as u32;
    }

    fn frequencies(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.freq.truncate(0);
        self.freq.resize_default(nb);
        fill(&mut self.fmass, nb, 0);
        fill(&mut self.fby, nb, NONE);
        for k in 0..nb {
            if self.rpo[k] != NONE {
                self.fby[self.rpo[k] as usize] = k as u32;
            }
        }
        if nb == 0 {
            return;
        }
        if b.counts.len() == nb && b.counts[0] != 0 {
            let entry = b.counts[0] as u128;
            for k in 0..nb {
                let cnt = b.counts[k];
                if self.rpo[k] == NONE || (b.blocks[k].flags & BLOCK_COLD) != 0 {
                    continue;
                }
                if cnt == 0 {
                    self.freq[k] = 1u64;
                    continue;
                }
                let scaled = (cnt as u128 * FREQ_ENTRY + entry / 2) / entry;
                self.freq[k] = if scaled == 0 {
                    1u64
                } else if scaled > FREQ_MAX {
                    FREQ_MAX
                } else {
                    scaled as u64
                };
            }
            return;
        }
        self.fmass[0] = FREQ_ENTRY;
        for r in 0..nb {
            let k = self.fby[r];
            if k == NONE {
                break;
            }
            let bk = b.blocks[k as usize];
            let mut m = self.fmass[k as usize];
            if self.inner[k as usize] == k {
                if !self.rare[k as usize] && (bk.flags & BLOCK_COLD) == 0 && m != 0 {
                    let pf = if self.parent[k as usize] != NONE {
                        self.freq[self.parent[k as usize] as usize]
                    } else {
                        FREQ_ENTRY
                    };
                    m = m.max(pf / 2);
                }
                m = (m * FREQ_LOOP).min(FREQ_MAX);
            }
            if (bk.flags & BLOCK_COLD) != 0 {
                continue;
            }
            self.freq[k as usize] = m;
            let tm = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(tm, &mut self.fedges);
            let (ns, ne) = self.loop_exit_counts(b, k, tm);
            let h0 = self.inner[k as usize];
            let mut total: u64 = 0;
            for e in 0..self.fedges.len() {
                total += self.loop_edge_weight(tm, e, b.edge_target(self.fedges[e]), h0, ns, ne);
            }
            for e in 0..self.fedges.len() {
                let t = b.edge_target(self.fedges[e]);
                if self.rpo[t as usize] == NONE || self.rpo[t as usize] <= r as u32 {
                    continue;
                }
                let mut share = m * self.loop_edge_weight(tm, e, t, h0, ns, ne) / total;
                let mut h = if ns != 0 && !self.rare[t as usize] && !self.in_loop(h0, t) {
                    self.parent[h0 as usize]
                } else {
                    h0
                };
                while h != NONE && !self.in_loop(h, t) {
                    share /= FREQ_LOOP;
                    h = self.parent[h as usize];
                }
                self.fmass[t as usize] += share.max((m != 0) as u64);
            }
        }
    }

    const fn loop_exit_counts(self: &Self, b: &Body, k: u32, tm: Inst) (u64, u64) {
        let h = self.inner[k as usize];
        if h == NONE || tm.op == O_BR && tm.aux != 0 || self.fedges.len() > 32 {
            return (0, 0);
        }
        let mut ns: u64 = 0;
        let mut ne: u64 = 0;
        for e in 0..self.fedges.len() {
            let t = b.edge_target(self.fedges[e]);
            if self.rare[t as usize] {
                continue;
            }
            if self.in_loop(h, t) {
                ns += 1;
            } else {
                ne += 1;
            }
        }
        return if ns != 0 && ne != 0 {
            (ns, ne)
        } else {
            (0, 0)
        };
    }

    const fn loop_edge_weight(self: &Self, tm: Inst, e: usize, t: u32, h: u32, ns: u64, ne: u64) u64 {
        if ns == 0 {
            return self.edge_weight(tm, e, t);
        }
        if self.rare[t as usize] {
            return ns * ne;
        }
        if self.in_loop(h, t) {
            return FREQ_SPLIT * ne * (FREQ_LOOP - 1);
        }
        return FREQ_SPLIT * ns;
    }

    const fn freq_weight(self: &Self, t: u32) u64 {
        return ast::pick(self.rare[t as usize], 1u64, FREQ_SPLIT);
    }

    const fn edge_weight(self: &Self, tm: Inst, e: usize, t: u32) u64 {
        if tm.op == O_BR && tm.aux != 0 {
            let q = (tm.aux - 1) as u64;
            return ast::pick(e == 0, q, BR_ODDS as u64 - q).max(1);
        }
        return self.freq_weight(t);
    }

    pub(package) const fn in_loop(self: &Self, h: u32, t: u32) bool {
        let mut l = self.inner[t as usize];
        while l != NONE {
            if l == h {
                return true;
            }
            l = self.parent[l as usize];
        }
        return false;
    }

    pub(package) const fn last_read(self: &Self, b: &Body, x: u32) u32 {
        let ni = b.insts.len() as u32;
        let e = self.end[x as usize];
        let l = self.last[x as usize];
        let read = if x < ni {
            self.uses[x as usize] != 0
        } else {
            x < ni + b.params.len() as u32 && self.uses[x as usize] > self.wn[x as usize] && (self.wpos[x as usize] == NONE || self.wpos[x as usize] < e)
        };
        return ast::pick(read && !self.kept[x as usize] && self.pos[self.def_blk[l as usize] as usize] == e, l, NONE);
    }
}

extend Live {
    /// Whether every block segment `s` holds its value through is one of `after`.
    pub(package) const fn seg_framed(self: &Self, s: u32) bool {
        for q in self.seg_a[s as usize]..self.seg_b[s as usize] + 1 {
            if self.holds_at(s, q) && !self.after[self.order[q as usize] as usize] {
                return false;
            }
        }
        return true;
    }

    pub(package) const fn seg_val(self: &Self, x: u32) bool {
        return x as usize < self.segd.len() && self.segd[x as usize];
    }

    pub(package) const fn seg_of(self: &Self, x: u32, q: u32) u32 {
        if self.seg_x.len() == 0 || x as usize >= self.vseg.len() {
            return NONE;
        }
        return self.held(x, q);
    }

    pub(package) const fn seg_sink_at(self: &Self, x: u32) bool {
        return x as usize < self.seg_sink.len() && self.seg_sink[x as usize];
    }

    pub(package) const fn homeless(self: &Self, want: &Vector<u8>) bool {
        for x in 0..self.end.len() {
            let d = self.def_blk[x];
            let held = x < self.segd.len() && self.segd[x] && !self.seg_mem[x];
            if (want[x] & (WANT_CALLEE | WANT_SCRATCH)) != 0 && (want[x] & WANT_REMAT) == 0 && !held && self.au[x] != 0 && d != NONE && self.pos[d as usize] != NONE && !self.after[d as usize] {
                return true;
            }
        }
        return false;
    }

    fn pair_parts(self: &mut Self, b: &Body) {
        let mut ks = Vector::<u32>::new();
        self.scan_ops([O_OR, O_TRUNC]);
        for q in 0..self.scan.len() {
            let i = self.scan[q];
            let t = b.insts[i as usize];
            if t.op == O_TRUNC {
                if is_inst(t.a) && is_int(t.ty) && t.ty != T_I128 && self.count[t.a as usize] == 1 && !self.pfold[t.a as usize] && self.by64(
                    b,
                    t.a,
                    O_LSHR,
                ) {
                    self.pfold[t.a as usize] = true;
                    ks.push(b.insts[t.a as usize].b);
                }
                continue;
            }
            if t.ty != T_I128 {
                continue;
            }
            for side in 0..2u32 {
                let (s, z) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
                if !is_inst(s) || self.count[s as usize] != 1 || self.pfold[s as usize] || !self.by64(b, s, O_SHL) || !self.word_ext(
                    b,
                    b.insts[s as usize].a,
                ) || !self.word_ext(b, z) {
                    continue;
                }
                self.pfold[s as usize] = true;
                self.pfold[b.insts[s as usize].a as usize] = true;
                self.pfold[z as usize] = true;
                ks.push(b.insts[s as usize].b);
                break;
            }
        }
        ks.sort();
        let mut q: usize = 0;
        while q < ks.len() {
            let mut e = q + 1;
            while e < ks.len() && ks[e] == ks[q] {
                e += 1;
            }
            self.pfold[ks[q] as usize] = self.count[ks[q] as usize] == (e - q) as u32;
            q = e;
        }
    }

    const fn by64(self: &Self, b: &Body, s: u32, op: u8) bool {
        let t = b.insts[s as usize];
        if t.op != op || t.ty != T_I128 || !is_inst(t.b) || self.pfold[t.b as usize] {
            return false;
        }
        let k = b.insts[t.b as usize];
        return k.op == O_WCONST && k.b == 2 && b.words[k.a as usize] == 64 && b.words[k.a as usize + 1] == 0;
    }

    const fn word_ext(self: &Self, b: &Body, v: Value) bool {
        if !is_inst(v) || self.count[v as usize] != 1 || self.pfold[v as usize] {
            return false;
        }
        let t = b.insts[v as usize];
        return t.op == O_ZEXT && t.ty == T_I128 && b.type_of(t.a) == T_I64;
    }

    fn carries(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let ao = O_ADDO as usize;
        let so = O_SUBO as usize;
        if self.op_at[ao + 1] == self.op_at[ao] && self.op_at[so + 1] == self.op_at[so] {
            return;
        }
        fill(&mut self.cnd, ni, 0);
        for i in 0..ni {
            each_use(b, b.insts[i], &mut self.succ);
            for u in 0..self.succ.len() {
                let v = self.succ[u];
                if (v & (VPARAM | VFLAG)) == VFLAG {
                    self.cnd[(v & ~VFLAG) as usize] += 1;
                }
            }
        }
        self.scan_ops([O_ADD, O_ADDO, O_SUB, O_SUBO]);
        for q in 0..self.scan.len() {
            let i = self.scan[q];
            if self.pfold[i as usize] {
                continue;
            }
            let t = b.insts[i as usize];
            let sub = t.op == O_SUB || t.op == O_SUBO;
            let j = self.join_of(b, i, sub);
            let fl = j == NONE && self.flag_link(b, i, sub);
            if j == NONE && !fl && !self.wrapping(b, i, sub) {
                continue;
            }
            for side in 0..2u32 {
                if sub && side == 0 {
                    continue;
                }
                let (z, h) = if side == 0 {
                    (t.a, t.b)
                } else {
                    (t.b, t.a)
                };
                if !is_inst(z) || self.count[z as usize] != 1 || self.pfold[z as usize] || (h & VFLAG) != 0 || is_inst(
                    h,
                ) && self.pfold[h as usize] {
                    continue;
                }
                let zh = if j == NONE {
                    NONE
                } else {
                    ast::pick(b.insts[j as usize].a == i + 1, b.insts[j as usize].b, b.insts[j as usize].a)
                };
                let folded = is_inst(h) && self.count[h as usize] == 1 && (j == NONE && !fl && self.wrapping(b, h, sub) || j != NONE && self.flag_ext(
                    b,
                    zh,
                    h,
                    t,
                ));
                if !folded && j != NONE {
                    continue;
                }
                let zt = b.insts[z as usize];
                let link = zt.op == O_OR && self.carry[z as usize] == CARRY_JOIN;
                let lo = if link {
                    z - 2
                } else if zt.op == O_ZEXT && zt.ty == t.ty && (zt.a & (VPARAM | VFLAG)) == VFLAG {
                    zt.a & ~VFLAG
                } else {
                    continue;
                };
                let lt = b.insts[lo as usize];
                if lt.op != ast::pick(sub, O_SUBO, O_ADDO) || lt.aux == OV_SIGNED || lt.ty != t.ty || !link && (self.cnd[lo as usize] != 1 || self.pfold[lo as usize]) {
                    continue;
                }
                if folded {
                    let ht = b.insts[h as usize];
                    if is_inst(ht.a) && self.pfold[ht.a as usize] || is_inst(ht.b) && self.pfold[ht.b as usize] {
                        continue;
                    }
                }
                let mut ok = lo < z && z < i && (!folded || lo < h && h < i);
                for k in lo + 1..i {
                    ok = ok && (k == z || folded && k == h || k == zh || link && k == lo + 1 || flagless(b, k));
                }
                if ok {
                    self.pfold[z as usize] = true;
                    if folded {
                        self.pfold[h as usize] = true;
                        self.carry[h as usize] = CARRY_PART;
                    }
                    if !link {
                        if self.carry[lo as usize] != CARRY_ADCS {
                            self.carry[lo as usize] = CARRY_LO;
                        }
                        self.carry[z as usize] = CARRY_PART;
                    }
                    self.carry[i as usize] = ast::pick(j == NONE && !fl, CARRY_ADC, CARRY_ADCS);
                    if j != NONE {
                        self.pfold[i as usize + 1] = true;
                        self.pfold[zh as usize] = true;
                        self.carry[i as usize + 1] = CARRY_PART;
                        self.carry[zh as usize] = CARRY_PART;
                        self.carry[j as usize] = CARRY_JOIN;
                        if self.count[j as usize] == 1 && self.zero_test(b, j + 1, j) {
                            self.pfold[j as usize] = true;
                            self.pfold[j as usize + 1] = false;
                            self.carry[j as usize + 1] = CARRY_JOIN;
                        }
                    }
                    for k in lo + 1..i {
                        if self.carry[k as usize] == CARRY_NONE {
                            self.carry[k as usize] = CARRY_GAP;
                        }
                    }
                    if (self.fold_ops & FOLD_LDOP) != 0 {
                        if !link && self.carry[lo as usize] == CARRY_LO {
                            self.carry_load(b, lo, lo);
                        }
                        if folded {
                            self.carry_load(b, h, i);
                        }
                    }
                    break;
                }
            }
        }
    }

    const fn join_of(self: &Self, b: &Body, i: u32, sub: bool) u32 {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, 8);
        if t.op != ast::pick(sub, O_SUBO, O_ADDO) || t.aux == OV_SIGNED || self.cnd[i as usize] != 1 || !is_int(t.ty) || bits != 32 && bits != 64 || i as usize + 2 >= b.insts.len() {
            return NONE;
        }
        let e = b.insts[i as usize + 1];
        let j = b.insts[i as usize + 2];
        if e.op != O_ZEXT || e.a != (VFLAG | i) || e.ty != t.ty || self.count[i as usize + 1] != 1 || self.pfold[i as usize + 1] || j.op != O_OR || j.ty != t.ty || self.pfold[i as usize + 2] || j.a != i + 1 && j.b != i + 1 {
            return NONE;
        }
        return i + 2;
    }

    const fn flag_link(self: &Self, b: &Body, i: u32, sub: bool) bool {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, 8);
        if t.op != ast::pick(sub, O_SUBO, O_ADDO) || t.aux == OV_SIGNED || self.cnd[i as usize] != 1 || !is_int(t.ty) || bits != 32 && bits != 64 || i as usize + 1 >= b.insts.len() {
            return false;
        }
        let e = b.insts[i as usize + 1];
        return e.op == O_ZEXT && e.a == (VFLAG | i) && e.ty == t.ty && self.count[i as usize + 1] == 1 && !self.pfold[i as usize + 1];
    }

    const fn zero_test(self: &Self, b: &Body, k: u32, v: Value) bool {
        if k as usize + 1 >= b.insts.len() {
            return false;
        }
        let n = b.insts[k as usize + 1];
        if self.pfold[k as usize] && (n.op != O_BR || n.a != k || self.count[k as usize] != 1) {
            return false;
        }
        let t = b.insts[k as usize];
        let z = ast::pick(t.a == v, t.b, t.a);
        return t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (t.a == v || t.b == v) && is_inst(z) && b.insts[z as usize].op == O_ICONST && b.insts[z as usize].a == 0 && b.insts[z as usize].b == 0;
    }

    const fn flag_ext(self: &Self, b: &Body, e: Value, h: u32, t: Inst) bool {
        if !is_inst(e) || self.count[e as usize] != 1 || self.pfold[e as usize] {
            return false;
        }
        let et = b.insts[e as usize];
        let ht = b.insts[h as usize];
        return et.op == O_ZEXT && et.a == (VFLAG | h) && et.ty == t.ty && ht.op == ast::pick(
            t.op == O_SUBO,
            O_SUBO,
            O_ADDO,
        ) && ht.aux != OV_SIGNED && ht.ty == t.ty && self.cnd[h as usize] == 1;
    }

    const fn carry_load(self: &mut Self, b: &Body, s: u32, at: u32) {
        let t = b.insts[s as usize];
        let sub = t.op == O_SUB || t.op == O_SUBO;
        for side in 0..2u32 {
            let o = ast::pick(side == 0, t.b, t.a);
            if side == 1 && sub || !is_inst(o) || o > s || self.count[o as usize] != 1 || self.pfold[o as usize] {
                continue;
            }
            let l = b.insts[o as usize];
            if l.op != O_LOAD || l.ty != t.ty || (l.aux & MEM_VOLATILE) != 0 || self.reg_param(b, l.a) || result_load(
                b,
                o,
                self.ret_regs,
            ) {
                continue;
            }
            let mut clear = true;
            for j in o + 1..at {
                clear = clear && !writes_mem(b.insts[j as usize]);
            }
            if clear {
                self.pfold[o as usize] = true;
                return;
            }
        }
    }

    const fn reg_param(self: &Self, b: &Body, v: Value) bool {
        if !agg_param(b, v) {
            return false;
        }
        let q = (v & ~VPARAM) - b.blocks[0].param_start;
        return q >= 64 || (self.mem_params >> q as u64 & 1) == 0;
    }

    const fn wrapping(self: &Self, b: &Body, i: u32, sub: bool) bool {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, 8);
        let (plain, ovf) = if sub {
            (O_SUB, O_SUBO)
        } else {
            (O_ADD, O_ADDO)
        };
        return (t.op == plain || t.op == ovf && self.cnd[i as usize] == 0) && is_int(t.ty) && (bits == 32 || bits == 64);
    }

    const fn exit_partner(self: &Self, b: &Body, x: u32) u32 {
        let ni = b.insts.len() as u32;
        if x < ni || x >= ni + b.params.len() as u32 {
            return NONE;
        }
        let k = self.def_blk[x as usize];
        if k == 0 || k == NONE || self.pos[k as usize] == NONE {
            return NONE;
        }
        let q = x - ni - b.blocks[k as usize].param_start;
        let mut px = NONE;
        let mut h = NONE;
        for j in self.pat[k as usize]..self.pat[k as usize + 1] {
            let pb = self.preds[j as usize];
            if self.pos[pb as usize] != NONE && self.pos[pb as usize] >= self.pos[k as usize] {
                return NONE;
            }
            let hh = self.left(b, pb);
            if self.pos[pb as usize] == NONE || hh == NONE || self.pos[k as usize] <= self.lend[hh as usize] {
                continue;
            }
            let t = term(b, pb);
            let ne = jb_edges(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != k {
                    continue;
                }
                let p = self.exit_value(b, hh, t, ed, q);
                if p == NONE || px != NONE && p != px {
                    return NONE;
                }
                px = p;
                h = hh;
            }
        }
        if px == NONE || b.params[(px - ni) as usize] != b.params[(x - ni) as usize] || self.end[px as usize] > self.lend[h as usize] {
            return NONE;
        }
        for j in self.pat[k as usize]..self.pat[k as usize + 1] {
            let pb = self.preds[j as usize];
            let pp = self.pos[pb as usize];
            if pp == NONE {
                continue;
            }
            let inside = pp >= self.pos[h as usize] && pp <= self.lend[h as usize] || self.left(b, pb) == h;
            if !inside && pp >= self.pos[h as usize] {
                return NONE;
            }
            if inside {
                let t = term(b, pb);
                if t.op != O_JMP && t.op != O_BR {
                    return NONE;
                }
                let ne = edge_count(t);
                for e in 0..ne {
                    let ed = edge_of(b, t, e);
                    if b.edge_target(ed) == k && self.exit_value(b, h, t, ed, q) != px {
                        return NONE;
                    }
                }
            }
        }
        return px;
    }

    /// Whether value index `x` of `b`, in a register by its range at instruction `i` of a rare block or of
    /// a block laid out last (`after`), is
    /// dead past `i`: no instruction after `i` in its block reads it (`uses_at`: an edge's arguments too),
    /// and it is not live into a block the block's edges enter. A range runs to the last block in the
    /// layout that reads the value, through the rare blocks before it that no path joins to a read. Only
    /// of an instruction with a caller-saved home or a segment: a parameter's register may hold the value
    /// an edge passes it (a loop's step), which no read of the parameter shows.
    pub(package) fn dead_past(self: &mut Self, b: &Body, x: u32, i: u32) bool {
        if x as usize >= b.insts.len() {
            return false;
        }
        if !self.past_ok {
            self.pasts(b);
        }
        let id = self.past_id[x as usize];
        if id == NONE {
            return false;
        }
        let bk = b.blocks[self.def_blk[i as usize] as usize];
        for j in i + 1..bk.start + bk.len {
            let a = self.ua[j as usize];
            for u in a..a + self.un[j as usize] {
                if self.uv[u as usize] == x {
                    return false;
                }
            }
        }
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        let w = self.past_w as usize;
        for q in 0..edge_count(t) {
            let p = self.pos[b.edge_target(edge_of(b, t, q)) as usize];
            if p != NONE && (self.past_in[p as usize * w + (id / 64) as usize] >> id % 64 & 1) != 0 {
                return false;
            }
        }
        return true;
    }

    fn pasts(self: &mut Self, b: &Body) {
        self.past_ok = true;
        let ni = b.insts.len();
        let np = self.order.len();
        fill(&mut self.past_id, ni, NONE);
        self.work.truncate(0);
        self.work.push(0);
        let aft = self.after.len() != 0;
        for p in 0..np {
            let k = self.order[p] as usize;
            self.work.push(self.work[p] + (self.rare[k] || aft && self.after[k]) as u32);
        }
        let mut n: u32 = 0;
        for x in 0..ni {
            let d = self.def_blk[x];
            if d == NONE || self.pos[d as usize] == NONE {
                continue;
            }
            if self.seg_val(x as u32) && self.work[self.end[x] as usize + 1] != self.work[self.pos[d as usize] as usize] {
                self.past_id[x] = n;
                n += 1;
            }
        }
        let w = (n as usize + 63) / 64;
        self.past_w = w as u32;
        fill(&mut self.past_in, np * w, 0);
        fill(&mut self.past_def, np * w, 0);
        if n == 0 {
            return;
        }
        for p in 0..np {
            let k = self.order[p];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let id = self.past_id[i as usize];
                if id != NONE {
                    self.past_def[p * w + (id / 64) as usize] |= 1u64 << id % 64;
                }
                let a = self.ua[i as usize];
                for u in a..a + self.un[i as usize] {
                    let v = self.uv[u as usize];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    let iu = self.past_id[v as usize];
                    if iu != NONE && self.def_blk[v as usize] != k {
                        self.past_in[p * w + (iu / 64) as usize] |= 1u64 << iu % 64;
                    }
                }
            }
        }
        let mut changed = true;
        for _ in 0..np + 1 {
            if !changed {
                break;
            }
            changed = false;
            for q in 0..np {
                let p = np - 1 - q;
                let bk = b.blocks[self.order[p] as usize];
                let t = b.insts[(bk.start + bk.len - 1) as usize];
                for e in 0..edge_count(t) {
                    let sp = self.pos[b.edge_target(edge_of(b, t, e)) as usize];
                    if sp == NONE {
                        continue;
                    }
                    for j in 0..w {
                        let add = self.past_in[sp as usize * w + j] & ~self.past_def[p * w + j] & ~self.past_in[p * w + j];
                        if add != 0 {
                            self.past_in[p * w + j] |= add;
                            changed = true;
                        }
                    }
                }
            }
        }
        assert(!changed, "live: the rare calls' live values do not settle");
    }

    // The loop block `k` of `b` leaves: its innermost one, or for a lone jump whose one predecessor is in a
    // loop the block is outside of (a split exit edge), that loop. NONE else.
    const fn left(self: &Self, b: &Body, k: u32) u32 {
        let h = self.inner[k as usize];
        if h != NONE {
            return h;
        }
        if b.blocks[k as usize].len != 1 || term(b, k).op != O_JMP || self.pat[k as usize + 1] - self.pat[k as usize] != 1 {
            return NONE;
        }
        let p = self.preds[self.pat[k as usize] as usize];
        let hp = self.inner[p as usize];
        return ast::pick(
            hp == NONE || self.pos[k as usize] == NONE || self.pos[k as usize] >= self.pos[hp as usize] && self.pos[k as usize] <= self.lend[hp as usize],
            NONE,
            hp,
        );
    }

    const fn exit_value(self: &Self, b: &Body, h: u32, t: Inst, ed: u32, q: u32) u32 {
        let v = self.arg(b, ed, q);
        if t.op == O_BR {
            let o = ast::pick(ed == t.b, t.c, t.b);
            if b.edge_target(o) == h {
                let hb = b.blocks[h as usize];
                for j in 0..hb.param_len as u32 {
                    if self.arg(b, o, j) == v {
                        return b.insts.len() as u32 + hb.param_start + j;
                    }
                }
            }
        }
        return self.header_of_value(b, h, v);
    }

    const fn header_of_value(self: &Self, b: &Body, h: u32, v: Value) u32 {
        let ni = b.insts.len() as u32;
        let hb = b.blocks[h as usize];
        if v != VNONE && (v & VFLAG) == 0 && (v & VPARAM) != 0 {
            let p = v & ~VPARAM;
            return if p >= hb.param_start && p < hb.param_start + hb.param_len as u32 {
                ni + p
            } else {
                NONE
            };
        }
        for j in self.pat[h as usize]..self.pat[h as usize + 1] {
            let pb = self.preds[j as usize];
            let pp = self.pos[pb as usize];
            if pp == NONE || pp < self.pos[h as usize] || pp > self.lend[h as usize] {
                continue;
            }
            let t = term(b, pb);
            let ne = jb_edges(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != h {
                    continue;
                }
                for q in 0..hb.param_len as u32 {
                    if self.arg(b, ed, q) == v {
                        return ni + hb.param_start + q;
                    }
                }
            }
        }
        return NONE;
    }

    fn rare_entries(self: &mut Self, b: &Body, kept: &mut Vector<bool>) {
        let np = self.order.len();
        let mut best = replace(&mut self.rare_best, Vector::<u32>::new());
        fill(&mut best, np, 0);
        let mut any = false;
        for p in 0..np {
            let bk = b.blocks[self.order[p] as usize];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
            for e in 0..self.succ.len() {
                let q = self.pos[b.edge_target(self.succ[e]) as usize] as usize;
                if q < p && best[q] < p as u32 {
                    best[q] = p as u32;
                    any = true;
                }
            }
        }
        if !any {
            self.rare_best = best;
            return;
        }
        let mut levels: usize = 1;
        while 1usize << levels <= np {
            levels += 1;
        }
        let mut sp = replace(&mut self.rare_sp, Vector::<u32>::new());
        sp.truncate(0);
        sp.reserve(levels * np);
        sp.extend_copy(&best);
        self.rare_best = best;
        for j in 1..levels {
            let h = 1usize << j - 1;
            for i in 0..np {
                let a = sp[(j - 1) * np + i];
                let c = if i + h < np {
                    sp[(j - 1) * np + i + h]
                } else {
                    0u32
                };
                sp.push(ast::pick(a > c, a, c));
            }
        }
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        for x in 0..self.end.len() {
            let d = self.def_blk[x];
            if d == NONE || self.pos[d as usize] == NONE {
                continue;
            }
            let lo = self.pos[d as usize] as usize + (x < ni || x >= nv) as usize;
            loop {
                let hi = self.end[x] as usize;
                if lo > hi {
                    break;
                }
                let j = 8 * sizeof(usize) - 1 - (hi - lo + 1).leading_zeros();
                let a = sp[j * np + lo];
                let c = sp[j * np + hi + 1 - (1usize << j)];
                let e = ast::pick(a > c, a, c);
                if e < self.end[x] || e == 0 {
                    break;
                }
                kept[x] = true;
                if e == self.end[x] {
                    break;
                }
                self.end[x] = e;
            }
        }
        self.rare_sp = sp;
    }
}

pub(package) const SEG_WT: u64 = (1u64 << 40) - 1;
const EDGE_BLOCK: u64 = 8;
const SAVE_COST: u64 = 2 * FREQ_ENTRY;
const ZERO_DEPTH: u32 = 4;
const EVICT_SCAN: u32 = 64;
const SEG_PARTS: u32 = 6;

extend Live {
    fn edge_freq(self: &mut Self, b: &Body, p: u32, k: u32) u64 {
        let tm = term(b, p);
        b.succ_edges(tm, &mut self.fedges);
        let (ns, ne) = self.loop_exit_counts(b, p, tm);
        let h0 = self.inner[p as usize];
        let mut total: u64 = 0;
        let mut mine: u64 = 0;
        for e in 0..self.fedges.len() {
            let t = b.edge_target(self.fedges[e]);
            let w = self.loop_edge_weight(tm, e, t, h0, ns, ne);
            total += w;
            if t == k {
                mine += w;
            }
        }
        let mut f = self.freq[p as usize] * mine / total.max(1);
        let mut h = if ns != 0 && !self.rare[k as usize] && !self.in_loop(h0, k) {
            self.parent[h0 as usize]
        } else {
            h0
        };
        while h != NONE && !self.in_loop(h, k) {
            f /= FREQ_LOOP;
            h = self.parent[h as usize];
        }
        return f;
    }
}

/// Physical register pools passed to `Live::assign`: callee/caller/clobber-free GP (`xc`/`xs`/`xw`),
/// callee/caller/upper FP (`vc`/`vs`/`vu`), arrival-only (`xa`), priority-first (`first`), and
/// paired CSR lower-reg bits (`pair`, whose save cost covers both halves).
pub(package) struct Sets {
    pub(package) xc: u64,
    pub(package) xs: u64,
    pub(package) xw: u64,
    pub(package) vc: u64,
    pub(package) vs: u64,
    pub(package) xa: u64,
    pub(package) vu: u64,
    pub(package) first: u64,
    pub(package) pair: u64,
}

extend Sets as Copy {}

extend Sets {
    const fn saved(self: &Self, r: u8) u64 {
        let bit = 1u64 << r as u64;
        let lo = (bit | bit >> 1) & self.pair;
        return (bit | lo | lo << 1) & (self.xc | self.vc);
    }
}

pub(package) const REG_NONE: u8 = 0xFF;

pub(package) const COVER_ALL: u32 = NONE - 1; /// `Live.cover` sentinel: synthetic call reads all regs

extend Live {
    /// Plan physical-register segments (`seg_*`, `gpool`, `sin`/`sin_at`, `bmask`, `solo`, `seg_mem`)
    /// for values requested in `want` under `caps`, `sets`, entry-arrival masks `arr`, and `quiet` regs.
    pub(package) fn assign(
        self: &mut Self,
        b: &Body,
        want: &Vector<u8>,
        caps: Caps,
        sets: Sets,
        arr: &Vector<u64>,
        quiet: u64,
    ) {
        self.past_ok = false;
        let n = self.end.len();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        let np = self.order.len();
        self.seg_x.truncate(0);
        self.seg_a.truncate(0);
        self.seg_b.truncate(0);
        self.seg_r.truncate(0);
        self.seg_at.truncate(0);
        self.gpool.truncate(0);
        self.sin.truncate(0);
        self.sin_at.truncate(0);
        self.segd.truncate(0);
        self.seg_mem.truncate(0);
        self.seg_past.truncate(0);
        self.seg_sink.truncate(0);
        self.sunk_at.truncate(0);
        self.sunk_ed.truncate(0);
        self.sunk_s.truncate(0);
        self.lcache_x = NONE;
        fill(&mut self.bmask, np, 0);
        fill(&mut self.solo, np, 0);
        fill(&mut self.edge_busy, np, 0);
        fill(&mut self.base, np + 1, 0);
        for p in 0..np {
            self.base[p + 1] = self.base[p] + b.blocks[self.order[p] as usize].len;
        }
        if np == 0 || n >= 1usize << 24 {
            return;
        }
        fill(&mut self.scand, n, false);
        self.cand.truncate(0);
        self.kw.truncate(0);
        self.kw.extend_copy(&self.wt);
        // Scale down rematerializable 1-instruction integer constants (e.g. `-1`, `0..65535`) so they
        // never displace real spillable loop values from callee-saved or scratch registers under pressure,
        // while keeping multi-instruction 64-bit constants (e.g. hash multipliers) hoisted in registers.
        for x in 0..ni {
            if (want[x] & WANT_REMAT) != 0 && b.insts[x].op == O_ICONST && self.kw[x] != 0 {
                let t = b.insts[x];
                let v = t.b as u64 << 32 | t.a as u64;
                let nv = ~v;
                let one_inst = (v & 0xFFFF_FFFF_FFFF_0000u64) == 0 || (v & 0xFFFF_FFFF_0000_FFFFu64) == 0 || (v & 0xFFFF_0000_FFFF_FFFFu64) == 0 || (v & 0x0000_FFFF_FFFF_FFFFu64) == 0 || (nv & 0xFFFF_FFFF_FFFF_0000u64) == 0 || (nv & 0xFFFF_FFFF_0000_FFFFu64) == 0 || (nv & 0xFFFF_0000_FFFF_FFFFu64) == 0 || (nv & 0x0000_FFFF_FFFF_FFFFu64) == 0;
                if one_inst {
                    self.kw[x] = (self.kw[x] / 4).max(1);
                }
            }
        }
        // `kc`: the blocks with a call before each layout position.
        let calls = self.cfirst.len() == np;
        fill(&mut self.kc, np + 1, 0);
        for p in 0..np {
            self.kc[p + 1] = self.kc[p] + (calls && self.cfirst[p] != NONE) as u32;
        }
        // Phase 1: boost weights along loop-carry/copy chains and sort allocation candidates descending.
        for p in 0..np {
            let k = self.order[p];
            let t = term(b, k);
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                let tk = b.edge_target(ed);
                let pt = self.pos[tk as usize];
                if pt == NONE {
                    continue;
                }
                let ps = b.blocks[tk as usize].param_start as usize;
                if pt as usize > p {
                    if !self.greedy || self.rare[k as usize] || self.rare[tk as usize] || self.freq[tk as usize] * 4 < self.freq[k as usize] {
                        continue;
                    }
                    let h = self.inner[k as usize];
                    let same_loop = h != NONE && self.in_loop(h, tk);
                    for j in 0..b.edge_nargs(ed) as usize {
                        let a = self.arg(b, ed, j as u32);
                        let y = ni + ps + j;
                        if a == VNONE || (a & VFLAG) != 0 {
                            continue;
                        }
                        if (a & VPARAM) == 0 {
                            if self.def_blk[a as usize] != k || self.end[a as usize] != p as u32 {
                                continue;
                            }
                            if same_loop {
                                let mut px = NONE;
                                let ua = self.ua[a as usize];
                                for u in ua..ua + self.un[a as usize] {
                                    let ux = self.vix(b, self.uv[u as usize]);
                                    if ux as usize >= ni && ux as usize < nv && self.def_blk[ux as usize] == h && self.over(
                                        b,
                                        ux,
                                        a,
                                    ) && !self.reads_after(b, k, a, VPARAM | ux - ni as u32) {
                                        px = ux;
                                        break;
                                    }
                                }
                                if px != NONE {
                                    let top = self.kw[y].max(self.kw[a as usize]).max(self.kw[px as usize]).min(
                                        SEG_WT - 4,
                                    );
                                    self.kw[y] = self.kw[y].max(top + 4);
                                    self.kw[px as usize] = self.kw[px as usize].max(top);
                                    continue;
                                }
                            }
                            if h == NONE || same_loop {
                                self.kw[y] = self.kw[y].max(self.kw[a as usize]);
                            }
                        } else if same_loop {
                            let ax = ni + (a & ~VPARAM) as usize;
                            if ax != y && self.kw[ax] > self.wt[ax] && self.kw[ax] > self.kw[y] + 1 {
                                self.kw[y] = self.kw[ax] - 1;
                            }
                        }
                    }
                    continue;
                }
                for j in 0..b.edge_nargs(ed) as usize {
                    let a = self.arg(b, ed, j as u32);
                    let y = ni + ps + j;
                    if a == VNONE || (a & VFLAG) != 0 {
                        continue;
                    }
                    if (a & VPARAM) != 0 {
                        if self.greedy && self.inner[tk as usize] == tk && self.in_loop(tk, k) && !self.rare[k as usize] {
                            let ax = ni + (a & ~VPARAM) as usize;
                            if ax != y {
                                let ak = self.def_blk[ax];
                                let ap = self.pos[ak as usize];
                                if ap != NONE && ap > pt && ap <= p as u32 && self.in_loop(tk, ak) && !self.rare[ak as usize] {
                                    let a_call = self.kc[p + 1] > self.kc[ap as usize];
                                    let y_no_call = self.kc[ap as usize] == self.kc[pt as usize];
                                    if self.end[y] < ap || y_no_call && a_call {
                                        self.kw[ax] = self.kw[ax].max((self.kw[y] + 1).min(SEG_WT - 1));
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    let ak = self.def_blk[a as usize];
                    let pv = VPARAM | (y - ni) as u32;
                    if ak == k {
                        let quiet = self.kc[p] == self.kc[pt as usize] && (!calls || self.cfirst[p] == NONE || self.last[y] <= self.cfirst[p]);
                        let past = self.end[a as usize] != p as u32 && self.kc[self.end[a as usize] as usize + 1] > self.kc[p + 1];
                        if quiet && past && self.end[y] == p as u32 && self.last[y] <= a {
                            let top = self.kw[a as usize].max(self.kw[y] + 1);
                            self.kw[a as usize] = top;
                            if self.greedy && !self.rare[k as usize] && self.kw[y] + 1 < top {
                                self.kw[y] = top - 1;
                            }
                            continue;
                        }
                        let near = self.kc[p] == self.kc[pt as usize] && (!calls || self.cfirst[p] == NONE || a < self.cfirst[p]);
                        if !near && (self.end[y] != p as u32 || !self.over(b, y as u32, a)) {
                            continue;
                        }
                        if !self.reads_after(b, k, a, pv) {
                            let top = self.kw[y].max(self.wt[a as usize]);
                            self.kw[y] = top;
                            if self.greedy && !self.rare[k as usize] && self.freq[k as usize] * 4 >= self.freq[tk as usize] {
                                self.kw[a as usize] = self.kw[a as usize].max(top);
                            }
                        }
                    } else if self.greedy && self.inner[tk as usize] == tk && self.in_loop(tk, ak) && !self.rare[k as usize] && !self.rare[ak as usize] {
                        let ap = self.pos[ak as usize];
                        if ap == NONE || ap < pt || ap > p as u32 {
                            continue;
                        }
                        if !self.reads_after(b, ak, a, pv) && (self.over(b, y as u32, a) || self.end[y] < ap) {
                            let y_call = self.kc[ap as usize] > self.kc[pt as usize] || calls && self.cfirst[ap as usize] != NONE && self.cfirst[ap as usize] < a;
                            let a_call = self.kc[p + 1] > self.kc[ap as usize + 1] || calls && self.clast[ap as usize] != NONE && self.clast[ap as usize] > a;
                            let hot = self.freq[ak as usize] * 4 >= self.freq[tk as usize];
                            if !y_call && a_call {
                                let top = self.kw[a as usize].max(self.kw[y] + 1);
                                self.kw[a as usize] = top;
                                if hot && self.kw[y] + 1 < top {
                                    self.kw[y] = top - 1;
                                }
                            } else {
                                let top = self.kw[y].max(self.wt[a as usize]);
                                self.kw[y] = top;
                                if hot {
                                    self.kw[a as usize] = self.kw[a as usize].max(top);
                                }
                            }
                        }
                    }
                }
            }
        }
        for x in 0..n {
            let d = self.def_blk[x];
            if (want[x] & (WANT_CALLEE | WANT_SCRATCH)) == 0 || self.au[x] == 0 || d == NONE || self.pos[d as usize] == NONE {
                continue;
            }
            self.scand[x] = true;
            self.cand.push(SEG_WT - self.kw[x].min(SEG_WT) << 24 | (n - 1 - x) as u64);
        }
        if self.cand.len() == 0 {
            return;
        }
        self.cand.sort();
        let e0 = b.blocks[0].param_start as usize;
        for k in 0..arr.len() {
            let x = ni + e0 + k;
            if arr[k] != 0 && x < nv && self.au[x] != 0 {
                self.scand[x] = true;
            }
        }
        // Phase 2: initialize per-block occupancy masks, entry-arrival pin horizons, and run main allocation loop.
        self.read_blocks(b, n);
        fill(&mut self.segd, n, false);
        fill(&mut self.seg_mem, n, false);
        fill(&mut self.seg_past, n, false);
        fill(&mut self.vseg, n, NONE);
        fill(&mut self.thru, np, 0);
        fill(&mut self.part, 2 * self.base[np] as usize, 0);
        fill(&mut self.part_any, np, 0);
        fill(&mut self.add_ok, np, 0);
        for q in 0..np {
            self.add_ok[q] = self.addable(q as u32, caps, sets);
        }
        self.pred_ec_ok = false;
        fill(&mut self.lin, np, 0);
        fill(&mut self.lout, np, 0);
        fill(&mut self.lrd, np, 0);
        fill(&mut self.lsel, np, 0);
        fill(&mut self.lix, np, 0);
        fill(&mut self.rhead, 64, NONE);
        self.rnext.truncate(0);
        self.vnext.truncate(0);
        self.sgen = 0;
        self.save = if self.after.len() != 0 {
            SAVE_COST.min(2 * self.after_into(b))
        } else {
            SAVE_COST
        };
        fill(&mut self.emark, np, 0);
        self.egen = 0;
        self.requeue.truncate(0);
        if self.greedy && self.after.len() == 0 {
            fill(&mut self.evict_cnt, n, 0);
            self.seg_wt.truncate(0);
            self.seg_span.truncate(0);
            self.seg_loop.truncate(0);
            self.seg_lo.truncate(0);
            self.seg_hi.truncate(0);
            self.sp_at.truncate(0);
            self.sp_len.truncate(0);
            self.sp_q.truncate(0);
            self.sp_lo.truncate(0);
            self.sp_hi.truncate(0);
            fill(&mut self.rcount, 64, 0);
        }
        self.arr_of.truncate(0);
        self.arr_of.extend_copy(arr);
        fill(&mut self.arr_hi, 64, 0);
        let mut pinm: u64 = 0;
        let mut st: u32 = 0;
        if self.pos[0] == 0 {
            for k in 0..arr.len() {
                let x = ni + e0 + k;
                if arr[k] == 0 || x >= nv || self.au[x] == 0 {
                    continue;
                }
                st += 1;
                self.spread(x, 0, st);
                let hi = self.ends(b, x as u32, 0, 0, st).1;
                let mut m = arr[k];
                while m != 0 {
                    let r = m.trailing_zeros();
                    m &= m - 1;
                    self.arr_hi[r] = self.arr_hi[r].max(hi);
                }
                pinm |= arr[k];
            }
        }
        let mut cused: u64 = 0;
        self.rr_gp = 0;
        self.rr_fp = 0;
        self.cs_defer.truncate(0);
        let rares = self.rcall.len() != 0 && self.rat.len() == np + 1;
        let mut ci: usize = 0;
        let mut ri: usize = 0;
        let max_steps = self.cand.len() + if self.greedy {
            2 * n
        } else {
            0
        };
        for _ in 0..max_steps {
            let x = if self.greedy && ri < self.requeue.len() {
                let rx = self.requeue[ri] as usize;
                ri += 1;
                rx
            } else if ci < self.cand.len() {
                let cx = n - 1 - (self.cand[ci] & 0xFFFFFF) as usize;
                ci += 1;
                cx
            } else {
                break;
            };
            if self.segd[x] {
                continue;
            }
            let w = want[x];
            st += 1;
            let dp = self.pos[self.def_blk[x] as usize];
            self.spread(x, dp, st);
            let (entry, own, keep) = self.cand_own_keep(x, ni, nv, e0, arr, quiet, sets);
            let nl = self.lblk.len();
            if self.llo.len() < nl {
                self.llo.resize_default(nl);
                self.lhi.resize_default(nl);
                self.lav.resize_default(nl);
                self.lnow.resize_default(nl);
            }
            let mut all: u64 = ~0u64;
            let mut any: u64 = 0;
            let bare = self.wt[x] + ast::pick(x >= ni, self.freq[self.def_blk[x] as usize], 0u64);
            let mut in_loop_rd = false;
            for i in 0..nl {
                let q = self.lblk[i];
                self.lix[q as usize] = i as u32;
                let (lo, hi) = self.ends(b, x as u32, q, dp, st);
                self.llo[i] = lo;
                self.lhi[i] = hi;
                let a = self.room(b, w, sets, x as u32, q, dp, lo, hi, st, own, pinm, keep, false);
                self.lav[i] = a;
                all &= a;
                any |= a;
                self.lnow[i] = 0;
                if self.block_loads(b, x, ni, q, dp, st) {
                    let bk = self.order[q as usize];
                    self.lnow[i] = self.freq[bk as usize];
                    if self.inner[bk as usize] != NONE && !self.rare[bk as usize] {
                        in_loop_rd = true;
                    }
                }
            }
            let cs = sets.xc | sets.vc;
            let whole = (w & (WANT_WHOLE | WANT_REMAT)) != 0 || x >= nv || x >= ni && agg_param(
                b,
                VPARAM | (x - ni) as u32,
            );
            let stored = !(entry && own == 0);
            let bound = self.after.len() != 0 && !self.after[self.def_blk[x] as usize];
            let stay = if bound && entry && x - ni - e0 < 64 && (self.quiet_out >> (x - ni - e0) as u64 & 1) != 0 && (own & own - 1) == 0 {
                own & (sets.xa | sets.xw)
            } else {
                0
            };
            if any == 0 {
                if !whole {
                    let _ = self.try_evict(
                        b,
                        want,
                        caps,
                        sets,
                        x,
                        dp,
                        st,
                        own,
                        pinm,
                        keep,
                        bare,
                        in_loop_rd,
                        nl,
                        0,
                        &mut cused,
                    );
                }
                if !self.segd[x] && (bound || !whole) {
                    self.hints(b, x as u32, dp, st, own);
                    if bound {
                        let _ = self.frame_put(
                            b,
                            w,
                            caps,
                            sets,
                            x as u32,
                            dp,
                            st,
                            own,
                            pinm,
                            keep,
                            stay,
                            whole,
                            &mut cused,
                        );
                    } else {
                        let _ = self.past_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stored, cused, 0);
                    }
                }
                continue;
            }
            self.hints(b, x as u32, dp, st, own);
            if (w & WANT_REMAT) != 0 && !bound && all != 0 && (all & ~cs) == 0 && x < b.insts.len() {
                let xop = b.insts[x].op;
                let cold_remat = !in_loop_rd && (xop == O_SYMADDR && self.count[x] == 1 || bare < FREQ_ENTRY / 2 && self.count[x] <= 4 && (xop == O_SYMADDR || xop == O_ICONST || xop == O_FCONST || xop == O_WCONST || xop == O_SLOTADDR));
                if cold_remat {
                    if (any & ~cs) != 0 {
                        let (br, _gain) = self.pick_span(b, dp, st, any & ~cs, sets, cused, pinm);
                        if br != REG_NONE {
                            cused |= sets.saved(br);
                            self.seg_put(b, caps, sets, x, dp, br);
                        }
                    }
                    self.seg_mem[x] = true;
                    continue;
                }
            }
            if (w & WANT_REMAT) != 0 && !bound && !in_loop_rd && all != 0 && (all & (~cs | cused)) == 0 && (any & ~cs) != 0 {
                let (br, _gain) = self.pick_span(b, dp, st, any & ~cs, sets, cused, pinm);
                if br != REG_NONE {
                    cused |= sets.saved(br);
                    self.seg_put(b, caps, sets, x, dp, br);
                    self.seg_mem[x] = true;
                    continue;
                }
            }
            if all != 0 {
                let mut pick_all = all;
                if self.greedy && (all & all - 1) != 0 {
                    let mut hmask: u64 = 0;
                    for hi in 0..self.hq.len() {
                        hmask |= 1u64 << (self.hq[hi] & 0xFF);
                    }
                    let bb = self.back_busy(b, x as u32, dp, all) & ~hmask;
                    let compat = all & ~bb;
                    if compat != 0 {
                        let keep_tier = if (all & ~cs) != 0 {
                            (compat & (~cs | cused)) != 0
                        } else if (all & cused) != 0 {
                            (compat & cused) != 0
                        } else {
                            true
                        };
                        if keep_tier {
                            pick_all = compat;
                        }
                    }
                }
                let xty = if x < b.insts.len() {
                    b.insts[x].ty
                } else if x < b.insts.len() + b.params.len() {
                    b.params[x - b.insts.len()]
                } else {
                    T_I8
                };
                let kept_cs = sets.xc | ast::pick(!is_vec(xty) || type_bytes(xty, 8) <= 8, sets.vc, 0u64);
                let mut rare: u64 = 0;
                if rares && (pick_all & kept_cs) != 0 {
                    for i in 0..nl {
                        let q = self.lblk[i] as usize;
                        if self.rat[q] != self.rat[q + 1] {
                            rare += self.rare_cost(b, q as u32, self.llo[i], self.lhi[i]);
                        }
                    }
                }
                let cold_only = self.kc[np] != 0 && (pick_all & (sets.xs | sets.xw | sets.vs)) != 0 && (pick_all & kept_cs & cused) == 0 && rare < FREQ_ENTRY / 2;
                let r = if rare != 0 && !cold_only {
                    self.pick_kept(pick_all, sets, kept_cs, cused, rare, bare >= self.save, pinm)
                } else {
                    self.pick(pick_all, sets, cused, bare >= self.save, pinm)
                };
                if r != REG_NONE {
                    fill(&mut self.lbest, nl, true);
                    cused |= sets.saved(r);
                    self.seg_put(b, caps, sets, x, dp, r);
                } else if bound {
                    let _ = self.frame_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stay, whole, &mut cused);
                } else if (all & cs & ~cused) != 0 {
                    self.cs_defer.push(x as u32);
                } else if !whole {
                    let _ = self.past_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stored, cused, 0);
                }
                continue;
            }
            if (w & WANT_REMAT) != 0 {
                let (br, _gain) = self.pick_span(b, dp, st, any, sets, cused, pinm);
                if br != REG_NONE {
                    cused |= sets.saved(br);
                    self.seg_put(b, caps, sets, x, dp, br);
                    self.seg_mem[x] = true;
                } else if !bound && (any & cs & ~cused) != 0 {
                    self.cs_defer.push(x as u32);
                }
                continue;
            }
            if bound && self.frame_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stay, whole, &mut cused) || whole {
                continue;
            }
            let span_any = any & ~(sets.xa & 0xFFFFFFFFu64);
            let (mut br, mut gain) = if span_any != 0 {
                self.pick_span(b, dp, st, span_any, sets, cused, pinm)
            } else {
                (REG_NONE, 0u64)
            };
            if br == REG_NONE && in_loop_rd && (any & sets.xa & 0xFFFFFFFFu64) != 0 {
                let (ar, ag) = self.pick_span(b, dp, st, any & sets.xa & 0xFFFFFFFFu64, sets, cused, pinm);
                br = ar;
                gain = ag;
            }
            // A register over all of its blocks, from a holder idle there, when that gains more.
            if self.try_evict(b, want, caps, sets, x, dp, st, own, pinm, keep, bare, in_loop_rd, nl, gain, &mut cused) {
                continue;
            }
            if br != REG_NONE {
                if !self.past_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stored, cused, gain) {
                    cused |= sets.saved(br);
                    self.seg_put(b, caps, sets, x, dp, br);
                    self.seg_mem[x] = true;
                    self.more_parts(b, want, caps, sets, x, dp, st, own, pinm, keep, in_loop_rd, &mut cused);
                }
            } else if (any & cs & ~cused) != 0 {
                self.cs_defer.push(x as u32);
            } else {
                let _ = self.past_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stored, cused, 0);
            }
        }
        // Phase 3: amortize unused CSR pairs across deferred candidates (`cs_defer`), rolling back unprofitable pairs.
        if self.cs_defer.len() != 0 {
            self.cand.truncate(0);
            for di in 0..self.cs_defer.len() {
                let dx = self.cs_defer[di] as usize;
                let mut wgt = self.spill_wt(b, self.def_blk[dx]);
                for u in self.su_at[dx]..self.su_at[dx + 1] {
                    wgt += self.spill_wt(b, self.order[self.su[u as usize] as usize]);
                }
                self.cand.push(SEG_WT - wgt.min(SEG_WT) << 24 | (n - 1 - dx) as u64);
            }
            self.cand.sort();
            for di in 0..self.cand.len() {
                self.cs_defer[di] = (n - 1 - (self.cand[di] & 0xFFFFFF) as usize) as u32;
            }
            let files: [u64; 2] = [sets.xc, sets.vc];
            for fi in 0..2usize {
                let is_fp = fi == 1;
                let mut avail = files[fi] & ~cused;
                while avail != 0 {
                    let mut any_left = false;
                    for di in 0..self.cs_defer.len() {
                        let dx = self.cs_defer[di] as usize;
                        if !self.segd[dx] && (want[dx] & WANT_V) != 0 == is_fp {
                            any_left = true;
                            break;
                        }
                    }
                    if !any_left {
                        break;
                    }
                    let r0 = ast::pick(
                        (avail & sets.first) != 0,
                        (avail & sets.first).trailing_zeros() as u8,
                        avail.trailing_zeros() as u8,
                    );
                    let pair = sets.saved(r0) & ~cused;
                    avail &= ~pair;
                    if pair == 0 {
                        continue;
                    }
                    let seg0 = self.seg_x.len();
                    let gpool0 = self.gpool.len();
                    let sp0 = self.sp_q.len();
                    let mut pair_gain: u64 = 0;
                    for di in 0..self.cs_defer.len() {
                        let x = self.cs_defer[di] as usize;
                        if self.segd[x] || (want[x] & WANT_V) != 0 != is_fp {
                            continue;
                        }
                        let w = want[x];
                        st += 1;
                        let dp = self.pos[self.def_blk[x] as usize];
                        self.spread(x, dp, st);
                        let entry = x >= ni && x < nv && self.def_blk[x] == 0 && x - ni - e0 < arr.len();
                        let part = x < self.part_in.len() && self.part_in[x] != REG_NONE;
                        let own = if entry {
                            arr[x - ni - e0]
                        } else if part {
                            1u64 << self.part_in[x] as u64
                        } else {
                            0
                        };
                        let nl = self.lblk.len();
                        let mut all: u64 = pair;
                        let mut any: u64 = 0;
                        let bare = self.wt[x] + ast::pick(x >= ni, self.freq[self.def_blk[x] as usize], 0u64);
                        let whole = (w & (WANT_WHOLE | WANT_REMAT)) != 0 || x >= nv || x >= ni && agg_param(
                            b,
                            VPARAM | (x - ni) as u32,
                        );
                        let stored = !(entry && own == 0);
                        let mut mem = ast::pick(stored, self.spill_wt(b, self.def_blk[x]), 0u64);
                        for i in 0..nl {
                            let q = self.lblk[i];
                            self.lix[q as usize] = i as u32;
                            let (lo, hi) = self.ends(b, x as u32, q, dp, st);
                            self.llo[i] = lo;
                            self.lhi[i] = hi;
                            let a = self.room(b, w, sets, x as u32, q, dp, lo, hi, st, own, pinm, 0, false) & pair;
                            self.lav[i] = a;
                            all &= a;
                            any |= a;
                            self.lnow[i] = 0;
                            if self.lrd[q as usize] == st {
                                let loads = if q == dp {
                                    x >= ni
                                } else {
                                    !(self.continues(b, q) && (self.lrd[q as usize - 1] == st || q - 1 == dp && x < ni))
                                };
                                if loads {
                                    let bk = self.order[q as usize];
                                    self.lnow[i] = self.freq[bk as usize];
                                    mem += self.spill_wt(b, bk);
                                }
                            }
                        }
                        if all != 0 {
                            self.hints(b, x as u32, dp, st, own);
                            let r = self.pick(all, sets, cused | pair, true, pinm);
                            let g = ast::pick(whole, bare.max(mem), mem);
                            fill(&mut self.lbest, nl, true);
                            self.seg_put(b, caps, sets, x, dp, r);
                            pair_gain += g;
                        } else if (!whole || (w & WANT_REMAT) != 0) && any != 0 {
                            let mut bg: u64 = 0;
                            let mut br = REG_NONE;
                            let mut left = any;
                            self.prepare_spans(b, dp, st, nl);
                            while left != 0 {
                                let r = left.trailing_zeros() as u8;
                                left &= ~(1u64 << r as u64);
                                let g = self.spans(b, dp, st, r, false, bg);
                                if g > bg {
                                    bg = g;
                                    br = r;
                                    let k = replace(&mut self.lkeep, Vector::<bool>::new());
                                    self.lkeep = replace(&mut self.lbest, k);
                                }
                            }
                            if br != REG_NONE {
                                self.seg_put(b, caps, sets, x, dp, br);
                                self.seg_mem[x] = true;
                                pair_gain += bg;
                            }
                        }
                    }
                    if pair_gain >= self.save {
                        cused |= pair;
                    } else {
                        for s in seg0..self.seg_x.len() {
                            let sx = self.seg_x[s] as usize;
                            for q in self.seg_a[s]..self.seg_b[s] + 1 {
                                if !self.holds_at(s as u32, q) {
                                    continue;
                                }
                                self.thru[q as usize] &= ~pair;
                                self.bmask[q as usize] &= ~pair;
                                self.part_any[q as usize] &= ~pair;
                                for hp in 2 * self.base[q as usize]..2 * self.base[q as usize + 1] {
                                    self.part[hp as usize] &= ~pair;
                                }
                                self.add_ok[q as usize] = self.addable(q, caps, sets);
                            }
                            if sx >= ni && sx < nv {
                                let dps = self.pos[self.def_blk[sx] as usize];
                                if self.holds_at(s as u32, dps) {
                                    let kk = self.order[dps as usize];
                                    for pi in self.pat[kk as usize]..self.pat[kk as usize + 1] {
                                        let pp = self.pos[self.preds[pi as usize] as usize];
                                        if pp != NONE {
                                            self.part[2 * self.base[pp as usize + 1] as usize - 1] &= ~pair;
                                            self.bmask[pp as usize] &= ~pair;
                                            self.add_ok[pp as usize] = self.addable(pp, caps, sets);
                                        }
                                    }
                                }
                            }
                            self.segd[sx] = false;
                            self.seg_mem[sx] = false;
                            self.vseg[sx] = NONE;
                        }
                        let mut pm = pair;
                        while pm != 0 {
                            let r = pm.trailing_zeros();
                            pm &= pm - 1;
                            self.rhead[r] = NONE;
                            if self.greedy && self.after.len() == 0 {
                                self.rcount[r] = 0;
                            }
                        }
                        self.seg_x.truncate(seg0);
                        self.seg_a.truncate(seg0);
                        self.seg_b.truncate(seg0);
                        self.seg_r.truncate(seg0);
                        self.seg_at.truncate(seg0);
                        self.rnext.truncate(seg0);
                        self.vnext.truncate(seg0);
                        self.gpool.truncate(gpool0);
                        if self.greedy && self.after.len() == 0 {
                            self.seg_wt.truncate(seg0);
                            self.seg_span.truncate(seg0);
                            self.seg_loop.truncate(seg0);
                            self.seg_lo.truncate(seg0);
                            self.seg_hi.truncate(seg0);
                            self.sp_at.truncate(seg0);
                            self.sp_len.truncate(seg0);
                            self.sp_q.truncate(sp0);
                            self.sp_lo.truncate(sp0);
                            self.sp_hi.truncate(sp0);
                        }
                        break;
                    }
                }
            }
            for di in 0..self.cs_defer.len() {
                let x = self.cs_defer[di] as usize;
                if self.segd[x] {
                    continue;
                }
                let w = want[x];
                let whole = (w & (WANT_WHOLE | WANT_REMAT)) != 0 || x >= nv || x >= ni && agg_param(
                    b,
                    VPARAM | (x - ni) as u32,
                );
                if whole {
                    continue;
                }
                st += 1;
                let dp = self.pos[self.def_blk[x] as usize];
                self.spread(x, dp, st);
                let (entry, own, keep) = self.cand_own_keep(x, ni, nv, e0, arr, quiet, sets);
                let stored = !(entry && own == 0);
                let nl = self.lblk.len();
                for i in 0..nl {
                    let q = self.lblk[i];
                    self.lix[q as usize] = i as u32;
                    let (lo, hi) = self.ends(b, x as u32, q, dp, st);
                    self.llo[i] = lo;
                    self.lhi[i] = hi;
                    self.lnow[i] = ast::pick(
                        self.block_loads(b, x, ni, q, dp, st),
                        self.freq[self.order[q as usize] as usize],
                        0u64,
                    );
                }
                self.hints(b, x as u32, dp, st, own);
                let _ = self.past_put(b, w, caps, sets, x as u32, dp, st, own, pinm, keep, stored, cused, 0);
            }
        }
        if self.seg_x.len() == 0 {
            self.segd.truncate(0);
            self.seg_mem.truncate(0);
            self.seg_past.truncate(0);
            self.lgen = st;
            self.lcache_x = NONE;
            return;
        }
        // Phase 4: build per-block segment entry lists (`sin`/`sin_at`) and sink spill stores onto cold exits.
        self.lgen = st;
        self.seg_lists(b);
        self.plan_seg_sink(b, want);
        self.lcache_x = NONE;
    }

    const fn spill_wt(self: &Self, b: &Body, k: u32) u64 {
        let f = self.freq[k as usize];
        if self.rare[k as usize] || (b.blocks[k as usize].flags & BLOCK_COLD) != 0 {
            return f;
        }
        let floor = ast::pick(self.inner[k as usize] != NONE, FREQ_ENTRY, FREQ_ENTRY / 3);
        return f.max(floor);
    }

    fn across(self: &mut Self, b: &Body, w: u8, sets: Sets, x: u32, dp: u32, st: u32, own: u64, pinm: u64, keep: u64) u64 {
        let mut m = sets.xs | sets.vs | sets.xw;
        for i in 0..self.lblk.len() {
            if m == 0 {
                break;
            }
            m &= self.room(b, w, sets, x, self.lblk[i], dp, self.llo[i], self.lhi[i], st, own, pinm, keep, true);
        }
        return m;
    }

    const fn saves_cost(self: &Self, b: &Body) u64 {
        let mut cost: u64 = 0;
        for i in 0..self.lblk.len() {
            let q = self.lblk[i];
            let (first, last) = self.crossed(b, q, self.llo[i], self.lhi[i]);
            cost += (self.ccount[last as usize] - self.ccount[first as usize]) as u64 * 2 * self.freq[self.order[q as usize] as usize].max(
                1,
            );
        }
        return cost;
    }

    const fn crossed(self: &Self, b: &Body, q: u32, lo: u32, hi: u32) (u32, u32) {
        let start = b.blocks[self.order[q as usize] as usize].start;
        let first = start + ((lo + 1) / 2 - self.base[q as usize]);
        let last = start + (hi / 2 - self.base[q as usize]);
        return (first, last.max(first));
    }

    fn past_put(
        self: &mut Self,
        b: &Body,
        w: u8,
        caps: Caps,
        sets: Sets,
        x: u32,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        stored: bool,
        cused: u64,
        min_gain: u64,
    ) bool {
        if self.ccount.len() != b.insts.len() + 1 {
            return false;
        }
        let per_call: u32 = ast::pick(!stored || (w & WANT_REMAT) != 0, 1u32, 2u32);
        let nl = self.lblk.len();
        let mut mem = ast::pick(stored, self.freq[self.def_blk[x as usize] as usize], 0u64);
        let mut stat_mem: u32 = ast::pick(stored, 1u32, 0u32);
        let mut stat_saves: u32 = 0;
        let mut in_loop = false;
        for i in 0..nl {
            let q = self.lblk[i];
            let bk = self.order[q as usize];
            if self.lnow[i] != 0 {
                mem += self.lnow[i];
                stat_mem += 1;
                if self.inner[bk as usize] != NONE && !self.rare[bk as usize] {
                    in_loop = true;
                }
            }
            let (first, last) = self.crossed(b, q, self.llo[i], self.lhi[i]);
            stat_saves += (self.ccount[last as usize] - self.ccount[first as usize]) * per_call;
        }
        let cost = if per_call == 1 {
            self.saves_cost(b) / 2
        } else {
            self.saves_cost(b)
        };
        if cost >= mem || mem - cost <= min_gain || !in_loop && stat_saves > stat_mem {
            return false;
        }
        let m = self.across(b, w, sets, x, dp, st, own, pinm, keep);
        if m == 0 {
            return false;
        }
        let r = self.pick(m, sets, cused, false, pinm);
        fill(&mut self.lbest, nl, true);
        self.seg_put(b, caps, sets, x as usize, dp, r);
        self.seg_past[x as usize] = true;
        return true;
    }

    fn frame_put(
        self: &mut Self,
        b: &Body,
        w: u8,
        caps: Caps,
        sets: Sets,
        x: u32,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        stay: u64,
        whole: bool,
        cused: &mut u64,
    ) bool {
        let counted = self.ccount.len() == b.insts.len() + 1;
        let m = if counted {
            self.across(b, w, sets, x, dp, st, own, pinm, keep)
        } else {
            0
        };
        let nl = self.lblk.len();
        let mut out: u64 = ~0u64;
        let mut into: u64 = ~0u64;
        let mut moves: u64 = 0;
        for i in 0..nl {
            let q = self.lblk[i];
            let k = self.order[q as usize];
            if self.after[k as usize] {
                into &= self.lav[i];
            } else if stay != 0 {
                out &= self.room(b, w, sets, x, q, dp, self.llo[i], self.lhi[i], st, own, pinm, stay, false);
            } else {
                out &= self.lav[i];
            }
            if q == dp {
                continue;
            }
            for j in self.pat[k as usize]..self.pat[k as usize + 1] {
                let p = self.preds[j as usize];
                if self.pos[p as usize] != NONE && self.after[p as usize] != self.after[k as usize] {
                    moves += self.edge_freq(b, p, k);
                }
            }
        }
        let split = !whole && out != 0 && into != 0 && into != ~0u64;
        let rin = if split {
            self.pick(into, sets, *cused, true, pinm)
        } else {
            REG_NONE
        };
        let fresh = split && (1u64 << rin as u64 & (sets.xc | sets.vc) & ~*cused) != 0;
        let moved = ast::pick(
            split && (out & stay) != 0 && (m & stay) == 0,
            self.freq[self.def_blk[x as usize] as usize],
            0u64,
        );
        if m != 0 && (!split || self.saves_cost(b) + moved <= moves + ast::pick(fresh, self.save, 0u64)) {
            let r = self.pick(m, sets, *cused, false, pinm);
            fill(&mut self.lbest, nl, true);
            self.seg_put(b, caps, sets, x as usize, dp, r);
            self.seg_past[x as usize] = true;
            return true;
        }
        if !split {
            return false;
        }
        let rout = if (out & stay) != 0 {
            stay.trailing_zeros() as u8
        } else {
            self.pick(out, sets, *cused, false, pinm)
        };
        fill(&mut self.lbest, nl, false);
        for i in 0..nl {
            self.lbest[i] = !self.after[self.order[self.lblk[i] as usize] as usize];
        }
        self.seg_put(b, caps, sets, x as usize, dp, rout);
        for i in 0..nl {
            self.lbest[i] = !self.lbest[i];
        }
        self.seg_put(b, caps, sets, x as usize, dp, rin);
        *cused |= sets.saved(rin);
        return true;
    }

    fn seg_lists(self: &mut Self, b: &Body) {
        let np = self.order.len();
        let ns = self.seg_x.len();
        let ni = b.insts.len() as u32;
        fill(&mut self.sin_at, np + 1, 0);
        fill(&mut self.multi, np, 0);
        fill(&mut self.edge_busy, np, 0);
        for s in 0..ns {
            let a = self.seg_a[s];
            let bit = 1u64 << self.seg_r[s] as u64;
            for q in a..self.seg_b[s] + 1 {
                if self.gpool[(self.seg_at[s] + q - a) as usize] {
                    self.multi[q as usize] |= self.solo[q as usize] & bit;
                    self.solo[q as usize] |= bit;
                    self.sin_at[q as usize] += 1;
                }
            }
            let x = self.seg_x[s];
            if x < ni || x >= ni + b.params.len() as u32 {
                continue;
            }
            let k = self.def_blk[x as usize];
            if !self.holds_at(s as u32, self.pos[k as usize]) {
                continue;
            }
            for i in self.pat[k as usize]..self.pat[k as usize + 1] {
                let pp = self.pos[self.preds[i as usize] as usize];
                if pp != NONE {
                    self.multi[pp as usize] |= bit;
                    self.edge_busy[pp as usize] |= bit;
                }
            }
        }
        for q in 0..np {
            self.solo[q] &= ~self.multi[q];
        }
        let mut acc: u32 = 0;
        for q in 0..np {
            let c = self.sin_at[q];
            self.sin_at[q] = acc;
            acc += c;
        }
        self.sin_at[np] = acc;
        fill(&mut self.sin, acc as usize, 0);
        for s in 0..ns {
            let a = self.seg_a[s];
            for q in a..self.seg_b[s] + 1 {
                if !self.gpool[(self.seg_at[s] + q - a) as usize] {
                    continue;
                }
                self.sin[self.sin_at[q as usize] as usize] = s as u32;
                self.sin_at[q as usize] += 1;
            }
        }
        for q0 in 0..np {
            let q = np - 1 - q0;
            self.sin_at[q + 1] = self.sin_at[q];
        }
        self.sin_at[0] = 0;
    }

    // Sink home-slot stores of partial-register (`seg_mem`) values from their defining block onto a
    // single cold forward exit edge where the value leaves its register segment. Populates CSR tables
    // `sunk_at`/`sunk_ed`/`sunk_s` and marks affected registers `edge_busy` so emitters preserve them.
    fn plan_seg_sink(self: &mut Self, b: &Body, want: &Vector<u8>) {
        let n = self.seg_mem.len();
        let mut any = false;
        for x in 0..n {
            if self.segd[x] && self.seg_mem[x] && (want[x] & WANT_REMAT) == 0 {
                any = true;
                break;
            }
        }
        if !any {
            return;
        }
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        let e0 = b.blocks[0].param_start as usize;
        let np = self.order.len();
        let mut pairs_q = replace(&mut self.tmp_u32a, Vector::<u32>::new());
        let mut pairs_e = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        let mut pairs_s = replace(&mut self.tmp_u32c, Vector::<u32>::new());
        let mut tmp_e = replace(&mut self.tmp_out, Vector::<u32>::new());
        let mut tmp_s = replace(&mut self.tmp_es, Vector::<u32>::new());
        let mut tmp_q = replace(&mut self.rare_best, Vector::<u32>::new());
        defer {
            self.tmp_u32a = pairs_q;
            self.tmp_u32b = pairs_e;
            self.tmp_u32c = pairs_s;
            self.tmp_out = tmp_e;
            self.tmp_es = tmp_s;
            self.rare_best = tmp_q;
        }
        pairs_q.truncate(0);
        pairs_e.truncate(0);
        pairs_s.truncate(0);
        for x in 0..n {
            if !self.segd[x] || !self.seg_mem[x] || (want[x] & WANT_REMAT) != 0 || x < self.seg_past.len() && self.seg_past[x] {
                continue;
            }
            let d = self.def_blk[x];
            if d == NONE || self.pos[d as usize] == NONE {
                continue;
            }
            let dp = self.pos[d as usize];
            if self.held(x as u32, dp) == NONE {
                continue;
            }
            if x >= ni && x < nv && d == 0 && x - ni - e0 < self.arr_of.len() && self.arr_of[x - ni - e0] == 0 {
                continue;
            }
            if x >= self.scand.len() || !self.scand[x] || self.su_at.len() <= x + 1 {
                continue;
            }
            let st = self.mark_live_in(x, dp, np);
            tmp_e.truncate(0);
            tmp_s.truncate(0);
            tmp_q.truncate(0);
            let mut ok = true;
            let mut exit_freq: u64 = 0;
            let mut s = self.vseg[x];
            while s != NONE && ok {
                let a = self.seg_a[s as usize];
                let end_b = self.seg_b[s as usize];
                let base = self.seg_at[s as usize];
                for q in a..end_b + 1 {
                    if !self.gpool[(base + q - a) as usize] {
                        continue;
                    }
                    let kb = self.order[q as usize];
                    let t = term(b, kb);
                    for ei in 0..edge_count(t) {
                        let ed = edge_of(b, t, ei);
                        let tk = b.edge_target(ed);
                        let tq = self.pos[tk as usize];
                        if tq == NONE || tq == dp || self.lin[tq as usize] != st {
                            continue;
                        }
                        if self.held(x as u32, tq) != NONE {
                            continue;
                        }
                        let mut dup = false;
                        for j in 0..tmp_e.len() {
                            if tmp_q[j] == q && tmp_e[j] == ed && tmp_s[j] == s {
                                dup = true;
                                break;
                            }
                        }
                        if dup {
                            continue;
                        }
                        if tq <= q || self.late_index(kb, ed) != NONE || self.after.len() != 0 && self.after[kb as usize] != self.after[tk as usize] || tmp_e.len() >= 1 {
                            ok = false;
                            break;
                        }
                        exit_freq += self.edge_freq(b, kb, tk);
                        tmp_e.push(ed);
                        tmp_s.push(s);
                        tmp_q.push(q);
                    }
                    if !ok {
                        break;
                    }
                }
                s = self.vnext[s as usize];
            }
            if !ok {
                continue;
            }
            if tmp_e.len() == 0 {
                if self.seg_sink.len() == 0 {
                    fill(&mut self.seg_sink, n, false);
                }
                self.seg_sink[x] = true;
                continue;
            }
            let ek = self.order[tmp_q[0] as usize];
            let etk = b.edge_target(tmp_e[0]);
            let cold_or_jmp = edge_count(term(b, ek)) == 1 || self.rare[etk as usize] || exit_freq * 4 <= self.freq[d as usize];
            if exit_freq >= self.freq[d as usize] || !cold_or_jmp {
                continue;
            }
            if self.seg_sink.len() == 0 {
                fill(&mut self.seg_sink, n, false);
            }
            self.seg_sink[x] = true;
            for j in 0..tmp_e.len() {
                let ed = tmp_e[j];
                let seg = tmp_s[j];
                let q = tmp_q[j];
                let sbit = 1u64 << self.seg_r[seg as usize] as u64;
                self.solo[q as usize] &= ~sbit;
                self.edge_busy[q as usize] |= sbit;
                pairs_q.push(q);
                pairs_e.push(ed);
                pairs_s.push(seg);
            }
        }
        if pairs_e.len() == 0 {
            return;
        }
        fill(&mut self.sunk_at, np + 1, 0);
        for j in 0..pairs_q.len() {
            self.sunk_at[pairs_q[j] as usize] += 1;
        }
        let mut acc: u32 = 0;
        for q in 0..np {
            let c = self.sunk_at[q];
            self.sunk_at[q] = acc;
            acc += c;
        }
        self.sunk_at[np] = acc;
        fill(&mut self.sunk_ed, acc as usize, 0);
        fill(&mut self.sunk_s, acc as usize, 0);
        for j in 0..pairs_q.len() {
            let q = pairs_q[j] as usize;
            let at = self.sunk_at[q] as usize;
            self.sunk_ed[at] = pairs_e[j];
            self.sunk_s[at] = pairs_s[j];
            self.sunk_at[q] += 1;
        }
        for q0 in 0..np {
            let q = np - 1 - q0;
            self.sunk_at[q + 1] = self.sunk_at[q];
        }
        self.sunk_at[0] = 0;
    }

    fn read_blocks(self: &mut Self, b: &Body, n: usize) {
        let np = self.order.len();
        fill(&mut self.su_at, n + 1, 0);
        for pass in 0..2u32 {
            fill(&mut self.smark, n, NONE);
            if pass == 1 {
                let mut acc: u32 = 0;
                for x in 0..n {
                    let c = self.su_at[x];
                    self.su_at[x] = acc;
                    acc += c;
                }
                self.su_at[n] = acc;
                fill(&mut self.su, acc as usize, 0);
                fill(&mut self.sul, acc as usize, 0);
            }
            for p in 0..np {
                let bk = b.blocks[self.order[p] as usize];
                for i in bk.start..bk.start + bk.len {
                    let a = self.ua[i as usize];
                    for u in a..a + self.un[i as usize] {
                        let x = self.vix(b, self.uv[u as usize]) as usize;
                        if x >= n || !self.scand[x] {
                            continue;
                        }
                        if self.smark[x] == p as u32 {
                            if pass == 1 {
                                self.sul[self.su_at[x] as usize - 1] = i;
                            }
                            continue;
                        }
                        self.smark[x] = p as u32;
                        if pass == 1 {
                            self.su[self.su_at[x] as usize] = p as u32;
                            self.sul[self.su_at[x] as usize] = i;
                        }
                        self.su_at[x] += 1;
                    }
                }
            }
        }
        for x0 in 0..n {
            let x = n - 1 - x0;
            self.su_at[x + 1] = self.su_at[x];
        }
        self.su_at[0] = 0;
    }

    fn spread(self: &mut Self, x: usize, dp: u32, st: u32) {
        self.lblk.truncate(0);
        self.stack.truncate(0);
        let mut lo_q = dp;
        let mut hi_q = dp;
        for k in self.su_at[x]..self.su_at[x + 1] {
            let q = self.su[k as usize];
            self.lrd[q as usize] = st;
            if q != dp && self.lin[q as usize] != st {
                self.lin[q as usize] = st;
                self.stack.push(q);
                self.lblk.push(q);
                lo_q = lo_q.min(q);
                hi_q = hi_q.max(q);
            }
        }
        while self.stack.len() != 0 {
            let last = self.stack.len() - 1;
            let q = self.stack[last];
            self.stack.truncate(last);
            let k = self.order[q as usize];
            for i in self.pat[k as usize]..self.pat[k as usize + 1] {
                let pp = self.pos[self.preds[i as usize] as usize];
                if pp == NONE {
                    continue;
                }
                self.lout[pp as usize] = st;
                if pp != dp && self.lin[pp as usize] != st {
                    self.lin[pp as usize] = st;
                    self.stack.push(pp);
                    self.lblk.push(pp);
                    lo_q = lo_q.min(pp);
                    hi_q = hi_q.max(pp);
                }
            }
        }
        self.lblk.push(dp);
        let nl = self.lblk.len();
        if nl <= 1 {
            return;
        }
        if nl == 2 {
            if self.lblk[0] > self.lblk[1] {
                let t = self.lblk[0];
                self.lblk[0] = self.lblk[1];
                self.lblk[1] = t;
            }
            return;
        }
        if (hi_q - lo_q) as usize <= 2 * nl {
            self.lblk.truncate(0);
            for q in lo_q..hi_q + 1 {
                if q == dp || self.lin[q as usize] == st {
                    self.lblk.push(q);
                }
            }
            return;
        }
        self.lblk.sort();
    }

    pub(package) const fn read_last(self: &Self, x: u32, q: u32) u32 {
        let mut lo = self.su_at[x as usize] as usize;
        let mut hi = self.su_at[x as usize + 1] as usize;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.su[mid] < q {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo < self.su_at[x as usize + 1] as usize && self.su[lo] == q {
            return self.sul[lo];
        }
        return NONE;
    }

    pub(package) fn live_in_pos(self: &mut Self, x: u32, sp: u32) bool {
        let d = self.def_blk[x as usize];
        if d == NONE || self.pos[d as usize] == NONE {
            return false;
        }
        let dp = self.pos[d as usize];
        if sp <= dp || sp > self.end[x as usize] {
            return false;
        }
        let np = self.order.len();
        if x as usize >= self.scand.len() || !self.scand[x as usize] || self.su_at.len() <= x as usize + 1 || self.lin.len() < np {
            return true;
        }
        if self.lcache_x != x {
            let _ = self.mark_live_in(x as usize, dp, np);
            self.lcache_x = x;
        }
        return self.lin[sp as usize] == self.lgen;
    }

    const fn unwrap_shift_mask(self: &Self, b: &Body, ext_ok: bool, mut m: Value) (Value, Value) {
        let mut ext = VNONE;
        if ext_ok && is_inst(m) && self.count[m as usize] == 1 && !self.pfold[m as usize] {
            let e = b.insts[m as usize];
            if (e.op == O_ZEXT || e.op == O_SEXT || e.op == O_TRUNC) && is_inst(e.a) && b.insts[e.a as usize].op == O_AND {
                let mty = b.type_of(e.a);
                if is_int(mty) && mty != T_I128 {
                    ext = m;
                    m = e.a;
                }
            }
        }
        return (m, ext);
    }

    const fn cand_own_keep(
        self: &Self,
        x: usize,
        ni: usize,
        nv: usize,
        e0: usize,
        arr: &Vector<u64>,
        quiet: u64,
        sets: Sets,
    ) (bool, u64, u64) {
        let entry = x >= ni && x < nv && self.def_blk[x] == 0 && x - ni - e0 < arr.len();
        let part = x < self.part_in.len() && self.part_in[x] != REG_NONE;
        let own = if entry {
            arr[x - ni - e0]
        } else if part {
            1u64 << self.part_in[x] as u64
        } else {
            0
        };
        let keep = if entry && x - ni - e0 < 64 && (quiet >> (x - ni - e0) as u64 & 1) != 0 && (own & own - 1) == 0 || part && (self.part_quiet & own) != 0 {
            own & sets.xa
        } else {
            0
        };
        return (entry, own, keep);
    }

    const fn block_loads(self: &Self, b: &Body, x: usize, ni: usize, q: u32, dp: u32, st: u32) bool {
        if self.lrd[q as usize] != st {
            return false;
        }
        if q == dp {
            return x >= ni;
        }
        return !(self.continues(b, q) && (self.lrd[q as usize - 1] == st || q - 1 == dp && x < ni));
    }

    fn try_evict(
        self: &mut Self,
        b: &Body,
        want: &Vector<u8>,
        caps: Caps,
        sets: Sets,
        x: usize,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        bare: u64,
        in_loop_rd: bool,
        nl: usize,
        gain: u64,
        cused: &mut u64,
    ) bool {
        if !(bare >= 2 * FREQ_ENTRY || in_loop_rd) {
            return false;
        }
        let r = self.evict(b, want, caps, sets, x as u32, dp, st, own, pinm, keep, bare, gain);
        if r != REG_NONE {
            fill(&mut self.lbest, nl, true);
            *cused |= sets.saved(r);
            self.seg_put(b, caps, sets, x, dp, r);
            return true;
        }
        if self.greedy && self.after.len() == 0 {
            let ar = self.evict_active(b, want, caps, sets, x as u32, dp, st, own, pinm, keep, bare, in_loop_rd, gain);
            if ar != REG_NONE {
                fill(&mut self.lbest, nl, true);
                *cused |= sets.saved(ar);
                self.seg_put(b, caps, sets, x, dp, ar);
                return true;
            }
        }
        if self.after.len() == 0 && in_loop_rd {
            let lr = self.evict_loop(b, want, caps, sets, x as u32, dp, st, own, pinm, keep, gain);
            if lr != REG_NONE {
                *cused |= sets.saved(lr);
                self.seg_put(b, caps, sets, x, dp, lr);
                self.seg_mem[x] = true;
                self.more_parts(b, want, caps, sets, x, dp, st, own, pinm, keep, in_loop_rd, cused);
                return true;
            }
        }
        return false;
    }

    fn mark_live_in(self: &mut Self, x: usize, dp: u32, np: usize) u32 {
        if self.lgen == 0xFFFFFFFFu32 {
            fill(&mut self.lin, np, 0);
            self.lgen = 0;
        }
        self.lgen += 1;
        let st = self.lgen;
        self.stack.truncate(0);
        for k in self.su_at[x]..self.su_at[x + 1] {
            let q = self.su[k as usize];
            if q != dp && self.lin[q as usize] != st {
                self.lin[q as usize] = st;
                self.stack.push(q);
            }
        }
        while self.stack.len() != 0 {
            let last = self.stack.len() - 1;
            let q = self.stack[last];
            self.stack.truncate(last);
            let bk = self.order[q as usize];
            for i in self.pat[bk as usize]..self.pat[bk as usize + 1] {
                let pp = self.pos[self.preds[i as usize] as usize];
                if pp != NONE && pp != dp && self.lin[pp as usize] != st {
                    self.lin[pp as usize] = st;
                    self.stack.push(pp);
                }
            }
        }
        return st;
    }

    pub(package) const fn val_of(self: &Self, b: &Body, x: u32) Value {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        return if x < ni {
            x
        } else if x < nv {
            VPARAM | x - ni
        } else if (x - nv) as usize < self.flag_inst.len() {
            VFLAG | self.flag_inst[(x - nv) as usize]
        } else {
            VNONE
        };
    }

    pub(package) const fn over(self: &Self, b: &Body, x: u32, l: u32) bool {
        let v = self.val_of(b, x);
        if v == VNONE {
            return false;
        }
        let t = b.insts[l as usize];
        let a = self.ua[l as usize];
        let mut n: u32 = 0;
        for u in a..a + self.un[l as usize] {
            n += (self.uv[u as usize] == v) as u32;
        }
        if is_terminator(t.op) {
            let mut m = (t.op == O_SWITCH && self.seen(t.a) == v) as u32;
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                for j in 0..b.edge_nargs(ed) {
                    m += (self.arg(b, ed, j) == v) as u32;
                }
            }
            return m == n;
        }
        if (t.op == O_CALL || t.op == O_CALLIND) && l as usize < self.cover.len() && self.cover[l as usize] != NONE {
            let c = self.cover[l as usize];
            return c == COVER_ALL && n != 0 || c != COVER_ALL && n == 1 && self.seen(b.pool[(t.c + c) as usize]) == v;
        }
        if self.three && (t.op == O_AND || t.op == O_XOR) {
            let (kind, s, xv) = bls_parts(b, t);
            if kind != 0 && self.pfold[s as usize] && self.seen(xv) == v {
                return true;
            }
        }
        return n == 1 && self.seen(t.a) == v && over_inst(b, t) || self.three && three_op(t) && (!self.two || n == 1 && self.two_op(
            b,
            l,
            v,
        ));
    }

    const fn two_op(self: &Self, b: &Body, l: u32, v: Value) bool {
        let t = b.insts[l as usize];
        let o = t.op;
        if o == O_VOP {
            return true;
        }
        let (ta, tb, tc) = (self.seen(t.a), self.seen(t.b), self.seen(t.c));
        if o == O_SELECT {
            return tb == v || tc == v;
        }
        if o == O_VSEL {
            return tc == v;
        }
        if o == O_LOAD {
            return ta == v;
        }
        if self.carry.len() == b.insts.len() && (self.carry[l as usize] == CARRY_ADC || self.carry[l as usize] == CARRY_ADCS) {
            if adc_word(b, &self.carry, l) == v {
                return true;
            }
            for q in 0..2u32 {
                let h = ast::pick(q == 0, t.a, t.b);
                if h != VNONE && (h & (VPARAM | VFLAG)) == 0 && self.carry[h as usize] == CARRY_PART && b.insts[h as usize].op != O_ZEXT && b.insts[h as usize].a == v {
                    return true;
                }
            }
        }
        let commutes = o == O_ADD || o == O_MUL || o == O_AND || o == O_OR || o == O_XOR || o == O_FADD || o == O_FMUL;
        return (commutes || o == O_PTRADD) && (ta == v || tb == v);
    }

    const fn ends(self: &Self, b: &Body, x: u32, q: u32, dp: u32, st: u32) (u32, u32) {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let bk = b.blocks[self.order[q as usize] as usize];
        let p0 = self.base[q as usize];
        let lo = if q == dp && x < ni {
            2 * (p0 + x - bk.start) + 1
        } else if q == dp && x >= nv && (x - nv) as usize < self.flag_inst.len() {
            2 * (p0 + self.flag_inst[(x - nv) as usize] - bk.start) + 1
        } else {
            2 * p0
        };
        if self.lout[q as usize] == st {
            return (lo, 2 * self.base[q as usize + 1] - 1);
        }
        let l = self.read_last(x, q);
        if l == NONE {
            return (lo, lo);
        }
        return (lo, 2 * (p0 + l - bk.start) + (!self.over(b, x, l)) as u32);
    }

    const fn arrival(self: &Self, b: &Body, x: u32) u64 {
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        if x >= ni + e0 && self.def_blk[x as usize] == 0 && (x - ni - e0) as usize < self.arr_of.len() {
            return self.arr_of[(x - ni - e0) as usize];
        }
        if x as usize < self.part_in.len() && self.part_in[x as usize] != REG_NONE {
            return 1u64 << self.part_in[x as usize] as u64;
        }
        return 0;
    }

    const fn held(self: &Self, y: u32, q: u32) u32 {
        let mut s = self.vseg[y as usize];
        for _ in 0..SEG_PARTS {
            if s == NONE || self.holds_at(s, q) {
                return s;
            }
            s = self.vnext[s as usize];
        }
        return NONE;
    }

    const fn clob_in(self: &Self, b: &Body, q: u32, lo: u32, hi: u32, wide: bool) u64 {
        let a = self.clob_at[q as usize];
        let z = self.clob_at[q as usize + 1];
        if a == z {
            return 0;
        }
        let bk = b.blocks[self.order[q as usize] as usize];
        let base = self.base[q as usize];
        let lo_after = (lo & 1) == 1;
        let lo_i = lo >> 1;
        let hi_i = hi >> 1;
        let mut m: u64 = 0;
        for k in a..z {
            let raw = self.clob_inst[k as usize];
            if !wide && (raw & 0x80000000u32) != 0 {
                continue;
            }
            let p = base + (raw & 0x7FFFFFFFu32) - bk.start;
            if lo_i > p || lo_after && lo_i == p {
                continue;
            }
            if hi_i < p || hi_i == p && !wide {
                continue;
            }
            m |= self.clob_mask[k as usize];
        }
        return m;
    }

    const fn calm(self: &Self, b: &Body, q: u32, lo: u32, hi: u32, wide: bool, vec: bool) bool {
        let np = self.order.len();
        if wide && self.wfirst.len() != np {
            return false;
        }
        if !wide && self.cfirst.len() != np {
            return true;
        }
        let (cf, cl) = if wide {
            (self.wfirst[q as usize], self.wlast[q as usize])
        } else if vec && self.vfirst.len() == np {
            (self.vfirst[q as usize], self.vlast[q as usize])
        } else {
            (self.cfirst[q as usize], self.clast[q as usize])
        };
        if cf == NONE {
            return true;
        }
        let bk = b.blocks[self.order[q as usize] as usize];
        let pf = self.base[q as usize] + cf - bk.start;
        let pl = self.base[q as usize] + cl - bk.start;
        if (lo & 1) == 1 && lo >> 1 >= pl {
            return true;
        }
        let li = hi >> 1;
        return li < pf || li == pf && !wide;
    }

    const fn calls_alone(self: &Self, b: &Body, q: u32, lo: u32, hi: u32) bool {
        if self.wcount.len() != self.ccount.len() {
            return false;
        }
        let (first, last) = self.crossed(b, q, lo, hi);
        return self.wcount[last as usize] - self.wcount[first as usize] == self.ccount[last as usize] - self.ccount[first as usize];
    }

    /// Return true when releasing `x`'s register `r` at instruction `cur` in layout block `q` leaves
    /// `r` free for temporaries through the rest of `q` (either `solo`, or no exit-edge/later segment needs `r`).
    pub(package) const fn releases_reg(self: &Self, b: &Body, q: u32, cur: u32, x: u32, r: u8) bool {
        let bit = 1u64 << r as u64;
        if (self.solo[q as usize] & bit) != 0 {
            return true;
        }
        if (self.edge_busy[q as usize] & bit) != 0 || q as usize + 1 >= self.sin_at.len() {
            return false;
        }
        let k = self.order[q as usize];
        let ni = b.insts.len() as u32;
        let a = self.sin_at[q as usize];
        let e = self.sin_at[q as usize + 1];
        for j in a..e {
            let s = self.sin[j as usize];
            if self.seg_r[s as usize] != r {
                continue;
            }
            let y = self.seg_x[s as usize];
            if y == x {
                continue;
            }
            if self.uses[y as usize] != 0 || self.end[y as usize] > q || y < ni && self.def_blk[y as usize] == k && y >= cur {
                return false;
            }
        }
        return true;
    }

    // Compute which register classes can accept another home at `q` while preserving scratch capacity
    // (`scap`, `jcap`, `vjcap`) for temporaries (including `xa_fp` in the FP allocation count).
    const fn addable(self: &Self, q: u32, caps: Caps, sets: Sets) u64 {
        let np = self.order.len();
        let a = self.bmask[q as usize];
        let xa_gp = sets.xa & 0xFFFFFFFFu64;
        let xa_fp = sets.xa & ~0xFFFFFFFFu64;
        let nc = (a & sets.xc).count_ones() as u32;
        let ns = (a & sets.xs).count_ones() as u32;
        let nw = (a & (sets.xw | xa_gp)).count_ones() as u32;
        let mut m = a;
        let temps = self.scap.len() != np || ns + nw < self.scap[q as usize];
        let joint = if self.jcap.len() == np {
            nc + ns + nw < self.jcap[q as usize]
        } else {
            nc + ns < caps.xj
        };
        if temps && joint && ns < caps.xs {
            m |= sets.xs;
        }
        if temps && (self.jcap.len() != np || nc + ns + nw < self.jcap[q as usize]) {
            m |= sets.xw | xa_gp;
        }
        if joint && nc < caps.xc {
            m |= sets.xc;
        }
        let vc = (a & sets.vc).count_ones() as u32;
        let vs = (a & sets.vs).count_ones() as u32;
        let vu = (a & sets.vu).count_ones() as u32;
        let va_fp = (a & xa_fp).count_ones() as u32;
        let v_alloc = (a & (sets.vc | sets.vs | xa_fp) & ~sets.first).count_ones() as u32;
        let vjc = if self.vjcap.len() == np {
            self.vjcap[q as usize]
        } else {
            caps.vj - caps.vu
        };
        if vc < caps.vc && (sets.vc & sets.first) != 0 {
            m |= sets.vc & sets.first;
        }
        let vpool = (sets.vs | xa_fp).count_ones() as u32;
        let v_scratch_ok = vpool < 8 || vs + va_fp + 5 < vpool;
        if v_alloc < vjc {
            if vs < caps.vs && v_scratch_ok {
                m |= sets.vs;
            }
            if vc < caps.vc {
                m |= sets.vc;
            }
            if v_scratch_ok {
                m |= xa_fp;
            }
        }
        if vu < caps.vu {
            m |= sets.vu;
        }
        return m;
    }

    // Compute the bitmask of physical registers available for `x` across half-open sub-block span
    // `[lo, hi]` in layout block `q`. Enforces register class (`want`), call/clobber calmness,
    // scratch-capacity caps (`add_ok`), entry-arrival pin lifetimes, and (for block parameters at
    // their defining block) predecessor edge-copy non-interference.
    const fn room(
        self: &mut Self,
        b: &Body,
        w: u8,
        sets: Sets,
        x: u32,
        q: u32,
        dp: u32,
        lo: u32,
        hi: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        past: bool,
    ) u64 {
        let ni = b.insts.len() as u32;
        let n = self.end.len() as u32;
        let k = self.order[q as usize];
        let vf = (w & WANT_V) != 0;
        let (c, s, wd) = if vf {
            (sets.vc, sets.vs, 0u64)
        } else {
            (sets.xc, sets.xs, sets.xw)
        };
        let mut m = keep;
        if (w & WANT_CALLEE) != 0 && (self.after.len() == 0 || self.after[k as usize]) {
            m |= c;
        }
        if (w & WANT_SCRATCH) != 0 {
            if past || self.calm(b, q, lo, hi, false, vf) {
                m |= s;
            } else if self.clob_at.len() == self.order.len() + 1 {
                m |= s & ~self.clob_in(b, q, lo, hi, false);
            }
            let has_rare = self.rat.len() == self.order.len() + 1 && self.rat[q as usize] != self.rat[q as usize + 1] && self.rare_cost(
                b,
                q,
                lo,
                hi,
            ) != 0;
            if wd != 0 {
                if self.calm(b, q, lo, hi, true, false) || past && self.calls_alone(b, q, lo, hi) {
                    if !past && has_rare && !self.rare[k as usize] && self.clob_at.len() == self.order.len() + 1 {
                        m |= wd & ~self.clob_in(b, q, lo, hi, true);
                    } else {
                        m |= wd;
                    }
                } else if self.clob_at.len() == self.order.len() + 1 {
                    m |= wd & ~self.clob_in(b, q, lo, hi, true);
                }
            }
            let wa_gp = sets.xa & 0xFFFFFFFFu64;
            if wa_gp != 0 && !past && !vf && self.calm(b, q, lo, hi, true, false) && !has_rare {
                m |= wa_gp;
            }
            let wa_fp = sets.xa & ~0xFFFFFFFFu64;
            if wa_fp != 0 && !past && vf && self.calm(b, q, lo, hi, true, false) && self.calm(b, q, lo, hi, false, true) && !has_rare {
                m |= wa_fp;
            }
        }
        if vf && (w & WANT_UPPER) != 0 {
            m |= sets.vu;
        }
        m &= self.add_ok[q as usize] & ~self.thru[q as usize];
        if m == 0 {
            return 0;
        }
        let p0 = 2 * self.base[q as usize];
        let p1 = 2 * self.base[q as usize + 1] - 1;
        let full_blk = lo == p0 && hi == p1;
        let mut recv: u64 = 0;
        if hi >= p1 - 1 && (full_blk && (m & self.bmask[q as usize]) != 0 || (m & self.part[p1 as usize]) != 0) && self.lrd[q as usize] == st {
            let v = self.val_of(b, x);
            if v != VNONE && self.read_last(x, q) == b.blocks[k as usize].start + b.blocks[k as usize].len - 1 {
                let t = term(b, k);
                for e in 0..edge_count(t) {
                    let ed = edge_of(b, t, e);
                    let tk = b.edge_target(ed);
                    for j in 0..b.edge_nargs(ed) {
                        let y = ni + b.blocks[tk as usize].param_start + j;
                        if self.arg(b, ed, j) != v {
                            continue;
                        }
                        let s = self.held(y, self.pos[tk as usize]);
                        if s != NONE {
                            recv |= 1u64 << self.seg_r[s as usize] as u64;
                        }
                    }
                }
            }
        }
        let mut acc: u64 = 0;
        if full_blk {
            acc = self.bmask[q as usize] & ~recv;
        }
        if (m & ~acc & self.part_any[q as usize]) != 0 {
            let lim = hi.min(p1 - 1);
            for hp in lo..lim + 1 {
                acc |= self.part[hp as usize];
            }
        }
        if hi >= p1 - 1 {
            acc |= self.part[p1 as usize] & ~recv;
        }
        if q == 0 {
            let mut pm = m & ~acc & pinm & ~own;
            while pm != 0 {
                let r = pm.trailing_zeros();
                pm &= pm - 1;
                if lo <= self.arr_hi[r] {
                    acc |= 1u64 << r as u64;
                }
            }
        }
        m &= ~acc;
        if m == 0 || x < ni || x >= ni + b.params.len() as u32 || q != dp {
            return m;
        }
        // Block-parameter check: ensure chosen register is free or already carries `x`'s edge arg in every predecessor.
        let j = x - ni - b.blocks[k as usize].param_start;
        let ep = self.exit_partner(b, x);
        let es = if ep != NONE {
            self.held(ep, self.pos[self.def_blk[ep as usize] as usize])
        } else {
            NONE
        };
        let epm = if es != NONE {
            1u64 << self.seg_r[es as usize] as u64
        } else {
            0
        };
        for i in self.pat[k as usize]..self.pat[k as usize + 1] {
            let p = self.preds[i as usize];
            let pp = self.pos[p as usize];
            if pp == NONE {
                continue;
            }
            let t = term(b, p);
            let d = 2 * self.base[pp as usize + 1] - 1;
            let mut mine = epm;
            let mut others: u64 = 0;
            let mut my_val: Value = VNONE;
            let mut my_same = true;
            let ne = edge_count(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                for ja in 0..b.edge_nargs(ed) {
                    let a = self.arg(b, ed, ja);
                    if a == VNONE {
                        continue;
                    }
                    let ax = self.vix(b, a);
                    if ax >= n {
                        continue;
                    }
                    let mut r: u64 = 0;
                    let s = self.held(ax, pp);
                    if s != NONE {
                        r = 1u64 << self.seg_r[s as usize] as u64;
                    } else if pp == 0 && self.vseg[ax as usize] == NONE {
                        r = self.arrival(b, ax);
                    }
                    if b.edge_target(ed) == k && ja == j {
                        mine |= r;
                        if my_val == VNONE {
                            my_val = a;
                        } else if my_val != a {
                            my_same = false;
                        }
                    } else {
                        others |= r;
                    }
                }
            }
            if my_same && my_val != VNONE && ne > 1 {
                let mut cand_same: u64 = 0;
                let mut cand_diff: u64 = 0;
                for e in 0..ne {
                    let ed = edge_of(b, t, e);
                    let tk2 = b.edge_target(ed);
                    let pt2 = self.pos[tk2 as usize];
                    if pt2 == NONE {
                        continue;
                    }
                    let ps2 = b.blocks[tk2 as usize].param_start;
                    for ja in 0..b.edge_nargs(ed) {
                        if tk2 == k && ja == j {
                            continue;
                        }
                        let y2 = ni + ps2 + ja;
                        let s2 = self.held(y2, pt2);
                        if s2 == NONE {
                            continue;
                        }
                        let r2 = 1u64 << self.seg_r[s2 as usize] as u64;
                        if self.arg(b, ed, ja) == my_val {
                            cand_same |= r2;
                        } else {
                            cand_diff |= r2;
                        }
                    }
                }
                mine |= cand_same & ~cand_diff & ~self.thru[pp as usize] & ~others;
            }
            let mut pins: u64 = 0;
            if pp == 0 {
                let mut pm = pinm;
                while pm != 0 {
                    let r = pm.trailing_zeros();
                    pm &= pm - 1;
                    if self.arr_hi[r] >= d {
                        pins |= 1u64 << r as u64;
                    }
                }
            }
            m &= ~((self.thru[pp as usize] | self.part[d as usize] | pins) & ~mine | others & ~mine) & (self.add_ok[pp as usize] | self.edge_room(
                pp,
                d,
                sets,
            ));
            if m == 0 {
                return 0;
            }
        }
        return m;
    }

    const fn edge_room(self: &Self, pp: u32, d: u32, sets: Sets) u64 {
        if self.tcap.len() != self.order.len() {
            return 0;
        }
        let g = sets.xc | sets.xs | sets.xw | sets.xa;
        let homes = (self.bmask[pp as usize] | self.part[d as usize]) & g;
        let alone = self.part[d as usize] & ~self.bmask[pp as usize] & g;
        return if homes.count_ones() as u32 + alone.count_ones() as u32 + 2 <= self.tcap[pp as usize] {
            sets.xc | sets.xs
        } else {
            0
        };
    }

    const fn arrives(self: &Self, b: &Body, k: u32, j: u32) u8 {
        let n = self.end.len() as u32;
        for i in self.pat[k as usize]..self.pat[k as usize + 1] {
            let t = term(b, self.preds[i as usize]);
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != k || j >= b.edge_nargs(ed) || self.arg(b, ed, j) == VNONE {
                    continue;
                }
                let ax = self.vix(b, self.arg(b, ed, j));
                if ax >= n || self.vseg[ax as usize] != NONE {
                    continue;
                }
                let m = self.arrival(b, ax);
                if m != 0 && (m & m - 1) == 0 {
                    return m.trailing_zeros() as u8;
                }
            }
        }
        return REG_NONE;
    }

    const fn back_busy(self: &Self, b: &Body, x: u32, dp: u32, all: u64) u64 {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        if x < ni || x >= nv {
            return 0;
        }
        let k = self.order[dp as usize];
        if self.inner[k as usize] != k {
            return 0;
        }
        let j = x - ni - b.blocks[k as usize].param_start;
        let n = self.end.len() as u32;
        let mut busy: u64 = 0;
        let mut any_unplaced = false;
        for i in self.pat[k as usize]..self.pat[k as usize + 1] {
            let p = self.preds[i as usize];
            let pp = self.pos[p as usize];
            if pp == NONE || !self.in_loop(k, p) {
                continue;
            }
            let t = term(b, p);
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != k || j >= b.edge_nargs(ed) {
                    continue;
                }
                let av = self.arg(b, ed, j);
                if av == VNONE {
                    continue;
                }
                let ax = self.vix(b, av);
                if ax >= n || ax == x {
                    continue;
                }
                let s = self.held(ax, pp);
                if s != NONE {
                    if (all >> self.seg_r[s as usize] as u64 & 1) != 0 {
                        return 0;
                    }
                    continue;
                }
                if self.vseg[ax as usize] != NONE {
                    continue;
                }
                any_unplaced = true;
                let ad = self.def_blk[ax as usize];
                let adp = ast::pick(ad != NONE, self.pos[ad as usize], NONE);
                if adp != NONE && adp <= pp {
                    let lim = (pp + 1).min(adp + 128);
                    for q in adp..lim {
                        if q != dp && self.in_loop(k, self.order[q as usize]) {
                            busy |= self.bmask[q as usize] | ~self.add_ok[q as usize];
                        }
                    }
                }
                for u in self.su_at[ax as usize]..self.su_at[ax as usize + 1] {
                    let q = self.su[u as usize];
                    if q != dp {
                        busy |= self.thru[q as usize] | ~self.add_ok[q as usize];
                    }
                }
            }
        }
        return ast::pick(any_unplaced, busy, 0u64);
    }

    fn hint(self: &mut Self, r: u8, wgt: u64) {
        let g = wgt.min(SEG_WT).max(1) << 8;
        for i in 0..self.hq.len() {
            if (self.hq[i] & 0xFF) as u8 == r {
                self.hq[i] += g;
                return;
            }
        }
        self.hq.push(g | r as u64);
    }

    // Populate `self.hq` with `(weight << 8) | reg` coalescing preferences for `x` from entry
    // arrivals, block-parameter edge arguments, destructive two-address operands, return registers,
    // and pre-computed call-argument hints (`ch_at`/`ch_val`).
    fn hints(self: &mut Self, b: &Body, x: u32, dp: u32, st: u32, own: u64) {
        self.hq.truncate(0);
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let n = self.end.len() as u32;
        let v = self.val_of(b, x);
        if v == VNONE {
            return;
        }
        let floor: u64 = ast::pick(self.two, 0u64, 4u64);
        if own != 0 && (own & own - 1) == 0 {
            self.hint(own.trailing_zeros() as u8, FREQ_ENTRY + floor);
        }
        if x >= ni && x < nv {
            let k = self.order[dp as usize];
            let j = x - ni - b.blocks[k as usize].param_start;
            let ep = self.exit_partner(b, x);
            if ep != NONE {
                let s = self.held(ep, self.pos[self.def_blk[ep as usize] as usize]);
                if s != NONE {
                    self.hint(self.seg_r[s as usize], self.freq[k as usize] + floor);
                }
            }
            for i in self.pat[k as usize]..self.pat[k as usize + 1] {
                let p = self.preds[i as usize];
                let pp = self.pos[p as usize];
                if pp == NONE {
                    continue;
                }
                let t = term(b, p);
                for e in 0..edge_count(t) {
                    let ed = edge_of(b, t, e);
                    if b.edge_target(ed) != k || j >= b.edge_nargs(ed) || self.arg(b, ed, j) == VNONE {
                        continue;
                    }
                    let ax = self.vix(b, self.arg(b, ed, j));
                    if ax >= n {
                        continue;
                    }
                    let mut f = self.edge_freq(b, p, k).min(self.freq[k as usize]) + floor;
                    if self.greedy && self.inner[k as usize] == k && self.in_loop(k, p) {
                        f = (f * 2).min(SEG_WT);
                    }
                    let s = self.held(ax, pp);
                    if s != NONE {
                        self.hint(self.seg_r[s as usize], f);
                    } else if self.vseg[ax as usize] == NONE {
                        let m = self.arrival(b, ax);
                        if m != 0 && (m & m - 1) == 0 {
                            self.hint(m.trailing_zeros() as u8, f);
                        }
                        if ax as usize + 1 < self.ch_at.len() {
                            for ci in self.ch_at[ax as usize]..self.ch_at[ax as usize + 1] {
                                let e = self.ch_val[ci as usize];
                                let hw = (e >> 8).min(f / 2 + 1);
                                self.hint((e & 0xFF) as u8, hw);
                            }
                        }
                    }
                    let av = self.arg(b, ed, j);
                    let ne2 = edge_count(t);
                    if ne2 > 1 {
                        for e2 in 0..ne2 {
                            let ed2 = edge_of(b, t, e2);
                            let tk2 = b.edge_target(ed2);
                            let pt2 = self.pos[tk2 as usize];
                            if pt2 == NONE {
                                continue;
                            }
                            let ps2 = b.blocks[tk2 as usize].param_start;
                            for j2 in 0..b.edge_nargs(ed2) {
                                if tk2 == k && j2 == j {
                                    continue;
                                }
                                if self.arg(b, ed2, j2) == av {
                                    let s2 = self.held(ni + ps2 + j2, pt2);
                                    if s2 != NONE && (s == NONE || self.seg_r[s2 as usize] != self.seg_r[s as usize]) {
                                        self.hint(self.seg_r[s2 as usize], f);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else if x < ni {
            let ta = self.seen(b.insts[x as usize].a);
            let df = self.freq[self.order[dp as usize] as usize];
            for u in self.ua[x as usize]..self.ua[x as usize] + self.un[x as usize] {
                let uv = self.uv[u as usize];
                let ax = self.vix(b, uv);
                if ax >= n || !self.over(b, ax, x) {
                    continue;
                }
                let w = ast::pick(self.two, df + (uv == ta) as u64, 1u64);
                let s = self.held(ax, dp);
                if s != NONE {
                    self.hint(self.seg_r[s as usize], w);
                } else if self.two && self.vseg[ax as usize] == NONE {
                    let m = self.arrival(b, ax);
                    if m != 0 && (m & m - 1) == 0 {
                        self.hint(m.trailing_zeros() as u8, w);
                    } else if self.rhint.len() == n as usize && self.rhint[ax as usize] != REG_NONE {
                        self.hint(self.rhint[ax as usize], df);
                    }
                }
            }
        }
        let mut ret_f: u64 = 0;
        for u in self.su_at[x as usize]..self.su_at[x as usize + 1] {
            let q = self.su[u as usize];
            let k = self.order[q as usize];
            let l = self.sul[u as usize];
            let t = term(b, k);
            let bk = b.blocks[k as usize];
            if t.op == O_RET && t.a != VNONE && self.vix(b, t.a) == x {
                ret_f += self.freq[k as usize];
            }
            if l == bk.start + bk.len - 1 {
                for e in 0..edge_count(t) {
                    let ed = edge_of(b, t, e);
                    let tk = b.edge_target(ed);
                    for j in 0..b.edge_nargs(ed) {
                        let y = ni + b.blocks[tk as usize].param_start + j;
                        if self.arg(b, ed, j) != v || self.pos[tk as usize] == NONE {
                            continue;
                        }
                        let s = self.held(y, self.pos[tk as usize]);
                        if s != NONE {
                            let mut f = self.edge_freq(b, k, tk).min(self.freq[tk as usize]) + floor;
                            if self.greedy && self.inner[tk as usize] == tk && self.in_loop(tk, k) {
                                f = (f * 2).min(SEG_WT);
                            }
                            self.hint(self.seg_r[s as usize], f);
                        } else if self.vseg[y as usize] == NONE {
                            let c = self.arrives(b, tk, j);
                            if c != REG_NONE {
                                self.hint(c, 1);
                            }
                            if y as usize + 1 < self.ch_at.len() {
                                let ef = self.edge_freq(b, k, tk).min(self.freq[tk as usize]);
                                for ci in self.ch_at[y as usize]..self.ch_at[y as usize + 1] {
                                    let e = self.ch_val[ci as usize];
                                    let hw = (e >> 8).min(ef / 2 + 1);
                                    self.hint((e & 0xFF) as u8, hw);
                                }
                            }
                        }
                    }
                }
            } else if self.lout[q as usize] != st && self.over(b, x, l) {
                let s = self.held(l, q);
                let is_lhs = self.seen(b.insts[l as usize].a) == v;
                if s != NONE {
                    self.hint(self.seg_r[s as usize], ast::pick(self.two, self.freq[k as usize] + is_lhs as u64, 1u64));
                } else if self.two && self.vseg[l as usize] == NONE && self.rhint.len() == n as usize && self.rhint[l as usize] != REG_NONE {
                    self.hint(self.rhint[l as usize], self.freq[k as usize]);
                }
            }
        }
        if self.rhint.len() == n as usize && self.rhint[x as usize] != REG_NONE {
            let rw = if self.greedy && ret_f != 0 {
                ret_f + 1 + floor
            } else {
                self.freq[self.order[dp as usize] as usize] + 1 + floor
            };
            self.hint(self.rhint[x as usize], rw);
        }
        if x as usize + 1 < self.ch_at.len() {
            for ci in self.ch_at[x as usize]..self.ch_at[x as usize + 1] {
                let e = self.ch_val[ci as usize];
                self.hint((e & 0xFF) as u8, (e >> 8) + floor);
            }
        }
    }

    const fn pick_rr(m: u64, rr: u8) u8 {
        let hi = if rr < 63 {
            m & ~((1u64 << rr as u64 + 1) - 1u64)
        } else {
            0u64
        };
        return ast::pick(hi != 0, hi.trailing_zeros() as u8, m.trailing_zeros() as u8);
    }

    const fn pick(self: &Self, mask: u64, sets: Sets, cused: u64, pay: bool, pinm: u64) u8 {
        let mut best: u64 = 0;
        for i in 0..self.hq.len() {
            if (mask >> (self.hq[i] & 0xFF) & 1) != 0 && self.hq[i] > best {
                best = self.hq[i];
            }
        }
        if best != 0 {
            return (best & 0xFF) as u8;
        }
        let rr = ast::pick(
            (mask & (sets.xs | sets.xw | sets.xc | sets.xa & 0xFFFFFFFFu64)) != 0,
            self.rr_gp,
            self.rr_fp,
        );
        let s = mask & (sets.xs | sets.vs);
        if (s & ~pinm & ~self.avoid) != 0 {
            return Live::pick_rr(s & ~pinm & ~self.avoid, rr);
        }
        if (s & ~pinm) != 0 {
            return Live::pick_rr(s & ~pinm, rr);
        }
        let wd = mask & sets.xw;
        if (wd & ~pinm & ~self.avoid) != 0 {
            return Live::pick_rr(wd & ~pinm & ~self.avoid, rr);
        }
        if (wd & ~pinm) != 0 {
            return Live::pick_rr(wd & ~pinm, rr);
        }
        if ((s | wd) & ~self.avoid) != 0 {
            return Live::pick_rr((s | wd) & ~self.avoid, rr);
        }
        if (s | wd) != 0 {
            return Live::pick_rr(s | wd, rr);
        }
        if (mask & sets.vu) != 0 {
            return Live::pick_rr(mask & sets.vu, rr);
        }
        let c = mask & (sets.xc | sets.vc);
        if (c & cused & sets.first) != 0 {
            return (c & cused & sets.first).trailing_zeros() as u8;
        }
        if (c & cused) != 0 {
            return (c & cused).trailing_zeros() as u8;
        }
        if c == 0 || !pay {
            let wa = mask & sets.xa;
            if wa != 0 {
                return ast::pick((wa & ~pinm) != 0, (wa & ~pinm).trailing_zeros() as u8, wa.trailing_zeros() as u8);
            }
            return REG_NONE;
        }
        return ast::pick((c & sets.first) != 0, (c & sets.first).trailing_zeros() as u8, c.trailing_zeros() as u8);
    }

    const fn pick_kept(self: &Self, mask: u64, sets: Sets, kept_cs: u64, cused: u64, rare: u64, pay: bool, pinm: u64) u8 {
        let mut best: u64 = 0;
        for i in 0..self.hq.len() {
            if (mask >> (self.hq[i] & 0xFF) & 1) != 0 && self.hq[i] > best {
                best = self.hq[i];
            }
        }
        let c = mask & kept_cs;
        if best != 0 && (c >> (best & 0xFF) & 1) != 0 {
            return (best & 0xFF) as u8;
        }
        let u = c & cused;
        let k = if u != 0 {
            u
        } else {
            c
        };
        let cost = if u != 0 {
            0u64
        } else {
            self.save
        };
        let hint_w = best >> 8;
        let prefer_caller = if u != 0 {
            hint_w >= 4 * rare
        } else {
            cost + hint_w / 2 >= rare
        };
        if k == 0 || prefer_caller {
            return self.pick(mask, sets, cused, pay, pinm);
        }
        return ast::pick((k & sets.first) != 0, (k & sets.first).trailing_zeros() as u8, k.trailing_zeros() as u8);
    }

    const fn rare_cost(self: &Self, b: &Body, q: u32, lo: u32, hi: u32) u64 {
        let k = self.order[q as usize];
        let bk = b.blocks[k as usize];
        let mut n: u64 = 0;
        for j in self.rat[q as usize]..self.rat[q as usize + 1] {
            let p = self.base[q as usize] + self.rcall[j as usize] - bk.start;
            let born = (lo & 1) == 1 && lo >> 1 >= p;
            n += (!born && lo >> 1 <= p && hi >> 1 > p) as u64;
        }
        return 2 * n * self.freq[k as usize].max(1);
    }

    fn evict(
        self: &mut Self,
        b: &Body,
        want: &Vector<u8>,
        caps: Caps,
        sets: Sets,
        x: u32,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        bare: u64,
        gain: u64,
    ) u8 {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let nl = self.lblk.len();
        let mut best = REG_NONE;
        let mut best_s = NONE;
        let mut best_net = gain;
        let mut regs = ast::pick(
            (want[x as usize] & WANT_V) != 0,
            sets.vc | sets.vs | sets.vu,
            sets.xc | sets.xs | sets.xw,
        );
        while regs != 0 {
            let r = regs.trailing_zeros() as u8;
            let bit = 1u64 << r as u64;
            regs &= ~bit;
            let mut q0 = NONE;
            for i in 0..nl {
                if (self.lav[i] & bit) == 0 {
                    q0 = self.lblk[i];
                    break;
                }
            }
            if q0 == NONE || (self.thru[q0 as usize] & bit) == 0 {
                continue;
            }
            let mut s = self.rhead[r as usize];
            for _ in 0..EVICT_SCAN {
                if s == NONE || self.holds_at(s, q0) {
                    break;
                }
                s = self.rnext[s as usize];
            }
            if s == NONE || !self.holds_at(s, q0) {
                continue;
            }
            let z = self.seg_x[s as usize];
            if (want[z as usize] & (WANT_WHOLE | WANT_REMAT)) != 0 || z >= nv || z >= ni && agg_param(
                b,
                VPARAM | z - ni,
            ) {
                continue;
            }
            self.egen += 2;
            let g = self.egen;
            for u in self.su_at[z as usize]..self.su_at[z as usize + 1] {
                self.emark[self.su[u as usize] as usize] = g;
            }
            self.emark[self.pos[self.def_blk[z as usize] as usize] as usize] = g;
            self.ev.truncate(0);
            let mut ok = true;
            for i in 0..nl {
                if (self.lav[i] & bit) != 0 {
                    continue;
                }
                let q = self.lblk[i];
                if (self.thru[q as usize] & bit) == 0 || self.emark[q as usize] == g || !self.holds_at(s, q) || (self.part[2 * self.base[q as usize + 1] as usize - 1] & bit) != 0 {
                    ok = false;
                    break;
                }
                self.ev.push(q);
            }
            if !ok {
                continue;
            }
            for j in 0..self.ev.len() {
                let q = self.ev[j] as usize;
                self.thru[q] &= ~bit;
                self.bmask[q] &= ~bit;
                self.add_ok[q] = self.addable(q as u32, caps, sets);
                self.emark[q] = g + 1;
            }
            let mut cost = ast::pick(self.seg_mem[z as usize], 0u64, self.freq[self.def_blk[z as usize] as usize]);
            for j in 0..self.ev.len() {
                let q = self.ev[j];
                let i = self.lix[q as usize] as usize;
                ok = ok && (self.room(
                    b,
                    want[x as usize],
                    sets,
                    x,
                    q,
                    dp,
                    self.llo[i],
                    self.lhi[i],
                    st,
                    own,
                    pinm,
                    keep,
                    false,
                ) & bit) != 0;
                let k = self.order[q as usize];
                let t = term(b, k);
                for e in 0..edge_count(t) {
                    let tk = b.edge_target(edge_of(b, t, e));
                    let tp = self.pos[tk as usize];
                    if tp != NONE && self.emark[tp as usize] != g + 1 && self.holds_at(s, tp) {
                        ok = ok && self.late_target(b, k) != tk;
                        cost += self.freq[k as usize].min(self.freq[tk as usize]) * self.edge_load(b, k, tk);
                    }
                }
            }
            for j in 0..self.ev.len() {
                let q = self.ev[j];
                self.thru[q as usize] |= bit;
                self.bmask[q as usize] |= bit;
                self.add_ok[q as usize] = self.addable(q, caps, sets);
            }
            if ok && bare > cost && bare - cost > best_net {
                best = r;
                best_s = s;
                best_net = bare - cost;
                let k = replace(&mut self.evb, Vector::<u32>::new());
                self.evb = replace(&mut self.ev, k);
            }
        }
        if best == REG_NONE {
            return REG_NONE;
        }
        let bit = 1u64 << best as u64;
        for j in 0..self.evb.len() {
            let q = self.evb[j];
            self.thru[q as usize] &= ~bit;
            self.bmask[q as usize] &= ~bit;
            self.add_ok[q as usize] = self.addable(q, caps, sets);
            self.gpool[(self.seg_at[best_s as usize] + q - self.seg_a[best_s as usize]) as usize] = false;
        }
        self.seg_mem[self.seg_x[best_s as usize] as usize] = true;
        return best;
    }

    const fn apply_seg_direct(self: &mut Self, s: u32, bit: u64, g: u32, mark_only: bool) {
        let a = self.sp_at[s as usize];
        let z = a + self.sp_len[s as usize];
        for k in a..z {
            let q = self.sp_q[k as usize];
            if mark_only && self.emark[q as usize] != g || !self.holds_at(s, q) {
                continue;
            }
            let qi = q as usize;
            let lo = self.sp_lo[k as usize];
            let hi = self.sp_hi[k as usize];
            if lo == 2 * self.base[qi] && hi == 2 * self.base[qi + 1] - 1 {
                self.thru[qi] |= bit;
            } else {
                self.part_any[qi] |= bit;
                for hp in lo..hi + 1 {
                    self.part[hp as usize] |= bit;
                }
            }
            self.bmask[qi] |= bit;
        }
    }

    const fn apply_seg_param_preds(
        self: &mut Self,
        b: &Body,
        caps: Caps,
        sets: Sets,
        s: u32,
        bit: u64,
        g: u32,
        mark_only: bool,
    ) {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let sx = self.seg_x[s as usize];
        if sx < ni || sx >= nv {
            return;
        }
        let dk = self.def_blk[sx as usize];
        let dp = self.pos[dk as usize];
        if dp == NONE || !self.holds_at(s, dp) {
            return;
        }
        for pi in self.pat[dk as usize]..self.pat[dk as usize + 1] {
            let pp = self.pos[self.preds[pi as usize] as usize];
            if pp == NONE || mark_only && self.emark[pp as usize] != g {
                continue;
            }
            self.part[2 * self.base[pp as usize + 1] as usize - 1] |= bit;
            if (self.add_ok[pp as usize] & bit) != 0 {
                self.bmask[pp as usize] |= bit;
                self.add_ok[pp as usize] = self.addable(pp, caps, sets);
            }
        }
    }

    const fn unlink_seg(self: &mut Self, r: u8, s: u32) {
        let mut prev = NONE;
        let mut cur = self.rhead[r as usize];
        for _ in 0..EVICT_SCAN {
            if cur == NONE {
                break;
            }
            if cur == s {
                if prev == NONE {
                    self.rhead[r as usize] = self.rnext[cur as usize];
                } else {
                    self.rnext[prev as usize] = self.rnext[cur as usize];
                }
                if self.rcount[r as usize] > 0 {
                    self.rcount[r as usize] -= 1;
                }
                break;
            }
            prev = cur;
            cur = self.rnext[cur as usize];
        }
        let z = self.seg_x[s as usize] as usize;
        let mut vp = NONE;
        let mut vc = self.vseg[z];
        for _ in 0..SEG_PARTS + 2 {
            if vc == NONE {
                break;
            }
            if vc == s {
                if vp == NONE {
                    self.vseg[z] = self.vnext[vc as usize];
                } else {
                    self.vnext[vp as usize] = self.vnext[vc as usize];
                }
                break;
            }
            vp = vc;
            vc = self.vnext[vc as usize];
        }
    }

    const fn back_coalesced_wt(self: &Self, b: &Body, sz: u32, r: u8) u64 {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let n = self.end.len() as u32;
        let mut extra: u64 = 0;
        if sz >= ni && sz < nv {
            let k = self.def_blk[sz as usize];
            if self.inner[k as usize] != k {
                return 0;
            }
            let j = sz - ni - b.blocks[k as usize].param_start;
            for i in self.pat[k as usize]..self.pat[k as usize + 1] {
                let p = self.preds[i as usize];
                let pp = self.pos[p as usize];
                if pp == NONE || !self.in_loop(k, p) {
                    continue;
                }
                let t = term(b, p);
                for e in 0..edge_count(t) {
                    let ed = edge_of(b, t, e);
                    if b.edge_target(ed) != k || j >= b.edge_nargs(ed) {
                        continue;
                    }
                    let av = self.arg(b, ed, j);
                    if av == VNONE {
                        continue;
                    }
                    let ax = self.vix(b, av);
                    if ax >= n || ax == sz {
                        continue;
                    }
                    let s2 = self.held(ax, pp);
                    if s2 != NONE && self.seg_r[s2 as usize] == r {
                        extra += self.freq[p as usize].min(self.freq[k as usize]);
                    }
                }
            }
            return extra;
        }
        if sz < ni {
            let v = self.val_of(b, sz);
            for u in self.su_at[sz as usize]..self.su_at[sz as usize + 1] {
                let q = self.su[u as usize];
                let k = self.order[q as usize];
                let bk = b.blocks[k as usize];
                if self.sul[u as usize] != bk.start + bk.len - 1 {
                    continue;
                }
                let t = term(b, k);
                for e in 0..edge_count(t) {
                    let ed = edge_of(b, t, e);
                    let tk = b.edge_target(ed);
                    if self.inner[tk as usize] != tk || !self.in_loop(tk, k) || self.pos[tk as usize] == NONE {
                        continue;
                    }
                    for j in 0..b.edge_nargs(ed) {
                        if self.arg(b, ed, j) != v {
                            continue;
                        }
                        let y = ni + b.blocks[tk as usize].param_start + j;
                        let s2 = self.held(y, self.pos[tk as usize]);
                        if s2 != NONE && self.seg_r[s2 as usize] == r {
                            extra += self.freq[k as usize].min(self.freq[tk as usize]);
                        }
                    }
                }
            }
        }
        return extra;
    }

    // Greedy whole-range eviction: searches up to 2 blocking active segments on each eligible
    // register `r` whose combined weight (or density for loop-read values) loses to `x`, speculatively
    // removes them to verify `x` fits every block via `room()`, then commits the highest-net eviction
    // and requeues evicted owners (capped at 2 evictions per value to prevent ping-pong).
    fn evict_active(
        self: &mut Self,
        b: &Body,
        want: &Vector<u8>,
        caps: Caps,
        sets: Sets,
        x: u32,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        bare: u64,
        in_loop_rd: bool,
        gain: u64,
    ) u8 {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let nl = self.lblk.len();
        let w = want[x as usize];
        let vf = (w & WANT_V) != 0;
        let (c, sm, wd) = if vf {
            (sets.vc, sets.vs, 0u64)
        } else {
            (sets.xc, sets.xs, sets.xw)
        };
        let mut elig = keep;
        if (w & WANT_CALLEE) != 0 {
            elig |= c;
        }
        if (w & WANT_SCRATCH) != 0 {
            elig |= sm | wd;
        }
        if vf && (w & WANT_UPPER) != 0 {
            elig |= sets.vu;
        }
        // Phase 1: filter eligible registers by call/clobber calmness and entry-pin conflicts across `x`'s blocks.
        let has_clob = self.clob_at.len() == self.order.len() + 1;
        let mut x_span: u32 = 0;
        for i in 0..nl {
            let q = self.lblk[i];
            let lo = self.llo[i];
            let hi = self.lhi[i];
            x_span += hi - lo + 1;
            if (elig & sm) != 0 && !self.calm(b, q, lo, hi, false, vf) {
                if has_clob {
                    elig &= ~self.clob_in(b, q, lo, hi, false);
                } else {
                    elig &= ~sm;
                }
            }
            if (elig & wd) != 0 && !self.calm(b, q, lo, hi, true, false) {
                if has_clob {
                    elig &= ~self.clob_in(b, q, lo, hi, true);
                } else {
                    elig &= ~wd;
                }
            }
            if q == 0 && (elig & pinm & ~own) != 0 {
                let mut pm = elig & pinm & ~own;
                while pm != 0 {
                    let pr = pm.trailing_zeros();
                    pm &= pm - 1;
                    if lo <= self.arr_hi[pr] {
                        elig &= ~(1u64 << pr as u64);
                    }
                }
            }
            if elig == 0 {
                return REG_NONE;
            }
        }
        if x_span == 0 {
            x_span = 1;
        }
        let is_xp = x >= ni && x < nv;
        let dk = self.order[dp as usize];
        let mut x_lo = self.lblk[0];
        let mut x_hi = self.lblk[nl - 1];
        let mut pg: u32 = 0;
        if is_xp {
            self.egen += 1;
            pg = self.egen;
            for pi in self.pat[dk as usize]..self.pat[dk as usize + 1] {
                let pp = self.pos[self.preds[pi as usize] as usize];
                if pp != NONE {
                    self.emark[pp as usize] = pg;
                    x_lo = x_lo.min(pp);
                    x_hi = x_hi.max(pp);
                }
            }
        }
        // Phase 2: evaluate each candidate register by speculatively unmasking up to 2 blockers and re-checking `room()`.
        let dp_i = self.lix[dp as usize] as usize;
        let mut best = REG_NONE;
        let mut best_nb: usize = 0;
        let mut best_s0 = NONE;
        let mut best_s1 = NONE;
        let mut best_net = gain;
        let mut regs = elig;
        while regs != 0 {
            let r = regs.trailing_zeros() as u8;
            let bit = 1u64 << r as u64;
            regs &= ~bit;
            if self.rhead[r as usize] == NONE || self.rcount[r as usize] == 0 || self.rcount[r as usize] > EVICT_SCAN {
                continue;
            }
            let dp_blk = is_xp && (self.lav[dp_i] & bit) == 0;
            let mut blk_s: [u32; 2] = [NONE, NONE];
            let mut nb_blk: usize = 0;
            let mut sum_wt: u64 = 0;
            let mut sum_span: u32 = 0;
            let mut any_loop_z = false;
            let mut ok = true;
            let mut cur = self.rhead[r as usize];
            for _ in 0..EVICT_SCAN {
                if cur == NONE {
                    break;
                }
                let s = cur;
                cur = self.rnext[cur as usize];
                if self.seg_hi[s as usize] < x_lo || self.seg_lo[s as usize] > x_hi {
                    continue;
                }
                let mut blocks = false;
                let a = self.sp_at[s as usize];
                let z_end = a + self.sp_len[s as usize];
                for k in a..z_end {
                    let q = self.sp_q[k as usize];
                    if !self.holds_at(s, q) {
                        continue;
                    }
                    if (q == dp || self.lin[q as usize] == st) && (self.lav[self.lix[q as usize] as usize] & bit) == 0 || dp_blk && self.emark[q as usize] == pg {
                        blocks = true;
                        break;
                    }
                }
                let sz = self.seg_x[s as usize];
                if !blocks && sz >= ni && sz < nv {
                    let dzk = self.def_blk[sz as usize];
                    let dpz = self.pos[dzk as usize];
                    if dpz != NONE && self.holds_at(s, dpz) {
                        for pi in self.pat[dzk as usize]..self.pat[dzk as usize + 1] {
                            let pp = self.pos[self.preds[pi as usize] as usize];
                            if pp == NONE {
                                continue;
                            }
                            if (pp == dp || self.lin[pp as usize] == st) && (self.lav[self.lix[pp as usize] as usize] & bit) == 0 || dp_blk && self.emark[pp as usize] == pg {
                                blocks = true;
                                break;
                            }
                        }
                    }
                }
                if !blocks {
                    continue;
                }
                if sz == x || sz >= nv || (want[sz as usize] & WANT_WHOLE) != 0 || sz >= ni && agg_param(
                    b,
                    VPARAM | sz - ni,
                ) || self.evict_cnt[sz as usize] >= 2 {
                    ok = false;
                    break;
                }
                let single = self.vseg[sz as usize] == s && self.vnext[s as usize] == NONE;
                if !single && !self.seg_mem[sz as usize] || self.seg_past[sz as usize] && !single {
                    ok = false;
                    break;
                }
                if nb_blk >= 2 {
                    ok = false;
                    break;
                }
                blk_s[nb_blk] = s;
                nb_blk += 1;
                let mut sw = ast::pick(
                    (want[sz as usize] & WANT_REMAT) != 0,
                    self.seg_wt[s as usize] / 2,
                    self.seg_wt[s as usize],
                );
                if self.rcount[r as usize] >= 2 {
                    sw += self.back_coalesced_wt(b, sz, r);
                }
                sum_wt += sw;
                sum_span += self.seg_span[s as usize];
                any_loop_z = any_loop_z || self.seg_loop[s as usize];
                if sum_wt >= bare * 2 {
                    ok = false;
                    break;
                }
            }
            if !ok || nb_blk == 0 || cur != NONE {
                continue;
            }
            let prio_win = bare > sum_wt && !(any_loop_z && !in_loop_rd && sum_span < x_span && sum_wt as u128 * x_span > bare as u128 * sum_span * 2);
            let dens_win = in_loop_rd && bare as u128 * 2 >= sum_wt && if !any_loop_z {
                x_span < sum_span && bare as u128 * sum_span > sum_wt as u128 * x_span * 2
            } else {
                x_span * 2 <= sum_span && bare as u128 * sum_span > sum_wt as u128 * x_span * 3
            };
            if !prio_win && !dens_win {
                continue;
            }
            let net = if prio_win {
                bare - sum_wt
            } else if bare > sum_wt / 2 {
                bare - sum_wt / 2
            } else {
                bare / 2
            };
            if net <= best_net {
                continue;
            }
            self.egen += 1;
            let g = self.egen;
            self.ev.truncate(0);
            self.ev_k.truncate(0);
            let mut aff_lo = NONE;
            let mut aff_hi: u32 = 0;
            for bi in 0..nb_blk {
                let s = blk_s[bi];
                let sa = self.seg_a[s as usize];
                let a = self.sp_at[s as usize];
                let z_end = a + self.sp_len[s as usize];
                for k in a..z_end {
                    let q = self.sp_q[k as usize];
                    if !self.holds_at(s, q) {
                        continue;
                    }
                    self.ev_k.push(s);
                    self.ev_k.push(q);
                    self.gpool[(self.seg_at[s as usize] + q - sa) as usize] = false;
                    let qi = q as usize;
                    if self.emark[qi] != g {
                        self.emark[qi] = g;
                        self.ev.push(q);
                        aff_lo = aff_lo.min(q);
                        aff_hi = aff_hi.max(q);
                    }
                    let lo = self.sp_lo[k as usize];
                    let hi = self.sp_hi[k as usize];
                    if lo != 2 * self.base[qi] || hi != 2 * self.base[qi + 1] - 1 {
                        for hp in lo..hi + 1 {
                            self.part[hp as usize] &= ~bit;
                        }
                    }
                }
                let sz = self.seg_x[s as usize];
                if sz >= ni && sz < nv {
                    let dzk = self.def_blk[sz as usize];
                    for pi in self.pat[dzk as usize]..self.pat[dzk as usize + 1] {
                        let pp = self.pos[self.preds[pi as usize] as usize];
                        if pp == NONE {
                            continue;
                        }
                        self.part[2 * self.base[pp as usize + 1] as usize - 1] &= ~bit;
                        if self.emark[pp as usize] != g {
                            self.emark[pp as usize] = g;
                            self.ev.push(pp);
                            aff_lo = aff_lo.min(pp);
                            aff_hi = aff_hi.max(pp);
                        }
                    }
                }
            }
            for j in 0..self.ev.len() {
                let qi = self.ev[j] as usize;
                self.thru[qi] &= ~bit;
                self.part_any[qi] &= ~bit;
                self.bmask[qi] &= ~bit;
            }
            let mut s2 = self.rhead[r as usize];
            for _ in 0..EVICT_SCAN {
                if s2 == NONE {
                    break;
                }
                if s2 != blk_s[0] && (nb_blk < 2 || s2 != blk_s[1]) && self.seg_hi[s2 as usize] >= aff_lo && self.seg_lo[s2 as usize] <= aff_hi {
                    self.apply_seg_direct(s2, bit, g, true);
                }
                s2 = self.rnext[s2 as usize];
            }
            for j in 0..self.ev.len() {
                let q = self.ev[j];
                self.add_ok[q as usize] = self.addable(q, caps, sets);
            }
            s2 = self.rhead[r as usize];
            for _ in 0..EVICT_SCAN {
                if s2 == NONE {
                    break;
                }
                if s2 != blk_s[0] && (nb_blk < 2 || s2 != blk_s[1]) && self.seg_hi[s2 as usize] >= aff_lo && self.seg_lo[s2 as usize] <= aff_hi {
                    self.apply_seg_param_preds(b, caps, sets, s2, bit, g, true);
                }
                s2 = self.rnext[s2 as usize];
            }
            for i in 0..nl {
                let q = self.lblk[i];
                if (self.lav[i] & bit) == 0 || is_xp && q == dp || self.emark[q as usize] == g {
                    if (self.room(b, w, sets, x, q, dp, self.llo[i], self.lhi[i], st, own, pinm, keep, false) & bit) == 0 {
                        ok = false;
                        break;
                    }
                }
            }
            let mut ei: usize = 0;
            while ei + 1 < self.ev_k.len() {
                let es = self.ev_k[ei];
                let eq = self.ev_k[ei + 1];
                self.gpool[(self.seg_at[es as usize] + eq - self.seg_a[es as usize]) as usize] = true;
                ei += 2;
            }
            for bi in 0..nb_blk {
                self.apply_seg_direct(blk_s[bi], bit, g, false);
            }
            for j in 0..self.ev.len() {
                let q = self.ev[j];
                self.add_ok[q as usize] = self.addable(q, caps, sets);
            }
            for bi in 0..nb_blk {
                self.apply_seg_param_preds(b, caps, sets, blk_s[bi], bit, g, false);
            }
            if is_xp {
                self.egen += 1;
                pg = self.egen;
                for pi in self.pat[dk as usize]..self.pat[dk as usize + 1] {
                    let pp = self.pos[self.preds[pi as usize] as usize];
                    if pp != NONE {
                        self.emark[pp as usize] = pg;
                    }
                }
            }
            if ok {
                best = r;
                best_nb = nb_blk;
                best_s0 = blk_s[0];
                best_s1 = blk_s[1];
                best_net = net;
            }
        }
        // Phase 3: permanently unlink winning victim segments, rebuild occupancy masks, and requeue evicted values.
        if best == REG_NONE {
            return REG_NONE;
        }
        let bit = 1u64 << best as u64;
        let win_s: [u32; 2] = [best_s0, best_s1];
        self.egen += 1;
        let g = self.egen;
        self.ev.truncate(0);
        let mut aff_lo = NONE;
        let mut aff_hi: u32 = 0;
        for bi in 0..best_nb {
            let s = win_s[bi];
            let sz = self.seg_x[s as usize];
            let sa = self.seg_a[s as usize];
            let a = self.sp_at[s as usize];
            let z_end = a + self.sp_len[s as usize];
            for k in a..z_end {
                let q = self.sp_q[k as usize];
                if !self.holds_at(s, q) {
                    continue;
                }
                self.gpool[(self.seg_at[s as usize] + q - sa) as usize] = false;
                let qi = q as usize;
                if self.emark[qi] != g {
                    self.emark[qi] = g;
                    self.ev.push(q);
                    aff_lo = aff_lo.min(q);
                    aff_hi = aff_hi.max(q);
                }
                let lo = self.sp_lo[k as usize];
                let hi = self.sp_hi[k as usize];
                if lo != 2 * self.base[qi] || hi != 2 * self.base[qi + 1] - 1 {
                    for hp in lo..hi + 1 {
                        self.part[hp as usize] &= ~bit;
                    }
                }
            }
            if sz >= ni && sz < nv {
                let dzk = self.def_blk[sz as usize];
                for pi in self.pat[dzk as usize]..self.pat[dzk as usize + 1] {
                    let pp = self.pos[self.preds[pi as usize] as usize];
                    if pp == NONE {
                        continue;
                    }
                    self.part[2 * self.base[pp as usize + 1] as usize - 1] &= ~bit;
                    if self.emark[pp as usize] != g {
                        self.emark[pp as usize] = g;
                        self.ev.push(pp);
                        aff_lo = aff_lo.min(pp);
                        aff_hi = aff_hi.max(pp);
                    }
                }
            }
        }
        for bi in 0..best_nb {
            self.unlink_seg(best, win_s[bi]);
        }
        for j in 0..self.ev.len() {
            let qi = self.ev[j] as usize;
            self.thru[qi] &= ~bit;
            self.part_any[qi] &= ~bit;
            self.bmask[qi] &= ~bit;
        }
        let mut s2 = self.rhead[best as usize];
        for _ in 0..EVICT_SCAN {
            if s2 == NONE {
                break;
            }
            if self.seg_hi[s2 as usize] >= aff_lo && self.seg_lo[s2 as usize] <= aff_hi {
                self.apply_seg_direct(s2, bit, g, true);
            }
            s2 = self.rnext[s2 as usize];
        }
        for j in 0..self.ev.len() {
            let q = self.ev[j];
            self.add_ok[q as usize] = self.addable(q, caps, sets);
        }
        s2 = self.rhead[best as usize];
        for _ in 0..EVICT_SCAN {
            if s2 == NONE {
                break;
            }
            if self.seg_hi[s2 as usize] >= aff_lo && self.seg_lo[s2 as usize] <= aff_hi {
                self.apply_seg_param_preds(b, caps, sets, s2, bit, g, true);
            }
            s2 = self.rnext[s2 as usize];
        }
        for bi in 0..best_nb {
            let bz = self.seg_x[win_s[bi] as usize] as usize;
            if bi == 1 && bz == self.seg_x[win_s[0] as usize] as usize {
                continue;
            }
            self.evict_cnt[bz] += 1;
            if self.vseg[bz] == NONE {
                self.segd[bz] = false;
                self.seg_mem[bz] = false;
                self.seg_past[bz] = false;
                self.requeue.push(bz as u32);
            }
        }
        return best;
    }

    // Loop-region eviction: punches a hole in one outer-defined segment `s` across a hot inner loop
    // `h` (forcing `s`'s owner to spill around `h`) when `x`'s in-loop load savings outweigh the
    // entry/exit reload costs of `x` and `s`. Selects `best` register and sets `self.lbest` to `h`.
    fn evict_loop(
        self: &mut Self,
        b: &Body,
        want: &Vector<u8>,
        caps: Caps,
        sets: Sets,
        x: u32,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        gain: u64,
    ) u8 {
        self.ensure_pred_ec(b);
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let nl = self.lblk.len();
        let dk = self.order[dp as usize];
        let lcap: usize = if self.greedy {
            8
        } else {
            4
        };
        // Phase 1: rank up to 8 candidate warm loops reading `x` (defined outside each loop) by in-loop load weight.
        let mut lhdrs: [u32; 8] = [NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE];
        let mut lwgts: [u64; 8] = [0, 0, 0, 0, 0, 0, 0, 0];
        let mut ncand: usize = 0;
        for i in 0..nl {
            if self.lnow[i] == 0 {
                continue;
            }
            let k = self.order[self.lblk[i] as usize];
            let mut h = self.inner[k as usize];
            while h != NONE {
                if !self.rare[h as usize] && !self.in_loop(h, dk) {
                    let mut at = ncand;
                    let nlim = ncand.min(8);
                    for j in 0..nlim {
                        if lhdrs[j] == h {
                            at = j;
                            break;
                        }
                    }
                    if at < nlim {
                        lwgts[at] += self.lnow[i];
                    } else if ncand < lcap {
                        lhdrs[ncand] = h;
                        lwgts[ncand] = self.lnow[i];
                        ncand += 1;
                    } else if self.greedy {
                        let mut min_j: usize = 0;
                        let mut min_w = lwgts[0];
                        for j in 1..8usize {
                            if lwgts[j] < min_w {
                                min_w = lwgts[j];
                                min_j = j;
                            }
                        }
                        if self.lnow[i] > min_w {
                            lhdrs[min_j] = h;
                            lwgts[min_j] = self.lnow[i];
                        }
                    }
                }
                h = self.parent[h as usize];
            }
        }
        if ncand == 0 {
            return REG_NONE;
        }
        ncand = ncand.min(8);
        let mut best = REG_NONE;
        let mut best_s = NONE;
        let mut best_h = NONE;
        let mut best_net = gain;
        let mut best_zread: u64 = 0;
        let np = self.order.len();
        let has_calls = self.cfirst.len() == np;
        let reg_all = ast::pick(
            (want[x as usize] & WANT_V) != 0,
            sets.vc | sets.vs | sets.vu,
            sets.xc | sets.xs | sets.xw,
        );
        // Phase 2: for each loop/register pair, cost-model punching a hole in the occupying outer segment `s`.
        for ci in 0..ncand {
            let h = lhdrs[ci];
            let lgain = lwgts[ci];
            if lgain <= best_net {
                continue;
            }
            let mut overlap = false;
            if self.segd[x as usize] {
                for i in 0..nl {
                    let q = self.lblk[i];
                    if self.in_loop(h, self.order[q as usize]) && self.seg_of(x, q) != NONE {
                        overlap = true;
                        break;
                    }
                }
            }
            if overlap {
                continue;
            }
            let mut xcost: u64 = 0;
            let mut lok = true;
            for i in 0..nl {
                let q = self.lblk[i];
                let k = self.order[q as usize];
                if !self.in_loop(h, k) {
                    continue;
                }
                for j in self.pat[k as usize]..self.pat[k as usize + 1] {
                    let p = self.preds[j as usize];
                    let pp = self.pos[p as usize];
                    if pp == NONE || (pp == dp || self.lin[pp as usize] == st) && self.in_loop(h, p) {
                        continue;
                    }
                    let c = self.pred_ec[j as usize];
                    if c == u64::MAX {
                        lok = false;
                        break;
                    }
                    xcost += c;
                }
                if !lok {
                    break;
                }
            }
            if !lok || lgain <= xcost + best_net {
                continue;
            }
            let mut regs = reg_all;
            while regs != 0 {
                let r = regs.trailing_zeros() as u8;
                let bit = 1u64 << r as u64;
                regs &= ~bit;
                let mut q0 = NONE;
                for i in 0..nl {
                    let q = self.lblk[i];
                    if self.in_loop(h, self.order[q as usize]) && (self.lav[i] & bit) == 0 {
                        q0 = q;
                        break;
                    }
                }
                if q0 == NONE || (self.thru[q0 as usize] & bit) == 0 {
                    continue;
                }
                let mut s = self.rhead[r as usize];
                for _ in 0..EVICT_SCAN {
                    if s == NONE || self.holds_at(s, q0) {
                        break;
                    }
                    s = self.rnext[s as usize];
                }
                if s == NONE || !self.holds_at(s, q0) {
                    continue;
                }
                let z = self.seg_x[s as usize];
                let dz = self.def_blk[z as usize];
                if (want[z as usize] & (WANT_WHOLE | WANT_REMAT)) != 0 || z >= nv || z >= ni && agg_param(
                    b,
                    VPARAM | z - ni,
                ) || self.seg_past[z as usize] || self.greedy && self.in_loop(h, dz) {
                    continue;
                }
                self.egen += 2;
                let g = self.egen;
                for u in self.su_at[z as usize]..self.su_at[z as usize + 1] {
                    self.emark[self.su[u as usize] as usize] = g;
                }
                let dz_pos = self.pos[dz as usize];
                self.emark[dz_pos as usize] = g;
                self.ev.truncate(0);
                let mut ok = true;
                let mut zread_cost: u64 = 0;
                for i in 0..nl {
                    let q = self.lblk[i];
                    if !self.in_loop(h, self.order[q as usize]) || (self.lav[i] & bit) != 0 {
                        continue;
                    }
                    if (self.thru[q as usize] & bit) == 0 || !self.holds_at(s, q) || (self.part[2 * self.base[q as usize + 1] as usize - 1] & bit) != 0 || q == dz_pos {
                        ok = false;
                        break;
                    }
                    if self.emark[q as usize] == g {
                        if !self.greedy {
                            ok = false;
                            break;
                        }
                        let fk = self.freq[self.order[q as usize] as usize];
                        let in_call = has_calls && self.cfirst[q as usize] != NONE;
                        zread_cost += ast::pick(in_call, 2 * fk, fk);
                        if xcost + zread_cost + best_net >= lgain {
                            ok = false;
                            break;
                        }
                    }
                    self.ev.push(q);
                }
                if ok && self.segd[x as usize] {
                    for i in 0..nl {
                        let q = self.lblk[i];
                        if !self.in_loop(h, self.order[q as usize]) || (self.lav[i] & bit) == 0 {
                            continue;
                        }
                        if (self.room(
                            b,
                            want[x as usize],
                            sets,
                            x,
                            q,
                            dp,
                            self.llo[i],
                            self.lhi[i],
                            st,
                            own,
                            pinm,
                            keep,
                            false,
                        ) & bit) == 0 {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                for j in 0..self.ev.len() {
                    let q = self.ev[j] as usize;
                    self.thru[q] &= ~bit;
                    self.bmask[q] &= ~bit;
                    self.add_ok[q] = self.addable(q as u32, caps, sets);
                    self.emark[q] = g + 1;
                }
                let mut zcost = zread_cost + if self.seg_mem[z as usize] {
                    0u64
                } else if self.parent[h as usize] != NONE {
                    let ph = self.parent[h as usize];
                    let cap = if !self.in_loop(ph, dz) {
                        self.freq[h as usize] / (FREQ_LOOP * FREQ_LOOP)
                    } else {
                        self.freq[h as usize] / FREQ_LOOP
                    };
                    self.freq[dz as usize].min(cap)
                } else {
                    self.freq[dz as usize]
                };
                for j in 0..self.ev.len() {
                    let q = self.ev[j];
                    let i = self.lix[q as usize] as usize;
                    ok = ok && (self.room(
                        b,
                        want[x as usize],
                        sets,
                        x,
                        q,
                        dp,
                        self.llo[i],
                        self.lhi[i],
                        st,
                        own,
                        pinm,
                        keep,
                        false,
                    ) & bit) != 0;
                    let k = self.order[q as usize];
                    let t = term(b, k);
                    for e in 0..edge_count(t) {
                        let tk = b.edge_target(edge_of(b, t, e));
                        let tp = self.pos[tk as usize];
                        if tp != NONE && self.emark[tp as usize] != g + 1 && self.holds_at(s, tp) {
                            ok = ok && self.late_target(b, k) != tk;
                            zcost += self.edge_freq(b, k, tk) * self.edge_load(b, k, tk);
                        }
                    }
                }
                for j in 0..self.ev.len() {
                    let q = self.ev[j];
                    self.thru[q as usize] |= bit;
                    self.bmask[q as usize] |= bit;
                    self.add_ok[q as usize] = self.addable(q, caps, sets);
                }
                let total_cost = xcost + zcost;
                if ok && lgain > total_cost && lgain - total_cost > best_net {
                    best = r;
                    best_s = s;
                    best_h = h;
                    best_net = lgain - total_cost;
                    best_zread = zread_cost;
                    let k = replace(&mut self.evb, Vector::<u32>::new());
                    self.evb = replace(&mut self.ev, k);
                }
            }
        }
        // Phase 3: commit the winning hole in `best_s`, mark its owner `seg_mem`, and select `best_h` blocks in `lbest`.
        if best == REG_NONE {
            return REG_NONE;
        }
        if best_zread != 0 && self.greedy {
            let old_w = self.seg_wt[best_s as usize];
            self.seg_wt[best_s as usize] = old_w - old_w.min(best_zread);
        }
        let bit = 1u64 << best as u64;
        for j in 0..self.evb.len() {
            let q = self.evb[j];
            self.thru[q as usize] &= ~bit;
            self.bmask[q as usize] &= ~bit;
            self.add_ok[q as usize] = self.addable(q, caps, sets);
            self.gpool[(self.seg_at[best_s as usize] + q - self.seg_a[best_s as usize]) as usize] = false;
        }
        self.seg_mem[self.seg_x[best_s as usize] as usize] = true;
        fill(&mut self.lbest, nl, false);
        for i in 0..nl {
            self.lbest[i] = self.in_loop(best_h, self.order[self.lblk[i] as usize]);
        }
        return best;
    }

    fn ensure_pred_ec(self: &mut Self, b: &Body) {
        if self.pred_ec_ok {
            return;
        }
        self.pred_ec_ok = true;
        let npr = self.preds.len();
        self.pred_ec.truncate(0);
        self.pred_ec.reserve(npr);
        for k in 0..b.blocks.len() as u32 {
            for j in self.pat[k as usize]..self.pat[k as usize + 1] {
                let p = self.preds[j as usize];
                let c = if self.pos[p as usize] == NONE {
                    0u64
                } else if self.late_target(b, p) == k {
                    u64::MAX
                } else {
                    self.edge_freq(b, p, k) * self.edge_load(b, p, k)
                };
                self.pred_ec.push(c);
            }
        }
    }

    pub(package) const fn holds_at(self: &Self, s: u32, q: u32) bool {
        return self.seg_a[s as usize] <= q && q <= self.seg_b[s as usize] && self.gpool[(self.seg_at[s as usize] + q - self.seg_a[s as usize]) as usize];
    }

    fn pick_span(self: &mut Self, b: &Body, dp: u32, st: u32, any: u64, sets: Sets, cused: u64, pinm: u64) (u8, u64) {
        let nl = self.lblk.len();
        let cs = sets.xc | sets.vc;
        let mut gain: u64 = 0;
        let mut br = REG_NONE;
        let mut left = any;
        fill(&mut self.rsig, 64, 0);
        fill(&mut self.rtop, 64, 0);
        for i in 0..nl {
            let mut m = self.lav[i];
            while m != 0 {
                let r = m.trailing_zeros();
                m &= m - 1;
                self.rsig[r] = (self.rsig[r] ^ i as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15);
                self.rtop[r] += self.lnow[i];
            }
        }
        self.rdone.truncate(0);
        let mut prepared = false;
        while left != 0 {
            let r = self.pick(left, sets, cused, true, pinm);
            let bit = 1u64 << r as u64;
            left &= ~bit;
            let fresh = (bit & cs & ~cused) != 0;
            let cap = if fresh {
                gain.saturating_add(self.save)
            } else {
                gain
            };
            if self.rtop[r as usize] <= cap {
                continue;
            }
            let key = self.rsig[r as usize] ^ fresh as u64;
            let mut tried = false;
            for j in 0..self.rdone.len() {
                tried = tried || self.rdone[j] == key;
            }
            if tried {
                continue;
            }
            self.rdone.push(key);
            if !prepared {
                self.prepare_spans(b, dp, st, nl);
                prepared = true;
            }
            let g = self.spans(b, dp, st, r, fresh, gain);
            if g > gain {
                gain = g;
                br = r;
                let k = replace(&mut self.lkeep, Vector::<bool>::new());
                self.lkeep = replace(&mut self.lbest, k);
            }
        }
        return (br, gain);
    }

    fn more_parts(
        self: &mut Self,
        b: &Body,
        want: &Vector<u8>,
        caps: Caps,
        sets: Sets,
        x: usize,
        dp: u32,
        st: u32,
        own: u64,
        pinm: u64,
        keep: u64,
        in_loop_rd: bool,
        cused: &mut u64,
    ) {
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        let nl = self.lblk.len();
        let w = want[x];
        for _ in 1..SEG_PARTS {
            let mut dp_cov = false;
            for i in 0..nl {
                if self.lbest[i] {
                    self.lav[i] = 0;
                    self.lnow[i] = 0;
                    if self.lblk[i] == dp {
                        dp_cov = true;
                    }
                }
            }
            let mut rem_any: u64 = 0;
            let mut rem_load: u64 = 0;
            let mut rem_loop = false;
            for i in 0..nl {
                let lw = self.lnow[i];
                if self.lav[i] != 0 {
                    if x >= ni && x < nv && dp_cov {
                        let q = self.lblk[i];
                        self.lav[i] &= self.room(
                            b,
                            w,
                            sets,
                            x as u32,
                            q,
                            dp,
                            self.llo[i],
                            self.lhi[i],
                            st,
                            own,
                            pinm,
                            keep,
                            false,
                        );
                    }
                    if self.lav[i] != 0 {
                        rem_any |= self.lav[i];
                        rem_load += lw;
                    }
                }
                if lw != 0 && in_loop_rd && !rem_loop {
                    let k = self.order[self.lblk[i] as usize];
                    rem_loop = self.inner[k as usize] != NONE && !self.rare[k as usize];
                }
            }
            let cs = sets.xc | sets.vc;
            let try_span = if self.greedy {
                rem_any != 0 && (rem_load >= FREQ_ENTRY / 4 || (rem_any & ~cs) != 0 && rem_load > 0)
            } else {
                rem_any != 0 && (in_loop_rd && rem_load > FREQ_ENTRY || !in_loop_rd && rem_load >= 2 * FREQ_ENTRY)
            };
            if !try_span && !rem_loop {
                break;
            }
            let mut added = false;
            if try_span {
                let (br2, _) = self.pick_span(b, dp, st, rem_any, sets, *cused, pinm);
                if br2 != REG_NONE {
                    *cused |= sets.saved(br2);
                    self.seg_put(b, caps, sets, x, dp, br2);
                    added = true;
                }
            }
            if !added && self.after.len() == 0 && rem_loop {
                let lr = self.evict_loop(b, want, caps, sets, x as u32, dp, st, own, pinm, keep, 0);
                if lr != REG_NONE {
                    *cused |= sets.saved(lr);
                    self.seg_put(b, caps, sets, x, dp, lr);
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
    }

    fn prepare_spans(self: &mut Self, b: &Body, dp: u32, st: u32, nl: usize) {
        self.ensure_pred_ec(b);
        self.sp_sat.truncate(0);
        self.sp_sat.reserve(nl + 1);
        self.sp_succs.truncate(0);
        self.sp_pat.truncate(0);
        self.sp_pat.reserve(nl + 1);
        self.sp_preds.truncate(0);
        self.sp_pec.truncate(0);
        if self.sp_ext_ec.len() < nl {
            self.sp_ext_ec.resize_default(nl);
            self.sp_ext_bad.resize_default(nl);
            self.sp_late.resize_default(nl);
            self.sp_no_loop.resize_default(nl);
        }
        for i in 0..nl {
            self.sp_sat.push(self.sp_succs.len() as u32);
            let q = self.lblk[i];
            let k = self.order[q as usize];
            self.sp_no_loop[i] = self.inner[k as usize] == NONE;
            let t = term(b, k);
            for e in 0..edge_count(t) {
                let sp = self.pos[b.edge_target(edge_of(b, t, e)) as usize];
                if sp != NONE && sp != dp && self.lin[sp as usize] == st {
                    let si = self.lix[sp as usize];
                    if si != i as u32 {
                        self.sp_succs.push(si);
                    }
                }
            }
            self.sp_pat.push(self.sp_preds.len() as u32);
            let mut eec: u64 = 0;
            let mut ebad = false;
            if q != dp {
                for j in self.pat[k as usize]..self.pat[k as usize + 1] {
                    let p = self.preds[j as usize];
                    let pp = self.pos[p as usize];
                    if pp == NONE {
                        continue;
                    }
                    let c = self.pred_ec[j as usize];
                    if pp == dp || self.lin[pp as usize] == st {
                        self.sp_preds.push(self.lix[pp as usize]);
                        self.sp_pec.push(c);
                    } else if c == u64::MAX {
                        ebad = true;
                    } else {
                        eec += c;
                    }
                }
            }
            self.sp_ext_ec[i] = eec;
            self.sp_ext_bad[i] = ebad;
            let mut late_ix = NONE;
            if self.greedy {
                let lt = self.late_target(b, k);
                if lt != NONE {
                    let lp = self.pos[lt as usize];
                    if lp != NONE && (lp == dp || self.lin[lp as usize] == st) {
                        late_ix = self.lix[lp as usize];
                    }
                }
            }
            self.sp_late[i] = late_ix;
        }
        self.sp_sat.push(self.sp_succs.len() as u32);
        self.sp_pat.push(self.sp_preds.len() as u32);
    }

    fn spans_run(self: &mut Self, nl: usize, use_ec: bool) u64 {
        let na = self.sp_act.len();
        if na == 0 {
            return 0;
        }
        if self.lcomp.len() < nl {
            self.lcomp.resize_default(nl);
            self.lgain.resize_default(nl);
            self.lcost.resize_default(nl);
            self.lbad.resize_default(nl);
        }
        let act = self.sp_act[0..na];
        let lcomp = self.lcomp.index_range_mut(0..nl);
        let lgain = self.lgain.index_range_mut(0..nl);
        let lcost = self.lcost.index_range_mut(0..nl);
        let lbad = self.lbad.index_range_mut(0..nl);
        let sp_ok = self.sp_ok[0..nl];
        let sp_sat = self.sp_sat.as_slice();
        let sp_succs = self.sp_succs.as_slice();
        let lnow = self.lnow[0..nl];
        for k in 0..na {
            let i = act[k] as usize;
            if unlikely(i >= nl) {
                continue;
            }
            lcomp[i] = i as u32;
            lgain[i] = 0;
            lcost[i] = 0;
            lbad[i] = false;
        }
        for k in 0..na {
            let i = act[k] as usize;
            if unlikely(i >= nl) {
                continue;
            }
            let s0 = sp_sat[i] as usize;
            let s1 = sp_sat[i + 1] as usize;
            if s0 >= s1 {
                continue;
            }
            let mut ra = i as u32;
            while lcomp[ra as usize] != ra {
                let up = lcomp[ra as usize];
                let up2 = lcomp[up as usize];
                lcomp[ra as usize] = up2;
                ra = up2;
            }
            for e in s0..s1 {
                let j = sp_succs[e];
                if !sp_ok[j as usize] {
                    continue;
                }
                let mut rb = j;
                while lcomp[rb as usize] != rb {
                    let up = lcomp[rb as usize];
                    let up2 = lcomp[up as usize];
                    lcomp[rb as usize] = up2;
                    rb = up2;
                }
                if ra != rb {
                    lcomp[ra as usize] = rb;
                    ra = rb;
                }
            }
        }
        if use_ec {
            let sp_ec = self.sp_ec[0..nl];
            for k in 0..na {
                let i = act[k] as usize;
                if unlikely(i >= nl) {
                    continue;
                }
                let mut r = i as u32;
                while lcomp[r as usize] != r {
                    let up = lcomp[r as usize];
                    let up2 = lcomp[up as usize];
                    lcomp[r as usize] = up2;
                    r = up2;
                }
                let g = r as usize;
                lcomp[i] = r;
                lgain[g] += lnow[i];
                lcost[g] += sp_ec[i];
            }
        } else {
            let sp_ext_bad = self.sp_ext_bad[0..nl];
            let sp_ext_ec = self.sp_ext_ec[0..nl];
            let sp_pat = self.sp_pat.as_slice();
            let sp_preds = self.sp_preds.as_slice();
            let sp_pec = self.sp_pec.as_slice();
            for k in 0..na {
                let i = act[k] as usize;
                if unlikely(i >= nl) {
                    continue;
                }
                let mut r = i as u32;
                while lcomp[r as usize] != r {
                    let up = lcomp[r as usize];
                    let up2 = lcomp[up as usize];
                    lcomp[r as usize] = up2;
                    r = up2;
                }
                let g = r as usize;
                lcomp[i] = r;
                lgain[g] += lnow[i];
                if sp_ext_bad[i] {
                    lbad[g] = true;
                } else {
                    lcost[g] += sp_ext_ec[i];
                }
                let p0 = sp_pat[i] as usize;
                let p1 = sp_pat[i + 1] as usize;
                for j in p0..p1 {
                    if sp_ok[sp_preds[j] as usize] {
                        continue;
                    }
                    let c = sp_pec[j];
                    if c == u64::MAX {
                        lbad[g] = true;
                    } else {
                        lcost[g] += c;
                    }
                }
            }
        }
        let mut total: u64 = 0;
        for k in 0..na {
            let i = act[k] as usize;
            if unlikely(i >= nl) {
                continue;
            }
            if lcomp[i] == i as u32 && !lbad[i] && lgain[i] > lcost[i] {
                total += lgain[i] - lcost[i];
            }
        }
        return total;
    }

    fn fill_keep(self: &mut Self, nl: usize, second: bool) {
        let na = self.sp_act.len();
        if second {
            fill(&mut self.sp_keep2, nl, false);
            for k in 0..na {
                let i = self.sp_act[k] as usize;
                let g = self.lcomp[i] as usize;
                if !self.lbad[g] && self.lgain[g] > self.lcost[g] {
                    self.sp_keep2[i] = true;
                }
            }
        } else {
            fill(&mut self.lkeep, nl, false);
            for k in 0..na {
                let i = self.sp_act[k] as usize;
                let g = self.lcomp[i] as usize;
                if !self.lbad[g] && self.lgain[g] > self.lcost[g] {
                    self.lkeep[i] = true;
                }
            }
        }
    }

    // Compute the best profitable partial-register block subset (`self.lkeep`) on physical register
    // `r` for the current candidate value. Drops blocks with forbidden late-edge reloads (`u64::MAX`),
    // scores connected components via `spans_run`, optionally prunes non-loop blocks whose entry
    // reload cost exceeds local savings, and returns net gain above `min_gain` (0 if unprofitable).
    fn spans(self: &mut Self, _b: &Body, _dp: u32, _st: u32, r: u8, fresh: bool, min_gain: u64) u64 {
        let nl = self.lblk.len();
        let bit = 1u64 << r as u64;
        let cap = if fresh {
            min_gain.saturating_add(self.save)
        } else {
            min_gain
        };
        if self.sp_ok.len() < nl {
            self.sp_ok.resize_default(nl);
        }
        self.sp_act.resize_default(nl);
        let mut na: usize = 0;
        let mut sum_now: u64 = 0;
        for i in 0..nl {
            let ok = (self.lav[i] & bit) != 0;
            self.sp_ok[i] = ok;
            self.sp_act[na] = i as u32;
            na += ok as usize;
            sum_now += ast::pick(ok, self.lnow[i], 0u64);
        }
        self.sp_act.truncate(na);
        if na == 0 || sum_now <= cap {
            return 0;
        }
        if !self.greedy {
            let total = self.spans_run(nl, false);
            if total <= cap {
                return 0;
            }
            self.fill_keep(nl, false);
            return if fresh {
                total - self.save
            } else {
                total
            };
        }
        if self.sp_ec.len() < nl {
            self.sp_ec.resize_default(nl);
            self.sp_bad.resize_default(nl);
        }
        let mut any_bad = false;
        for k in 0..na {
            let i = self.sp_act[k] as usize;
            let mut ec = self.sp_ext_ec[i];
            let mut bad = self.sp_ext_bad[i];
            let p0 = self.sp_pat[i];
            let p1 = self.sp_pat[i + 1];
            for j in p0..p1 {
                if self.sp_ok[self.sp_preds[j as usize] as usize] {
                    continue;
                }
                let c = self.sp_pec[j as usize];
                if c == u64::MAX {
                    bad = true;
                } else {
                    ec += c;
                }
            }
            self.sp_ec[i] = ec;
            self.sp_bad[i] = bad;
            if bad {
                any_bad = true;
            }
        }
        if any_bad {
            for _ in 0..4u32 {
                let mut changed = false;
                for k in 0..na {
                    let i = self.sp_act[k] as usize;
                    if self.sp_ok[i] && self.sp_bad[i] {
                        self.sp_ok[i] = false;
                        changed = true;
                        let li = self.sp_late[i];
                        if li != NONE && self.sp_ok[li as usize] && !self.sp_bad[li as usize] {
                            self.sp_bad[li as usize] = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            let mut nb: usize = 0;
            for k in 0..na {
                let i = self.sp_act[k];
                let ok = self.sp_ok[i as usize];
                self.sp_act[nb] = i;
                nb += ok as usize;
            }
            na = nb;
            self.sp_act.truncate(na);
        }
        let total = self.spans_run(nl, !any_bad);
        let mut any_prune = false;
        for k in 0..na {
            let i = self.sp_act[k] as usize;
            if self.sp_ec[i] <= self.lnow[i] || !self.sp_no_loop[i] {
                continue;
            }
            let g = self.lcomp[i] as usize;
            if self.lbad[g] || self.lgain[g] <= self.lcost[g] || self.lcost[g] != 0 {
                any_prune = true;
                break;
            }
        }
        if !any_prune {
            if total <= cap {
                return 0;
            }
            self.fill_keep(nl, false);
            return if fresh {
                total - self.save
            } else {
                total
            };
        }
        let saved_first = total > cap;
        if saved_first {
            self.fill_keep(nl, true);
        }
        let mut nb: usize = 0;
        for k in 0..na {
            let i = self.sp_act[k] as usize;
            let keep = !(self.sp_ec[i] > self.lnow[i] && self.sp_no_loop[i]);
            self.sp_ok[i] = keep;
            self.sp_act[nb] = i as u32;
            nb += keep as usize;
        }
        self.sp_act.truncate(nb);
        let total2 = self.spans_run(nl, false);
        if total2 > total && total2 > cap {
            self.fill_keep(nl, false);
            return if fresh {
                total2 - self.save
            } else {
                total2
            };
        }
        if saved_first {
            let prev = replace(&mut self.sp_keep2, Vector::<bool>::new());
            self.lkeep = prev;
            return if fresh {
                total - self.save
            } else {
                total
            };
        }
        return 0;
    }

    const fn edge_load(self: &Self, b: &Body, p: u32, k: u32) u64 {
        if edge_count(term(b, p)) <= 1 || self.pos[k as usize] == self.pos[p as usize] + 1 {
            return 1;
        }
        let hp = self.inner[p as usize];
        let hk = self.inner[k as usize];
        if hk != NONE && !self.in_loop(hk, p) || hp != NONE && !self.in_loop(hp, k) {
            return 2;
        }
        return EDGE_BLOCK;
    }

    fn seg_put(self: &mut Self, b: &Body, caps: Caps, sets: Sets, x: usize, dp: u32, r: u8) {
        let ni = b.insts.len();
        let nl = self.lblk.len();
        let bit = 1u64 << r as u64;
        if ((sets.xs | sets.xw) & bit) != 0 {
            self.rr_gp = r;
        } else if ((sets.vs | sets.vu) & bit) != 0 {
            self.rr_fp = r;
        }
        let mut a = NONE;
        let mut bb: u32 = 0;
        let track_seg = self.greedy && self.after.len() == 0;
        let sp0 = self.sp_q.len() as u32;
        let mut sw: u64 = 0;
        let mut sspan: u32 = 0;
        let mut all_kept = true;
        let mut has_loop = false;
        self.sgen += 1;
        let st = self.sgen;
        for i in 0..nl {
            if !self.lbest[i] {
                all_kept = false;
                continue;
            }
            let q = self.lblk[i];
            self.lsel[q as usize] = st;
            if a == NONE {
                a = q;
            }
            bb = q;
            let lo = self.llo[i];
            let hi = self.lhi[i];
            if lo == 2 * self.base[q as usize] && hi == 2 * self.base[q as usize + 1] - 1 {
                self.thru[q as usize] |= bit;
            } else {
                self.part_any[q as usize] |= bit;
                for hp in lo..hi + 1 {
                    self.part[hp as usize] |= bit;
                }
            }
            self.bmask[q as usize] |= bit;
            self.add_ok[q as usize] = self.addable(q, caps, sets);
            if track_seg {
                self.sp_q.push(q);
                self.sp_lo.push(lo);
                self.sp_hi.push(hi);
                sw += self.lnow[i];
                sspan += hi - lo + 1;
                let bk = self.order[q as usize];
                if self.lnow[i] != 0 && self.inner[bk as usize] != NONE && !self.rare[bk as usize] {
                    has_loop = true;
                }
            }
        }
        if a == NONE {
            if track_seg {
                self.sp_q.truncate(sp0 as usize);
                self.sp_lo.truncate(sp0 as usize);
                self.sp_hi.truncate(sp0 as usize);
            }
            return;
        }
        self.vnext.push(self.vseg[x]);
        self.vseg[x] = self.seg_x.len() as u32;
        self.rnext.push(self.rhead[r as usize]);
        self.rhead[r as usize] = self.seg_x.len() as u32;
        self.seg_x.push(x as u32);
        self.seg_a.push(a);
        self.seg_b.push(bb);
        self.seg_r.push(r);
        self.seg_at.push(self.gpool.len() as u32);
        for q in a..bb + 1 {
            self.gpool.push(self.lsel[q as usize] == st);
        }
        self.segd[x] = true;
        let mut lo_t = a;
        let mut hi_t = bb;
        if x >= ni && x < ni + b.params.len() && self.lsel[dp as usize] == st {
            let k = self.order[dp as usize];
            for i in self.pat[k as usize]..self.pat[k as usize + 1] {
                let pp = self.pos[self.preds[i as usize] as usize];
                if pp != NONE {
                    lo_t = lo_t.min(pp);
                    hi_t = hi_t.max(pp);
                    self.part[2 * self.base[pp as usize + 1] as usize - 1] |= bit;
                    if (self.add_ok[pp as usize] & bit) != 0 {
                        self.bmask[pp as usize] |= bit;
                        self.add_ok[pp as usize] = self.addable(pp, caps, sets);
                    }
                }
            }
        }
        if track_seg {
            if all_kept {
                let bare = self.wt[x] + ast::pick(x >= ni, self.freq[self.def_blk[x] as usize], 0u64);
                sw = sw.max(bare);
            } else if self.lsel[dp as usize] == st {
                sw += self.freq[self.order[dp as usize] as usize];
            }
            self.seg_wt.push(sw);
            self.seg_span.push(sspan.max(1));
            self.seg_loop.push(has_loop);
            self.seg_lo.push(lo_t);
            self.seg_hi.push(hi_t);
            self.sp_at.push(sp0);
            self.sp_len.push(self.sp_q.len() as u32 - sp0);
            self.rcount[r as usize] += 1;
        }
    }
}

fn heap_push(h: &mut Vector<u64>, v: u64) {
    let mut i = h.len();
    h.push(v);
    while i > 0 {
        let p = (i - 1) / 2;
        if h[p] >= h[i] {
            break;
        }
        let tmp = h[p];
        h[p] = h[i];
        h[i] = tmp;
        i = p;
    }
}

fn heap_pop(h: &mut Vector<u64>) u64 {
    let top = h[0];
    let last = h.pop().unwrap();
    let n = h.len();
    if n == 0 {
        return top;
    }
    h[0] = last;
    let mut i: usize = 0;
    while 2 * i + 1 < n {
        let l = 2 * i + 1;
        let r = l + 1;
        let best = if r < n && h[r] > h[l] {
            r
        } else {
            l
        };
        if h[i] >= h[best] {
            break;
        }
        let tmp = h[i];
        h[i] = h[best];
        h[best] = tmp;
        i = best;
    }
    return top;
}

pub(package) const fn vcmp_second(x: Inst, ty: u8, first: bool) bool {
    let c = x.aux;
    if is_float(lane_type(ty)) {
        let order = c == C_OLT || c == C_OGT || c == C_OLE || c == C_OGE;
        return !order || first == (c == C_OGT || c == C_OGE);
    }
    if c == C_EQ || c == C_NE {
        return true;
    }
    return c < C_ULT && first == (c == C_SLT || c == C_SGE);
}

pub(package) const fn reduces(t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    return code >= core::OP_SIMD && code < core::OP_CMP_LANES && core::simd_op((code - core::OP_SIMD) as u8).rule == core::SR_REDUCE;
}
pub(package) fn reads_slot(b: &Body, t: Inst, s: u32, us: &mut Vector<Value>) bool {
    each_use(b, t, us);
    for q in 0..us.len() {
        let v = us[q];
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR && b.insts[v as usize].a == s {
            return true;
        }
    }
    return false;
}

const BACK_SCAN: u32 = 32;

const READERS: u32 = 0xFFFFFFFE;

pub(package) const SPAN_BLOCKS: u32 = 0xFFFFFFFE; /// `Spans.blk` sentinel: slot accessed in multiple blocks

/// Reusable single-block and multi-block slot liveness/coloring tables populated by `Live::place_slots`
/// and validated by `codegen::verify::verify_slot_layout_with`.
pub(package) struct Spans {
    pub(package) multi_colored: bool,
    pub(package) of: Vector<u32>,
    pub(package) pos: Vector<u32>,
    pub(package) blk: Vector<u32>,
    pub(package) first: Vector<u32>,
    pub(package) last: Vector<u32>,
    pub(package) own: Vector<bool>,
    pub(package) esc: Vector<bool>,
    order: Vector<u64>,
    live: Vector<u64>,
    us: Vector<Value>,
    pub(package) c_id: Vector<u32>,
    pub(package) c_slot: Vector<u32>,
    pub(package) rpo_blk: Vector<u32>,
    pub(package) has_write: Vector<u64>,
    pub(package) up_read: Vector<u64>,
    pub(package) kill: Vector<u64>,
    pub(package) born_in: Vector<u64>,
    pub(package) born_out: Vector<u64>,
    pub(package) need_in: Vector<u64>,
    pub(package) need_out: Vector<u64>,
    pub(package) interf: Vector<u64>,
    placed: Vector<u32>,
    t_seen: Vector<u32>,
    t_lo: Vector<u32>,
    t_hi: Vector<u32>,
    touched: Vector<u32>,
    pub(package) blk_at: Vector<u32>,
    pub(package) blk_s: Vector<u32>,
    pub(package) blk_lo: Vector<u32>,
    pub(package) blk_hi: Vector<u32>,
    es: Vector<u32>,
}

extend Spans {
    const fn access(self: &mut Self, v: Value, k: u32, p: u32, w: bool) {
        if !is_inst(v) || self.of[v as usize] == NONE {
            return;
        }
        let s = self.of[v as usize] as usize;
        if self.blk[s] == NONE {
            self.blk[s] = k;
            self.first[s] = p;
            self.own[s] = self.own[s] || !w;
        } else if self.blk[s] != k {
            self.blk[s] = SPAN_BLOCKS;
        }
        self.first[s] = self.first[s].min(p);
        self.last[s] = self.last[s].max(p);
    }

    const fn escape(self: &mut Self, v: Value) {
        if is_inst(v) && self.of[v as usize] != NONE {
            let s = self.of[v as usize] as usize;
            self.own[s] = true;
            self.esc[s] = true;
        }
    }

    fn note_col(self: &mut Self, v: Value, k: u32, kb: usize, p: u32, is_read: bool, is_write: bool, is_kill: bool) {
        if !is_inst(v) || self.of[v as usize] == NONE {
            return;
        }
        let s = self.of[v as usize] as usize;
        let ci = self.c_id[s];
        if ci == NONE {
            return;
        }
        let cu = ci as usize;
        let wi = kb + (cu >> 6);
        let bit_c = 1u64 << (cu & 63) as u64;
        if is_read && (self.kill[wi] & bit_c) == 0 {
            self.up_read[wi] |= bit_c;
        }
        if is_write {
            self.has_write[wi] |= bit_c;
        }
        if is_kill {
            self.kill[wi] |= bit_c;
        }
        if self.t_seen[cu] != k {
            self.t_seen[cu] = k;
            self.t_lo[cu] = p;
            self.t_hi[cu] = p;
            self.touched.push(ci);
        } else {
            if p < self.t_lo[cu] {
                self.t_lo[cu] = p;
            }
            if p > self.t_hi[cu] {
                self.t_hi[cu] = p;
            }
        }
    }
}

pub(package) const OP_RETADDR: u8 = 1;
pub(package) const OP_VASTART: u8 = 2;
pub(package) const OP_ASM: u8 = 4;
pub(package) const OP_SYS: u8 = 8;

pub(package) const fn op_flags(b: &Body) u8 {
    let mut f: u8 = 0;
    for i in 0..b.insts.len() {
        let op = b.insts[i].op;
        if op == O_RETADDR {
            f |= OP_RETADDR;
        } else if op == O_VASTART {
            f |= OP_VASTART;
        } else if op == O_ASM {
            f |= OP_ASM;
        } else if op == O_SYS {
            f |= OP_SYS;
        }
    }
    return f;
}

pub(package) fn each_use(b: &Body, t: Inst, out: &mut Vector<Value>) {
    lv::uses_edges(b, t, out);
    if t.op == O_RET && (b.pool[b.sig as usize + 2] & AGG) != 0 {
        out.push(VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]);
    }
}

const fn jb_edges(t: Inst) u32 {
    return if t.op == O_SWITCH {
        0
    } else {
        edge_count(t)
    };
}

pub(package) fn each_edge_param(b: &Body, t: Inst, out: &mut Vector<u32>) {
    out.truncate(0);
    let ni = b.insts.len() as u32;
    b.succ_edges(t, out);
    let ne = out.len();
    for e in 0..ne {
        let sb = b.blocks[b.edge_target(out[e]) as usize];
        for q in 0..sb.param_len as u32 {
            out.push(ni + sb.param_start + q);
        }
    }
    let np = out.len() - ne;
    for i in 0..np {
        out[i] = out[ne + i];
    }
    out.truncate(np);
}

fn reads_before(lv: &Live, b: &Body, from: u32, stop: u32, v: Value, pos: &Vector<u32>, last: u32) bool {
    let mut seen = Vector::<u32>::new();
    let mut work = Vector::<u32>::new();
    let mut us = Vector::<Value>::new();
    let mut es = Vector::<u32>::new();
    work.push(from);
    while let Some(k) = work.pop() {
        if k == stop || pos[k as usize] == NONE || pos[k as usize] > last || contains_u32(&seen, k) {
            continue;
        }
        if seen.len() as u32 >= BACK_SCAN {
            return true;
        }
        seen.push(k);
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            each_use(b, t, &mut us);
            for u in 0..us.len() {
                if lv.seen(us[u]) == v {
                    return true;
                }
            }
            if is_terminator(t.op) {
                b.succ_edges(t, &mut es);
                for x in 0..es.len() {
                    for q in 0..b.edge_nargs(es[x]) {
                        if lv.arg(b, es[x], q) == v {
                            return true;
                        }
                    }
                    work.push(b.edge_target(es[x]));
                }
            }
        }
    }
    return false;
}

const fn find_root(root: &mut Vector<u32>, k0: u32) u32 {
    let mut k = k0;
    while root[k as usize] != k {
        root[k as usize] = root[root[k as usize] as usize];
        k = root[k as usize];
    }
    return k;
}

const fn contains_u32(xs: &Vector<u32>, x: u32) bool {
    for k in 0..xs.len() {
        if xs[k] == x {
            return true;
        }
    }
    return false;
}

/// A rotation (`rotate_of`): value `x` by amount `amt` (VNONE for constant `k`, rotating left), to the
/// right when `right`; `x` VNONE for none. `src` is the shift's own amount operand, `amt` maybe past an
/// extension of it (`rot_amount`). A funnel shift when `y`, the value shifted right, is not `x`: `x << k |
/// y >> (w - k)`, by a constant.
pub(package) struct Rotation {
    pub(package) x: Value, /// left-shifted value (`VNONE` if unmatched)
    pub(package) y: Value, /// right-shifted value (equals `x` for pure rotates)
    pub(package) amt: Value, /// dynamic shift amount (`VNONE` for constant `k`)
    pub(package) src: Value, /// raw shift-count operand before unwrapping `zext`/`trunc`
    pub(package) k: u32, /// constant left-shift count when `amt == VNONE`
    pub(package) right: bool, /// true if dynamic rotation direction is right
}

extend Rotation as Copy {}

pub(package) const fn rotate_of(b: &Body, i: u32) Rotation {
    let none = Rotation { x: VNONE, y: VNONE, amt: VNONE, src: VNONE, k: 0, right: false };
    let t = b.insts[i as usize];
    if t.op != O_OR && t.op != O_XOR && t.op != O_ADD || !is_int(t.ty) || t.ty == T_I128 || !is_inst(t.a) || !is_inst(
        t.b,
    ) {
        return none;
    }
    let bits = type_bits(t.ty, 8) as u64;
    let p = b.insts[t.a as usize];
    let q = b.insts[t.b as usize];
    let (l, r) = if p.op == O_SHL && q.op == O_LSHR {
        (p, q)
    } else if p.op == O_LSHR && q.op == O_SHL {
        (q, p)
    } else {
        return none;
    };
    if l.ty != t.ty || r.ty != t.ty || l.a != r.a && bits < 32 {
        return none;
    }
    let kl = int_const(b, l.b);
    let kr = int_const(b, r.b);
    let al = amount_of(b, l.b);
    let ar = amount_of(b, r.b);
    if kl != u64::MAX && kr != u64::MAX {
        if kl > 0 && kl < bits && kl + kr == bits {
            return Rotation { x: l.a, y: r.a, amt: VNONE, src: VNONE, k: kl as u32, right: false };
        }
        return none;
    }
    if l.a != r.a {
        return none;
    }
    let or = t.op == O_OR;
    if negated(b, ar, al, bits, or) {
        return Rotation { x: l.a, y: l.a, amt: al, src: l.b, k: 0, right: false };
    }
    if negated(b, al, ar, bits, or) {
        return Rotation { x: l.a, y: l.a, amt: ar, src: r.b, k: 0, right: true };
    }
    return none;
}

/// Matched bitfield-insert pattern `(x & ~(mask << s)) | ((v & mask) << s)` for AArch64 `bfi`.
/// `x == VNONE` signals no match; `keep`/`field`/`trunc` are the intermediate ops folded away.
pub(package) struct Bfi {
    pub(package) x: Value, /// base value receiving the inserted bits (`VNONE` if unmatched)
    pub(package) v: Value, /// source value whose low `w` bits are inserted
    pub(package) keep: Value, /// masked-base op (`O_AND` or `O_ZEXT`)
    pub(package) field: Value, /// shifted-field op (`O_SHL`)
    pub(package) trunc: Value, /// optional inner `O_TRUNC` folded into `keep` (`VNONE` if none)
    pub(package) s: u32, /// bit offset (`lsb`)
    pub(package) w: u32, /// bitfield width (`1..=bits - s`)
}

pub(package) const fn bfi_of(b: &Body, t: Inst) Bfi {
    let none = Bfi { x: VNONE, v: VNONE, keep: VNONE, field: VNONE, trunc: VNONE, s: 0, w: 0 };
    let bits = type_bits(t.ty, 8);
    if t.op != O_OR || !is_int(t.ty) || bits != 32 && bits != 64 || !is_inst(t.a) || !is_inst(t.b) {
        return none;
    }
    let all = ast::pick(bits == 64, u64::MAX, 0xFFFFFFFFu64);
    for side in 0..2 {
        let (ka, kb) = if side == 0 {
            (t.a, t.b)
        } else {
            (t.b, t.a)
        };
        let a = b.insts[ka as usize];
        let sh = b.insts[kb as usize];
        if a.op != O_AND && a.op != O_ZEXT || sh.op != O_SHL || !is_inst(sh.a) {
            continue;
        }
        let f = b.insts[sh.a as usize];
        let s = int_const(b, sh.b);
        let m = if f.op == O_AND {
            int_const(b, f.b)
        } else if f.op == O_ZEXT && type_bits(b.type_of(f.a), 8) < 64 {
            (1u64 << type_bits(b.type_of(f.a), 8) as u64) - 1
        } else {
            u64::MAX
        };
        let (x, k, tr) = if a.op == O_AND {
            (a.a, int_const(b, a.b), VNONE)
        } else if is_inst(a.a) && b.insts[a.a as usize].op == O_TRUNC && type_bits(b.type_of(a.a), 8) < 64 {
            let n = b.insts[a.a as usize];
            (n.a, (1u64 << type_bits(n.ty, 8) as u64) - 1, a.a)
        } else {
            (VNONE, u64::MAX, VNONE)
        };
        if s == u64::MAX || m == u64::MAX || k == u64::MAX || m == 0 || (m & m + 1) != 0 || s >= bits as u64 || type_bits(
            b.type_of(x),
            8,
        ) != bits {
            continue;
        }
        let w = (m + 1).trailing_zeros() as u64;
        if s + w <= bits as u64 && (k & all) == (~(m << s) & all) {
            return Bfi { x: x, v: f.a, keep: ka, field: kb, trunc: tr, s: s as u32, w: w as u32 };
        }
    }
    return none;
}

pub(package) const fn inversion(b: &Body, v: Value) Value
    panics if true
    ensures |r| r == VNONE || v as int < b.insts.view().len()
{
    if !is_inst(v) {
        return VNONE;
    }
    let t = b.insts[v as usize];
    if t.op == O_NOT {
        return t.a;
    }
    let m = if type_bits(t.ty, 8) >= 64 {
        u64::MAX
    } else {
        (1u64 << type_bits(t.ty, 8) as u64) - 1
    };
    return ast::pick(
        t.op == O_XOR && is_int(t.ty) && t.ty != T_I128 && is_const_val(b, t.b) && (const_val(b, t.b) & m) == m,
        t.a,
        VNONE,
    );
}

pub(package) const fn not_side(b: &Body, folded: &Vector<bool>, t: Inst) Value
    panics if true
    ensures |r| r == VNONE || r as int < b.insts.view().len()
{
    if t.op != O_AND && t.op != O_OR && t.op != O_XOR {
        return VNONE;
    }
    if is_inst(t.b) && folded[t.b as usize] && inversion(b, t.b) != VNONE {
        return t.b;
    }
    return ast::pick(is_inst(t.a) && folded[t.a as usize] && inversion(b, t.a) != VNONE, t.a, VNONE);
}

pub(package) const fn bls_parts(b: &Body, t: Inst) (u8, Value, Value) {
    if t.op != O_AND && t.op != O_XOR || !is_int(t.ty) || t.ty == T_I128 {
        return (0, VNONE, VNONE);
    }
    let m = if type_bits(t.ty, 8) >= 64 {
        u64::MAX
    } else {
        (1u64 << type_bits(t.ty, 8) as u64) - 1
    };
    for side in 0..2 {
        let (s, x) = if side == 0 {
            (t.b, t.a)
        } else {
            (t.a, t.b)
        };
        if !is_inst(s) {
            continue;
        }
        let d = b.insts[s as usize];
        if d.ty != t.ty {
            continue;
        }
        let dec = d.a == x && (d.op == O_ADD && is_const_val(b, d.b) && (const_val(b, d.b) & m) == m || d.op == O_SUB && is_const_val(
            b,
            d.b,
        ) && (const_val(b, d.b) & m) == 1);
        let neg = d.op == O_NEG && d.a == x || d.op == O_SUB && d.b == x && is_const_val(b, d.a) && (const_val(b, d.a) & m) == 0;
        if dec {
            return (ast::pick(t.op == O_AND, 1u8, 2u8), s, x);
        }
        if neg && t.op == O_AND {
            return (3, s, x);
        }
    }
    return (0, VNONE, VNONE);
}

pub(package) const fn rmw_load(b: &Body, folded: &Vector<bool>, t: Inst) Value
    panics if true
    ensures |r| r == VNONE || r as int < b.insts.view().len()
{
    let v = t.b;
    if !is_inst(v) {
        return VNONE;
    }
    let o = b.insts[v as usize];
    let alu = o.op == O_ADD || o.op == O_SUB || o.op == O_AND || o.op == O_OR || o.op == O_XOR;
    if !alu || !is_int(o.ty) || o.ty == T_I128 || o.ty == T_PTR {
        return VNONE;
    }
    for q in 0..2u32 {
        let (l, other) = if q == 0 {
            (o.a, o.b)
        } else {
            (o.b, o.a)
        };
        if q == 1 && o.op == O_SUB || !is_inst(l) || l == other || is_inst(other) && folded[other as usize] && !folded[v as usize] {
            continue;
        }
        let x = b.insts[l as usize];
        if x.op == O_LOAD && x.a == t.a && x.c == t.c && x.ty == o.ty && (x.aux & (MEM_VOLATILE | MEM_RANGE)) == 0 && folded[l as usize] == folded[v as usize] {
            return l;
        }
    }
    return VNONE;
}

pub(package) const fn wide_vec(t: u8) bool {
    return is_vec(t) && type_bytes(t, 8) > 16;
}

pub(package) const fn into_store(b: &Body, i: u32) u32 {
    let c = b.insts[i as usize].op;
    if c != O_CALL && c != O_CALLIND {
        return NONE;
    }
    let mut j = i + 1;
    while j as usize < b.insts.len() && b.insts[j as usize].op == O_SLOTADDR {
        j += 1;
    }
    if j as usize >= b.insts.len() {
        return NONE;
    }
    let t = b.insts[j as usize];
    if t.op != O_STORE || t.b != i || t.c != 0 || t.a == i || (t.a & (VPARAM | VFLAG)) != 0 || b.insts[t.a as usize].op != O_SLOTADDR {
        return NONE;
    }
    return j;
}

pub(package) const fn writes_mem(t: Inst) bool {
    let op = t.op;
    return op == O_STORE || op == O_CALL || op == O_CALLIND || op == O_MEMCPY || op == O_MEMSET || op >= O_ALOAD && op <= O_FENCE || op == O_ASM || op == O_SYS || op == O_VASTART || op == O_VAARG;
}

pub(package) const fn pair_join(b: &Body, folded: &Vector<bool>, i: u32) (Value, Value) {
    let t = b.insts[i as usize];
    if t.op != O_OR || t.ty != T_I128 || !is_inst(t.a) || !is_inst(t.b) || !folded[t.a as usize] || !folded[t.b as usize] {
        return (VNONE, VNONE);
    }
    let (s, z) = ast::pick(b.insts[t.a as usize].op == O_SHL, (t.a, t.b), (t.b, t.a));
    return (b.insts[z as usize].a, b.insts[b.insts[s as usize].a as usize].a);
}

pub(package) const fn pair_high(b: &Body, folded: &Vector<bool>, i: u32) Value {
    let t = b.insts[i as usize];
    if t.op != O_TRUNC || !is_inst(t.a) || !folded[t.a as usize] || b.insts[t.a as usize].op != O_LSHR || b.insts[t.a as usize].ty != T_I128 {
        return VNONE;
    }
    return b.insts[t.a as usize].a;
}

pub(package) const fn adc_word(b: &Body, carry: &Vector<u8>, i: u32) Value {
    let t = b.insts[i as usize];
    let mut x = VNONE;
    for q in 0..2u32 {
        let v = ast::pick(q == 0, t.a, t.b);
        if is_inst(v) && carry[v as usize] == CARRY_PART && b.insts[v as usize].op != O_ZEXT {
            return VNONE;
        }
        let c = is_inst(v) && (carry[v as usize] == CARRY_PART || carry[v as usize] == CARRY_JOIN);
        if !c && (q == 0 || t.op == O_ADD || t.op == O_ADDO) && x == VNONE {
            x = v;
        }
    }
    return x;
}

pub(package) const fn join_link(b: &Body, i: u32) (u32, bool) {
    let t = b.insts[i as usize];
    if t.op == O_ICMP {
        return (i - 3, t.aux == C_EQ);
    }
    return (i - 2, false);
}

const fn flagless(b: &Body, k: u32) bool {
    let t = b.insts[k as usize];
    if t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || is_inst(t.a) && b.insts[t.a as usize].op == O_ICONST || t.op == O_STORE && (t.b & VFLAG) != 0 {
        return false;
    }
    let ty = if t.op == O_STORE {
        b.type_of(t.b)
    } else {
        t.ty
    };
    return ty == T_PTR || is_int(ty) && ty != T_I128;
}

const fn result_load(b: &Body, i: u32, regs: u32) bool {
    let a = b.insts[i as usize].a;
    let mut k = i;
    while k > 0 && k + LDOP_REACH > i {
        k -= 1;
        let t = b.insts[k as usize];
        if t.op == O_CALL || t.op == O_CALLIND {
            let rt = b.pool[t.b as usize + 2];
            return (rt & AGG) != 0 && b.pool[(rt & ~AGG) as usize] <= regs && b.pool[(t.c + b.pool[t.b as usize]) as usize] == a;
        }
        if t.op != O_LOAD || t.a != a {
            return false;
        }
    }
    return false;
}

const fn agg_param(b: &Body, v: Value) bool {
    if (v & VPARAM) == 0 || v == VNONE || b.sig == NONE {
        return false;
    }
    let e = b.blocks[0];
    if (v & ~VPARAM) < e.param_start {
        return false;
    }
    let q = (v & ~VPARAM) - e.param_start;
    let np = b.pool[b.sig as usize];
    if q >= e.param_len as u32 {
        return false;
    }
    return q < np && (b.pool[(b.sig + 3 + q) as usize] & AGG) != 0 || q == np && (b.pool[b.sig as usize + 2] & AGG) != 0;
}

pub(package) const fn carry_inc(b: &Body, folded: &Vector<bool>, i: u32) Value {
    let t = b.insts[i as usize];
    if t.op != O_SELECT || !is_int(t.ty) || type_bits(t.ty, 8) < 32 || t.ty == T_I128 || !is_inst(t.a) || !folded[t.a as usize] {
        return VNONE;
    }
    let c = b.insts[t.a as usize];
    if c.op != O_ICMP || type_bits(b.type_of(c.a), 8) > 64 {
        return VNONE;
    }
    if is_inst(t.b) && !folded[t.b as usize] && cs_kind(b, t.b, t.c) == CS_INC {
        return t.b;
    }
    return ast::pick(is_inst(t.c) && !folded[t.c as usize] && cs_kind(b, t.c, t.b) == CS_INC, t.c, VNONE);
}

pub(package) const fn cs_kind(b: &Body, v: Value, other: Value) u8 {
    if other == VNONE {
        return CS_NONE;
    }
    if neg_sub(b, v, other) {
        return CS_NEG;
    }
    let (k, x) = cs_base(b, v);
    return ast::pick(x == other, k, CS_NONE);
}

const fn narrow_load(b: &Body, v: Value) bool {
    if !is_inst(v) {
        return false;
    }
    let t = b.insts[v as usize];
    return t.op == O_LOAD && (t.ty == T_I8 || t.ty == T_I16 || t.ty == T_I32);
}

pub(package) const fn neg_sub(b: &Body, v: Value, other: Value) bool {
    if !is_inst(v) || !is_inst(other) {
        return false;
    }
    let s = b.insts[v as usize];
    let o = b.insts[other as usize];
    return s.op == O_SUB && o.op == O_SUB && s.ty == o.ty && is_int(s.ty) && s.ty != T_I128 && s.a == o.b && s.b == o.a;
}

pub(package) const fn cs_base(b: &Body, v: Value) (u8, Value) {
    if !is_inst(v) {
        return (CS_NONE, VNONE);
    }
    let t = b.insts[v as usize];
    let ops = t.op == O_ADD || t.op == O_SUB || t.op == O_NEG || t.op == O_NOT || t.op == O_XOR;
    if !ops || !is_int(t.ty) || t.ty == T_I128 {
        return (CS_NONE, VNONE);
    }
    let m = if type_bits(t.ty, 8) >= 64 {
        u64::MAX
    } else {
        (1u64 << type_bits(t.ty, 8) as u64) - 1
    };
    let un = t.op == O_NEG || t.op == O_NOT;
    let ka = const_val(b, t.a) & m;
    let kb = if un {
        0
    } else {
        const_val(b, t.b) & m
    };
    let ca = is_const_val(b, t.a);
    let cb = !un && is_const_val(b, t.b);
    if t.op == O_ADD && cb && kb == 1 || t.op == O_SUB && cb && kb == m {
        return (CS_INC, t.a);
    }
    if t.op == O_ADD && ca && ka == 1 {
        return (CS_INC, t.b);
    }
    if t.op == O_NEG {
        return (CS_NEG, t.a);
    }
    if t.op == O_SUB && ca && ka == 0 && !cb {
        return (CS_NEG, t.b);
    }
    if t.op == O_NOT || t.op == O_XOR && cb && kb == m {
        return (CS_NOT, t.a);
    }
    if t.op == O_XOR && ca && ka == m {
        return (CS_NOT, t.b);
    }
    return (CS_NONE, VNONE);
}

const fn is_const_val(b: &Body, v: Value) bool {
    return is_inst(v) && b.insts[v as usize].op == O_ICONST;
}

const fn const_val(b: &Body, v: Value) u64 {
    if !is_const_val(b, v) {
        return 0;
    }
    let t = b.insts[v as usize];
    return t.a as u64 | t.b as u64 << 32;
}

pub(package) const fn shop_side(b: &Body, pfold: &Vector<bool>, t: Inst) Value
    panics if true
    ensures |r| r == VNONE || r as int < b.insts.view().len()
{
    let ops = t.op == O_ADD || t.op == O_SUB || t.op == O_AND || t.op == O_OR || t.op == O_XOR;
    if !ops || !is_int(t.ty) || t.ty == T_I128 {
        return VNONE;
    }
    if is_inst(t.b) && pfold[t.b as usize] && b.insts[t.b as usize].op >= O_SHL && b.insts[t.b as usize].op <= O_ASHR {
        return t.b;
    }
    return ast::pick(
        is_inst(t.a) && pfold[t.a as usize] && b.insts[t.a as usize].op >= O_SHL && b.insts[t.a as usize].op <= O_ASHR,
        t.a,
        VNONE,
    );
}

pub(package) const fn mull_ext(b: &Body, t: Inst) u8 {
    if !is_inst(t.a) || !is_inst(t.b) || t.a == t.b {
        return 0;
    }
    let x = b.insts[t.a as usize];
    let y = b.insts[t.b as usize];
    if is_const_val(b, t.b) && (x.op == O_ZEXT || x.op == O_SEXT) && b.type_of(x.a) == T_I32 {
        let c = const_val(b, t.b);
        let fits = if x.op == O_ZEXT {
            c >> 32 == 0
        } else {
            c as i64 >= -2147483648 && c as i64 < 2147483648
        };
        return ast::pick(fits, x.op, 0u8);
    }
    return ast::pick(
        x.op != y.op || x.op != O_ZEXT && x.op != O_SEXT || b.type_of(x.a) != T_I32 || b.type_of(y.a) != T_I32,
        0,
        x.op,
    );
}

pub(package) const fn shl_source(b: &Body, pfold: &Vector<bool>, v: Value) Value {
    if !is_inst(v) || !pfold[v as usize] || b.insts[v as usize].op != O_ZEXT {
        return v;
    }
    return b.insts[v as usize].a;
}

pub(package) const fn step_op(t: Inst) bool {
    let o = t.op;
    let lanes = o == O_ADD || o == O_SUB || o == O_AND || o == O_OR || o == O_XOR || o >= O_FADD && o <= O_FDIV;
    return lanes || !is_vec(t.ty) && (o == O_MUL || o >= O_SHL && o <= O_ASHR);
}

pub(package) const fn over_op(t: Inst) bool {
    return step_op(t) || !is_vec(t.ty) && (t.op == O_ADDO || t.op == O_SUBO);
}

pub(package) const fn over_inst(b: &Body, t: Inst) bool {
    if over_op(t) || t.op == O_PTRADD && t.b == VNONE || t.op == O_VSUMW || t.op == O_VDOT {
        return true;
    }
    if t.op != O_ZEXT && t.op != O_SEXT && t.op != O_TRUNC && t.op != O_PTRTOINT && t.op != O_INTTOPTR || t.a == VNONE {
        return false;
    }
    let f = b.type_of(t.a);
    return (is_int(t.ty) || t.ty == T_PTR) && (is_int(f) || f == T_PTR) && type_bits(t.ty, 8) <= 64 && type_bits(f, 8) <= 64;
}

pub(package) const fn three_op(t: Inst) bool {
    let o = t.op;
    let scalar = o >= O_ADD && o <= O_FNEG || o >= O_SEXT && o <= O_INTTOPTR || o >= O_ADDO && o <= O_MULO || o == O_PTRADD || o == O_LOAD || o == O_SELECT;
    let bits = o >= O_CLZ && o <= O_POPCNT || o == O_BSWAP || o == O_BITREV || o == O_MULHU || o == O_MULHS;
    return scalar || bits || o == O_VOP || o == O_FMA || o == O_FSQRT || o == O_SPLAT || o == O_VCMP || o == O_VSEL || o == O_VSUMW || o == O_VDOT;
}

pub(package) const fn inc_side(b: &Body, t: Inst) u8 {
    let c = t.a;
    if (c & VPARAM) != 0 || (c & VFLAG) == 0 && b.insts[c as usize].op != O_ICMP {
        return 0;
    }
    for q in 0..2u8 {
        let (s, o) = if q == 0 {
            (t.b, t.c)
        } else {
            (t.c, t.b)
        };
        if (s & (VPARAM | VFLAG)) == 0 && s != VNONE && b.insts[s as usize].op == O_ADD && b.insts[s as usize].a == o && int_const(
            b,
            b.insts[s as usize].b,
        ) == 1 {
            return q + 1;
        }
    }
    return 0;
}

pub(package) const fn shift_amount(b: &Body, pfold: &Vector<bool>, v: Value) Value {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || !pfold[v as usize] {
        return v;
    }
    let mut m = v;
    let op = b.insts[v as usize].op;
    if op == O_ZEXT || op == O_SEXT || op == O_TRUNC {
        m = b.insts[v as usize].a;
        if !is_inst(m) || !pfold[m as usize] {
            return v;
        }
    }
    if b.insts[m as usize].op != O_AND {
        return v;
    }
    let z = b.insts[m as usize].a;
    if is_inst(z) && pfold[z as usize] {
        return b.insts[z as usize].a;
    }
    return z;
}

pub(package) const fn rot_amount(b: &Body, folded: &Vector<bool>, r: Rotation) Value {
    let mut n = r.src;
    for _ in 0..2 {
        if !is_inst(n) || !folded[n as usize] {
            break;
        }
        n = b.insts[n as usize].a;
    }
    return n;
}

pub(package) const fn amount_of(b: &Body, v: Value) Value {
    if is_inst(v) && (b.insts[v as usize].op == O_ZEXT || b.insts[v as usize].op == O_TRUNC) {
        return b.insts[v as usize].a;
    }
    return v;
}

const fn negated(b: &Body, v: Value, s: Value, w: u64, masks: bool) bool {
    if !is_inst(v) {
        return false;
    }
    let mut u = v;
    let masked = masks && b.insts[u as usize].op == O_AND && int_const(b, b.insts[u as usize].b) == w - 1;
    if masked {
        u = amount_of(b, b.insts[u as usize].a);
        if !is_inst(u) {
            return false;
        }
    }
    let p = b.insts[u as usize];
    let n = if p.op == O_SUB {
        let c = int_const(b, p.a);
        if c != u64::MAX && (masked && c % w == 0 || c == w) {
            p.b
        } else {
            VNONE
        }
    } else if p.op == O_NEG && masked {
        p.a
    } else {
        VNONE
    };
    if n == VNONE {
        return false;
    }
    let m = amount_of(b, n);
    return m == s || is_inst(s) && b.insts[s as usize].op == O_AND && int_const(b, b.insts[s as usize].b) == w - 1 && amount_of(
        b,
        b.insts[s as usize].a,
    ) == m;
}

pub(package) const fn lea_shift(b: &Body, v: Value) u32
    panics if true
    ensures |r| r == 0 || v as int < b.insts.view().len()
{
    if !is_inst(v) || b.insts[v as usize].op != O_SHL {
        return 0;
    }
    let k = int_const(b, b.insts[v as usize].b);
    return if k >= 1 && k <= 3 {
        k as u32
    } else {
        0u32
    };
}

/// Matched x86-64 `lea` address expression `base + (index << sh) + disp`.
/// `ok == false` when operands exceed 32-bit signed displacement or single scaled index limits.
pub(package) struct Lea {
    pub(package) ok: bool,
    pub(package) base: Value, /// unscaled base operand (`VNONE` if omitted)
    pub(package) index: Value, /// optional index operand (`VNONE` if omitted)
    pub(package) sh: u32, /// index scale shift (`0..=3`, i.e. x1/x2/x4/x8)
    pub(package) disp: i64, /// signed 32-bit constant displacement
}

extend Lea as Copy {}

pub(package) fn lea_of(b: &Body, folded: &Vector<bool>, i: u32) Lea {
    let mut f = Lea { ok: true, base: VNONE, index: VNONE, sh: 0, disp: 0 };
    let t = b.insts[i as usize];
    if t.op != O_ADD && t.op != O_SUB && !is_sum_or(b, t) || !is_int(t.ty) || t.ty == T_I128 || t.op == O_SUB && int_const(
        b,
        t.b,
    ) == u64::MAX {
        f.ok = false;
        return f;
    }
    let bits = type_bits(t.ty, 8);
    for q in 0..2u32 {
        let v = ast::pick(q == 0, t.a, t.b);
        let neg = q == 1 && t.op == O_SUB;
        if is_inst(v) && folded[v as usize] && b.insts[v as usize].op == O_ADD {
            lea_term(b, folded, b.insts[v as usize].a, false, bits, &mut f);
            lea_term(b, folded, b.insts[v as usize].b, false, bits, &mut f);
        } else {
            lea_term(b, folded, v, neg, bits, &mut f);
        }
    }
    if f.disp < -2147483648 || f.disp > 2147483647 || f.base == VNONE && (f.index == VNONE || f.sh > 1) {
        f.ok = false;
    }
    return f;
}

const fn lea_term(b: &Body, folded: &Vector<bool>, v: Value, neg: bool, bits: u32, f: &mut Lea) {
    let k = int_const(b, v);
    if k != u64::MAX {
        let s = sext_bits(k, bits);
        f.disp = if neg {
            f.disp - s
        } else {
            f.disp + s
        };
        return;
    }
    let fold = is_inst(v) && folded[v as usize];
    if fold && lea_shift(b, v) != 0 && f.index == VNONE {
        f.index = b.insts[v as usize].a;
        f.sh = lea_shift(b, v);
    } else if fold {
        f.ok = false;
    } else if f.base == VNONE {
        f.base = v;
    } else if f.index == VNONE {
        f.index = v;
    } else {
        f.ok = false;
    }
}

pub(package) fn is_sum_or(b: &Body, t: Inst) bool {
    if t.op != O_OR || !is_int(t.ty) || t.ty == T_I128 || t.ty == T_PTR {
        return false;
    }
    let bits = type_bits(t.ty, 8);
    return (ones_of(b, t.a, bits, ONES_DEPTH) & ones_of(b, t.b, bits, ONES_DEPTH)) == 0;
}

pub(package) fn ones_of(b: &Body, v: Value, bits: u32, depth: u32) u64 {
    let all = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let k = int_const(b, v);
    if k != u64::MAX {
        return k & all;
    }
    if !is_inst(v) || depth == 0 {
        return all;
    }
    let t = b.insts[v as usize];
    if t.op != O_AND && t.op != O_SHL && t.op != O_LSHR && t.op != O_ZEXT {
        return all;
    }
    let c = if t.op == O_ZEXT {
        u64::MAX
    } else {
        int_const(b, t.b)
    };
    if t.op == O_AND {
        let m = if c != u64::MAX {
            c
        } else {
            ones_of(b, t.b, bits, depth - 1)
        };
        return ones_of(b, t.a, bits, depth - 1) & m & all;
    }
    if (t.op == O_SHL || t.op == O_LSHR) && c != u64::MAX && c < bits as u64 {
        let x = ones_of(b, t.a, bits, depth - 1);
        return if t.op == O_SHL {
            x << c & all
        } else {
            x >> c
        };
    }
    if t.op == O_ZEXT && is_int(b.type_of(t.a)) && b.type_of(t.a) != T_I128 {
        return ones_of(b, t.a, type_bits(b.type_of(t.a), 8), depth - 1);
    }
    return all;
}

const ONES_DEPTH: u32 = 4;

pub(package) const PK_NONE: u8 = 0;
pub(package) const PK_ID: u8 = 1;
pub(package) const PK_DUP: u8 = 2;
pub(package) const PK_ROT: u8 = 3;
pub(package) const PK_REV: u8 = 4;
pub(package) const PK_ZIP: u8 = 5;
pub(package) const PK_TBL1: u8 = 6;
pub(package) const PK_TBL2: u8 = 7;

pub(package) const PZIP_LO: u32 = 0;
pub(package) const PZIP_HI: u32 = 1;
pub(package) const PUZP_LO: u32 = 2;
pub(package) const PUZP_HI: u32 = 3;

/// Classified SIMD shuffle/swizzle lowering plan returned by `classify_perm` (`PK_*`).
pub(package) struct PermPlan {
    pub(package) kind: u8, /// `PK_*` pattern tag (`PK_NONE` if unclassifiable)
    pub(package) src: u8, /// primary source operand index in `O_VOP` pool
    pub(package) src2: u8, /// secondary source operand index (for `PK_ROT`/`PK_ZIP`/`PK_TBL2`)
    pub(package) arg: u32, /// pattern parameter: lane index (`PK_DUP`), byte count (`PK_ROT`), or `PZIP_*`/`PUZP_*`
}

pub(package) const fn classify_perm(b: &Body, t: Inst) PermPlan {
    let none = PermPlan { kind: PK_NONE, src: 0, src2: 0, arg: 0 };
    if t.op != O_VOP || t.c == VNONE {
        return none;
    }
    let code = (t.aux & VOP_CODE) as u32;
    let is_swiz = code == core::OP_SIMD + core::SIMD_SWIZZLE as u32 && t.b == 1;
    let is_shuf = code == core::OP_SIMD + core::SIMD_SHUFFLE as u32 && t.b >= 2 && t.b <= 3;
    if !is_swiz && !is_shuf {
        return none;
    }
    let n = lanes(t.ty);
    let nb = type_bytes(t.ty, 8);
    let eb = type_bytes(lane_type(t.ty), 8);
    if n < 2 || nb != 8 && nb != 16 && nb != 32 && nb != 64 || b.pool[t.c as usize] != n {
        return none;
    }
    for o in 0..t.b {
        if b.type_of(b.pool[(t.a + o) as usize]) != t.ty {
            return none;
        }
    }
    let idx0 = b.pool[(t.c + 1) as usize];
    if idx0 >= t.b * n {
        return none;
    }
    let s0 = idx0 / n;
    let l0 = idx0 % n;
    let mut same_op = true;
    for k in 0..n {
        let j = b.pool[(t.c + 1 + k) as usize];
        if j >= t.b * n {
            return none;
        }
        if j / n != s0 {
            same_op = false;
        }
    }
    if same_op {
        let mut is_id = true;
        let mut is_dup = true;
        let mut is_rot = l0 > 0 && l0 < n;
        for k in 0..n {
            let ln = b.pool[(t.c + 1 + k) as usize] % n;
            is_id = is_id && ln == k;
            is_dup = is_dup && ln == l0;
            is_rot = is_rot && ln == (l0 + k) % n;
        }
        if is_id {
            return PermPlan { kind: PK_ID, src: s0 as u8, src2: 0, arg: 0 };
        }
        if is_dup {
            return PermPlan { kind: PK_DUP, src: s0 as u8, src2: 0, arg: l0 };
        }
        if nb == 8 || nb == 16 {
            let m = 8 / eb;
            let rev = m > 1 && (l0 & m - 1) == m - 1;
            let swap = n > m && (l0 & ~(m - 1)) == n - m;
            let want = rev as u32 * (m - 1) | swap as u32 * (n - m);
            if (rev || swap) && l0 == want {
                let mut ok = true;
                for k in 0..n {
                    if b.pool[(t.c + 1 + k) as usize] % n != (k ^ l0) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let flags = rev as u32 * PERM_REV8 as u32 | swap as u32 * PERM_SWAP8 as u32;
                    return PermPlan { kind: PK_REV, src: s0 as u8, src2: 0, arg: flags };
                }
            }
        }
        if is_rot {
            return PermPlan { kind: PK_ROT, src: s0 as u8, src2: s0 as u8, arg: l0 * eb };
        }
    } else if l0 > 0 && l0 < n {
        let split = n - l0;
        let s1 = b.pool[(t.c + 1 + split) as usize] / n;
        let mut ok = true;
        for k in 0..split {
            let j = b.pool[(t.c + 1 + k) as usize];
            if j / n != s0 || j % n != l0 + k {
                ok = false;
                break;
            }
        }
        if ok {
            for k in split..n {
                let j = b.pool[(t.c + 1 + k) as usize];
                if j / n != s1 || j % n != k - split {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return PermPlan { kind: PK_ROT, src: s0 as u8, src2: s1 as u8, arg: l0 * eb };
        }
    }
    let half = n / 2;
    let z1 = b.pool[(t.c + 2) as usize] / n;
    let mut zlo = true;
    let mut zhi = true;
    for k in 0..half {
        let a = b.pool[(t.c + 1 + 2 * k) as usize];
        let c = b.pool[(t.c + 2 + 2 * k) as usize];
        zlo = zlo && a == s0 * n + k && c == z1 * n + k;
        zhi = zhi && a == s0 * n + half + k && c == z1 * n + half + k;
    }
    if zlo {
        return PermPlan { kind: PK_ZIP, src: s0 as u8, src2: z1 as u8, arg: PZIP_LO };
    }
    if zhi {
        return PermPlan { kind: PK_ZIP, src: s0 as u8, src2: z1 as u8, arg: PZIP_HI };
    }
    let u1 = b.pool[(t.c + 1 + half) as usize] / n;
    let mut ulo = true;
    let mut uhi = true;
    for k in 0..half {
        let a = b.pool[(t.c + 1 + k) as usize];
        let c = b.pool[(t.c + 1 + half + k) as usize];
        ulo = ulo && a == s0 * n + 2 * k && c == u1 * n + 2 * k;
        uhi = uhi && a == s0 * n + 2 * k + 1 && c == u1 * n + 2 * k + 1;
    }
    if ulo {
        return PermPlan { kind: PK_ZIP, src: s0 as u8, src2: u1 as u8, arg: PUZP_LO };
    }
    if uhi {
        return PermPlan { kind: PK_ZIP, src: s0 as u8, src2: u1 as u8, arg: PUZP_HI };
    }
    if same_op {
        return PermPlan { kind: PK_TBL1, src: s0 as u8, src2: 0, arg: 0 };
    }
    if nb == 8 || nb == 16 {
        return PermPlan { kind: PK_TBL2, src: 0, src2: 0, arg: 0 };
    }
    return none;
}

pub(package) const PERM_REV8: u8 = 1;
pub(package) const PERM_SWAP8: u8 = 2;

pub(package) const fn lane_pair(b: &Body, t: Inst) bool
    panics if true
    ensures |r| !r || t.a as int < b.insts.view().len() && t.b as int < b.insts.view().len()
{
    if t.op != O_FADD || is_vec(t.ty) || !is_inst(t.a) || !is_inst(t.b) {
        return false;
    }
    let x = b.insts[t.a as usize];
    let y = b.insts[t.b as usize];
    return x.op == O_VEXTRACT && y.op == O_VEXTRACT && x.a == y.a && x.aux + y.aux == 1 && lanes(b.type_of(x.a)) == 2 && type_bytes(
        t.ty,
        8,
    ) >= 4;
}

pub(package) const fn lane0_op(b: &Body, pfold: &Vector<bool>, t: Inst) bool {
    if t.op != O_FADD && t.op != O_FSUB && t.op != O_FMUL && t.op != O_FDIV || is_vec(t.ty) {
        return false;
    }
    return is_inst(t.a) && pfold[t.a as usize] && lane0_of(b, t.a) != VNONE || is_inst(t.b) && pfold[t.b as usize] && lane0_of(
        b,
        t.b,
    ) != VNONE;
}

pub(package) const fn lane0_of(b: &Body, v: Value) Value
    panics if true
    ensures |r| r == VNONE || v as int < b.insts.view().len()
{
    if !is_inst(v) {
        return VNONE;
    }
    let t = b.insts[v as usize];
    if t.op != O_VEXTRACT || t.aux != 0 || !is_float(t.ty) {
        return VNONE;
    }
    let vb = type_bytes(b.type_of(t.a), 8);
    return ast::pick(vb == 8 || vb == 16, t.a, VNONE);
}

const fn is_inst(v: Value) bool {
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0;
}

const fn sext_bits(k: u64, bits: u32) i64 {
    let s = 64 - bits as u64;
    return (k << s) as i64 >> s as i64;
}

const fn word_bits(t: u8) u32 {
    return ast::pick(t == T_PTR || is_int(t) && t != T_I128, type_bits(t, 8), 0u32);
}

pub(package) const fn xty(b: &Body, x: u32) u8 {
    let ni = b.insts.len() as u32;
    if x < ni {
        return b.insts[x as usize].ty;
    }
    if x < ni + b.params.len() as u32 {
        return b.params[(x - ni) as usize];
    }
    return T_I8;
}

pub(package) const fn tls_sym(p: &Package, b: &Body, s: u32) bool {
    return p.syms[b.syms[s as usize] as usize].kind == SK_TLS;
}

pub(package) const fn remat_inst(p: &Package, b: &Body, v: Value) bool {
    if (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_PTRTOINT && is_inst(t.a) {
        let s = b.insts[t.a as usize];
        return s.op == O_SLOTADDR || s.op == O_SYMADDR && !tls_sym(p, b, s.a);
    }
    return t.op == O_ICONST || t.op == O_FCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR && !tls_sym(p, b, t.a);
}

const FITS_DEPTH: u32 = 4;

const fn type_mask(t: u8) u64 {
    let n = type_bits(t, 4);
    return if n >= 64 {
        u64::MAX
    } else {
        (1u64 << n as u64) - 1
    };
}

fn fits_low(b: &Body, v: Value, m: u64, depth: u32) bool {
    let ty = b.type_of(v);
    if type_bits(ty, 4) > 32 {
        return false;
    }
    let tm = type_mask(ty);
    if tm <= m {
        return true;
    }
    if (v & (VPARAM | VFLAG)) != 0 || depth == 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST {
        return (int_const(b, v) & tm) <= m;
    }
    if t.op == O_ZEXT || t.op == O_UDIV && int_const(b, t.b) != u64::MAX {
        return fits_low(b, t.a, m, depth - 1);
    }
    if t.op == O_AND {
        return fits_low(b, t.a, m, depth - 1) || fits_low(b, t.b, m, depth - 1);
    }
    if t.op == O_SELECT {
        return fits_low(b, t.b, m, depth - 1) && fits_low(b, t.c, m, depth - 1);
    }
    if t.op != O_LSHR && t.op != O_UREM {
        return false;
    }
    let k = int_const(b, t.b);
    if t.op == O_LSHR && k < type_bits(ty, 4) as u64 {
        return tm >> k <= m || fits_low(b, t.a, m, depth - 1);
    }
    return t.op == O_UREM && (k & tm) != 0 && ((k & tm) - 1 <= m || fits_low(b, t.a, m, depth - 1));
}

const fn bounded_side(b: &Body, c: Value, side: Value, on_true: bool) bool {
    if ((c | side) & (VPARAM | VFLAG)) != 0 || b.insts[side as usize].op != O_TRUNC || b.insts[c as usize].op != O_ICMP {
        return false;
    }
    let s = b.insts[side as usize];
    let q = b.insts[c as usize];
    let k = int_const(b, q.b);
    let ft = b.type_of(q.a);
    if q.a != s.a || k == u64::MAX || ft != T_I16 && ft != T_I32 {
        return false;
    }
    let m = type_mask(s.ty);
    let kk = k & type_mask(ft);
    if on_true {
        return q.aux == C_ULT && kk <= m + 1 || q.aux == C_ULE && kk <= m;
    }
    return q.aux == C_UGT && kk <= m || q.aux == C_UGE && kk <= m + 1;
}

pub(package) const fn shl_fits(b: &Body, t: Inst, k: u64) bool {
    if !is_inst(t.a) || b.insts[t.a as usize].op != O_ZEXT {
        return false;
    }
    let src = b.insts[t.a as usize].a;
    let mut fb = word_bits(b.type_of(src));
    if is_inst(src) {
        let c = b.insts[src as usize];
        let code = (c.aux & VOP_CODE) as u32;
        if c.op == O_VOP && code >= core::OP_CMP_LANES && code < core::OP_CHOOSE_LANES && c.b != 0 && is_vec(
            b.type_of(b.pool[c.a as usize]),
        ) {
            fb = fb.min(lanes(b.type_of(b.pool[c.a as usize])));
        }
    }
    return fb != 0 && fb as u64 + k <= word_bits(t.ty) as u64;
}

pub(package) const fn const_of(b: &Body, v: Value, out: &mut u64) bool
    panics if true
    ensures |r| !r || v as int < b.insts.view().len()
{
    if (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op != O_ICONST {
        return false;
    }
    *out = t.b as u64 << 32 | t.a as u64;
    return true;
}

pub(package) const fn vec_shift_amount(b: &Body, t: Inst) u32 {
    let lt = lane_type(t.ty);
    if !is_vec(t.ty) || !is_int(lt) || (t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE {
        return NONE;
    }
    let a = b.insts[t.b as usize];
    let bits = 8 * type_bytes(lt, 8) as u64;
    let m = if bits == 64 {
        ~0u64
    } else {
        (1u64 << bits) - 1
    };
    let mut k: u64 = 0;
    if a.op == O_SPLAT && const_of(b, a.a, &mut k) {
        k &= m;
    } else if a.op == O_WCONST {
        k = b.words[a.a as usize] & m;
        for q in 0..a.b {
            let x = b.words[(a.a + q) as usize];
            for l in 0..64 / bits {
                if (x >> l * bits & m) != k {
                    return NONE;
                }
            }
        }
    } else {
        return NONE;
    }
    return if k < bits {
        k as u32
    } else {
        NONE
    };
}

pub(package) fn dead_end(p: &Package, b: &Body, lv: &Live, i: usize, uses: &mut Vector<Value>) bool {
    let bk = b.blocks[lv.def_blk[i] as usize];
    let end = (bk.start + bk.len - 1) as usize;
    if b.insts[end].op != O_UNREACHABLE {
        return false;
    }
    for j in i + 1..end {
        each_use(b, b.insts[j], uses);
        for u in 0..uses.len() {
            if !remat_inst(p, b, uses[u]) {
                return false;
            }
        }
    }
    return true;
}

const fn int_const(b: &Body, v: Value) u64 {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICONST {
        return u64::MAX;
    }
    let t = b.insts[v as usize];
    return t.a as u64 | t.b as u64 << 32;
}
