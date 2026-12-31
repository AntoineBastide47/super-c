// Shared codegen liveness state, capabilities, fold flags, and analysis entry points.
import lir::ir as *;
import ast::ast as ast;
import codegen::live::folds as *;
import codegen::live::layout as *;
import codegen::live::assign as *;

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
pub(module) const LDOP_REACH: u32 = 32;
pub(module) const LD3_REACH: u32 = 64;
pub(package) const WARM_CALLS: u32 = 4;
pub(package) const WARM_SIZE: u32 = 4096;

pub(package) const CS_NONE: u8 = 0;
pub(package) const CS_INC: u8 = 1;
pub(package) const CS_NEG: u8 = 2;
pub(package) const CS_NOT: u8 = 3;
pub(module) const CCMP_MAX: u8 = 8;
pub(module) const FOLD_DEPTH: u32 = 2 * CCMP_MAX as u32 + 2;
const SINK_DEPTH: u32 = 4;

pub(package) const fn free_conv(op: u8) bool {
    return op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST;
}

pub(module) const FREQ_ENTRY: u64 = 1u64 << 20;
pub(module) const FREQ_LOOP: u64 = 8;
pub(module) const FREQ_SPLIT: u64 = 15;
pub(module) const FREQ_MAX: u64 = 1u64 << 40;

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
    pub(module) use_next: Vector<u32>,
    pub(package) end: Vector<u32>,
    pub(package) uses: Vector<u32>,
    pub(package) last: Vector<u32>,
    pub(module) sole: Vector<u32>,
    pub(module) rlast: Vector<u32>,
    pub(module) op_at: Vector<u32>,
    pub(module) by_op: Vector<u32>,
    pub(module) op_cur: Vector<u32>,
    pub(module) scan: Vector<u32>,
    pub(module) iblk: Vector<u32>,
    pub(module) iblk_ok: bool,
    pub(module) iblk_asc: bool,
    pub(module) ep_read: Vector<u32>,
    pub(module) ep_gen: u32,
    pub(module) ep_head: u32,
    pub(module) ep_seen: Vector<bool>,
    pub(module) ep_min: Vector<u32>,
    pub(module) ep_min_ok: bool,
    pub(module) past_id: Vector<u32>,
    pub(module) past_in: Vector<u64>,
    pub(module) past_def: Vector<u64>,
    pub(module) past_w: u32,
    pub(module) past_ok: bool,
    pub(module) wpos: Vector<u32>,
    pub(module) wn: Vector<u32>,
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
    pub(module) cnd: Vector<u32>,
    pub(module) andu: Vector<u32>,
    pub(module) xuse: Vector<u8>,
    pub(package) base: Vector<u32>,
    pub(package) freq: Vector<u64>,
    pub(module) fmass: Vector<u64>,
    pub(module) fby: Vector<u32>,
    pub(module) fedges: Vector<u32>,
    pub(module) start: Vector<u32>,
    pub(module) stop: Vector<u32>,
    pub(module) wt: Vector<u64>,
    pub(module) au: Vector<u32>,
    pub(module) cand: Vector<u64>,
    pub(module) cnt: Vector<u32>,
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
    pub(module) multi: Vector<u64>,
    pub(module) edge_busy: Vector<u64>,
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
    pub(module) sgen: u32,
    pub(module) lgen: u32,
    pub(module) lcache_x: u32,
    pub(module) save: u64,
    pub(module) thru: Vector<u64>,
    pub(module) part: Vector<u64>,
    pub(module) add_ok: Vector<u64>,
    pub(module) part_any: Vector<u64>,
    pub(module) pred_ec: Vector<u64>,
    pub(module) pred_ec_ok: bool,
    pub(module) lblk: Vector<u32>,
    pub(module) lin: Vector<u32>,
    pub(module) lout: Vector<u32>,
    pub(module) lrd: Vector<u32>,
    pub(module) lsel: Vector<u32>,
    pub(module) lix: Vector<u32>,
    pub(module) llo: Vector<u32>,
    pub(module) lhi: Vector<u32>,
    pub(module) lav: Vector<u64>,
    pub(module) lnow: Vector<u64>,
    pub(module) lcomp: Vector<u32>,
    pub(module) lgain: Vector<u64>,
    pub(module) lcost: Vector<u64>,
    pub(module) lbad: Vector<bool>,
    pub(module) lkeep: Vector<bool>,
    pub(module) lbest: Vector<bool>,
    pub(module) sul: Vector<u32>,
    pub(module) hq: Vector<u64>,
    pub(module) cs_defer: Vector<u32>,
    pub(module) kw: Vector<u64>,
    pub(module) kc: Vector<u32>,
    pub(module) arr_of: Vector<u64>,
    pub(module) arr_hi: Vector<u32>,
    pub(package) rhead: Vector<u32>,
    pub(package) rnext: Vector<u32>,
    pub(module) emark: Vector<u32>,
    pub(module) egen: u32,
    pub(package) greedy: bool,
    pub(module) evict_cnt: Vector<u8>,
    pub(module) seg_wt: Vector<u64>,
    pub(module) seg_span: Vector<u32>,
    pub(module) seg_loop: Vector<bool>,
    pub(module) seg_lo: Vector<u32>,
    pub(module) seg_hi: Vector<u32>,
    pub(module) sp_at: Vector<u32>,
    pub(module) sp_len: Vector<u32>,
    pub(module) sp_q: Vector<u32>,
    pub(module) sp_lo: Vector<u32>,
    pub(module) sp_hi: Vector<u32>,
    pub(module) rcount: Vector<u32>,
    pub(module) requeue: Vector<u32>,
    pub(module) ev_k: Vector<u32>,
    pub(module) sp_ec: Vector<u64>,
    pub(module) sp_bad: Vector<bool>,
    pub(module) sp_ok: Vector<bool>,
    pub(module) sp_keep2: Vector<bool>,
    pub(module) sp_act: Vector<u32>,
    pub(module) sp_sat: Vector<u32>,
    pub(module) sp_succs: Vector<u32>,
    pub(module) sp_pat: Vector<u32>,
    pub(module) sp_preds: Vector<u32>,
    pub(module) sp_pec: Vector<u64>,
    pub(module) sp_ext_ec: Vector<u64>,
    pub(module) sp_ext_bad: Vector<bool>,
    pub(module) sp_late: Vector<u32>,
    pub(module) sp_no_loop: Vector<bool>,
    pub(module) lay_fdeg: Vector<u32>,
    pub(module) lay_slot: Vector<u32>,
    pub(module) lay_heaps: Vector<Vector<u64>>,
    pub(module) ev: Vector<u32>,
    pub(module) evb: Vector<u32>,
    pub(module) rsig: Vector<u64>,
    pub(module) rtop: Vector<u64>,
    pub(module) rdone: Vector<u64>,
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
    pub(module) scand: Vector<bool>,
    pub(module) smark: Vector<u32>,
    pub(module) su_at: Vector<u32>,
    pub(module) su: Vector<u32>,
    pub(package) gpool: Vector<bool>,
    pub(package) seg_at: Vector<u32>,
    pub(module) kept: Vector<bool>,
    pub(package) jcap: Vector<u32>,
    pub(package) tcap: Vector<u32>,
    pub(package) scap: Vector<u32>,
    pub(package) vjcap: Vector<u32>,
    pub(package) avoid: u64,
    pub(module) rr_gp: u8,
    pub(module) rr_fp: u8,
    pub(package) rpo: Vector<u32>,
    pub(module) succ: Vector<u32>,
    pub(module) stack: Vector<u32>,
    pub(module) work: Vector<u32>,
    pub(package) count: Vector<u32>,
    pub(module) keys: Vector<u64>,
    pub(module) rd: Vector<Value>,
    pub(module) ru: Vector<Value>,
    pub(module) tmp_seen: Vector<bool>,
    pub(module) tmp_b1: Vector<bool>,
    pub(module) tmp_b2: Vector<bool>,
    pub(module) tmp_u32a: Vector<u32>,
    pub(module) tmp_u32b: Vector<u32>,
    pub(module) tmp_u32c: Vector<u32>,
    pub(module) tmp_u64: Vector<u64>,
    pub(module) tmp_out: Vector<u32>,
    pub(module) tmp_es: Vector<u32>,
    pub(module) rare_best: Vector<u32>,
    pub(module) rare_sp: Vector<u32>,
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

    // Bounded dominance check using predecessor chains (`d == x` or every path from `x`'s preds reaches `d`).
    pub(package) const fn dominates_small(self: &Self, d: u32, x: u32) bool {
        if d == x {
            return true;
        }
        if x == 0 || x as usize >= self.npred.len() {
            return false;
        }
        let np = self.npred[x as usize];
        if np == 0 || np > 4 {
            return false;
        }
        let p0 = self.pat[x as usize] as usize;
        for q in 0..np as usize {
            let mut cur = self.preds[p0 + q];
            let mut ok = false;
            for _ in 0..8 {
                if cur == d {
                    ok = true;
                    break;
                }
                if cur == 0 || cur as usize >= self.npred.len() || self.npred[cur as usize] != 1 {
                    break;
                }
                let next = self.preds[self.pat[cur as usize] as usize];
                if next == cur {
                    break;
                }
                cur = next;
            }
            if !ok {
                return false;
            }
        }
        return true;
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

    pub(module) fn def_blocks(self: &mut Self, b: &Body, n: usize)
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

    pub(module) const fn ext_index(self: &Self, b: &Body, v: Value) bool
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

    pub(module) fn select_incs(self: &mut Self, b: &Body) {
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

    pub(module) fn sinks(self: &mut Self, b: &Body) {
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

    pub(module) fn widenings(self: &mut Self, b: &Body) {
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

    pub(module) fn count_exts(self: &mut Self, b: &Body) {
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

    pub(module) fn group_ops(self: &mut Self, b: &Body)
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

    pub(module) fn block_ops(self: &mut Self, b: &Body, op: u8) {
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

    pub(module) fn scan_ops(self: &mut Self, ops: []u8)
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

    pub(module) fn shift_counts(self: &mut Self, b: &Body) {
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
}
