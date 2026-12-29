// Shared codegen register-span assignment, hints, eviction, and segment planning.
import codegen::live::core as *;
import codegen::live::folds as *;
import codegen::live::layout as *;
import lir::ir as *;
import ast::ast as ast;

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

    pub(module) const fn unwrap_shift_mask(self: &Self, b: &Body, ext_ok: bool, mut m: Value) (Value, Value) {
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

    pub(module) const fn held(self: &Self, y: u32, q: u32) u32 {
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

    pub(module) const fn pick(self: &Self, mask: u64, sets: Sets, cused: u64, pay: bool, pinm: u64) u8 {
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
    pub(module) fn spans(self: &mut Self, _b: &Body, _dp: u32, _st: u32, r: u8, fresh: bool, min_gain: u64) u64 {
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
