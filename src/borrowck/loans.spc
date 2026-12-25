// Location-sensitive loan-scope solver over a `CoreBody`'s origin-and-CFG graph: takes `CoreBody`,
// `BodyFacts`, `Cfg`, and `Liveness`, and reports conflicting accesses and escaping local borrows.
// A point-stripped reachability prepass filters candidates (sound over-approximation); bodies above
// `SPARSE_MIN_CELLS` switch from dense bitsets to sparse intervals/point lists with identical results.
import lexer::token as tok;
import ir::core as ir;
import borrowck::facts as bf;
import borrowck::dataflow as df;
import borrowck::loan_set as ls;
import utils::bits as bits;

/// Borrow error kinds for `BorrowErr.kind`.
pub(package) const BE_CONFLICT: u8 = 0; // access invalidates a required loan
pub(package) const BE_ESCAPE: u8 = 1; // local borrow escapes through a universal origin

/// `BorrowErr.acc` sentinel for a conflict caused by storage death at scope exit.
pub(package) const ACC_DEAD: u8 = 5;

/// Single borrow-checker diagnostic emitted by `Solver` (conflict against an active loan or
/// local-loan escape through a universal origin).
pub(package) struct BorrowErr {
    pub(package) kind: u8, // BE_CONFLICT or BE_ESCAPE
    pub(package) acc: u8, // ACC_* access kind (ACC_DEAD for storage death)
    pub(package) loan: u32, // index into `BodyFacts.loans`
    pub(package) point: u32, // Core IR program point of the conflicting access or return
    pub(package) span: tok::Span,
}

/// Reusable per-body loan solver state; `b`, `f`, and `c` borrow the caller's inputs while active.
pub(package) struct Solver {
    pub(package) b: *const ir::CoreBody,
    pub(package) f: *const bf::BodyFacts,
    pub(package) c: *const df::Cfg,
    pub(package) errs: Vector<BorrowErr>,
    pub(package) flow_pushes: u32,
    pub(package) point_block: Vector<u32>,
    pub(package) sub_by_point: Vector<u32>,
    pub(package) sub_pt_start: Vector<u32>,
    pub(package) live_pts: Vector<u64>,
    pub(package) pwords: u32,
    pub(package) oreach: Vector<u64>,
    pub(package) owords: u32,
    pub(package) cuts: Vector<u64>,
    pub(package) req_cache: Vector<u64>,
    pub(package) req_have: Vector<bool>,
    pub(package) scope: ls::LoanMat,
    pub(package) kill_keys: Vector<u64>,
    pub(package) ret_pts: Vector<u32>,
    pub(package) sparse: bool,
    pub(package) lv_start: Vector<u32>,
    pub(package) lv_iv: Vector<u64>,
    pub(package) rq_range: Vector<u64>,
    pub(package) rq_pts: Vector<u32>,
    pub(package) tgt_col: Vector<u32>,
    vt: Vector<u64>,
    vt_used: Vector<u32>,
    vt_shift: u32,
    pub(package) issues_blk: Vector<u32>,
    pub(package) issue_start: Vector<u32>,
    pub(package) kills_blk: Vector<u64>,
    pub(package) kill_start: Vector<u32>,
    pub(package) visit: Vector<u64>,
    pub(package) visit_dirty: Vector<u32>,
    pub(package) work: Vector<u64>,
    pub(package) succs: Vector<u32>,
    s_cur32: Vector<u32>,
    s_ic: Vector<u32>,
    s_kc: Vector<u32>,
    s_uses: Vector<u64>,
    s_cur64: Vector<u64>,
    s_dset: Vector<u64>,
    s_uset: Vector<u64>,
    s_flow: Vector<u64>,
    s_flow_queued: Vector<bool>,
    s_flow_queue: Vector<u32>,
    s_lo_start: Vector<u32>,
    s_lo_flat: Vector<u32>,
    s_lb_start: Vector<u32>,
    s_lb_flat: Vector<u32>,
    s_omask: Vector<u64>,
    s_open: Vector<u32>,
    s_opos: Vector<u32>,
    s_members: Vector<u32>,
    s_flags: Vector<u8>,
    s_touched: Vector<u32>,
    s_ivloc: Vector<u32>,
    s_ivrec: Vector<u64>,
    s_rq: Vector<u32>,
}

/// Origin-by-point cell threshold above which `build_into` selects sparse rows.
pub(package) const SPARSE_MIN_CELLS: u64 = 1u64 << 20;

const fn flood_node(o: u32, p: u32, d: u32) u64 {
    return o as u64 << 32 | d as u64 << 30 | p as u64;
}

pub(package) fn solve(b: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg, lv: &df::Liveness) Solver {
    let mut s = Solver::empty();
    s.build_into(b, f, c, lv);
    return s;
}

extend Solver {
    pub(package) fn empty() Solver {
        return Solver { scope: ls::LoanMat::new(0, 0), vt_shift: 64 };
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.errs.capacity() * sizeof(BorrowErr) + self.point_block.capacity() * sizeof(u32) + self.sub_by_point.capacity() * sizeof(u32) + self.sub_pt_start.capacity() * sizeof(u32) + self.live_pts.capacity() * sizeof(u64) + self.oreach.capacity() * sizeof(u64) + self.cuts.capacity() * sizeof(u64) + self.req_cache.capacity() * sizeof(u64) + self.req_have.capacity() * sizeof(bool) + self.issues_blk.capacity() * sizeof(u32) + self.issue_start.capacity() * sizeof(u32) + self.kills_blk.capacity() * sizeof(u64) + self.kill_start.capacity() * sizeof(u32) + self.visit.capacity() * sizeof(u64) + self.visit_dirty.capacity() * sizeof(u32) + self.work.capacity() * sizeof(u64) + self.succs.capacity() * sizeof(u32) + self.s_cur32.capacity() * sizeof(u32) + self.s_ic.capacity() * sizeof(u32) + self.s_kc.capacity() * sizeof(u32) + self.s_uses.capacity() * sizeof(u64) + self.s_cur64.capacity() * sizeof(u64) + self.s_dset.capacity() * sizeof(u64) + self.s_uset.capacity() * sizeof(u64) + self.s_flow.capacity() * sizeof(u64) + self.s_flow_queued.capacity() * sizeof(bool) + self.s_flow_queue.capacity() * sizeof(u32) + self.s_lo_start.capacity() * sizeof(u32) + self.s_lo_flat.capacity() * sizeof(u32) + self.s_lb_start.capacity() * sizeof(u32) + self.s_lb_flat.capacity() * sizeof(u32) + self.s_omask.capacity() * sizeof(u64) + self.scope.pool.capacity() * 8 + self.kill_keys.capacity() * sizeof(u64) + self.ret_pts.capacity() * sizeof(u32) + self.lv_start.capacity() * sizeof(u32) + self.lv_iv.capacity() * sizeof(u64) + self.rq_range.capacity() * sizeof(u64) + self.rq_pts.capacity() * sizeof(u32) + self.tgt_col.capacity() * sizeof(u32) + self.vt.capacity() * sizeof(u64) + self.vt_used.capacity() * sizeof(u32) + self.s_open.capacity() * sizeof(u32) + self.s_opos.capacity() * sizeof(u32) + self.s_members.capacity() * sizeof(u32) + self.s_flags.capacity() * sizeof(u8) + self.s_touched.capacity() * sizeof(u32) + self.s_ivloc.capacity() * sizeof(u32) + self.s_ivrec.capacity() * sizeof(u64) + self.s_rq.capacity() * sizeof(u32)) as u64;
    }

    pub(package) fn reset(self: &mut Self) {
        self.pwords = 0;
        self.owords = 0;
        self.errs.truncate(0);
        self.flow_pushes = 0;
        self.point_block.truncate(0);
        self.sub_by_point.truncate(0);
        self.oreach.truncate(0);
        self.cuts.truncate(0);
        self.req_cache.truncate(0);
        self.req_have.truncate(0);
        self.issues_blk.truncate(0);
        self.issue_start.truncate(0);
        self.kills_blk.truncate(0);
        self.kill_start.truncate(0);
        self.visit.truncate(0);
        self.visit_dirty.truncate(0);
        self.work.truncate(0);
        self.succs.truncate(0);
        self.scope.reset_to(0, 0);
        self.kill_keys.truncate(0);
        self.ret_pts.truncate(0);
        self.lv_iv.truncate(0);
        self.rq_range.truncate(0);
        self.rq_pts.truncate(0);
        self.tgt_col.truncate(0);
        self.vt_clear();
    }

    /// Solve `b` in place, reusing vector capacities and selecting sparse rows above `SPARSE_MIN_CELLS`.
    /// Ownership: `b`, `f`, and `c` must outlive any follow-up queries on `self`.
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg, lv: &df::Liveness) {
        self.build_rows(b, f, c, lv, f.norigins as u64 * f.npoints as u64 > SPARSE_MIN_CELLS);
    }

    /// Solve `b` in place with explicit `sparse` or dense row representation.
    /// Ownership: `b`, `f`, and `c` must outlive any follow-up queries on `self`.
    pub(package) fn build_rows(
        self: &mut Self,
        b: &ir::CoreBody,
        f: &bf::BodyFacts,
        c: &df::Cfg,
        lv: &df::Liveness,
        sparse: bool,
    ) {
        let s = self;
        s.reset();
        s.sparse = sparse;
        s.b = b;
        s.f = f;
        s.c = c;
        if f.loans.len() == 0 {
            return;
        }
        s.index_points(b, f, c);
        s.origin_live_points(b, f, c, lv);
        s.prepass(b, f);
        s.scope_flow(f, c);
        s.conflicts(b, f);
        s.escapes(b, f);
    }

    const fn body(self: &Self) &ir::CoreBody {
        // Safety: `build_rows` stores valid caller-owned references for the lifetime of active queries.
        return unsafe &*self.b;
    }

    const fn fx(self: &Self) &bf::BodyFacts {
        // Safety: `build_rows` stores valid caller-owned references for the lifetime of active queries.
        return unsafe &*self.f;
    }

    const fn cfg(self: &Self) &df::Cfg {
        // Safety: `build_rows` stores valid caller-owned references for the lifetime of active queries.
        return unsafe &*self.c;
    }

    fn index_points(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg) {
        for bi in 0..c.nblocks {
            let base = f.block_base[bi as usize];
            let mut end = f.npoints;
            if (bi + 1) as usize < f.block_base.len() {
                end = f.block_base[bi as usize + 1];
            }
            for _p in base..end {
                self.point_block.push(bi);
            }
        }
        let n = f.subsets.len();
        self.sub_pt_start.truncate(0);
        self.sub_pt_start.resize_default((f.npoints + 1) as usize);
        for i in 0..n {
            let p = f.subsets.at(i).point;
            self.sub_pt_start.set(p as usize + 1, self.sub_pt_start[p as usize + 1] + 1);
        }
        for p in 0..f.npoints {
            self.sub_pt_start.set(p as usize + 1, self.sub_pt_start[p as usize + 1] + self.sub_pt_start[p as usize]);
        }
        self.s_cur32.truncate(0);
        for p in 0..f.npoints {
            self.s_cur32.push(self.sub_pt_start[p as usize]);
        }
        self.sub_by_point.resize_default(n);
        for i in 0..n {
            let p = f.subsets.at(i).point as usize;
            self.sub_by_point.set(self.s_cur32[p] as usize, i as u32);
            self.s_cur32.set(p, self.s_cur32[p] + 1);
        }
        for i in 0..f.cuts.len() {
            self.cuts.push(f.cuts[i]);
        }
        self.cuts.sort();

        let nb = c.nblocks;
        self.s_ic.truncate(0);
        self.s_kc.truncate(0);
        self.s_ic.resize_default(nb as usize);
        self.s_kc.resize_default(nb as usize);
        for l in 0..f.loans.len() {
            let blk = self.point_block[f.loans.at(l).issued_at as usize] as usize;
            self.s_ic.set(blk, self.s_ic[blk] + 1);
        }
        for k in 0..f.kills.len() {
            let blk = self.point_block[f.kills.at(k).point as usize] as usize;
            self.s_kc.set(blk, self.s_kc[blk] + 1);
        }
        let mut ia: u32 = 0;
        let mut ka: u32 = 0;
        for bi in 0..nb {
            self.issue_start.push(ia);
            self.kill_start.push(ka);
            ia += self.s_ic[bi as usize];
            ka += self.s_kc[bi as usize];
            self.s_ic.set(bi as usize, 0);
            self.s_kc.set(bi as usize, 0);
        }
        self.issue_start.push(ia);
        self.kill_start.push(ka);
        self.issues_blk.resize_default(ia as usize);
        self.kills_blk.resize_default(ka as usize);
        for l in 0..f.loans.len() {
            let blk = self.point_block[f.loans.at(l).issued_at as usize] as usize;
            self.issues_blk.set((self.issue_start[blk] + self.s_ic[blk]) as usize, l as u32);
            self.s_ic.set(blk, self.s_ic[blk] + 1);
        }
        for k in 0..f.kills.len() {
            self.kills_blk.set(k, f.kills.at(k).point as u64 << 32 | f.kills.at(k).loan as u64);
        }
        self.kills_blk.sort();
        if self.sparse {
            for k in 0..f.kills.len() {
                self.kill_keys.push(f.kills.at(k).loan as u64 << 32 | f.kills.at(k).point as u64);
            }
            self.kill_keys.sort();
        }
        for bi in 0..nb {
            let blk = bd.block(bi);
            if blk.term.kind == ir::TM_RETURN {
                self.ret_pts.push(f.block_base[bi as usize] + blk.stmt_len * 2);
            }
        }
    }

    fn origin_live_points(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg, lvr: &df::Liveness) {
        let lw = f.lwords as usize;
        let nl = f.nlive as usize;
        self.s_lo_start.truncate(0);
        self.s_lo_start.resize_default(nl + 1);
        for o in f.nuniversal..f.norigins {
            let l = f.origin_local[o as usize];
            if l != bf::BF_NONE {
                self.s_lo_start.set(l as usize + 1, self.s_lo_start[l as usize + 1] + 1);
            }
        }
        for i in 0..nl {
            self.s_lo_start.set(i + 1, self.s_lo_start[i + 1] + self.s_lo_start[i]);
        }
        self.s_cur32.truncate(0);
        for i in 0..nl {
            self.s_cur32.push(self.s_lo_start[i]);
        }
        self.s_lo_flat.truncate(0);
        self.s_lo_flat.resize_default(self.s_lo_start[nl] as usize);
        for o in f.nuniversal..f.norigins {
            let l = f.origin_local[o as usize] as usize;
            if l as u32 != bf::BF_NONE {
                self.s_lo_flat.set(self.s_cur32[l] as usize, o);
                self.s_cur32.set(l, self.s_cur32[l] + 1);
            }
        }
        self.s_omask.truncate(0);
        self.s_omask.resize_default(lw);
        for l in 0..nl {
            if self.s_lo_start[l] != self.s_lo_start[l + 1] {
                self.s_omask.set(l / 64, self.s_omask[l / 64] | 1u64 << (l & 63) as u64);
            }
        }
        let mut uses = replace(&mut self.s_uses, Vector::<u64>::new());
        uses.truncate(0);
        let mut df: usize = 0;
        for a in 0..f.accesses.len() {
            let ac = *f.accesses.at(a);
            if ac.place == bf::BF_NONE {
                let freed = df < f.dead_free.len() && f.dead_free[df] == a as u32;
                if freed {
                    df += 1;
                }
                if !freed && ac.local != bf::BF_NONE && f.observed[ac.local as usize] {
                    let l = if f.drop_slot[ac.local as usize] != bf::BF_NONE {
                        f.drop_slot[ac.local as usize]
                    } else {
                        ac.local
                    };
                    if (self.s_omask[(l / 64) as usize] >> (l & 63) as u64 & 1u64) != 0 {
                        uses.push(ac.point as u64 << 32 | l as u64);
                    }
                }
                continue;
            }
            let pl = self.body().place(ac.place);
            let ds = f.drop_slot[pl.base as usize];
            if ds != bf::BF_NONE && ac.def {
                uses.push(ac.point as u64 << 32 | ds as u64 | 1u64 << 63);
            } else if ds != bf::BF_NONE && pl.proj_len == 0 && (self.s_omask[(ds / 64) as usize] >> (ds & 63) as u64 & 1u64) != 0 {
                uses.push(ac.point as u64 << 32 | ds as u64);
            }
            if (self.s_omask[(pl.base / 64) as usize] >> (pl.base & 63) as u64 & 1u64) == 0 {
                continue;
            }
            // Bit 63 marks a definition (kills liveness); bit 62 marks copy-out (live at lo2 only).
            let is_def = ac.def;
            let mut enc = ac.point as u64 << 32 | pl.base as u64;
            if is_def {
                enc = enc | 1u64 << 63;
            } else if ac.copy_out {
                enc = enc | 1u64 << 62;
            }
            uses.push(enc);
        }
        let mut np: usize = 0;
        let mut sorted = true;
        for i in 0..uses.len() {
            let pt = (uses[i] >> 32 & 0x3FFFFFFFu64) as usize;
            if pt + 1 > np {
                np = pt + 1;
            } else if pt + 1 < np {
                sorted = false;
            }
        }
        if !sorted {
            let mut at = replace(&mut self.s_cur32, Vector::<u32>::new());
            let mut out = replace(&mut self.s_cur64, Vector::<u64>::new());
            at.truncate(0);
            at.resize_default(np + 1);
            for i in 0..uses.len() {
                let pt = (uses[i] >> 32 & 0x3FFFFFFFu64) as usize;
                at.set(pt + 1, at[pt + 1] + 1);
            }
            for p in 0..np {
                at.set(p + 1, at[p + 1] + at[p]);
            }
            out.truncate(0);
            out.resize_default(uses.len());
            for i in 0..uses.len() {
                let pt = (uses[i] >> 32 & 0x3FFFFFFFu64) as usize;
                out.set(at[pt] as usize, uses[i]);
                at.set(pt, at[pt] + 1);
            }
            self.s_cur32 = at;
            self.s_cur64 = uses;
            uses = out;
        }
        self.s_uses = uses;
        if self.sparse {
            self.live_intervals(bd, f, c, lvr);
        } else {
            self.live_dense(bd, f, c, lvr);
        }
    }

    fn live_dense(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg, lvr: &df::Liveness) {
        self.pwords = (f.npoints + 63) / 64;
        if self.pwords == 0 {
            self.pwords = 1;
        }
        let ninf = f.norigins - f.nuniversal;
        self.live_pts.truncate(0);
        self.live_pts.resize_default((ninf * self.pwords) as usize);
        let lw = f.lwords as usize;
        let nl = f.nlive as usize;
        let uses = replace(&mut self.s_uses, Vector::<u64>::new());
        let mut cur = replace(&mut self.s_cur64, Vector::<u64>::new());
        let mut dset = replace(&mut self.s_dset, Vector::<u64>::new());
        let mut uset = replace(&mut self.s_uset, Vector::<u64>::new());
        let mut dirty = replace(&mut self.s_cur32, Vector::<u32>::new());
        cur.truncate(0);
        dset.truncate(0);
        uset.truncate(0);
        cur.resize_default(lw);
        dset.resize_default(lw);
        uset.resize_default(lw);
        let mut ub: usize = 0;
        for bi in 0..c.nblocks {
            let (base, end) = block_span(f, bi);
            for k in 0..lw {
                cur.set(k, lvr.live_out[bi as usize * lw + k]);
            }
            if bd.block_ref(bi).term.kind == ir::TM_RETURN {
                for r in 0..bd.returns {
                    cur.set((r / 64) as usize, cur[(r / 64) as usize] | 1u64 << (r & 63));
                }
            }
            let first = advance_uses(&uses, &mut ub, base, end);
            let mut wpos = ub;
            let mut p = end;
            while p > base + 1 {
                let hi2 = p - 1;
                let lo2 = p - 2;
                p -= 2;
                let wlo = pair_uses(&uses, first, wpos, lo2);
                dirty.truncate(0);
                let hi_w = wpos;
                let mut i = wlo;
                while i < wpos {
                    let l = (uses[i] & 0xFFFFFFFFu64) as usize;
                    if (uses[i] >> 62 & 1u64) != 0 {
                        i += 1;
                        continue;
                    }
                    if (dset[l / 64] | uset[l / 64]) == 0 {
                        dirty.push((l / 64) as u32);
                    }
                    if uses[i] >> 63 != 0 {
                        dset.set(l / 64, dset[l / 64] | 1u64 << (l & 63) as u64);
                    } else {
                        uset.set(l / 64, uset[l / 64] | 1u64 << (l & 63) as u64);
                    }
                    i += 1;
                }
                wpos = wlo;
                for k in 0..lw {
                    let mut m = (cur[k] | uset[k] | dset[k]) & self.s_omask[k];
                    while m != 0 {
                        let l = k * 64 + m.trailing_zeros();
                        m = m & m - 1u64;
                        if l >= nl {
                            continue;
                        }
                        for oi in self.s_lo_start[l]..self.s_lo_start[l + 1] {
                            let o = self.s_lo_flat[oi as usize];
                            let row = ((o - f.nuniversal) * self.pwords) as usize;
                            self.live_pts.set(
                                row + (lo2 / 64) as usize,
                                self.live_pts[row + (lo2 / 64) as usize] | 1u64 << (lo2 & 63) as u64,
                            );
                            self.live_pts.set(
                                row + (hi2 / 64) as usize,
                                self.live_pts[row + (hi2 / 64) as usize] | 1u64 << (hi2 & 63) as u64,
                            );
                        }
                    }
                }
                for di in 0..dirty.len() {
                    let k = dirty[di] as usize;
                    cur.set(k, cur[k] & ~dset[k] | uset[k]);
                    dset.set(k, 0u64);
                    uset.set(k, 0u64);
                }
                for j in wlo..hi_w {
                    if (uses[j] >> 62 & 1u64) == 0 {
                        continue;
                    }
                    let l = (uses[j] & 0xFFFFFFFFu64) as usize;
                    cur.set(l / 64, cur[l / 64] | 1u64 << (l & 63) as u64);
                    for oi in self.s_lo_start[l]..self.s_lo_start[l + 1] {
                        let o = self.s_lo_flat[oi as usize];
                        let row = ((o - f.nuniversal) * self.pwords) as usize;
                        self.live_pts.set(
                            row + (lo2 / 64) as usize,
                            self.live_pts[row + (lo2 / 64) as usize] | 1u64 << (lo2 & 63) as u64,
                        );
                    }
                }
            }
        }
        self.s_uses = uses;
        self.s_cur64 = cur;
        self.s_dset = dset;
        self.s_uset = uset;
        self.s_cur32 = dirty;
    }

    fn live_intervals(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg, lvr: &df::Liveness) {
        let lw = f.lwords as usize;
        let nl = f.nlive as usize;
        let uses = replace(&mut self.s_uses, Vector::<u64>::new());
        let mut open = replace(&mut self.s_open, Vector::<u32>::new());
        let mut opos = replace(&mut self.s_opos, Vector::<u32>::new());
        let mut members = replace(&mut self.s_members, Vector::<u32>::new());
        let mut flags = replace(&mut self.s_flags, Vector::<u8>::new());
        let mut touched = replace(&mut self.s_touched, Vector::<u32>::new());
        let mut ivloc = replace(&mut self.s_ivloc, Vector::<u32>::new());
        let mut ivrec = replace(&mut self.s_ivrec, Vector::<u64>::new());
        open.truncate(0);
        opos.truncate(0);
        flags.truncate(0);
        open.resize_default(nl);
        opos.resize_default(nl);
        flags.resize_default(nl);
        members.truncate(0);
        ivloc.truncate(0);
        ivrec.truncate(0);
        let mut ub: usize = 0;
        for bi in 0..c.nblocks {
            let (base, end) = block_span(f, bi);
            let first_iv = ivrec.len();
            for k in 0..lw {
                let mut m = lvr.live_out[bi as usize * lw + k] & self.s_omask[k];
                while m != 0 {
                    let l = k * 64 + m.trailing_zeros();
                    m = m & m - 1u64;
                    open.set(l, end);
                    opos.set(l, members.len() as u32);
                    members.push(l as u32);
                }
            }
            if bd.block_ref(bi).term.kind == ir::TM_RETURN {
                for r in 0..bd.returns {
                    let owns = (self.s_omask[(r / 64) as usize] >> (r & 63) as u64 & 1u64) != 0;
                    if owns && open[r as usize] == 0 {
                        open.set(r as usize, end);
                        opos.set(r as usize, members.len() as u32);
                        members.push(r);
                    }
                }
            }
            let first = advance_uses(&uses, &mut ub, base, end);
            let mut wpos = ub;
            let mut p = end;
            while p > base + 1 {
                let hi2 = p - 1;
                let lo2 = p - 2;
                p -= 2;
                let wlo = pair_uses(&uses, first, wpos, lo2);
                touched.truncate(0);
                for i in wlo..wpos {
                    let l = (uses[i] & 0xFFFFFFFFu64) as usize;
                    let bit: u8 = if uses[i] >> 63 != 0 {
                        1
                    } else if (uses[i] >> 62 & 1u64) != 0 {
                        4
                    } else {
                        2
                    };
                    if flags[l] == 0 {
                        touched.push(l as u32);
                    }
                    flags.set(l, flags[l] | bit);
                }
                wpos = wlo;
                for ti in 0..touched.len() {
                    let l = touched[ti] as usize;
                    let fl = flags[l];
                    flags.set(l, 0);
                    if open[l] == 0 {
                        let top = if (fl & 3) != 0 {
                            hi2
                        } else {
                            lo2
                        };
                        open.set(l, top + 1);
                        opos.set(l, members.len() as u32);
                        members.push(l as u32);
                    }
                    if fl == 1 {
                        ivloc.push(l as u32);
                        ivrec.push(lo2 as u64 << 32 | (open[l] - 1) as u64);
                        let last = members[members.len() - 1];
                        members.set(opos[l] as usize, last);
                        opos.set(last as usize, opos[l]);
                        let _ = members.pop();
                        open.set(l, 0);
                    }
                }
            }
            for mi in 0..members.len() {
                let l = members[mi] as usize;
                ivloc.push(l as u32);
                ivrec.push(base as u64 << 32 | (open[l] - 1) as u64);
                open.set(l, 0);
            }
            members.truncate(0);
            let mut i = first_iv;
            let mut j = ivrec.len();
            while i + 1 < j {
                j -= 1;
                ivrec.swap(i, j);
                ivloc.swap(i, j);
                i += 1;
            }
        }
        self.lv_start.truncate(0);
        self.lv_start.resize_default(nl + 1);
        for i in 0..ivloc.len() {
            let l = ivloc[i] as usize;
            self.lv_start.set(l + 1, self.lv_start[l + 1] + 1);
        }
        self.s_cur32.truncate(0);
        for l in 0..nl {
            self.lv_start.set(l + 1, self.lv_start[l + 1] + self.lv_start[l]);
            self.s_cur32.push(self.lv_start[l]);
        }
        self.lv_iv.truncate(0);
        self.lv_iv.resize_default(ivrec.len());
        for i in 0..ivloc.len() {
            let l = ivloc[i] as usize;
            self.lv_iv.set(self.s_cur32[l] as usize, ivrec[i]);
            self.s_cur32.set(l, self.s_cur32[l] + 1);
        }
        self.s_uses = uses;
        self.s_open = open;
        self.s_opos = opos;
        self.s_members = members;
        self.s_flags = flags;
        self.s_touched = touched;
        self.s_ivloc = ivloc;
        self.s_ivrec = ivrec;
    }

    const fn local_live_at(self: &Self, l: u32, p: u32) bool {
        let i0 = self.lv_start[l as usize] as usize;
        let mut lo = i0;
        let mut hi = self.lv_start[l as usize + 1] as usize;
        let key = p as u64 << 32 | 0xFFFFFFFFu64;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.lv_iv[mid] <= key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo > i0 && (self.lv_iv[lo - 1] & 0xFFFFFFFFu64) >= p as u64;
    }

    const fn origin_live_at(self: &Self, o: u32, p: u32) bool {
        let f = self.fx();
        if o < f.nuniversal {
            return true;
        }
        if self.sparse {
            let l = f.origin_local[o as usize];
            return l != bf::BF_NONE && self.local_live_at(l, p);
        }
        let row = ((o - f.nuniversal) * self.pwords) as usize;
        return (*self.live_pts.at(row + (p / 64) as usize) >> (p & 63) as u64 & 1u64) != 0;
    }

    fn prepass(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts) {
        self.subset_sources(f);
        self.reach_targets(bd, f);
    }

    fn subset_sources(self: &mut Self, f: &bf::BodyFacts) {
        let no = f.norigins as usize;
        self.s_lb_start.truncate(0);
        self.s_lb_start.resize_default(no + 1);
        for i in 0..f.subsets.len() {
            let t = f.subsets.at(i).to as usize;
            self.s_lb_start.set(t + 1, self.s_lb_start[t + 1] + 1);
        }
        self.s_ic.truncate(0);
        for o in 0..no {
            self.s_lb_start.set(o + 1, self.s_lb_start[o + 1] + self.s_lb_start[o]);
            self.s_ic.push(self.s_lb_start[o]);
        }
        self.s_lb_flat.truncate(0);
        self.s_lb_flat.resize_default(f.subsets.len());
        for i in 0..f.subsets.len() {
            let e = *f.subsets.at(i);
            self.s_lb_flat.set(self.s_ic[e.to as usize] as usize, e.from);
            self.s_ic.set(e.to as usize, self.s_ic[e.to as usize] + 1);
        }
    }

    fn reach_targets(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts) {
        let no = f.norigins as usize;
        self.tgt_col.truncate(0);
        self.tgt_col.resize_default(no);
        for o in 0..no {
            self.tgt_col.set(o, bf::BF_NONE);
        }
        // Only universal origins and return-slot origins are ever queried as reachability targets.
        let mut ncol: u32 = 0;
        for u in 0..f.nuniversal {
            self.tgt_col.set(u as usize, ncol);
            ncol += 1;
        }
        for r in 0..bd.returns {
            if r as usize < f.local_origin.len() {
                let o = f.local_origin[r as usize];
                if o != bf::BF_NONE && self.tgt_col[o as usize] == bf::BF_NONE {
                    self.tgt_col.set(o as usize, ncol);
                    ncol += 1;
                }
            }
        }
        self.owords = (ncol + 63) / 64;
        if self.owords == 0 {
            self.owords = 1;
        }
        let ow = self.owords as usize;
        self.oreach.resize_default(no * ow);
        let mut queue = replace(&mut self.s_flow_queue, Vector::<u32>::new());
        for t in 0..no {
            let col = self.tgt_col[t];
            if col == bf::BF_NONE {
                continue;
            }
            let w = (col / 64) as usize;
            let bit = 1u64 << (col & 63) as u64;
            self.oreach.set(t * ow + w, self.oreach[t * ow + w] | bit);
            queue.truncate(0);
            queue.push(t as u32);
            while queue.len() != 0 {
                let to = queue[queue.len() - 1] as usize;
                let _ = queue.pop();
                for k in self.s_lb_start[to]..self.s_lb_start[to + 1] {
                    let from = self.s_lb_flat[k as usize] as usize;
                    if (self.oreach[from * ow + w] & bit) == 0 {
                        self.oreach.set(from * ow + w, self.oreach[from * ow + w] | bit);
                        queue.push(from as u32);
                    }
                }
            }
        }
        self.s_flow_queue = queue;
    }

    const fn prereach(self: &Self, from: u32, to: u32) bool {
        let col = self.tgt_col[to as usize];
        if col == bf::BF_NONE {
            panic("the prepass has a column for every asked target");
        }
        return (*self.oreach.at(from as usize * self.owords as usize + (col / 64) as usize) >> (col & 63) as u64 & 1u64) != 0;
    }

    /// Return true if `from` can reach `to` in the point-stripped subset graph (`to` must be a target).
    pub(package) const fn origin_reaches(self: &Self, from: u32, to: u32) bool {
        return from == to || self.prereach(from, to);
    }

    pub(package) const fn cut_at(self: &Self, o: u32, p: u32) bool {
        return switch self.cuts.binary_search(&(o as u64 << 32 | p as u64)) {
            Ok(_) => true,
            Err(_) => false,
        };
    }

    fn scope_flow(self: &mut Self, f: &bf::BodyFacts, c: &df::Cfg) {
        let nb = c.nblocks;
        self.scope.reset_to(f.loans.len() as u32, nb);
        let mut scratch = replace(&mut self.s_flow, Vector::<u64>::new());
        let mut queued = replace(&mut self.s_flow_queued, Vector::<bool>::new());
        let mut queue = replace(&mut self.s_flow_queue, Vector::<u32>::new());
        scratch.truncate(0);
        queued.truncate(0);
        queue.truncate(0);
        queued.resize_default(nb as usize);
        for i in 0..c.rpo.len() {
            queued.set(c.rpo[i] as usize, true);
        }
        for bi in 0..nb {
            if !queued[bi as usize] {
                queue.push(bi);
            }
        }
        for i in 0..c.rpo.len() {
            queue.push(c.rpo[c.rpo.len() - 1 - i]);
        }
        for bi in 0..nb {
            queued.set(bi as usize, true);
        }
        self.flow_pushes = nb;
        let bound = nb as u64 + c.succ.len() as u64 * f.loans.len() as u64;
        while queue.len() != 0 {
            let bi = queue[queue.len() - 1];
            let _ = queue.pop();
            queued.set(bi as usize, false);
            self.transfer_block(bi, bf::BF_NONE, &mut scratch);
            for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                let t = c.succ[s as usize];
                if self.scope.or_scratch(t, &scratch) && !queued[t as usize] {
                    queued.set(t as usize, true);
                    queue.push(t);
                    self.flow_pushes += 1;
                    assert(self.flow_pushes as u64 <= bound, "the loan scope fixpoint stays within its bound");
                }
            }
        }
        self.s_flow = scratch;
        self.s_flow_queued = queued;
        self.s_flow_queue = queue;
    }

    fn transfer_block(self: &mut Self, bi: u32, before: u32, scratch: &mut Vector<u64>) {
        let f = self.fx();
        self.scope.read_row(bi, scratch);
        let mut i = self.issue_start[bi as usize];
        let ie = self.issue_start[bi as usize + 1];
        let mut k = self.kill_start[bi as usize];
        let ke = self.kill_start[bi as usize + 1];
        // Kills before issues at equal points so a same-point kill never erases a fresh issue.
        while i < ie || k < ke {
            let ip: u32 = if i < ie {
                f.loans.at(self.issues_blk[i as usize] as usize).issued_at
            } else {
                bf::BF_NONE
            };
            let kp: u32 = if k < ke {
                (self.kills_blk[k as usize] >> 32) as u32
            } else {
                bf::BF_NONE
            };
            if kp != bf::BF_NONE && (ip == bf::BF_NONE || kp <= ip) {
                if kp >= before {
                    break;
                }
                bits::bit_clear(scratch, (self.kills_blk[k as usize] & 0xFFFFFFFFu64) as u32);
                k += 1;
            } else if ip != bf::BF_NONE {
                if ip >= before {
                    break;
                }
                bits::bit_set(scratch, self.issues_blk[i as usize]);
                i += 1;
            }
        }
    }

    fn point_succs(self: &Self, p: u32, out: &mut Vector<u32>) {
        out.clear();
        let f = self.fx();
        let bi = self.point_block[p as usize];
        let mut end = f.npoints;
        if (bi + 1) as usize < f.block_base.len() {
            end = f.block_base[bi as usize + 1];
        }
        if p + 1 < end {
            out.push(p + 1);
            return;
        }
        for s in self.cfg().succ_start[bi as usize]..self.cfg().succ_start[bi as usize + 1] {
            out.push(f.block_base[self.cfg().succ[s as usize] as usize]);
        }
    }

    fn vt_clear(self: &mut Self) {
        for i in 0..self.vt_used.len() {
            self.vt.set(self.vt_used[i] as usize, 0u64);
        }
        self.vt_used.truncate(0);
    }

    const fn vt_find(self: &Self, k: u64) usize {
        let mask = self.vt.len() - 1;
        let mut i = (k.wrapping_mul(0x9E3779B97F4A7C15u64) >> self.vt_shift as u64) as usize;
        for _ in 0..self.vt.len() {
            let e = self.vt[i];
            if e == 0 || e >> 2 == k {
                return i;
            }
            i = i + 1 & mask;
        }
        assert(false, "the visited set is never full");
        return 0;
    }

    fn vt_grow(self: &mut Self) {
        let mut n = self.vt.len() * 2;
        if n < 64 {
            n = 64;
        }
        let old = replace(&mut self.vt, Vector::<u64>::new());
        self.vt.resize_default(n);
        self.vt_shift = 64 - n.trailing_zeros() as u32;
        for i in 0..self.vt_used.len() {
            let e = old[self.vt_used[i] as usize];
            let slot = self.vt_find(e >> 2);
            self.vt.set(slot, e);
            self.vt_used.set(i, slot as u32);
        }
    }

    // Open-addressed table storing `(key << 2) | (level + 1)`; 0 is empty and `e & 3 > d` skips dominated visits.
    fn vt_mark(self: &mut Self, o: u32, p: u32, d: u32) bool {
        let k = o as u64 << 32 | p as u64;
        let slot = self.vt_find(k);
        let e = self.vt[slot];
        if (e & 3u64) > d as u64 {
            return false;
        }
        if e == 0 {
            self.vt_used.push(slot as u32);
        }
        self.vt.set(slot, k << 2 | d as u64 + 1u64);
        if self.vt_used.len() * 2 > self.vt.len() {
            self.vt_grow();
        }
        return true;
    }

    /// Lazily flood loan `li` through the origin-CFG graph and return its row index for `req_at`.
    pub(package) fn required(self: &mut Self, li: u32) usize {
        // Safety: `build_rows` initializes `self.f` to the caller's live `BodyFacts`.
        let f = unsafe &*self.f;
        if self.req_have.len() == 0 {
            self.req_have.resize_default(f.loans.len());
            if self.sparse {
                self.rq_range.resize_default(f.loans.len());
            } else {
                self.req_cache.resize_default(f.loans.len() * self.pwords as usize);
            }
        }
        let row = if self.sparse {
            li as usize
        } else {
            (li * self.pwords) as usize
        };
        if self.req_have[li as usize] {
            return row;
        }
        self.req_have.set(li as usize, true);
        if self.sparse {
            assert(f.norigins < 1u32 << 30, "a visited-set key leaves room for its level bits");
            self.vt_clear();
            if self.vt.len() == 0 {
                self.vt_grow();
            }
            self.s_rq.truncate(0);
        } else {
            let vwords = ((f.norigins as u64 * f.npoints as u64 * 2 + 63) / 64) as usize;
            self.visit.resize_default(vwords);
            for d in 0..self.visit_dirty.len() {
                self.visit.set(self.visit_dirty[d] as usize, 0u64);
            }
            self.visit_dirty.truncate(0);
        }
        self.work.clear();
        let lo = *f.loans.at(li as usize);
        let self_org = f.local_origin[self.body().place(lo.place).base as usize];
        assert(f.npoints < 1u32 << 30, "a flood node leaves room for its level bits");
        self.work.push(flood_node(lo.origin, lo.issued_at, lo.level));
        let mut succs = replace(&mut self.succs, Vector::<u32>::new());
        while self.work.len() != 0 {
            let node = self.work[self.work.len() - 1];
            let _ = self.work.pop();
            let o = (node >> 32) as u32;
            let p = (node & 0x3FFFFFFFu64) as u32;
            let d = (node >> 30 & 3u64) as u32;
            if self.sparse {
                if !self.vt_mark(o, p, d) {
                    continue;
                }
            } else {
                let bit = (o as u64 * f.npoints as u64 + p as u64) * 2;
                let w = (bit / 64) as usize;
                let sh = bit & 63;
                if (self.visit[w] >> sh & 3u64) > d as u64 {
                    continue;
                }
                if self.visit[w] == 0 {
                    self.visit_dirty.push(w as u32);
                }
                self.visit.set(w, self.visit[w] & ~(3u64 << sh) | d as u64 + 1u64 << sh);
            }
            if self.origin_live_at(o, p) {
                if self.sparse {
                    self.s_rq.push(p);
                } else {
                    self.req_cache.set(
                        row + (p / 64) as usize,
                        self.req_cache[row + (p / 64) as usize] | 1u64 << (p & 63) as u64,
                    );
                }
            }
            // Subset edges step past a redefinition cut to `p + 1`; edges back to the borrowed local's own origin are dropped.
            for i in self.sub_pt_start[p as usize]..self.sub_pt_start[p as usize + 1] {
                let e = *f.subsets.at(self.sub_by_point[i as usize] as usize);
                let nd = bf::sd_level(e.delta, d);
                if e.from == o && nd != bf::SD_DROP as u32 && (self_org == bf::BF_NONE || e.to != self_org) {
                    let mut tp = p;
                    if self.cut_at(e.to, p) {
                        tp = p + 1;
                    }
                    self.work.push(flood_node(e.to, tp, nd));
                }
            }
            self.point_succs(p, &mut succs);
            for s in 0..succs.len() {
                let q = succs[s];
                if q == p + 1 && self.cut_at(o, p) {
                    continue;
                }
                if o < f.nuniversal || self.origin_live_at(o, q) {
                    self.work.push(flood_node(o, q, d));
                }
            }
        }
        self.succs = succs;
        if self.sparse {
            self.s_rq.sort();
            let start = self.rq_pts.len();
            for i in 0..self.s_rq.len() {
                if i == 0 || self.s_rq[i] != self.s_rq[i - 1] {
                    self.rq_pts.push(self.s_rq[i]);
                }
            }
            self.rq_range.set(li as usize, start as u64 << 32 | self.rq_pts.len() as u64);
        }
        return row;
    }

    const fn call_entry(self: &Self, p: u32) bool {
        let bi = self.point_block[p as usize] as usize;
        let blk = self.body().block(bi as u32);
        return blk.term.kind == ir::TM_CALL && self.fx().block_base[bi] + blk.stmt_len * 2 == p;
    }

    pub(package) const fn req_at(self: &Self, row: usize, p: u32) bool {
        if self.sparse {
            let r = self.rq_range[row];
            let mut lo = (r >> 32) as usize;
            let mut hi = (r & 0xFFFFFFFFu64) as usize;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if self.rq_pts[mid] < p {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            return lo < (r & 0xFFFFFFFFu64) as usize && self.rq_pts[lo] == p;
        }
        return (*self.req_cache.at(row + (p / 64) as usize) >> (p & 63) as u64 & 1u64) != 0;
    }

    pub(package) const fn req_word(self: &Self, row: usize, w: u32) u64 {
        return *self.req_cache.at(row + w as usize);
    }

    const fn kind_conflicts(self: &Self, lo: &bf::Loan, ac: &bf::Access) bool {
        if ac.kind == bf::ACC_READ {
            if lo.kind == bf::LK_SHARED {
                return false;
            }
            if lo.kind == bf::LK_RESERVED {
                return lo.activated_at != bf::BF_NONE && ac.point > lo.activated_at;
            }
            return true;
        }
        return true;
    }

    const fn killed_in(self: &Self, li: u32, lo: u32, hi: u32) bool {
        if lo >= hi {
            return false;
        }
        let first = li as u64 << 32 | lo as u64;
        let mut a: usize = 0;
        let mut z = self.kill_keys.len();
        while a < z {
            let mid = a + (z - a) / 2;
            if self.kill_keys[mid] < first {
                a = mid + 1;
            } else {
                z = mid;
            }
        }
        return a < self.kill_keys.len() && self.kill_keys[a] < (li as u64 << 32 | hi as u64);
    }

    /// Return true when loan `li` is in scope at point `p` (sparse-row path; requires `kill_keys`).
    pub(package) const fn in_scope(self: &Self, li: u32, p: u32) bool {
        let f = self.fx();
        let bi = self.point_block[p as usize];
        let base = f.block_base[bi as usize];
        let ip = f.loans.at(li as usize).issued_at;
        if ip >= base && ip < p {
            return !self.killed_in(li, ip + 1, p);
        }
        return self.scope.get(bi, li) && !self.killed_in(li, base, p);
    }

    fn conflicts(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts) {
        let mut scratch = replace(&mut self.s_flow, Vector::<u64>::new());
        let na = f.accesses.len();
        let nl = f.loans.len();
        let bucketed = na * nl >= 1024;
        if bucketed {
            bf::bucket_loans_by_base(bd, &f.loans, &mut self.s_lb_start, &mut self.s_lb_flat, &mut self.s_ic);
        }
        for a in 0..na {
            let ac = *f.accesses.at(a);
            let mut it0: usize = 0;
            let mut it1 = nl;
            let mut scoped = false;
            if bucketed {
                let base = if ac.place == bf::BF_NONE {
                    ac.local as usize
                } else {
                    self.body().place(ac.place).base as usize
                };
                it0 = self.s_lb_start[base] as usize;
                it1 = self.s_lb_start[base + 1] as usize;
            }
            for it in it0..it1 {
                let li = if bucketed {
                    self.s_lb_flat[it] as usize
                } else {
                    it
                };
                let lo = *f.loans.at(li);
                if ac.place == bf::BF_NONE {
                    if lo.through || self.body().place(lo.place).base != ac.local {
                        continue;
                    }
                } else {
                    if ac.point == lo.issued_at || ac.point == lo.activated_at && ac.place == lo.place {
                        continue;
                    }
                    if !self.kind_conflicts(&lo, &ac) {
                        continue;
                    }
                    if !bf::places_conflict(self.body(), lo.place, ac.place) {
                        continue;
                    }
                }
                if !self.sparse {
                    if !scoped {
                        self.transfer_block(self.point_block[ac.point as usize], ac.point, &mut scratch);
                        scoped = true;
                    }
                    if !bits::bit_get(&scratch, li as u32) {
                        continue;
                    }
                } else if !self.in_scope(li as u32, ac.point) {
                    continue;
                }
                let row = self.required(li as u32);
                if !self.req_at(row, ac.point) {
                    continue;
                }
                let mut overwrite = false;
                if ac.kind == bf::ACC_WRITE {
                    if self.sparse {
                        overwrite = self.killed_in(li as u32, ac.point, ac.point + 1);
                    } else {
                        for kk in 0..f.kills.len() {
                            let kl = *f.kills.at(kk);
                            if kl.loan == li as u32 && kl.point == ac.point {
                                overwrite = true;
                            }
                        }
                    }
                }
                // Overwriting a pointer along a deref-projected loan rebinds the pointer without mutating the pointee.
                if overwrite && (lo.deref || ac.place != bf::BF_NONE && self.body().deref_past(
                    lo.place,
                    self.body().place(ac.place).proj_len,
                )) {
                    continue;
                }
                // Activation, overwrite, and call-entry claims conflict only if the loan remains required after the access.
                let claim = (ac.kind == bf::ACC_WRITE || ac.kind == bf::ACC_ACT) && self.call_entry(ac.point);
                if ac.kind == bf::ACC_ACT || overwrite || claim {
                    let mut later = false;
                    if claim && !overwrite {
                        later = self.req_at(row, ac.point + 1);
                    } else {
                        let mut succs = replace(&mut self.succs, Vector::<u32>::new());
                        self.point_succs(ac.point + 1, &mut succs);
                        for k in 0..succs.len() {
                            if self.req_at(row, succs[k]) {
                                later = true;
                            }
                        }
                        self.succs = succs;
                    }
                    if !later {
                        continue;
                    }
                }
                let mut sp = ac.span;
                let mut ak = ac.kind;
                if ac.place == bf::BF_NONE {
                    sp = lo.span;
                    ak = ACC_DEAD;
                }
                self.errs.push(BorrowErr { kind: BE_CONFLICT, acc: ak, loan: li as u32, point: ac.point, span: sp });
            }
        }
        self.s_flow = scratch;
    }

    fn escapes(self: &mut Self, bd: &ir::CoreBody, f: &bf::BodyFacts) {
        for li in 0..f.loans.len() {
            let lo = *f.loans.at(li);
            if lo.through {
                continue;
            }
            let pl = bd.place(lo.place);
            let st = bd.local(pl.base).storage;
            if st == ir::LS_STATIC_REF {
                continue;
            }
            let mut cand = false;
            for u in 0..f.nuniversal {
                if self.prereach(lo.origin, u) && lo.origin != u {
                    cand = true;
                }
            }
            if !cand {
                continue;
            }
            let row = self.required(li as u32);
            for ri in 0..self.ret_pts.len() {
                let p = self.ret_pts[ri];
                if self.req_at(row, p) || self.req_at(row, p + 1) {
                    self.errs.push(BorrowErr { kind: BE_ESCAPE, acc: 0, loan: li as u32, point: p, span: lo.span });
                    break;
                }
            }
        }
    }

    /// Assert that sparse solver `self` and dense solver `d` agree on errors, required points, liveness, and scope.
    pub(package) fn assert_agrees(self: &mut Self, d: &mut Solver) {
        assert(self.sparse && !d.sparse, "one sparse and one dense solve");
        assert(self.errs.len() == d.errs.len(), "sparse and dense rows find as many borrow errors");
        for i in 0..self.errs.len() {
            let a = *self.errs.at(i);
            let b = *d.errs.at(i);
            assert(
                a.kind == b.kind && a.acc == b.acc && a.loan == b.loan && a.point == b.point && a.span.start == b.span.start && a.span.end == b.span.end,
                "sparse and dense rows find the same borrow errors in the same order",
            );
        }
        // Safety: `self` was built via `build_rows` against live `BodyFacts` and `CoreBody`.
        let f = unsafe &*self.f;
        let bd = unsafe &*self.b;
        if f.loans.len() == 0 {
            return;
        }
        for li in 0..f.loans.len() {
            let rs = self.required(li as u32);
            let rd = d.required(li as u32);
            let r = self.rq_range[rs];
            let mut k = (r >> 32) as usize;
            for w in 0..d.pwords {
                let mut m = d.req_word(rd, w);
                while m != 0 {
                    let p = w as usize * 64 + m.trailing_zeros();
                    m = m & m - 1u64;
                    assert(
                        k < (r & 0xFFFFFFFFu64) as usize && self.rq_pts[k] as usize == p,
                        "a required point in both rows",
                    );
                    k += 1;
                }
            }
            assert(k == (r & 0xFFFFFFFFu64) as usize, "no required point only in the sparse row");
        }
        for o in f.nuniversal..f.norigins {
            let l = f.origin_local[o as usize];
            let mut n: u64 = 0;
            for w in 0..d.pwords {
                let mut m = d.live_pts[((o - f.nuniversal) * d.pwords + w) as usize];
                while m != 0 {
                    let p = w * 64 + m.trailing_zeros() as u32;
                    m = m & m - 1u64;
                    assert(l != bf::BF_NONE && self.local_live_at(l, p), "a live point in both rows");
                    n += 1;
                }
            }
            if l != bf::BF_NONE {
                for i in self.lv_start[l as usize]..self.lv_start[l as usize + 1] {
                    let iv = self.lv_iv[i as usize];
                    n -= (iv & 0xFFFFFFFFu64) - (iv >> 32) + 1;
                }
            }
            assert(n == 0, "no live point only in the sparse row");
        }
        for t in 0..f.norigins {
            if self.tgt_col[t as usize] == bf::BF_NONE {
                continue;
            }
            for o in 0..f.norigins {
                assert(self.prereach(o, t) == d.prereach(o, t), "the prepass columns agree");
            }
        }
        let mut start = Vector::<u32>::new();
        let mut flat = Vector::<u32>::new();
        let mut cur = Vector::<u32>::new();
        let mut row = Vector::<u64>::new();
        bf::bucket_loans_by_base(bd, &f.loans, &mut start, &mut flat, &mut cur);
        for a in 0..f.accesses.len() {
            let ac = *f.accesses.at(a);
            let base = if ac.place == bf::BF_NONE {
                ac.local as usize
            } else {
                bd.place(ac.place).base as usize
            };
            d.transfer_block(d.point_block[ac.point as usize], ac.point, &mut row);
            for it in start[base]..start[base + 1] {
                let li = flat[it as usize];
                assert(
                    self.in_scope(li, ac.point) == bits::bit_get(&row, li),
                    "the in-scope query matches the block replay",
                );
            }
        }
    }
}

/// Dense `[nloans x pwords]` bitset of required program points computed by `solve_reference`.
pub(package) struct RefResult {
    pub(package) required: Vector<u64>,
    pub(package) pwords: u32, // 64-bit words per loan row
}

/// Unoptimized full product-graph reference solver used by tests to validate `Solver::required`.
pub(package) fn solve_reference(b: &ir::CoreBody, f: &bf::BodyFacts, c: &df::Cfg, lv: &df::Liveness) RefResult {
    let sv = solve(b, f, c, lv);
    let mut pwords = (f.npoints + 63) / 64;
    if pwords == 0 {
        pwords = 1;
    }
    let mut r = RefResult { required: Vector::<u64>::new(), pwords: pwords };
    for li in 0..f.loans.len() {
        let lo = *f.loans.at(li);
        let mut seen = Vector::<u64>::new();
        let vwords = ((f.norigins as u64 * f.npoints as u64 * 4 + 63) / 64) as usize;
        seen.resize_default(vwords);
        let mut req = Vector::<u64>::new();
        req.resize_default(pwords as usize);
        let mut work = Vector::<u64>::new();
        let self_org = f.local_origin[b.place(lo.place).base as usize];
        work.push(flood_node(lo.origin, lo.issued_at, lo.level));
        let mut succs = Vector::<u32>::new();
        while work.len() != 0 {
            let node = work[work.len() - 1];
            let _ = work.pop();
            let o = (node >> 32) as u32;
            let p = (node & 0x3FFFFFFFu64) as u32;
            let d = (node >> 30 & 3u64) as u32;
            let bit = (o as u64 * f.npoints as u64 + p as u64) * 4 + d as u64;
            if (seen[(bit / 64) as usize] & 1u64 << (bit & 63)) != 0 {
                continue;
            }
            seen.set((bit / 64) as usize, seen[(bit / 64) as usize] | 1u64 << (bit & 63));
            if sv.origin_live_at(o, p) {
                req.set((p / 64) as usize, req[(p / 64) as usize] | 1u64 << (p & 63) as u64);
            }
            for i in 0..f.subsets.len() {
                let e = *f.subsets.at(i);
                let nd = bf::sd_level(e.delta, d);
                if e.point == p && e.from == o && nd != bf::SD_DROP as u32 && (self_org == bf::BF_NONE || e.to != self_org) {
                    let mut tp = p;
                    if sv.cut_at(e.to, p) {
                        tp = p + 1;
                    }
                    work.push(flood_node(e.to, tp, nd));
                }
            }
            sv.point_succs(p, &mut succs);
            for s in 0..succs.len() {
                let q = succs[s];
                if q == p + 1 && sv.cut_at(o, p) {
                    continue;
                }
                if o < f.nuniversal || sv.origin_live_at(o, q) {
                    work.push(flood_node(o, q, d));
                }
            }
        }
        for w in 0..pwords {
            r.required.push(req[w as usize]);
        }
    }
    return r;
}

const fn block_span(f: &bf::BodyFacts, bi: u32) (u32, u32) {
    let base = f.block_base[bi as usize];
    let end = if (bi + 1) as usize < f.block_base.len() {
        f.block_base[bi as usize + 1]
    } else {
        f.npoints
    };
    return (base, end);
}

const fn advance_uses(uses: &Vector<u64>, ub: &mut usize, base: u32, end: u32) usize {
    while *ub < uses.len() && (uses[*ub] >> 32 & 0x3FFFFFFFu64) < base as u64 {
        *ub += 1;
    }
    let first = *ub;
    while *ub < uses.len() && (uses[*ub] >> 32 & 0x3FFFFFFFu64) < end as u64 {
        *ub += 1;
    }
    return first;
}

const fn pair_uses(uses: &Vector<u64>, first: usize, wpos: usize, lo2: u32) usize {
    let mut wlo = wpos;
    while wlo > first && (uses[wlo - 1] >> 32 & 0x3FFFFFFFu64) >= lo2 as u64 {
        wlo -= 1;
    }
    return wlo;
}

lemma loans_flood_node_roundtrip(o: u32, p: u32, d: u32)
    requires d <= 2 && p < 1u32 << 30
    ensures (flood_node(o, p, d) >> 32) as u32 == o
    ensures (flood_node(o, p, d) >> 30 & 3u64) as u32 == d
    ensures (flood_node(o, p, d) & 0x3FFFFFFFu64) as u32 == p
{}

lemma loans_flood_node_injective(o1: u32, p1: u32, d1: u32, o2: u32, p2: u32, d2: u32)
    requires d1 <= 2 && d2 <= 2 && p1 < 1u32 << 30 && p2 < 1u32 << 30
    requires flood_node(o1, p1, d1) == flood_node(o2, p2, d2)
    ensures o1 == o2 && p1 == p2 && d1 == d2
{}

spec fn loan_kind_conflicts(loan_kind: u8, activated_at: u32, acc_kind: u8, acc_point: u32) bool {
    return if acc_kind == bf::ACC_READ {
        if loan_kind == bf::LK_SHARED {
            false
        } else if loan_kind == bf::LK_RESERVED {
            activated_at != bf::BF_NONE && acc_point > activated_at
        } else {
            true
        }
    } else {
        true
    };
}

lemma loans_conflict_rules(loan_kind: u8, act: u32, acc_kind: u8, pt: u32)
    ensures !loan_kind_conflicts(bf::LK_SHARED, act, bf::ACC_READ, pt)
    ensures loan_kind_conflicts(bf::LK_MUT, act, acc_kind, pt)
    ensures loan_kind_conflicts(bf::LK_CAP, act, acc_kind, pt)
    ensures acc_kind != bf::ACC_READ ==> loan_kind_conflicts(loan_kind, act, acc_kind, pt)
    ensures act == bf::BF_NONE || pt <= act ==> !loan_kind_conflicts(bf::LK_RESERVED, act, bf::ACC_READ, pt)
    ensures act != bf::BF_NONE && pt > act ==> loan_kind_conflicts(bf::LK_RESERVED, act, bf::ACC_READ, pt)
{}

lemma loans_scope_transfer_sound(in1: u64, in2: u64, kills: u64, issues: u64)
    requires (in1 & ~in2) == 0u64
    ensures ((in1 & ~kills | issues) & ~(in2 & ~kills | issues)) == 0u64
    ensures (issues & ~(in1 & ~kills | issues)) == 0u64
    ensures ((in1 & ~kills | issues) & (kills & ~issues)) == 0u64
{}

lemma loans_scope_flow_bound(old_w: u64, add_w: u64)
    ensures (old_w & ~(old_w | add_w)) == 0u64
    ensures (old_w | add_w) != old_w == ((add_w & ~old_w) != 0u64)
    ensures (old_w | add_w | add_w) == (old_w | add_w)
{}
