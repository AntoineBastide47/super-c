// Post-pass codegen verifier: validates register allocation live-range non-interference (`Live::assign`)
// and stack-slot alignment / non-overlap (`Live::place_slots`, `color_multi_slots`). Gated by
// `SC_CG_VERIFY` in the generators (checked once per generator and reusing `Scratch` with zero
// per-body allocations) and exercised directly by unit tests.
import lir::ir as *;
import codegen::live as lv;
import stdlib;

/// Whether runtime post-pass codegen verification (`SC_CG_VERIFY`) is enabled.
pub(package) fn enabled() bool {
    return stdlib::getenv("SC_CG_VERIFY") != null;
}

/// Reusable scratch buffers for `verify_reg_plan_with` and `verify_slot_layout_with`: stays empty
/// (zero allocations) when `SC_CG_VERIFY` is disabled, and uses `O(np + ni + ns)` space when active.
pub(package) struct Scratch {
    gen: u32,
    val_st: Vector<u32>,
    need_st: Vector<u32>,
    need_id: Vector<u32>,
    need_vals: Vector<u32>,
    dup_mask: Vector<u64>,
    vseg_at: Vector<u32>,
    vseg_cur: Vector<u32>,
    vseg_s: Vector<u32>,
    rd_at: Vector<u32>,
    rd_cur: Vector<u32>,
    rd_blk: Vector<u32>,
    rd_last: Vector<u32>,
    rd_seen: Vector<u32>,
    in_st: Vector<u32>,
    out_st: Vector<u32>,
    last_st: Vector<u32>,
    last_i: Vector<u32>,
    work: Vector<u32>,
    succ: Vector<u32>,
    dup_at: Vector<u32>,
    dup_cur: Vector<u32>,
    dup_r: Vector<u8>,
    dup_lo: Vector<u32>,
    dup_hi: Vector<u32>,
}

extend Scratch {
    pub(package) const fn new() Scratch {
        return Scratch {};
    }

    fn next_stamp(self: &mut Self) u32 {
        if self.gen >= 0xF0000000 {
            self.gen = 0;
            fill(&mut self.val_st, self.val_st.len(), 0);
            fill(&mut self.need_st, self.need_st.len(), 0);
            fill(&mut self.in_st, self.in_st.len(), 0);
            fill(&mut self.out_st, self.out_st.len(), 0);
            fill(&mut self.last_st, self.last_st.len(), 0);
        }
        self.gen += 1;
        return self.gen;
    }

    fn ensure_vals(self: &mut Self, n: usize) {
        if self.val_st.len() < n {
            self.val_st.resize_default(n);
            self.need_st.resize_default(n);
            self.need_id.resize_default(n);
        }
    }

    fn ensure_blks(self: &mut Self, n: usize) {
        if self.in_st.len() < n {
            self.in_st.resize_default(n);
            self.out_st.resize_default(n);
            self.last_st.resize_default(n);
            self.last_i.resize_default(n);
        }
    }
}

/// The union of all register classes `sets` permits a segment to hold.
pub(package) const fn allowed_regs(sets: lv::Sets) u64 {
    return sets.xc | sets.xs | sets.xw | sets.vc | sets.vs | sets.xa | sets.vu;
}

/// Whether two inclusive half-instruction intervals `[lo1, hi1]` and `[lo2, hi2]` share a point.
pub(package) const fn half_intervals_overlap(lo1: u32, hi1: u32, lo2: u32, hi2: u32) bool
    ensures |r| r == (lo1 <= hi2 && lo2 <= hi1)
    ensures |r| !(lo1 <= hi1 && lo2 <= hi2) || !r == (hi1 < lo2 || hi2 < lo1)
{
    return lo1 <= hi2 && lo2 <= hi1;
}

/// Whether two half-open stack byte ranges `[o1, o1 + s1)` and `[o2, o2 + s2)` share a byte.
pub(package) const fn byte_ranges_overlap(o1: u32, s1: u32, o2: u32, s2: u32) bool
    ensures |r| r == (s1 != 0 && s2 != 0 && o1 as u64 < o2 as u64 + s2 as u64 && o2 as u64 < o1 as u64 + s1 as u64)
    ensures |r| !(s1 == 0 || s2 == 0) || !r
    ensures |r| r || s1 == 0 || s2 == 0 || o1 as u64 + s1 as u64 <= o2 as u64 || o2 as u64 + s2 as u64 <= o1 as u64
{
    return s1 != 0 && s2 != 0 && o1 as u64 < o2 as u64 + s2 as u64 && o2 as u64 < o1 as u64 + s1 as u64;
}

/// Whether a stack slot at offset `off` of `size` bytes and power-of-two alignment `al` lies within
/// `[at, top]` and is aligned to `al`.
pub(package) const fn slot_in_frame(off: u32, size: u32, al: u32, at: u32, top: u32) bool
    ensures |r| !r || al != 0 && (al & al - 1) == 0 && off >= at && (off & al - 1) == 0 && off as u64 + size as u64 <= top as u64
{
    return al != 0 && (al & al - 1) == 0 && off >= at && (off & al - 1) == 0 && off as u64 + size as u64 <= top as u64;
}

// Whether any segment of value `u` in `sc.vseg_s[sc.vseg_at[u]..sc.vseg_at[u + 1]]` holds its
// register in layout position `q`.
const fn vseg_holds(lv: &lv::Live, sc: &Scratch, u: usize, q: u32) bool {
    let a = sc.vseg_at[u] as usize;
    let z = sc.vseg_at[u + 1] as usize;
    for i in a..z {
        let s = sc.vseg_s[i] as usize;
        if q >= lv.seg_a[s] && q <= lv.seg_b[s] && lv.gpool[(lv.seg_at[s] + q - lv.seg_a[s]) as usize] {
            return true;
        }
    }
    return false;
}

/// Convenience wrapper for unit tests: verify the register plan with a fresh `Scratch`.
pub(package) fn verify_reg_plan(b: &Body, lv: &lv::Live, sets: lv::Sets) str<'static> {
    let mut sc = Scratch::new();
    return verify_reg_plan_with(b, lv, sets, &mut sc);
}

/// Verify the register segment plan produced by `Live::assign` on body `b` under register sets `sets`,
/// reusing `sc` across bodies. Returns `""` when every structural, CSR, register-set, cross-block
/// continuity, and half-position non-interference check passes, or the first violated invariant.
pub(package) fn verify_reg_plan_with(b: &Body, lv: &lv::Live, sets: lv::Sets, sc: &mut Scratch) str<'static> {
    let ns = lv.seg_x.len();
    if lv.seg_a.len() != ns || lv.seg_b.len() != ns || lv.seg_r.len() != ns || lv.seg_at.len() != ns {
        return "seg-table-len";
    }
    if ns == 0 {
        return "";
    }
    let np = lv.order.len();
    if lv.sin_at.len() != np + 1 || lv.base.len() != np + 1 || lv.bmask.len() != np {
        return "seg-layout-len";
    }
    if lv.sin_at[0] != 0 || lv.sin_at[np] as usize != lv.sin.len() {
        return "sin-bounds";
    }
    for q in 0..np {
        if lv.sin_at[q] > lv.sin_at[q + 1] || lv.base[q] > lv.base[q + 1] {
            return "sin-or-base-order";
        }
    }
    let allowed = allowed_regs(sets);
    let nv_max = lv.def_blk.len();
    for s in 0..ns {
        let a = lv.seg_a[s];
        let bb = lv.seg_b[s];
        let r = lv.seg_r[s];
        if a > bb || bb as usize >= np {
            return "seg-range";
        }
        if r >= 64 || (allowed & 1u64 << r as u64) == 0 {
            return "seg-reg-invalid";
        }
        let span = (bb - a + 1) as u64;
        if lv.seg_at[s] as u64 + span > lv.gpool.len() as u64 {
            return "seg-gpool-range";
        }
        if lv.seg_x[s] as usize >= nv_max {
            return "seg-value-range";
        }
    }

    sc.ensure_vals(nv_max);
    sc.ensure_blks(np);
    fill(&mut sc.dup_mask, np, 0);
    let need_st = sc.next_stamp();
    sc.need_vals.truncate(0);
    fill(&mut sc.dup_at, np + 1, 0);
    let mut dup_total: u32 = 0;

    // Pass 2: validate `sin`, `gpool`, `bmask`, O(1) duplicate-value check, and detect blocks where
    // two or more segments share a physical register (`dup_mask[q]`).
    for q in 0..np {
        let s0 = lv.sin_at[q] as usize;
        let s1 = lv.sin_at[q + 1] as usize;
        let q_st = sc.next_stamp();
        let mut seen_regs: u64 = 0;
        let mut dup_regs: u64 = 0;
        for idx in s0..s1 {
            let s = lv.sin[idx];
            if s as usize >= ns {
                return "sin-seg-range";
            }
            if q as u32 < lv.seg_a[s as usize] || q as u32 > lv.seg_b[s as usize] {
                return "sin-seg-span";
            }
            if !lv.gpool[(lv.seg_at[s as usize] + q as u32 - lv.seg_a[s as usize]) as usize] {
                return "sin-gpool-false";
            }
            let r = lv.seg_r[s as usize];
            let bit = 1u64 << r as u64;
            if (lv.bmask[q] & bit) == 0 {
                return "bmask-missing-reg";
            }
            let x = lv.seg_x[s as usize] as usize;
            if sc.val_st[x] == q_st {
                return "dup-value-in-block";
            }
            sc.val_st[x] = q_st;
            dup_regs |= seen_regs & bit;
            seen_regs |= bit;
        }
        sc.dup_mask[q] = dup_regs;
        if dup_regs != 0 {
            let mut cnt: u32 = 0;
            for idx in s0..s1 {
                let s = lv.sin[idx] as usize;
                let bit = 1u64 << lv.seg_r[s] as u64;
                if (dup_regs & bit) != 0 {
                    cnt += 1;
                    let x = lv.seg_x[s] as usize;
                    if sc.need_st[x] != need_st {
                        sc.need_st[x] = need_st;
                        sc.need_id[x] = sc.need_vals.len() as u32;
                        sc.need_vals.push(x as u32);
                    }
                }
            }
            sc.dup_at[q] = dup_total;
            dup_total += cnt;
        } else {
            sc.dup_at[q] = dup_total;
        }
    }
    sc.dup_at[np] = dup_total;

    // Also include segmented values without a stack home (`!seg_mem[x]`) for cross-block continuity.
    if np > 1 {
        for s in 0..ns {
            let x = lv.seg_x[s] as usize;
            if !lv.seg_mem[x] && sc.need_st[x] != need_st {
                sc.need_st[x] = need_st;
                sc.need_id[x] = sc.need_vals.len() as u32;
                sc.need_vals.push(x as u32);
            }
        }
    }

    let n_need = sc.need_vals.len();
    if n_need == 0 {
        return "";
    }

    // Build compact CSR of segments per tracked value (`vseg_at`/`vseg_s`).
    fill(&mut sc.vseg_at, n_need + 1, 0);
    for s in 0..ns {
        let x = lv.seg_x[s] as usize;
        if sc.need_st[x] == need_st {
            sc.vseg_at[sc.need_id[x] as usize + 1] += 1;
        }
    }
    for u in 0..n_need {
        sc.vseg_at[u + 1] += sc.vseg_at[u];
    }
    let vseg_n = sc.vseg_at[n_need] as usize;
    fill(&mut sc.vseg_s, vseg_n, 0);
    sc.vseg_cur.truncate(0);
    sc.vseg_cur.extend_copy(&sc.vseg_at);
    for s in 0..ns {
        let x = lv.seg_x[s] as usize;
        if sc.need_st[x] == need_st {
            let u = sc.need_id[x] as usize;
            let pos = sc.vseg_cur[u] as usize;
            sc.vseg_s[pos] = s as u32;
            sc.vseg_cur[u] = pos as u32 + 1;
        }
    }

    // Build compact CSR of read blocks `(q, last_inst)` for tracked values in two linear scans over
    // body instructions + edge arguments (no `n_need * np` dense table).
    fill(&mut sc.rd_at, n_need + 1, 0);
    fill(&mut sc.rd_seen, n_need, NONE);
    for q in 0..np {
        let k = lv.order[q];
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len {
            let ua = lv.ua[i as usize];
            let un = lv.un[i as usize];
            for j in ua..ua + un {
                let x = lv.vix(b, lv.uv[j as usize]);
                if x != NONE && x as usize < nv_max && sc.need_st[x as usize] == need_st {
                    let u = sc.need_id[x as usize] as usize;
                    if sc.rd_seen[u] != q as u32 {
                        sc.rd_seen[u] = q as u32;
                        sc.rd_at[u + 1] += 1;
                    }
                }
            }
        }
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        for e in 0..edge_count(tm) {
            let ed = edge_of(b, tm, e);
            for j in 0..b.edge_nargs(ed) {
                let x = lv.vix(b, lv.arg(b, ed, j));
                if x != NONE && x as usize < nv_max && sc.need_st[x as usize] == need_st {
                    let u = sc.need_id[x as usize] as usize;
                    if sc.rd_seen[u] != q as u32 {
                        sc.rd_seen[u] = q as u32;
                        sc.rd_at[u + 1] += 1;
                    }
                }
            }
        }
    }
    for u in 0..n_need {
        sc.rd_at[u + 1] += sc.rd_at[u];
    }
    let rd_n = sc.rd_at[n_need] as usize;
    fill(&mut sc.rd_blk, rd_n, 0);
    fill(&mut sc.rd_last, rd_n, 0);
    sc.rd_cur.truncate(0);
    sc.rd_cur.extend_copy(&sc.rd_at);
    fill(&mut sc.rd_seen, n_need, NONE);
    for q in 0..np {
        let k = lv.order[q];
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len {
            let ua = lv.ua[i as usize];
            let un = lv.un[i as usize];
            for j in ua..ua + un {
                let x = lv.vix(b, lv.uv[j as usize]);
                if x != NONE && x as usize < nv_max && sc.need_st[x as usize] == need_st {
                    let u = sc.need_id[x as usize] as usize;
                    if sc.rd_seen[u] != q as u32 {
                        sc.rd_seen[u] = q as u32;
                        let p = sc.rd_cur[u] as usize;
                        sc.rd_blk[p] = q as u32;
                        sc.rd_last[p] = i;
                        sc.rd_cur[u] = p as u32 + 1;
                    } else {
                        sc.rd_last[sc.rd_cur[u] as usize - 1] = i;
                    }
                }
            }
        }
        let ti = bk.start + bk.len - 1;
        let tm = b.insts[ti as usize];
        for e in 0..edge_count(tm) {
            let ed = edge_of(b, tm, e);
            for j in 0..b.edge_nargs(ed) {
                let x = lv.vix(b, lv.arg(b, ed, j));
                if x != NONE && x as usize < nv_max && sc.need_st[x as usize] == need_st {
                    let u = sc.need_id[x as usize] as usize;
                    if sc.rd_seen[u] != q as u32 {
                        sc.rd_seen[u] = q as u32;
                        let p = sc.rd_cur[u] as usize;
                        sc.rd_blk[p] = q as u32;
                        sc.rd_last[p] = ti;
                        sc.rd_cur[u] = p as u32 + 1;
                    } else {
                        sc.rd_last[sc.rd_cur[u] as usize - 1] = ti;
                    }
                }
            }
        }
    }

    if dup_total != 0 {
        fill(&mut sc.dup_r, dup_total as usize, 0);
        fill(&mut sc.dup_lo, dup_total as usize, 0);
        fill(&mut sc.dup_hi, dup_total as usize, 0);
        sc.dup_cur.truncate(0);
        sc.dup_cur.extend_copy(&sc.dup_at);
    }

    // Per tracked value `u`: run sparse O(live blocks) stamp-based backward BFS, check cross-block
    // continuity for `!seg_mem` values, and emit `(r, lo, hi)` entries for any shared-register blocks.
    let ni = b.insts.len() as u32;
    let nv = ni + b.params.len() as u32;
    for u in 0..n_need {
        let x = sc.need_vals[u];
        let db = lv.def_blk[x as usize];
        let dp = if db != NONE {
            lv.pos[db as usize]
        } else {
            NONE
        };
        let st = sc.next_stamp();
        sc.work.truncate(0);
        let r0 = sc.rd_at[u] as usize;
        let r1 = sc.rd_at[u + 1] as usize;
        for ri in r0..r1 {
            let q = sc.rd_blk[ri];
            sc.last_st[q as usize] = st;
            sc.last_i[q as usize] = sc.rd_last[ri];
            if q != dp {
                sc.in_st[q as usize] = st;
                sc.work.push(q);
            }
        }
        let mut head: usize = 0;
        while head < sc.work.len() {
            let q = sc.work[head];
            head += 1;
            let k = lv.order[q as usize] as usize;
            for pi in lv.pat[k]..lv.pat[k + 1] {
                let pr = lv.preds[pi as usize];
                let pp = lv.pos[pr as usize];
                if pp == NONE {
                    continue;
                }
                sc.out_st[pp as usize] = st;
                if pp != dp && sc.in_st[pp as usize] != st {
                    sc.in_st[pp as usize] = st;
                    sc.work.push(pp);
                }
            }
        }

        // Cross-block continuity: if `x` has no stack home (`!seg_mem`), every block `q` where `x`
        // is live-in and reached from a predecessor holding `x` must also hold `x` in a segment.
        if !lv.seg_mem[x as usize] && sc.work.len() != 0 {
            for wi in 0..sc.work.len() {
                let q = sc.work[wi];
                if vseg_holds(lv, sc, u, q) {
                    continue;
                }
                let k = lv.order[q as usize] as usize;
                for pi in lv.pat[k]..lv.pat[k + 1] {
                    let pr = lv.preds[pi as usize];
                    let pp = lv.pos[pr as usize];
                    if pp != NONE && vseg_holds(lv, sc, u, pp) {
                        return "live-in-missing-home";
                    }
                }
            }
        }

        // Emit exact `(r, lo, hi)` only for blocks `q` where `x`'s register is shared by >= 2 segments.
        if dup_total != 0 {
            let va = sc.vseg_at[u] as usize;
            let vz = sc.vseg_at[u + 1] as usize;
            for vi in va..vz {
                let s = sc.vseg_s[vi] as usize;
                let r = lv.seg_r[s];
                let bit = 1u64 << r as u64;
                let sa = lv.seg_a[s];
                let sb = lv.seg_b[s];
                let gat = lv.seg_at[s];
                for q in sa..sb + 1 {
                    if (sc.dup_mask[q as usize] & bit) == 0 || !lv.gpool[(gat + q - sa) as usize] {
                        continue;
                    }
                    let bk = b.blocks[lv.order[q as usize] as usize];
                    let p0 = 2 * lv.base[q as usize];
                    let p1 = 2 * lv.base[q as usize + 1] - 1;
                    let lo = if q == dp && x < ni {
                        2 * (lv.base[q as usize] + x - bk.start) + 1
                    } else if q == dp && x >= nv && (x - nv) as usize < lv.flag_inst.len() {
                        2 * (lv.base[q as usize] + lv.flag_inst[(x - nv) as usize] - bk.start) + 1
                    } else {
                        p0
                    };
                    let hi = if sc.out_st[q as usize] == st {
                        p1
                    } else if sc.last_st[q as usize] == st {
                        let l = sc.last_i[q as usize];
                        2 * (lv.base[q as usize] + l - bk.start) + (!lv.over(b, x, l)) as u32
                    } else {
                        lo
                    };
                    if lo > hi {
                        return "seg-interval-order";
                    }
                    let idx = sc.dup_cur[q as usize] as usize;
                    sc.dup_r[idx] = r;
                    sc.dup_lo[idx] = lo;
                    sc.dup_hi[idx] = hi;
                    sc.dup_cur[q as usize] = idx as u32 + 1;
                }
            }
        }
    }

    // Check pairwise half-position non-interference ONLY in blocks with shared registers.
    if dup_total != 0 {
        for q in 0..np {
            let d0 = sc.dup_at[q] as usize;
            let d1 = sc.dup_at[q + 1] as usize;
            if d1 - d0 < 2 {
                continue;
            }
            for i in d0..d1 {
                let ra = sc.dup_r[i];
                let loa = sc.dup_lo[i];
                let hia = sc.dup_hi[i];
                for j in i + 1..d1 {
                    if ra == sc.dup_r[j] && half_intervals_overlap(loa, hia, sc.dup_lo[j], sc.dup_hi[j]) {
                        return "reg-interference";
                    }
                }
            }
        }
    }
    return "";
}

/// Convenience wrapper for unit tests: verify stack-slot layout with a fresh `Scratch`.
pub(package) fn verify_slot_layout(b: &Body, lv: &lv::Live, at: u32, top: u32, off: &Vector<u32>) str<'static> {
    let mut sc = Scratch::new();
    return verify_slot_layout_with(b, lv, at, top, off, &mut sc);
}

/// Verify stack-slot alignment, frame bounds, and pairwise non-overlap for the offsets `off`
/// produced by `Live::place_slots` (both single-block and multi-block coloring paths), reusing `sc`.
pub(package) fn verify_slot_layout_with(b: &Body, lv: &lv::Live, at: u32, top: u32, off: &Vector<u32>, sc: &mut Scratch) str<
    'static
> {
    let ns = b.slots.len();
    if off.len() != ns || lv.slot_al.len() != ns {
        return "slot-table-len";
    }
    if top < at {
        return "slot-frame-order";
    }
    for k in 0..ns {
        let al = lv.slot_al[k];
        if al == 0 {
            continue;
        }
        let min_al = 1u32 << b.slots[k].align_log2 as u32;
        if al < min_al || !slot_in_frame(off[k], b.slots[k].size, al, at, top) {
            return "slot-align-or-bounds";
        }
    }
    if ns <= 1 {
        return "";
    }
    let sp = &lv.spans;
    if sp.multi_colored {
        // Independently validate the multi-block dataflow fixpoint (`born`, `need`) over reachable blocks.
        let nb = b.blocks.len();
        let m = sp.c_slot.len();
        let wcnt = (m + 63) / 64;
        for r in 0..nb {
            let k = sp.rpo_blk[r];
            if k == NONE {
                continue;
            }
            let kb = k as usize * wcnt;
            let p0 = lv.pat[k as usize] as usize;
            let p1 = lv.pat[k as usize + 1] as usize;
            let bk = b.blocks[k as usize];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut sc.succ);
            for w in 0..wcnt {
                let bi = sp.born_in[kb + w];
                let bo = sp.born_out[kb + w];
                for pi in p0..p1 {
                    let pr = lv.preds[pi] as usize;
                    if lv.rpo[pr] != NONE && lv.pos[pr] != NONE && (sp.born_out[pr * wcnt + w] & ~bi) != 0 {
                        return "slot-born-in-incomplete";
                    }
                }
                if ((bi | sp.has_write[kb + w]) & ~bo) != 0 {
                    return "slot-born-out-incomplete";
                }
                let ni = sp.need_in[kb + w];
                let no = sp.need_out[kb + w];
                for e in 0..sc.succ.len() {
                    let s = b.edge_target(sc.succ[e]) as usize;
                    if lv.rpo[s] != NONE && lv.pos[s] != NONE && (sp.need_in[s * wcnt + w] & ~no) != 0 {
                        return "slot-need-out-incomplete";
                    }
                }
                if ((sp.up_read[kb + w] | no & ~sp.kill[kb + w]) & ~ni) != 0 {
                    return "slot-need-in-incomplete";
                }
            }
        }
        for a in 0..ns {
            if lv.slot_al[a] == 0 {
                continue;
            }
            for c in a + 1..ns {
                if lv.slot_al[c] == 0 {
                    continue;
                }
                if !byte_ranges_overlap(off[a], b.slots[a].size, off[c], b.slots[c].size) {
                    continue;
                }
                if sp.esc[a] || sp.esc[c] || sp.blk[a] == NONE || sp.blk[c] == NONE {
                    return "slot-overlap-escaped";
                }
                let ca = sp.c_id[a];
                let cc = sp.c_id[c];
                if ca == NONE || cc == NONE || ca as usize >= m || cc as usize >= m {
                    return "slot-overlap-uncolored";
                }
                let wa = (ca >> 6) as usize;
                let ba = 1u64 << (ca & 63) as u64;
                let wc = (cc >> 6) as usize;
                let bc = 1u64 << (cc & 63) as u64;
                for r in 0..nb {
                    let k = sp.rpo_blk[r];
                    if k == NONE {
                        continue;
                    }
                    let kb = k as usize * wcnt;
                    let a_in = (sp.born_in[kb + wa] & sp.need_in[kb + wa] & ba) != 0;
                    let c_in = (sp.born_in[kb + wc] & sp.need_in[kb + wc] & bc) != 0;
                    if a_in && c_in {
                        return "slot-overlap-live-in";
                    }
                    let a_out = (sp.born_out[kb + wa] & sp.need_out[kb + wa] & ba) != 0;
                    let c_out = (sp.born_out[kb + wc] & sp.need_out[kb + wc] & bc) != 0;
                    if a_out && c_out {
                        return "slot-overlap-live-out";
                    }
                    let a0 = sp.blk_at[k as usize] as usize;
                    let a1 = sp.blk_at[k as usize + 1] as usize;
                    let mut ta = NONE;
                    let mut tc = NONE;
                    for i in a0..a1 {
                        if sp.blk_s[i] == ca {
                            ta = i as u32;
                        }
                        if sp.blk_s[i] == cc {
                            tc = i as u32;
                        }
                    }
                    if ta != NONE && c_in && c_out || tc != NONE && a_in && a_out {
                        return "slot-overlap-live-through";
                    }
                    if ta != NONE && tc != NONE {
                        let alo = if a_in {
                            0u32
                        } else {
                            sp.blk_lo[ta as usize]
                        };
                        let ahi = if a_out {
                            u32::MAX
                        } else {
                            sp.blk_hi[ta as usize]
                        };
                        let clo = if c_in {
                            0u32
                        } else {
                            sp.blk_lo[tc as usize]
                        };
                        let chi = if c_out {
                            u32::MAX
                        } else {
                            sp.blk_hi[tc as usize]
                        };
                        if alo <= ahi && clo <= chi && half_intervals_overlap(alo, ahi, clo, chi) {
                            return "slot-overlap-in-block";
                        }
                    }
                }
            }
        }
        return "";
    }

    // Single-block coloring path.
    for a in 0..ns {
        if lv.slot_al[a] == 0 {
            continue;
        }
        for c in a + 1..ns {
            if lv.slot_al[c] == 0 {
                continue;
            }
            if !byte_ranges_overlap(off[a], b.slots[a].size, off[c], b.slots[c].size) {
                continue;
            }
            if sp.own[a] || sp.own[c] || sp.esc[a] || sp.esc[c] || sp.blk[a] == NONE || sp.blk[c] == NONE || sp.blk[a] == lv::SPAN_BLOCKS || sp.blk[c] == lv::SPAN_BLOCKS {
                return "slot-overlap-dedicated";
            }
            if sp.blk[a] == sp.blk[c] {
                if sp.first[a] > sp.last[a] || sp.first[c] > sp.last[c] || half_intervals_overlap(
                    sp.first[a],
                    sp.last[a],
                    sp.first[c],
                    sp.last[c],
                ) {
                    return "slot-overlap-same-block";
                }
            }
        }
    }
    return "";
}

// --- Verification proofs for interval, byte-range, alignment, and register non-interference ---

// Disjoint inclusive half-instruction intervals share no program half-point `p`.
lemma half_interval_non_interference(lo1: u32, hi1: u32, lo2: u32, hi2: u32, p: u32)
    requires lo1 <= hi1 && lo2 <= hi2
    requires !half_intervals_overlap(lo1, hi1, lo2, hi2)
    ensures !(lo1 <= p && p <= hi1 && lo2 <= p && p <= hi2)
{}

// Half-interval overlap is symmetric and reflexive.
lemma half_interval_sym_refl(lo1: u32, hi1: u32, lo2: u32, hi2: u32)
    requires lo1 <= hi1 && lo2 <= hi2
    ensures half_intervals_overlap(lo1, hi1, lo1, hi1)
    ensures half_intervals_overlap(lo1, hi1, lo2, hi2) == half_intervals_overlap(lo2, hi2, lo1, hi1)
{}

// Disjoint stack byte ranges share no stack byte address `x`.
lemma byte_range_non_overlap(o1: u32, s1: u32, o2: u32, s2: u32, x: u64)
    requires !byte_ranges_overlap(o1, s1, o2, s2)
    ensures !(o1 as u64 <= x && x < o1 as u64 + s1 as u64 && o2 as u64 <= x && x < o2 as u64 + s2 as u64)
{}

// Byte-range overlap is symmetric and reflexive for non-empty slots.
lemma byte_range_sym_refl(o1: u32, s1: u32, o2: u32, s2: u32)
    ensures byte_ranges_overlap(o1, s1, o2, s2) == byte_ranges_overlap(o2, s2, o1, s1)
    ensures s1 == 0 || byte_ranges_overlap(o1, s1, o1, s1)
{}

// Power-of-two mask alignment implies exact shift-aligned offset (`(off >> k) << k == off`).
lemma slot_alignment_pow2(off: u32, k: u32)
    requires k < 31 && (off & (1u32 << k) - 1) == 0
    ensures off >> k << k == off
{}

// Distinct physical register numbers below 64 occupy disjoint bits in `u64` masks (`bmask`, `sets`).
lemma reg_mask_disjoint(r1: u8, r2: u8)
    requires r1 < 64 && r2 < 64 && r1 != r2
    ensures (1u64 << r1 as u64 & 1u64 << r2 as u64) == 0
{}

// Multi-block slot liveness dataflow soundness: a slot live at both entry and exit (`live_in && live_out`)
// spans the whole block `[0, u32::MAX]`, which overlaps every valid in-block span `[lo, hi]`.
lemma live_through_overlaps_any_span(lo: u32, hi: u32)
    requires lo <= hi
    ensures half_intervals_overlap(0, u32::MAX, lo, hi)
{}
