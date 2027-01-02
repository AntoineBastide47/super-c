// Reusable scratch workspace (`RaScratch`) and hint-aware linear-scan fast path for acyclic
// low-pressure functions ahead of full greedy register allocation.
import codegen::greedy_ra::intervals as *;

const SCRATCH_CAP_LIMIT: usize = 65536;
const SCRATCH_SMALL_CAP: usize = 4096;

@always_inline
fn trim_vec<T>(v: &mut Vector<T>, cap_limit: usize) {
    if v.capacity() > cap_limit {
        *v = Vector::<T>::new();
    }
}

/// Reusable per-worker scratch buffers for `greedy_ra::solve_with`, eliminating per-function
/// heap allocations across `build_intervals`, the linear-scan fast path, and greedy RA stages.
pub(package) struct RaScratch {
    // Stage 0/1 & shared interval buffers
    pub(module) blocks: Vector<RaBlock>,
    pub(module) inst_blk: Vector<u32>,
    pub(module) seg_pool: Vector<Segment>,
    pub(module) reg_ranges: Vector<Range>,
    pub(module) empty_skip: Vector<bool>,
    pub(module) def_count: Vector<u32>,
    pub(module) single_def: Vector<u32>,
    // `build_intervals` scratch
    pub(module) liveness: Vector<u64>,
    pub(module) raw_segs: Vector<RawSeg>,
    pub(module) cur_end: Vector<u32>,
    pub(module) touched: Vector<u32>,
    // Linear-scan fast-path scratch
    pub(module) ls_phys: Vector<u8>,
    pub(module) ls_hint_p: Vector<u8>,
    pub(module) ls_hint_p2: Vector<u8>,
    pub(module) ls_hint_w: Vector<u32>,
    pub(module) ls_hint_w2: Vector<u32>,
    pub(module) ls_hint_v: Vector<u32>,
    pub(module) ls_raw_cost: Vector<u64>,
    pub(module) ls_order: Vector<u64>,
    // Greedy RA Stage 2-6 scratch
    pub(module) pred_at: Vector<u32>,
    pub(module) preds: Vector<u32>,
    pub(module) has_jtbl_pred: Vector<bool>,
    pub(module) split_reloads: Vector<u32>,
    pub(module) split_stores: Vector<u32>,
    pub(module) hole_stores: Vector<u32>,
    pub(module) hole_reloads: Vector<u32>,
    pub(module) loop_in: Vector<bool>,
    pub(module) loop_q: Vector<u32>,
    pub(module) loop_blks: Vector<u32>,
    pub(module) loop_out_preds: Vector<u32>,
    pub(module) loop_reloads: Vector<u32>,
    pub(module) best_loop_blks: Vector<u32>,
    pub(module) best_loop_reloads: Vector<u32>,
    pub(module) best_loop_segs: Vector<Segment>,
    pub(module) pref_sc: PrefixScratch,
    pub(module) uf_parent: Vector<u32>,
    pub(module) vreg_range: Vector<Range>,
    pub(module) vreg_remat_cur: Vector<bool>,
    pub(module) vreg_def_cur: Vector<u32>,
    pub(module) vreg_defs_cur: Vector<u32>,
    pub(module) vreg_coalesced: Vector<bool>,
    pub(module) is_deleted_copy: Vector<bool>,
    pub(module) cands: Vector<CopyCand>,
    pub(module) vregs: Vector<DynVreg>,
    pub(module) occs: Vector<Occ>,
    pub(module) heap: Vector<HeapItem>,
    pub(module) phys_segs: Vector<Vector<PhysSeg>>,
    pub(module) vspill_range: Vector<Range>,
    pub(module) vspill_fp: Vector<bool>,
    pub(module) pending_folds: Vector<PendingFold>,
    pub(module) confs: Vector<u32>,
    pub(module) best_confs: Vector<u32>,
    pub(module) tmp_insts: Vector<u32>,
    pub(module) tmp_occ_ids: Vector<u32>,
    pub(module) vspill_color: Vector<u32>,
    pub(module) inst_has_edit: Vector<bool>,
    // `build_split_cfg` & `promote_and_color_spills` scratch
    pub(module) pcnt: Vector<u32>,
    pub(module) pcur: Vector<u32>,
    pub(module) sid_owner: Vector<u32>,
    pub(module) sid_nonlocal: Vector<u32>,
    pub(module) sid_child_head: Vector<u32>,
    pub(module) sid_fold_cnt: Vector<u32>,
    pub(module) child_next: Vector<u32>,
    pub(module) promo_cands: Vector<u64>,
    pub(module) fp_order: Vector<SpillOrder>,
    pub(module) gp_order: Vector<SpillOrder>,
    pub(module) color_members: Vector<Vector<u32>>,
}

extend RaScratch {
    pub(package) fn new() Self {
        let mut phys_segs = Vector::<Vector<PhysSeg>>::new();
        phys_segs.reserve(64);
        for _p in 0..64 {
            phys_segs.push(Vector::<PhysSeg>::new());
        }
        return Self {
            blocks: Vector::<RaBlock>::new(),
            inst_blk: Vector::<u32>::new(),
            seg_pool: Vector::<Segment>::new(),
            reg_ranges: Vector::<Range>::new(),
            empty_skip: Vector::<bool>::new(),
            def_count: Vector::<u32>::new(),
            single_def: Vector::<u32>::new(),
            liveness: Vector::<u64>::new(),
            raw_segs: Vector::<RawSeg>::new(),
            cur_end: Vector::<u32>::new(),
            touched: Vector::<u32>::new(),
            ls_phys: Vector::<u8>::new(),
            ls_hint_p: Vector::<u8>::new(),
            ls_hint_p2: Vector::<u8>::new(),
            ls_hint_w: Vector::<u32>::new(),
            ls_hint_w2: Vector::<u32>::new(),
            ls_hint_v: Vector::<u32>::new(),
            ls_raw_cost: Vector::<u64>::new(),
            ls_order: Vector::<u64>::new(),
            pred_at: Vector::<u32>::new(),
            preds: Vector::<u32>::new(),
            has_jtbl_pred: Vector::<bool>::new(),
            split_reloads: Vector::<u32>::new(),
            split_stores: Vector::<u32>::new(),
            hole_stores: Vector::<u32>::new(),
            hole_reloads: Vector::<u32>::new(),
            loop_in: Vector::<bool>::new(),
            loop_q: Vector::<u32>::new(),
            loop_blks: Vector::<u32>::new(),
            loop_out_preds: Vector::<u32>::new(),
            loop_reloads: Vector::<u32>::new(),
            best_loop_blks: Vector::<u32>::new(),
            best_loop_reloads: Vector::<u32>::new(),
            best_loop_segs: Vector::<Segment>::new(),
            pref_sc: new_prefix_scratch(),
            uf_parent: Vector::<u32>::new(),
            vreg_range: Vector::<Range>::new(),
            vreg_remat_cur: Vector::<bool>::new(),
            vreg_def_cur: Vector::<u32>::new(),
            vreg_defs_cur: Vector::<u32>::new(),
            vreg_coalesced: Vector::<bool>::new(),
            is_deleted_copy: Vector::<bool>::new(),
            cands: Vector::<CopyCand>::new(),
            vregs: Vector::<DynVreg>::new(),
            occs: Vector::<Occ>::new(),
            heap: Vector::<HeapItem>::new(),
            phys_segs: phys_segs,
            vspill_range: Vector::<Range>::new(),
            vspill_fp: Vector::<bool>::new(),
            pending_folds: Vector::<PendingFold>::new(),
            confs: Vector::<u32>::new(),
            best_confs: Vector::<u32>::new(),
            tmp_insts: Vector::<u32>::new(),
            tmp_occ_ids: Vector::<u32>::new(),
            vspill_color: Vector::<u32>::new(),
            inst_has_edit: Vector::<bool>::new(),
            pcnt: Vector::<u32>::new(),
            pcur: Vector::<u32>::new(),
            sid_owner: Vector::<u32>::new(),
            sid_nonlocal: Vector::<u32>::new(),
            sid_child_head: Vector::<u32>::new(),
            sid_fold_cnt: Vector::<u32>::new(),
            child_next: Vector::<u32>::new(),
            promo_cands: Vector::<u64>::new(),
            fp_order: Vector::<SpillOrder>::new(),
            gp_order: Vector::<SpillOrder>::new(),
            color_members: Vector::<Vector<u32>>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.reset_fast();
        self.trim_fast_bloated();
        self.reset_slow();
        self.trim_slow_bloated();
    }

    pub(module) const fn reset_fast(self: &mut Self) {
        self.blocks.clear_copy();
        self.inst_blk.clear_copy();
        self.seg_pool.clear_copy();
        self.reg_ranges.clear_copy();
        self.def_count.clear_copy();
        self.single_def.clear_copy();
        self.liveness.clear_copy();
        self.raw_segs.clear_copy();
        self.cur_end.clear_copy();
        self.touched.clear_copy();
        self.ls_phys.clear_copy();
        self.ls_hint_p.clear_copy();
        self.ls_hint_p2.clear_copy();
        self.ls_hint_w.clear_copy();
        self.ls_hint_w2.clear_copy();
        self.ls_hint_v.clear_copy();
        self.ls_raw_cost.clear_copy();
        self.ls_order.clear_copy();
    }

    pub(module) fn trim_fast_bloated(self: &mut Self) {
        trim_vec(&mut self.blocks, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.inst_blk, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.seg_pool, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.reg_ranges, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.def_count, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.single_def, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.liveness, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.raw_segs, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.cur_end, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.touched, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_phys, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_hint_p, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_hint_p2, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_hint_w, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_hint_w2, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_hint_v, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_raw_cost, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.ls_order, SCRATCH_CAP_LIMIT);
    }

    pub(module) const fn reset_slow(self: &mut Self) {
        self.pred_at.clear_copy();
        self.preds.clear_copy();
        self.has_jtbl_pred.clear_copy();
        self.split_reloads.clear_copy();
        self.split_stores.clear_copy();
        self.hole_stores.clear_copy();
        self.hole_reloads.clear_copy();
        self.loop_in.clear_copy();
        self.loop_q.clear_copy();
        self.loop_blks.clear_copy();
        self.loop_out_preds.clear_copy();
        self.loop_reloads.clear_copy();
        self.best_loop_blks.clear_copy();
        self.best_loop_reloads.clear_copy();
        self.best_loop_segs.clear_copy();
        self.uf_parent.clear_copy();
        self.vreg_range.clear_copy();
        self.vreg_remat_cur.clear_copy();
        self.vreg_def_cur.clear_copy();
        self.vreg_defs_cur.clear_copy();
        self.vreg_coalesced.clear_copy();
        self.is_deleted_copy.clear_copy();
        self.cands.clear_copy();
        self.vregs.clear_copy();
        self.occs.clear_copy();
        self.heap.clear_copy();
        for p in 0..self.phys_segs.len() {
            self.phys_segs[p].clear_copy();
        }
        self.vspill_range.clear_copy();
        self.vspill_fp.clear_copy();
        self.pending_folds.clear_copy();
        self.confs.clear_copy();
        self.best_confs.clear_copy();
        self.tmp_insts.clear_copy();
        self.tmp_occ_ids.clear_copy();
        self.vspill_color.clear_copy();
        self.inst_has_edit.clear_copy();
        self.pcnt.clear_copy();
        self.pcur.clear_copy();
        self.sid_owner.clear_copy();
        self.sid_nonlocal.clear_copy();
        self.sid_child_head.clear_copy();
        self.sid_fold_cnt.clear_copy();
        self.child_next.clear_copy();
        self.promo_cands.clear_copy();
        self.fp_order.clear_copy();
        self.gp_order.clear_copy();
        for c in 0..self.color_members.len() {
            self.color_members[c].clear_copy();
        }
    }

    pub(module) fn trim_slow_bloated(self: &mut Self) {
        trim_vec(&mut self.pred_at, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.preds, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.has_jtbl_pred, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.split_reloads, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.split_stores, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.hole_stores, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.hole_reloads, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.loop_in, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.loop_q, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.loop_blks, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.loop_out_preds, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.loop_reloads, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.best_loop_blks, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.best_loop_reloads, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.best_loop_segs, SCRATCH_CAP_LIMIT);
        if self.pref_sc.pref_in.capacity() > SCRATCH_CAP_LIMIT {
            self.pref_sc = new_prefix_scratch();
        }
        trim_vec(&mut self.uf_parent, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vreg_range, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vreg_remat_cur, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vreg_def_cur, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vreg_defs_cur, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vreg_coalesced, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.is_deleted_copy, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.cands, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vregs, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.occs, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.heap, SCRATCH_CAP_LIMIT);
        for p in 0..self.phys_segs.len() {
            trim_vec(&mut self.phys_segs[p], SCRATCH_SMALL_CAP);
        }
        trim_vec(&mut self.vspill_range, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.vspill_fp, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.pending_folds, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.confs, SCRATCH_SMALL_CAP);
        trim_vec(&mut self.best_confs, SCRATCH_SMALL_CAP);
        trim_vec(&mut self.tmp_insts, SCRATCH_SMALL_CAP);
        trim_vec(&mut self.tmp_occ_ids, SCRATCH_SMALL_CAP);
        trim_vec(&mut self.vspill_color, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.inst_has_edit, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.pcnt, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.pcur, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.sid_owner, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.sid_nonlocal, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.sid_child_head, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.sid_fold_cnt, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.child_next, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.promo_cands, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.fp_order, SCRATCH_CAP_LIMIT);
        trim_vec(&mut self.gp_order, SCRATCH_CAP_LIMIT);
        if self.color_members.capacity() > 128 {
            self.color_members = Vector::<Vector<u32>>::new();
        }
    }
}

@always_inline
const fn ls_can_place(
    seg_pool: &Vector<Segment>,
    reg_ranges: &Vector<Range>,
    active_end: &[u32; 64],
    active_prev_end: &[u32; 64],
    active_vreg: &[u32; 64],
    vr: Range,
    min_pos: u32,
    p: u8,
    allow_hole: bool,
) u8 {
    let pi = p as usize;
    if active_end[pi] <= min_pos {
        return if !ranges_overlap(seg_pool, vr, reg_ranges[pi]) {
            1u8
        } else {
            0u8
        };
    }
    if allow_hole {
        let av = active_vreg[pi];
        if av != NO_REG && active_prev_end[pi] <= min_pos && !ranges_overlap(seg_pool, vr, reg_ranges[pi]) && !ranges_overlap(
            seg_pool,
            vr,
            reg_ranges[VREG_BASE as usize + av as usize],
        ) {
            return 2u8;
        }
    }
    return 0u8;
}

@always_inline
const fn ls_hint_beats(w_a: u32, p_a: u8, w_b: u32, p_b: u8) bool {
    return w_a > w_b || w_a == w_b && p_a < p_b;
}

@always_inline
const fn ls_add_phys_hint(
    hint_p: &mut Vector<u8>,
    hint_p2: &mut Vector<u8>,
    hint_w: &mut Vector<u32>,
    hint_w2: &mut Vector<u32>,
    v: usize,
    pr: u8,
    w: u32,
) {
    let h0 = hint_p[v];
    if h0 == PHYS_NONE {
        hint_p[v] = pr;
        hint_w[v] = w;
        return;
    }
    if h0 == pr {
        hint_w[v] = hint_w[v].saturating_add(w);
        return;
    }
    let h1 = hint_p2[v];
    if h1 == pr {
        let nw = hint_w2[v].saturating_add(w);
        if ls_hint_beats(nw, pr, hint_w[v], h0) {
            hint_p2[v] = h0;
            hint_w2[v] = hint_w[v];
            hint_p[v] = pr;
            hint_w[v] = nw;
        } else {
            hint_w2[v] = nw;
        }
        return;
    }
    if ls_hint_beats(w, pr, hint_w[v], h0) {
        hint_p2[v] = h0;
        hint_w2[v] = hint_w[v];
        hint_p[v] = pr;
        hint_w[v] = w;
    } else if h1 == PHYS_NONE || ls_hint_beats(w, pr, hint_w2[v], h1) {
        hint_p2[v] = pr;
        hint_w2[v] = w;
    }
}

/// Hint-aware single-pass linear-scan fast path for acyclic single-def low-pressure functions.
/// Guarantees zero spills, zero avoidable CSR pushes, zero missed vreg-to-vreg coalescing,
/// and leaves `f` completely untouched on abort (returning `false` to fall through to greedy RA).
pub(module) fn try_linear_scan_fast(f: &RaFunc, cfg: &RaConfig, out: &mut RaResult, sc: &mut RaScratch) bool {
    let ni = f.insts.len();
    let nv = f.nvregs as usize;
    let fp_base = cfg_fp_base(cfg);
    let has_no_csr = f.vreg_no_csr.len() == nv;
    let has_no_upper = fp_base == 16 && f.vreg_no_upper.len() == nv && (cfg.fp_alloc & 0xFFFF00000000u64) != 0;
    let has_vsize = f.vreg_size.len() == nv;

    // Step 1: verify every live vreg has at least one def; detect whether instruction-order scan
    // already visits live vregs in exact ascending `min_pos` order (no sorting needed).
    let mut all_single_ordered = true;
    for v in 0..nv {
        let vr = sc.reg_ranges[VREG_BASE as usize + v];
        if vr.len == 0 {
            continue;
        }
        if sc.def_count[v] == 0 {
            return false;
        }
        if all_single_ordered {
            let d = sc.single_def[v];
            if sc.def_count[v] != 1 || d >= ni as u32 || sc.seg_pool[vr.off as usize].start != d * 2 + 1 {
                all_single_ordered = false;
            }
        }
    }

    sc.ls_phys.assign_fill(nv, PHYS_NONE);
    sc.ls_hint_p.assign_fill(nv, PHYS_NONE);
    sc.ls_hint_p2.assign_fill(nv, PHYS_NONE);
    sc.ls_hint_w.assign_fill(nv, 0u32);
    sc.ls_hint_w2.assign_fill(nv, 0u32);
    sc.ls_hint_v.assign_fill(nv, NO_REG);
    sc.ls_raw_cost.assign_fill(nv, 0u64);

    // Step 2: backward pass collecting ref costs, ABI/copy/tied hints, and 1-pass return-hint propagation.
    let entry_freq0: u32 = if sc.blocks.len() > 0 && sc.blocks[0].freq > 0 {
        sc.blocks[0].freq
    } else {
        1u32
    };
    let mut has_cold_blk = false;
    for b in 1..sc.blocks.len() {
        let bf = if sc.blocks[b].freq > 0 {
            sc.blocks[b].freq
        } else {
            1u32
        };
        if bf < entry_freq0 {
            has_cold_blk = true;
            break;
        }
    }
    let static_floor: u32 = if entry_freq0 >= 32 {
        entry_freq0 / 32
    } else {
        0u32
    };
    let mut hinted_mask: u64 = 0;

    let mut bi = ni;
    while bi > 0 {
        bi -= 1;
        let inst = f.insts[bi];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        let blk = sc.blocks[sc.inst_blk[bi] as usize];
        let freq = if blk.freq > 0 {
            blk.freq
        } else {
            1u32
        };
        let eff_freq: u64 = freq as u64 + static_floor as u64;

        for k in 0..inst.nrd as usize {
            let r = inst.rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let v = (r - VREG_BASE) as usize;
                sc.ls_raw_cost[v] = sc.ls_raw_cost[v].saturating_add(eff_freq);
            }
        }
        for k in 0..inst.nwr as usize {
            let r = inst.wr[k];
            if r >= VREG_BASE && r != NO_REG {
                if k == 1 && inst.wr[1] == inst.wr[0] {
                    continue;
                }
                let v = (r - VREG_BASE) as usize;
                sc.ls_raw_cost[v] = sc.ls_raw_cost[v].saturating_add(eff_freq);
            }
        }

        if (inst.fl & (RAF_COPY | RAF_TIED)) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
            let dst = inst.wr[0];
            let src = inst.rd[0];
            if dst < VREG_BASE && src >= VREG_BASE && src != NO_REG {
                let vs = (src - VREG_BASE) as usize;
                let pr = dst as u8;
                let no_csr = has_no_csr && f.vreg_no_csr[vs];
                let no_upper = has_no_upper && f.vreg_fp[vs] && f.vreg_no_upper[vs];
                let (pool, _, _) = vreg_pools(cfg, f.vreg_fp[vs], no_csr, no_upper);
                if pr >= fp_base == f.vreg_fp[vs] && (pool >> pr as u64 & 1u64) != 0 {
                    ls_add_phys_hint(
                        &mut sc.ls_hint_p,
                        &mut sc.ls_hint_p2,
                        &mut sc.ls_hint_w,
                        &mut sc.ls_hint_w2,
                        vs,
                        pr,
                        freq,
                    );
                    hinted_mask |= 1u64 << pr as u64;
                }
            } else if src < VREG_BASE && dst >= VREG_BASE && dst != NO_REG {
                let vd = (dst - VREG_BASE) as usize;
                let pr = src as u8;
                let no_csr = has_no_csr && f.vreg_no_csr[vd];
                let no_upper = has_no_upper && f.vreg_fp[vd] && f.vreg_no_upper[vd];
                let (pool, _, _) = vreg_pools(cfg, f.vreg_fp[vd], no_csr, no_upper);
                if pr >= fp_base == f.vreg_fp[vd] && (pool >> pr as u64 & 1u64) != 0 {
                    ls_add_phys_hint(
                        &mut sc.ls_hint_p,
                        &mut sc.ls_hint_p2,
                        &mut sc.ls_hint_w,
                        &mut sc.ls_hint_w2,
                        vd,
                        pr,
                        freq,
                    );
                    hinted_mask |= 1u64 << pr as u64;
                }
            } else if dst >= VREG_BASE && dst != NO_REG && src >= VREG_BASE && src != NO_REG {
                let can_coalesce_op = (inst.fl & RAF_TIED) != 0 || (inst.fl & RAF_NO_COALESCE) == 0;
                let vd = (dst - VREG_BASE) as usize;
                let vs = (src - VREG_BASE) as usize;
                if can_coalesce_op && vd != vs && f.vreg_fp[vd] == f.vreg_fp[vs] {
                    let r_vd = sc.reg_ranges[VREG_BASE as usize + vd];
                    let r_vs = sc.reg_ranges[VREG_BASE as usize + vs];
                    if r_vd.len > 0 && r_vs.len > 0 && !ranges_overlap(&sc.seg_pool, r_vd, r_vs) {
                        let min_d = sc.seg_pool[r_vd.off as usize].start;
                        let min_s = sc.seg_pool[r_vs.off as usize].start;
                        if min_s < min_d || min_s == min_d && vs < vd {
                            if sc.ls_hint_v[vd] == NO_REG {
                                sc.ls_hint_v[vd] = vs as u32;
                            }
                        } else if sc.ls_hint_v[vs] == NO_REG {
                            // `vd` (e.g. a multi-def phi vreg) is allocated before `vs`: hint `vs` toward `vd`
                            // so `vs` can coalesce into `vd`'s dead hole in another branch arm.
                            sc.ls_hint_v[vs] = vd as u32;
                        }
                        let no_csr = has_no_csr && f.vreg_no_csr[vs];
                        let no_upper = has_no_upper && f.vreg_fp[vs] && f.vreg_no_upper[vs];
                        let (pool, _, _) = vreg_pools(cfg, f.vreg_fp[vs], no_csr, no_upper);
                        let hp = sc.ls_hint_p[vd];
                        if hp < VREG_BASE as u8 && (pool >> hp as u64 & 1u64) != 0 {
                            ls_add_phys_hint(
                                &mut sc.ls_hint_p,
                                &mut sc.ls_hint_p2,
                                &mut sc.ls_hint_w,
                                &mut sc.ls_hint_w2,
                                vs,
                                hp,
                                sc.ls_hint_w[vd],
                            );
                        }
                        let hp2 = sc.ls_hint_p2[vd];
                        if hp2 < VREG_BASE as u8 && (pool >> hp2 as u64 & 1u64) != 0 {
                            ls_add_phys_hint(
                                &mut sc.ls_hint_p,
                                &mut sc.ls_hint_p2,
                                &mut sc.ls_hint_w,
                                &mut sc.ls_hint_w2,
                                vs,
                                hp2,
                                sc.ls_hint_w2[vd],
                            );
                        }
                    }
                }
            }
        }
    }

    // Count per-physical-register hint contention across independent (non-coalesced) vregs,
    // matching `collect_pref_regs`'s `hint_count` tie-breaker for equal-weight physical hints.
    let mut hint_count: [u16; 64] = [0; 64];
    for v in 0..nv {
        if sc.reg_ranges[VREG_BASE as usize + v].len == 0 || sc.ls_hint_v[v] != NO_REG {
            continue;
        }
        let h0 = sc.ls_hint_p[v];
        if h0 < VREG_BASE as u8 && hint_count[h0 as usize] < 65535 {
            hint_count[h0 as usize] += 1;
        }
        let h1 = sc.ls_hint_p2[v];
        if h1 < VREG_BASE as u8 && hint_count[h1 as usize] < 65535 {
            hint_count[h1 as usize] += 1;
        }
    }

    // Step 3: forward linear-scan allocation in exact ascending `min_pos` order.
    let mut active_end: [u32; 64] = [0; 64];
    let mut active_prev_end: [u32; 64] = [0; 64];
    let mut active_vreg: [u32; 64] = [NO_REG; 64];
    let mut used_csr: u64 = 0;

    if !all_single_ordered {
        sc.ls_order.clear_copy();
        sc.ls_order.reserve(nv);
        for v in 0..nv {
            let vr = sc.reg_ranges[VREG_BASE as usize + v];
            if vr.len == 0 {
                continue;
            }
            let min_pos = sc.seg_pool[vr.off as usize].start;
            sc.ls_order.push(min_pos as u64 << 32 | v as u64);
        }
        if sc.ls_order.len() > 1 {
            sc.ls_order.sort();
        }
    }

    let n_iter = if all_single_ordered {
        ni
    } else {
        sc.ls_order.len()
    };
    for it in 0..n_iter {
        let n_sub = if all_single_ordered {
            let inst = f.insts[it];
            if (inst.fl & RAF_DEAD) != 0 {
                continue;
            }
            inst.nwr as usize
        } else {
            1usize
        };
        for k in 0..n_sub {
            let v: usize = if all_single_ordered {
                let inst = f.insts[it];
                let r = inst.wr[k];
                if r < VREG_BASE || r == NO_REG {
                    continue;
                }
                if k == 1 && inst.wr[1] == inst.wr[0] {
                    continue;
                }
                (r - VREG_BASE) as usize
            } else {
                (sc.ls_order[it] & 0xFFFFFFFFu64) as usize
            };
            let vr = sc.reg_ranges[VREG_BASE as usize + v];
            if vr.len == 0 {
                continue;
            }
            let min_pos = sc.seg_pool[vr.off as usize].start;
            let max_pos = sc.seg_pool[(vr.off + vr.len - 1) as usize].end;
            let is_fp = f.vreg_fp[v];
            let no_csr = has_no_csr && f.vreg_no_csr[v];
            let no_upper = has_no_upper && is_fp && f.vreg_no_upper[v];
            let (pool, caller, callee) = vreg_pools(cfg, is_fp, no_csr, no_upper);
            let pair_free = cfg.csr_pair_free && ((used_csr & callee).count_ones() & 1) != 0;
            let eff_csr_cost: u64 = if pair_free {
                0u64
            } else {
                cfg.csr_cost
            };
            let new_csr_ok = !f.vreg_remat[v] && sc.ls_raw_cost[v] > eff_csr_cost;
            let mut chosen: u8 = PHYS_NONE;

            // 1. Copy/tied partner vreg hint (reuses already-assigned reg, zero new CSR cost).
            //    Also supports coalescing into an active vreg's dead branch hole.
            let mut place_kind: u8 = 0;
            let pv = sc.ls_hint_v[v];
            if pv != NO_REG {
                let hp = sc.ls_phys[pv as usize];
                if hp < VREG_BASE as u8 && (pool >> hp as u64 & 1u64) != 0 {
                    let is_unused_csr = ((callee & ~used_csr) >> hp as u64 & 1u64) != 0;
                    if !is_unused_csr || new_csr_ok && !has_cold_blk {
                        let pk = ls_can_place(
                            &sc.seg_pool,
                            &sc.reg_ranges,
                            &active_end,
                            &active_prev_end,
                            &active_vreg,
                            vr,
                            min_pos,
                            hp,
                            true,
                        );
                        if pk != 0 {
                            chosen = hp;
                            place_kind = pk;
                        }
                    }
                }
            }

            // 2. Physical hints (ABI arg / return / propagated copy chain), including dead-hole reuse.
            if chosen == PHYS_NONE {
                let mut h0 = sc.ls_hint_p[v];
                let mut h1 = sc.ls_hint_p2[v];
                if h0 < VREG_BASE as u8 && h1 < VREG_BASE as u8 && sc.ls_hint_w[v] == sc.ls_hint_w2[v] && hint_count[h1 as usize] < hint_count[h0 as usize] {
                    let tmp = h0;
                    h0 = h1;
                    h1 = tmp;
                }
                let hints: [u8; 2] = [h0, h1];
                for hi in 0..2usize {
                    let hp = hints[hi];
                    if hp >= VREG_BASE as u8 || (pool >> hp as u64 & 1u64) == 0 {
                        continue;
                    }
                    let is_unused_csr = ((callee & ~used_csr) >> hp as u64 & 1u64) != 0;
                    if is_unused_csr && (!new_csr_ok || has_cold_blk) {
                        continue;
                    }
                    let pk = ls_can_place(
                        &sc.seg_pool,
                        &sc.reg_ranges,
                        &active_end,
                        &active_prev_end,
                        &active_vreg,
                        vr,
                        min_pos,
                        hp,
                        true,
                    );
                    if pk != 0 {
                        chosen = hp;
                        place_kind = pk;
                        break;
                    }
                }
            }

            // 3. Lowest free caller-saved register (unhinted first, low REX/EVEX encoding first on x86-64).
            if chosen == PHYS_NONE && caller != 0 {
                let unh = caller & ~hinted_mask;
                let hnt = caller & hinted_mask;
                let tiers: [u64; 4] = if fp_base == 16 {
                    if is_fp {
                        [unh & 0xFFFF0000u64, unh & 0xFFFF00000000u64, hnt & 0xFFFF0000u64, hnt & 0xFFFF00000000u64]
                    } else {
                        [unh & 0xFFu64, unh & ~0xFFu64, hnt & 0xFFu64, hnt & ~0xFFu64]
                    }
                } else {
                    [unh, 0u64, hnt, 0u64]
                };
                for ti in 0..4usize {
                    let mut m = tiers[ti];
                    while m != 0 {
                        let p = m.trailing_zeros() as u8;
                        m &= m - 1;
                        let pk = ls_can_place(
                            &sc.seg_pool,
                            &sc.reg_ranges,
                            &active_end,
                            &active_prev_end,
                            &active_vreg,
                            vr,
                            min_pos,
                            p,
                            false,
                        );
                        if pk != 0 {
                            chosen = p;
                            place_kind = pk;
                            break;
                        }
                    }
                    if chosen != PHYS_NONE {
                        break;
                    }
                }
            }

            // 4. Callee-saved register ONLY when every caller-saved register is blocked by fixed-reg
            //    interference (e.g. live across a call), never due to high caller-saved vreg pressure.
            //    On functions with cold blocks (`has_cold_blk`), defer new CSR allocation to greedy RA
            //    so cold-block splitting around rare calls is considered before prologue CSR saves.
            if chosen == PHYS_NONE && callee != 0 {
                let mut caller_blocked_by_vreg = false;
                let mut cm = caller;
                while cm != 0 {
                    let p = cm.trailing_zeros();
                    cm &= cm - 1;
                    if active_end[p] > min_pos && !ranges_overlap(&sc.seg_pool, vr, sc.reg_ranges[p]) {
                        caller_blocked_by_vreg = true;
                        break;
                    }
                }
                if caller_blocked_by_vreg {
                    return false;
                }
                let mut m = callee & used_csr;
                while m != 0 {
                    let p = m.trailing_zeros() as u8;
                    m &= m - 1;
                    let pk = ls_can_place(
                        &sc.seg_pool,
                        &sc.reg_ranges,
                        &active_end,
                        &active_prev_end,
                        &active_vreg,
                        vr,
                        min_pos,
                        p,
                        false,
                    );
                    if pk != 0 {
                        chosen = p;
                        place_kind = pk;
                        break;
                    }
                }
                if chosen == PHYS_NONE {
                    if !new_csr_ok || has_cold_blk {
                        return false;
                    }
                    let mut m2 = callee & ~used_csr;
                    while m2 != 0 {
                        let p = m2.trailing_zeros() as u8;
                        m2 &= m2 - 1;
                        let pk = ls_can_place(
                            &sc.seg_pool,
                            &sc.reg_ranges,
                            &active_end,
                            &active_prev_end,
                            &active_vreg,
                            vr,
                            min_pos,
                            p,
                            false,
                        );
                        if pk != 0 {
                            chosen = p;
                            place_kind = pk;
                            break;
                        }
                    }
                }
            }

            if chosen == PHYS_NONE {
                return false;
            }
            sc.ls_phys[v] = chosen;
            if place_kind == 2 && max_pos <= active_end[chosen as usize] {
                active_prev_end[chosen as usize] = max_pos;
            } else {
                active_prev_end[chosen as usize] = active_end[chosen as usize];
                active_end[chosen as usize] = max_pos;
                active_vreg[chosen as usize] = v as u32;
            }
            if (callee >> chosen as u64 & 1u64) != 0 {
                used_csr |= 1u64 << chosen as u64;
            }
        }
    }

    // Step 4: materialize `out` in a single pass, verifying tied ops and coalescing invariants.
    out.inst_rd.reserve(ni);
    out.inst_wr.reserve(ni);
    let mut all_used: u64 = 0;
    let mut written_regs: u64 = 0;

    for i in 0..ni {
        let inst = f.insts[i];
        let mut rda: [u8; 4] = [PHYS_NONE; 4];
        let mut wra: [u8; 2] = [PHYS_NONE; 2];
        let mut deleted = false;
        if (inst.fl & RAF_DEAD) == 0 {
            for k in 0..inst.nrd as usize {
                let r = inst.rd[k];
                if r == NO_REG {
                    continue;
                }
                if r < VREG_BASE {
                    rda[k] = r as u8;
                } else {
                    let p = sc.ls_phys[(r - VREG_BASE) as usize];
                    if p >= VREG_BASE as u8 {
                        out.clear();
                        return false;
                    }
                    rda[k] = p;
                }
            }
            for k in 0..inst.nwr as usize {
                let r = inst.wr[k];
                if r == NO_REG {
                    continue;
                }
                if r < VREG_BASE {
                    wra[k] = r as u8;
                } else {
                    let p = sc.ls_phys[(r - VREG_BASE) as usize];
                    if p >= VREG_BASE as u8 {
                        out.clear();
                        return false;
                    }
                    wra[k] = p;
                }
            }

            if (inst.fl & RAF_COPY) != 0 && inst.nwr == 1 && inst.nrd == 1 {
                let wp = wra[0];
                let rp = rda[0];
                if wp < VREG_BASE as u8 && wp == rp && inst.clob == 0 && inst.fix_wr == 0 && inst.fix_rd == 0 {
                    deleted = true;
                    out.coalesced += 1;
                    out.edits.push(
                        RaEdit {
                            inst: i as u32,
                            kind: EDIT_DEL_COPY,
                            op_idx: 0,
                            phys: PHYS_NONE,
                            phys2: PHYS_NONE,
                            is_fp: (inst.fl & RAF_FP) != 0,
                            slot: 0,
                            vreg: NO_REG,
                        },
                    );
                } else if (inst.fl & RAF_NO_COALESCE) == 0 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && inst.rd[0] >= VREG_BASE && inst.rd[0] != NO_REG {
                    let vd = (inst.wr[0] - VREG_BASE) as usize;
                    let vs = (inst.rd[0] - VREG_BASE) as usize;
                    if vd != vs && f.vreg_fp[vd] == f.vreg_fp[vs] && (!has_no_csr || f.vreg_no_csr[vd] == f.vreg_no_csr[vs]) && (!has_no_upper || f.vreg_no_upper[vd] == f.vreg_no_upper[vs]) && (!has_vsize || f.vreg_size[vd] == f.vreg_size[vs]) && !f.vreg_remat[vd] && !ranges_overlap(
                        &sc.seg_pool,
                        sc.reg_ranges[VREG_BASE as usize + vd],
                        sc.reg_ranges[VREG_BASE as usize + vs],
                    ) {
                        // Missed a vreg-to-vreg copy coalesce that greedy RA Stage 2 would catch.
                        out.clear();
                        return false;
                    }
                }
            }

            if !deleted && (inst.fl & RAF_TIED) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
                let dst_p = wra[0];
                let src0_p = rda[0];
                if dst_p >= VREG_BASE as u8 || src0_p >= VREG_BASE as u8 {
                    out.clear();
                    return false;
                }
                if dst_p == src0_p {
                    if inst.wr[0] != inst.rd[0] {
                        out.coalesced += 1;
                    }
                } else {
                    if inst.wr[0] < VREG_BASE || inst.wr[0] == NO_REG {
                        out.clear();
                        return false;
                    }
                    let vd_t = (inst.wr[0] - VREG_BASE) as usize;
                    if sc.def_count[vd_t] != 1 {
                        out.clear();
                        return false;
                    }
                    if inst.rd[0] >= VREG_BASE && inst.rd[0] != NO_REG {
                        let vd = (inst.wr[0] - VREG_BASE) as usize;
                        let vs = (inst.rd[0] - VREG_BASE) as usize;
                        if vd != vs && f.vreg_fp[vd] == f.vreg_fp[vs] && (!has_no_csr || f.vreg_no_csr[vd] == f.vreg_no_csr[vs]) && (!has_no_upper || f.vreg_no_upper[vd] == f.vreg_no_upper[vs]) && (!has_vsize || f.vreg_size[vd] == f.vreg_size[vs]) && !f.vreg_remat[vd] && !f.vreg_remat[vs] && !ranges_overlap(
                            &sc.seg_pool,
                            sc.reg_ranges[VREG_BASE as usize + vd],
                            sc.reg_ranges[VREG_BASE as usize + vs],
                        ) {
                            // Missed a non-overlapping two-address tied coalesce.
                            out.clear();
                            return false;
                        }
                        if has_no_upper && f.vreg_fp[vs] && f.vreg_no_upper[vs] && dst_p >= 32 {
                            out.clear();
                            return false;
                        }
                        if has_no_csr && f.vreg_no_csr[vs] && f.vreg_no_csr[vd] {
                            let callee_m = if f.vreg_fp[vs] {
                                cfg.fp_callee
                            } else {
                                cfg.gp_callee
                            };
                            if (callee_m >> dst_p as u64 & 1u64) != 0 {
                                out.clear();
                                return false;
                            }
                        }
                    }
                    for m in 1..inst.nrd as usize {
                        if rda[m] == dst_p {
                            out.clear();
                            return false;
                        }
                    }
                    if range_contains_slot(&sc.seg_pool, sc.reg_ranges[dst_p as usize], i as u32 * 2) {
                        out.clear();
                        return false;
                    }
                    out.edits.push(
                        RaEdit {
                            inst: i as u32,
                            kind: EDIT_COPY,
                            op_idx: 5,
                            phys: dst_p,
                            phys2: src0_p,
                            is_fp: dst_p >= fp_base,
                            slot: 0,
                            vreg: NO_REG,
                        },
                    );
                    all_used |= 1u64 << dst_p as u64 | 1u64 << src0_p as u64;
                    written_regs |= 1u64 << dst_p as u64;
                    rda[0] = dst_p;
                }
            }

            if !deleted {
                for k in 0..inst.nrd as usize {
                    let p = rda[k];
                    if p < VREG_BASE as u8 {
                        all_used |= 1u64 << p as u64;
                    }
                }
                for k in 0..inst.nwr as usize {
                    let p = wra[k];
                    if p < VREG_BASE as u8 {
                        all_used |= 1u64 << p as u64;
                        written_regs |= 1u64 << p as u64;
                    }
                }
            }
        }
        out.inst_rd.push(rda);
        out.inst_wr.push(wra);
    }

    out.used_regs = all_used;
    out.used_csr = written_regs & (cfg.gp_callee | cfg.fp_callee);
    return true;
}
