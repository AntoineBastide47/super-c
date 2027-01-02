// Greedy register allocator priority-queue solver and CFG lattice verifier.
import codegen::greedy_ra::intervals as *;
import codegen::greedy_ra::fast as *;

/// Allocate physical registers and spill slots for `f` under `cfg`, writing operand mappings and
/// phase-ordered edits (`EDIT_STORE_BEFORE` < `RELOAD`/`REMAT`/`COPY` < `STORE`) into `out`.
/// Rewrites `f`'s coalesced operands in place; returns true on success.
pub(package) fn solve(f: &mut RaFunc, cfg: &RaConfig, out: &mut RaResult) bool {
    let mut sc = RaScratch::new();
    return solve_with(f, cfg, out, &mut sc);
}

/// Allocate physical registers and spill slots for `f` under `cfg` using reusable scratch buffers
/// `sc`. Attempts the hint-aware linear-scan fast path on acyclic single-def functions before
/// falling back to the full greedy priority-queue allocator.
pub(package) fn solve_with(f: &mut RaFunc, cfg: &RaConfig, out: &mut RaResult, sc: &mut RaScratch) bool {
    out.clear();
    let ni = f.insts.len();
    if ni == 0 {
        return true;
    }
    let nv = f.nvregs as usize;
    if f.vreg_fp.len() < nv || f.vreg_remat.len() < nv || f.vreg_def.len() < nv {
        return false;
    }

    sc.reset_fast();
    if f.blocks.len() > 0 {
        sc.blocks.reserve(f.blocks.len());
        for b in 0..f.blocks.len() {
            sc.blocks.push(f.blocks[b]);
        }
    } else {
        sc.blocks.push(RaBlock { lo: 0, hi: ni as u32, succ0: NO_REG, succ1: NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    }
    let nb = sc.blocks.len();

    sc.inst_blk.assign_fill(ni, 0u32);
    for b in 0..nb {
        let blk = sc.blocks[b];
        let lo = blk.lo as usize;
        let hi = if blk.hi as usize <= ni {
            blk.hi as usize
        } else {
            ni
        };
        for i in lo..hi {
            sc.inst_blk[i] = b as u32;
        }
    }

    let mut has_any_loop = false;
    let mut is_acyclic = true;
    for b in 0..nb {
        if sc.blocks[b].loop_depth > 0 {
            if cfg.allow_split && nb > 1 {
                has_any_loop = true;
            }
            is_acyclic = false;
            break;
        }
    }

    // Stage 1: build initial live intervals and count virtual-register definitions.
    build_intervals(
        f,
        &sc.blocks,
        &sc.empty_skip,
        &mut sc.seg_pool,
        &mut sc.reg_ranges,
        &mut sc.liveness,
        &mut sc.raw_segs,
        &mut sc.cur_end,
        &mut sc.touched,
    );

    sc.def_count.assign_fill(nv, 0u32);
    sc.single_def.assign_fill(nv, NO_REG);
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        for k in 0..inst.nwr as usize {
            let r = inst.wr[k];
            if r >= VREG_BASE && r != NO_REG {
                let v = (r - VREG_BASE) as usize;
                if v >= nv {
                    return false;
                }
                if k == 1 && inst.wr[1] == inst.wr[0] {
                    continue;
                }
                sc.def_count[v] += 1;
                if sc.def_count[v] == 1 {
                    sc.single_def[v] = i as u32;
                } else {
                    sc.single_def[v] = NO_REG;
                }
            }
        }
        for k in 0..inst.nrd as usize {
            let r = inst.rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let v = (r - VREG_BASE) as usize;
                if v >= nv {
                    return false;
                }
            }
        }
    }
    for v in 0..nv {
        if f.vreg_def[v] < ni as u32 && sc.def_count[v] == 1 {
            sc.single_def[v] = f.vreg_def[v];
        }
    }

    if is_acyclic && try_linear_scan_fast(f, cfg, out, sc) {
        if ni > 4096 || nv > 4096 {
            sc.trim_fast_bloated();
        }
        return true;
    }

    let ok = solve_greedy(f, cfg, out, sc, has_any_loop);
    if ni > 4096 || nv > 4096 {
        sc.trim_fast_bloated();
        sc.trim_slow_bloated();
    }
    return ok;
}

@noinline
fn solve_greedy(f: &mut RaFunc, cfg: &RaConfig, out: &mut RaResult, sc: &mut RaScratch, has_any_loop: bool) bool {
    let ni = f.insts.len();
    let nv = f.nvregs as usize;
    sc.reset_slow();

    let blocks = &sc.blocks;
    let nb = blocks.len();
    let inst_blk = &sc.inst_blk;
    let seg_pool = &mut sc.seg_pool;
    let reg_ranges = &sc.reg_ranges;
    let def_count = &sc.def_count;
    let single_def = &sc.single_def;

    let pred_at = &mut sc.pred_at;
    let preds = &mut sc.preds;
    let has_jtbl_pred = &mut sc.has_jtbl_pred;
    let mut split_cfg_built = false;
    let split_reloads = &mut sc.split_reloads;
    let split_stores = &mut sc.split_stores;
    let hole_stores = &mut sc.hole_stores;
    let hole_reloads = &mut sc.hole_reloads;
    let loop_in = &mut sc.loop_in;
    let loop_q = &mut sc.loop_q;
    let loop_blks = &mut sc.loop_blks;
    let loop_out_preds = &mut sc.loop_out_preds;
    let loop_reloads = &mut sc.loop_reloads;
    let best_loop_blks = &mut sc.best_loop_blks;
    let best_loop_reloads = &mut sc.best_loop_reloads;
    let best_loop_segs = &mut sc.best_loop_segs;
    let pref_sc = &mut sc.pref_sc;
    let pcnt = &mut sc.pcnt;
    let pcur = &mut sc.pcur;

    let has_no_csr = f.vreg_no_csr.len() == nv;
    let fp_base = cfg_fp_base(cfg);
    let has_no_upper = fp_base == 16 && f.vreg_no_upper.len() == nv && (cfg.fp_alloc & 0xFFFF00000000u64) != 0;
    let has_vsize = f.vreg_size.len() == nv;
    let uf_parent = &mut sc.uf_parent;
    let vreg_range = &mut sc.vreg_range;
    let vreg_remat_cur = &mut sc.vreg_remat_cur;
    let vreg_def_cur = &mut sc.vreg_def_cur;
    let vreg_defs_cur = &mut sc.vreg_defs_cur;
    let vreg_coalesced = &mut sc.vreg_coalesced;
    uf_parent.reserve(nv);
    vreg_range.reserve(nv);
    vreg_remat_cur.reserve(nv);
    vreg_def_cur.reserve(nv);
    vreg_defs_cur.reserve(nv);
    vreg_coalesced.assign_fill(nv, false);
    for v in 0..nv {
        uf_parent.push(v as u32);
        vreg_range.push(reg_ranges[VREG_BASE as usize + v]);
        vreg_remat_cur.push(f.vreg_remat[v]);
        vreg_def_cur.push(single_def[v]);
        vreg_defs_cur.push(def_count[v]);
    }

    let is_deleted_copy = &mut sc.is_deleted_copy;
    is_deleted_copy.assign_fill(ni, false);

    // Stage 2: union-find copy and two-address (`RAF_TIED`) coalescing in descending loop/freq order.
    let cands = &mut sc.cands;
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        let is_cp = (inst.fl & RAF_COPY) != 0 && (inst.fl & RAF_NO_COALESCE) == 0;
        let is_td = (inst.fl & RAF_TIED) != 0;
        if !is_cp && !is_td || inst.nwr < 1 || inst.nrd < 1 {
            continue;
        }
        let dst = inst.wr[0];
        let src = inst.rd[0];
        if dst == NO_REG || src == NO_REG {
            continue;
        }
        let blk = blocks[inst_blk[i] as usize];
        let freq = if blk.freq > 0 {
            blk.freq
        } else {
            1u32
        };
        cands.push(CopyCand { inst: i as u32, freq: freq, depth: blk.loop_depth, is_copy: is_cp });
    }
    cands.sort_by(
        |a: &CopyCand, b: &CopyCand| if copy_cand_gt(*a, *b) {
            -1
        } else if copy_cand_gt(*b, *a) {
            1
        } else {
            0
        },
    );

    for ci in 0..cands.len() {
        let cand = cands[ci];
        let i = cand.inst as usize;
        let inst = f.insts[i];
        let dst = inst.wr[0];
        let src = inst.rd[0];
        if dst < VREG_BASE || src < VREG_BASE {
            if cand.is_copy && dst == src {
                is_deleted_copy[i] = true;
                out.coalesced += 1;
            }
            continue;
        }
        let vd = uf_find(uf_parent, dst - VREG_BASE);
        let vs = uf_find(uf_parent, src - VREG_BASE);
        if vd == vs {
            if cand.is_copy {
                is_deleted_copy[i] = true;
                out.coalesced += 1;
            }
            continue;
        }
        if f.vreg_fp[vd as usize] != f.vreg_fp[vs as usize] {
            continue;
        }
        if has_no_csr && f.vreg_no_csr[vd as usize] != f.vreg_no_csr[vs as usize] {
            continue;
        }
        if has_no_upper && f.vreg_no_upper[vd as usize] != f.vreg_no_upper[vs as usize] {
            continue;
        }
        if has_vsize && f.vreg_size[vd as usize] != f.vreg_size[vs as usize] {
            continue;
        }
        let rd_remat = vreg_remat_cur[vd as usize];
        let rs_remat = vreg_remat_cur[vs as usize];
        if rd_remat {
            continue;
        }
        if rs_remat {
            if !cand.is_copy || vreg_defs_cur[vd as usize] != 1 || vreg_def_cur[vd as usize] != cand.inst {
                continue;
            }
        }
        if ranges_overlap(seg_pool, vreg_range[vd as usize], vreg_range[vs as usize]) {
            continue;
        }
        let root = if rs_remat {
            vs
        } else if vd < vs {
            vd
        } else {
            vs
        };
        let child = if root == vd {
            vs
        } else {
            vd
        };
        uf_parent[child as usize] = root;
        vreg_coalesced[root as usize] = true;
        let merged = merge_ranges(seg_pool, vreg_range[root as usize], vreg_range[child as usize]);
        vreg_range[root as usize] = merged;
        if cand.is_copy {
            let new_defs = vreg_defs_cur[root as usize] + vreg_defs_cur[child as usize] - 1;
            vreg_defs_cur[root as usize] = new_defs;
            if new_defs == 1 {
                if vreg_def_cur[root as usize] == cand.inst {
                    vreg_def_cur[root as usize] = vreg_def_cur[child as usize];
                }
            } else {
                vreg_def_cur[root as usize] = NO_REG;
            }
            is_deleted_copy[i] = true;
        } else {
            let new_defs = vreg_defs_cur[root as usize] + vreg_defs_cur[child as usize];
            vreg_defs_cur[root as usize] = new_defs;
            vreg_def_cur[root as usize] = NO_REG;
        }
        out.coalesced += 1;
    }

    // Stage 3: collect operand occurrences, spill weights, and physical copy hints; seed max-heap.
    let vregs = &mut sc.vregs;
    vregs.reserve(nv + 32);
    for v in 0..nv {
        let mut dv = empty_dyn_vreg();
        dv.is_fp = f.vreg_fp[v];
        dv.is_remat = vreg_remat_cur[v];
        dv.orig_vreg = v as u32;
        dv.def_inst = vreg_def_cur[v];
        if dv.def_inst < ni as u32 {
            dv.def_loop_depth = blocks[inst_blk[dv.def_inst as usize] as usize].loop_depth;
        }
        if dv.is_remat && dv.def_inst < ni as u32 && (f.insts[dv.def_inst as usize].fl & RAF_REMAT_HEAVY) != 0 {
            dv.is_heavy_remat = true;
        }
        dv.has_coalesced = vreg_coalesced[v];
        dv.range = vreg_range[v];
        if dv.range.len > 0 {
            dv.min_pos = seg_pool[dv.range.off as usize].start;
            dv.max_pos = seg_pool[(dv.range.off + dv.range.len - 1) as usize].end;
        }
        vregs.push(dv);
    }

    let entry_freq0: u32 = if blocks.len() > 0 && blocks[0].freq > 0 {
        blocks[0].freq
    } else {
        1u32
    };
    let static_floor: u32 = if entry_freq0 >= 32 {
        entry_freq0 / 32
    } else {
        0u32
    };
    let occs = &mut sc.occs;
    occs.reserve(ni * 3 + 16);
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] {
            continue;
        }
        let blk = blocks[inst_blk[i] as usize];
        let freq = if blk.freq > 0 {
            blk.freq
        } else {
            1u32
        };
        let eff_freq: u64 = freq as u64 + static_floor as u64;
        let depth: u64 = blk.loop_depth;
        let ref_cost: u64 = eff_freq.saturating_mul(1u64 + 8u64 * depth);
        let copy_w: u32 = if ref_cost > 0xFFFFFFFFu64 {
            0xFFFFFFFFu32
        } else if ref_cost == 0 {
            1u32
        } else {
            ref_cost as u32
        };

        for k in 0..inst.nrd as usize {
            let r = inst.rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(uf_parent, r - VREG_BASE) as usize;
                let idx = occs.len() as u32;
                occs.push(Occ { inst: i as u32, is_wr: false, op_idx: k as u8, next: vregs[c].occ_head });
                vregs[c].occ_head = idx;
                if depth > 0 {
                    vregs[c].has_loop_use = true;
                }
                let is_deeper_use = vregs[c].is_remat && vregs[c].def_inst < ni as u32 && blk.loop_depth > vregs[c].def_loop_depth;
                if is_deeper_use {
                    vregs[c].has_deeper_loop_use = true;
                }
                let foldable = cfg.allow_fold && inst.fold_idx == k as i8 && !((inst.fl & RAF_TIED) != 0 && k == 0);
                let copy_to_phys = (inst.fl & RAF_COPY) != 0 && inst.nwr == 1 && inst.wr[0] < VREG_BASE;
                let add_c = if vregs[c].is_remat {
                    if vregs[c].is_heavy_remat && (is_deeper_use || depth > 0) {
                        if cfg.allow_remat && copy_to_phys {
                            (ref_cost / 2).max(1)
                        } else {
                            ref_cost
                        }
                    } else if cfg.allow_remat && copy_to_phys {
                        1u64
                    } else {
                        (ref_cost / 2).max(1)
                    }
                } else if foldable {
                    (ref_cost / 3 * 2).max(1)
                } else {
                    ref_cost
                };
                vregs[c].raw_cost = vregs[c].raw_cost.saturating_add(add_c);
            }
        }
        for k in 0..inst.nwr as usize {
            let r = inst.wr[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(uf_parent, r - VREG_BASE) as usize;
                let idx = occs.len() as u32;
                occs.push(Occ { inst: i as u32, is_wr: true, op_idx: k as u8, next: vregs[c].occ_head });
                vregs[c].occ_head = idx;
                if !vregs[c].is_remat {
                    vregs[c].raw_cost = vregs[c].raw_cost.saturating_add(ref_cost);
                }
            }
        }

        if (inst.fl & (RAF_COPY | RAF_TIED)) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
            let dst = inst.wr[0];
            let src = inst.rd[0];
            let (vr, pr) = if dst < VREG_BASE && src >= VREG_BASE && src != NO_REG {
                (src - VREG_BASE, dst as u8)
            } else if src < VREG_BASE && dst >= VREG_BASE && dst != NO_REG {
                (dst - VREG_BASE, src as u8)
            } else {
                (NO_REG, PHYS_NONE)
            };
            if vr != NO_REG {
                let c = uf_find(uf_parent, vr) as usize;
                let pool = if vregs[c].is_fp {
                    if has_no_upper && vregs[c].orig_vreg as usize < nv && f.vreg_no_upper[vregs[c].orig_vreg as usize] {
                        cfg.fp_alloc & ~0xFFFF00000000u64
                    } else {
                        cfg.fp_alloc
                    }
                } else {
                    cfg.gp_alloc
                };
                if pr >= fp_base == vregs[c].is_fp && (pool >> pr & 1u64) != 0 {
                    add_hint(&mut vregs[c], pr, freq);
                }
            } else if (inst.fl & RAF_COPY) != 0 && dst >= VREG_BASE && dst != NO_REG && src >= VREG_BASE && src != NO_REG {
                let cd = uf_find(uf_parent, dst - VREG_BASE) as usize;
                let cs = uf_find(uf_parent, src - VREG_BASE) as usize;
                if cd != cs && vregs[cd].is_fp == vregs[cs].is_fp && vregs[cd].range.len > 0 && vregs[cs].range.len > 0 {
                    add_copy_partner(&mut vregs[cd], cs as u32, copy_w);
                    add_copy_partner(&mut vregs[cs], cd as u32, copy_w);
                }
            }
        }
    }

    let heap = &mut sc.heap;
    heap.reserve(nv);
    let mut hinted_mask: u64 = 0;
    let mut hint_count: [u16; 64] = [0; 64];
    for v in 0..nv {
        if uf_parent[v] != v as u32 || vregs[v].range.len == 0 || vregs[v].occ_head == NO_REG {
            continue;
        }
        for hi in 0..4usize {
            let hp = vregs[v].hint_reg[hi];
            if hp < VREG_BASE as u8 {
                hinted_mask |= 1u64 << hp as u64;
                if hint_count[hp as usize] < 65535 {
                    hint_count[hp as usize] += 1;
                }
            }
        }
        let tlen = range_total_len(seg_pool, vregs[v].range);
        let eff_cost = if cfg.allow_remat && vregs[v].is_remat {
            if vregs[v].is_heavy_remat && vregs[v].has_deeper_loop_use {
                vregs[v].raw_cost
            } else if vregs[v].is_heavy_remat && vregs[v].has_loop_use {
                (vregs[v].raw_cost >> 1).max(1)
            } else {
                (vregs[v].raw_cost >> 2).max(1)
            }
        } else {
            vregs[v].raw_cost
        };
        vregs[v].weight = compute_weight(eff_cost, tlen);
        heap_push(heap, vregs, v as u32);
    }

    let phys_segs = &mut sc.phys_segs;

    let vspill_range = &mut sc.vspill_range;
    let vspill_fp = &mut sc.vspill_fp;
    let pending_folds = &mut sc.pending_folds;
    let mut used_csr: u64 = 0;
    let mut rr_gp: u8 = 0;
    let mut rr_fp: u8 = fp_base;

    let confs = &mut sc.confs;
    let best_confs = &mut sc.best_confs;
    let tmp_insts = &mut sc.tmp_insts;
    let tmp_occ_ids = &mut sc.tmp_occ_ids;

    let entry_freq: u32 = if blocks.len() > 0 && blocks[0].freq > 0 {
        blocks[0].freq
    } else {
        1u32
    };
    let remat_csr_thresh: u64 = (entry_freq as u64 * 8u64).max(cfg.csr_cost);

    // Stage 4: greedy priority-queue loop (assign -> evict -> CSR relocate -> split -> remat -> spill).
    let max_ra_steps: usize = (nv + ni + 64) * 32;
    let mut ra_steps: usize = 0;

    while heap.len() > 0 {
        ra_steps += 1;
        if ra_steps > max_ra_steps {
            return false;
        }
        let vid = heap_pop(heap);
        let mut v = vregs[vid as usize];
        if v.assigned_phys != PHYS_NONE || v.spilled || v.rematted || v.range.len == 0 {
            continue;
        }

        let no_csr = has_no_csr && v.orig_vreg as usize < nv && f.vreg_no_csr[v.orig_vreg as usize];
        let no_upper = has_no_upper && v.is_fp && v.orig_vreg as usize < nv && f.vreg_no_upper[v.orig_vreg as usize];
        let (pool, caller, callee) = vreg_pools(cfg, v.is_fp, no_csr, no_upper);
        let pair_free = cfg.csr_pair_free && ((used_csr & callee).count_ones() & 1) != 0;
        let eff_csr_cost: u64 = if pair_free {
            0u64
        } else {
            cfg.csr_cost
        };
        let hoisted_heavy_remat = v.is_remat && v.is_heavy_remat && v.has_deeper_loop_use;
        let csr_allowed = if v.is_remat && !hoisted_heavy_remat && !(v.is_heavy_remat && v.has_loop_use) {
            v.raw_cost > remat_csr_thresh
        } else {
            v.raw_cost > eff_csr_cost
        };

        let mut chosen: u8 = PHYS_NONE;

        let mut pref_regs: [u8; 8] = [PHYS_NONE; 8];
        let n_prefs = collect_pref_regs(vregs, v, &hint_count, &mut pref_regs);
        for hi in 0..n_prefs {
            let p = pref_regs[hi];
            if p >= VREG_BASE as u8 || (pool >> p & 1u64) == 0 {
                continue;
            }
            let is_unused_csr = ((callee & ~used_csr) >> p & 1u64) != 0;
            if is_unused_csr && !csr_allowed {
                continue;
            }
            if is_phys_free_for(seg_pool, reg_ranges, phys_segs, v, p) {
                chosen = p;
                break;
            }
        }

        if chosen == PHYS_NONE {
            // When volatile registers are scarce relative to CSRs (e.g. Win64 XMM0..5 or Win64 GP),
            // pack disjoint short intervals into the lowest free volatile registers instead of
            // round-robin spreading them across all volatile registers and forcing CSR spills.
            let pack_caller = callee != 0 && caller.count_ones() <= 8;
            let rr = if v.is_fp {
                rr_fp
            } else {
                rr_gp
            };
            let unh = caller & ~hinted_mask;
            let hnt = caller & hinted_mask;
            let tiers: [u64; 4] = if fp_base == 16 {
                if v.is_fp {
                    [unh & 0xFFFF0000u64, unh & 0xFFFF00000000u64, hnt & 0xFFFF0000u64, hnt & 0xFFFF00000000u64]
                } else {
                    [unh & 0xFFu64, unh & ~0xFFu64, hnt & 0xFFu64, hnt & ~0xFFu64]
                }
            } else {
                [unh, 0u64, hnt, 0u64]
            };
            for ti in 0..4usize {
                let tier = tiers[ti];
                if tier == 0 {
                    continue;
                }
                let hi_m = if pack_caller {
                    tier
                } else if rr < 63 {
                    tier & ~((1u64 << rr as u64 + 1) - 1u64)
                } else {
                    0u64
                };
                let lo_m = tier & ~hi_m;
                let halves: [u64; 2] = [hi_m, lo_m];
                for hi_i in 0..2usize {
                    let mut m = halves[hi_i];
                    while m != 0 {
                        let p = m.trailing_zeros() as u8;
                        m &= m - 1;
                        if is_phys_free_for(seg_pool, reg_ranges, phys_segs, v, p) {
                            chosen = p;
                            break;
                        }
                    }
                    if chosen != PHYS_NONE {
                        break;
                    }
                }
                if chosen != PHYS_NONE {
                    break;
                }
            }
            if chosen != PHYS_NONE && !pack_caller {
                if v.is_fp {
                    rr_fp = chosen;
                } else {
                    rr_gp = chosen;
                }
            }
        }

        if chosen == PHYS_NONE {
            let mut m = callee & used_csr;
            while m != 0 {
                let p = m.trailing_zeros() as u8;
                m &= m - 1;
                if is_phys_free_for(seg_pool, reg_ranges, phys_segs, v, p) {
                    chosen = p;
                    break;
                }
            }
        }

        // Before activating an unused CSR, try packing 1..=2 conflicting intervals off a volatile
        // register `p` onto other free volatile register(s) so `v` fits without touching a CSR.
        if chosen == PHYS_NONE && !v.is_split_local && (callee & ~used_csr) != 0 && caller != 0 {
            let mut pm = caller;
            while pm != 0 && chosen == PHYS_NONE {
                let p = pm.trailing_zeros() as u8;
                pm &= pm - 1;
                if ranges_overlap(seg_pool, v.range, reg_ranges[p as usize]) {
                    continue;
                }
                phys_collect_conflicts(seg_pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, confs);
                if confs.len() == 0 || confs.len() > 2 {
                    continue;
                }
                let mut ok = true;
                let mut dst_q: [u8; 2] = [PHYS_NONE; 2];
                for ci in 0..confs.len() {
                    let cid = confs[ci];
                    let cv = vregs[cid as usize];
                    if cv.is_split_local {
                        ok = false;
                        break;
                    }
                    let cv_no_upper = has_no_upper && cv.is_fp && cv.orig_vreg as usize < nv && f.vreg_no_upper[cv.orig_vreg as usize];
                    let mut qm = if cv_no_upper {
                        caller & 0xFFFFFFFFu64
                    } else {
                        caller
                    } & ~(1u64 << p as u64);
                    let mut found_q = PHYS_NONE;
                    while qm != 0 {
                        let q = qm.trailing_zeros() as u8;
                        qm &= qm - 1;
                        if is_phys_free_for(seg_pool, reg_ranges, phys_segs, cv, q) {
                            found_q = q;
                            break;
                        }
                    }
                    if found_q == PHYS_NONE {
                        ok = false;
                        break;
                    }
                    dst_q[ci] = found_q;
                }
                if ok {
                    for ci in 0..confs.len() {
                        let cid = confs[ci];
                        phys_remove(phys_segs, p, cid);
                        phys_assign(seg_pool, phys_segs, vregs, cid, dst_q[ci]);
                    }
                    chosen = p;
                }
            }
        }

        if chosen == PHYS_NONE && !v.is_split_local && csr_allowed {
            let mut m = callee & ~used_csr;
            while m != 0 {
                let p = m.trailing_zeros() as u8;
                m &= m - 1;
                if is_phys_free_for(seg_pool, reg_ranges, phys_segs, v, p) {
                    chosen = p;
                    break;
                }
            }
        }

        if chosen != PHYS_NONE {
            phys_assign(seg_pool, phys_segs, vregs, vid, chosen);
            if (callee >> chosen & 1u64) != 0 {
                used_csr |= 1u64 << chosen;
            }
            continue;
        }

        let primary_evict_mask = if v.is_split_local {
            caller | callee & used_csr
        } else if csr_allowed {
            pool
        } else {
            caller | callee & used_csr
        };
        chosen = try_evict(
            seg_pool,
            reg_ranges,
            phys_segs,
            vregs,
            heap,
            vid,
            primary_evict_mask,
            confs,
            best_confs,
            &mut out.evictions,
        );

        if chosen == PHYS_NONE && v.is_split_local {
            let mut m = callee & ~used_csr;
            while m != 0 {
                let p = m.trailing_zeros() as u8;
                m &= m - 1;
                if is_phys_free_for(seg_pool, reg_ranges, phys_segs, v, p) {
                    chosen = p;
                    break;
                }
            }
            if chosen == PHYS_NONE {
                chosen = try_evict(
                    seg_pool,
                    reg_ranges,
                    phys_segs,
                    vregs,
                    heap,
                    vid,
                    pool,
                    confs,
                    best_confs,
                    &mut out.evictions,
                );
            }
        }

        if chosen != PHYS_NONE {
            phys_assign(seg_pool, phys_segs, vregs, vid, chosen);
            if (callee >> chosen & 1u64) != 0 {
                used_csr |= 1u64 << chosen;
            }
            continue;
        }

        // CSR relocation before spill: if `v` is blocked only by `!csr_allowed` and every non-CSR
        // register is busy at `v`'s def, move one conflicting high-cost caller-saved vreg to a free
        // unused CSR so `v` takes its slot with zero spill and no extra CSR beyond spilling.
        if chosen == PHYS_NONE && !v.is_split_local && !v.is_remat && !csr_allowed && (callee & ~used_csr) != 0 && v.def_inst != NO_REG {
            let def_slot = v.def_inst * 2 + 1;
            let mut def_blocked = true;
            let mut dm = caller | callee & used_csr;
            while dm != 0 {
                let dp = dm.trailing_zeros();
                dm &= dm - 1;
                if !range_contains_slot(seg_pool, reg_ranges[dp], def_slot) && !phys_contains_slot(
                    &phys_segs[dp],
                    def_slot,
                ) {
                    def_blocked = false;
                    break;
                }
            }
            if def_blocked {
                let mut reloc_p: u8 = PHYS_NONE;
                let mut reloc_c: u8 = PHYS_NONE;
                let mut reloc_cid: u32 = NO_REG;
                let mut pm = caller;
                while pm != 0 && reloc_p == PHYS_NONE {
                    let p = pm.trailing_zeros() as u8;
                    pm &= pm - 1;
                    if ranges_overlap(seg_pool, v.range, reg_ranges[p as usize]) {
                        continue;
                    }
                    phys_collect_conflicts(seg_pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, confs);
                    if confs.len() != 1 {
                        continue;
                    }
                    let cid = confs[0];
                    let cv = vregs[cid as usize];
                    if cv.is_split_local || cv.raw_cost <= eff_csr_cost {
                        continue;
                    }
                    if has_no_csr && cv.orig_vreg as usize < nv && f.vreg_no_csr[cv.orig_vreg as usize] {
                        continue;
                    }
                    let cv_no_upper = has_no_upper && cv.is_fp && cv.orig_vreg as usize < nv && f.vreg_no_upper[cv.orig_vreg as usize];
                    let mut cm = if cv_no_upper {
                        callee & 0xFFFFFFFFu64
                    } else {
                        callee
                    } & ~used_csr;
                    while cm != 0 {
                        let c = cm.trailing_zeros() as u8;
                        cm &= cm - 1;
                        if is_phys_free_for(seg_pool, reg_ranges, phys_segs, cv, c) {
                            reloc_p = p;
                            reloc_c = c;
                            reloc_cid = cid;
                            break;
                        }
                    }
                }
                if reloc_p != PHYS_NONE {
                    phys_remove(phys_segs, reloc_p, reloc_cid);
                    phys_assign(seg_pool, phys_segs, vregs, reloc_cid, reloc_c);
                    used_csr |= 1u64 << reloc_c;
                    phys_assign(seg_pool, phys_segs, vregs, vid, reloc_p);
                    continue;
                }
            }
        }

        if v.is_split_local {
            return false;
        }

        // --- Step C.0: Cold-call hole split (single-def or multi-def): when a hot vreg fails
        // allocation only because it crosses 1..=8 strictly colder clobbering calls, punch holes
        // around those cold calls (`EDIT_STORE_BEFORE` before arg setup, `EDIT_RELOAD` after) so
        // the vreg stays in a caller-saved register on the hot path with zero hot-path stack ops.
        if cfg.allow_split && v.split_count == 0 && v.vspill_id == NO_REG && (!v.is_remat || hoisted_heavy_remat) && caller != 0 {
            let call_clob_check = if v.is_fp {
                caller
            } else {
                caller & ~(1u64 << 10 | 1u64 << 11)
            };
            tmp_occ_ids.truncate(0);
            let mut cur_o = v.occ_head;
            let mut max_use_freq: u32 = 0;
            let mut total_use_freq: u64 = 0;
            let mut n_rd_uses: u32 = 0;
            let mut has_loop_use = false;
            while cur_o != NO_REG {
                let o = occs[cur_o as usize];
                tmp_occ_ids.push(cur_o);
                if !o.is_wr {
                    n_rd_uses += 1;
                }
                let ob = blocks[inst_blk[o.inst as usize] as usize];
                let fq = if ob.freq > 0 {
                    ob.freq
                } else {
                    1u32
                };
                if fq > max_use_freq {
                    max_use_freq = fq;
                }
                total_use_freq += fq;
                if ob.loop_depth > 0 {
                    has_loop_use = true;
                }
                cur_o = o.next;
            }
            if max_use_freq > 1 && call_clob_check != 0 && tmp_occ_ids.len() >= 1 && (!v.is_remat || n_rd_uses >= 2) {
                hole_stores.truncate(0);
                hole_reloads.truncate(0);
                let seg_save = seg_pool.len();
                let mut n_holes: u32 = 0;
                let mut total_hole_freq: u64 = 0;
                let mut holes_ok = true;
                for s_i in 0..v.range.len as usize {
                    if !holes_ok {
                        break;
                    }
                    let seg = seg_pool[v.range.off as usize + s_i];
                    let mut seg_s = seg.start;
                    let mut ci = seg.start / 2;
                    let ci_hi = ((seg.end + 1) / 2).min(ni as u32);
                    while ci < ci_hi {
                        let cinst = f.insts[ci as usize];
                        let is_clob = (cinst.fl & RAF_DEAD) == 0 && !is_deleted_copy[ci as usize] && (cinst.fl & RAF_CALL) != 0 && (cinst.clob & call_clob_check) != 0 && ci * 2 + 1 >= seg_s && ci * 2 + 1 < seg.end;
                        if !is_clob {
                            ci += 1;
                            continue;
                        }
                        let cb = inst_blk[ci as usize];
                        let blk = blocks[cb as usize];
                        let cfq = if blk.freq > 0 {
                            blk.freq
                        } else {
                            1u32
                        };
                        let cold_ok = if has_loop_use {
                            cfq < max_use_freq
                        } else {
                            cfq * 2 <= max_use_freq
                        };
                        if !cold_ok || n_holes >= 8 {
                            holes_ok = false;
                            break;
                        }
                        // Walk backwards over contiguous pre-call fixed-phys arg setup copies.
                        let mut scan = ci;
                        while scan > blk.lo && scan * 2 > seg_s {
                            let pi_idx = scan - 1;
                            let pinst = f.insts[pi_idx as usize];
                            if (pinst.fl & RAF_DEAD) != 0 || is_deleted_copy[pi_idx as usize] || is_remat_def_inst(
                                f,
                                pi_idx,
                            ) {
                                scan = pi_idx;
                                continue;
                            }
                            let is_arg_setup = pinst.nwr == 1 && pinst.wr[0] < VREG_BASE && (pinst.fl & (RAF_CALL | RAF_BRANCH)) == 0;
                            if !is_arg_setup {
                                break;
                            }
                            let mut touches_v = false;
                            for oi in 0..tmp_occ_ids.len() {
                                if occs[tmp_occ_ids[oi] as usize].inst == pi_idx {
                                    touches_v = true;
                                    break;
                                }
                            }
                            if touches_v {
                                break;
                            }
                            scan = pi_idx;
                        }
                        if scan * 2 < seg_s || (f.insts[scan as usize].fl & RAF_DEAD) != 0 || is_deleted_copy[scan as usize] {
                            holes_ok = false;
                            break;
                        }
                        // Advance `ri` past any adjacent cold clobbering calls and fixed-phys return copies.
                        let mut ri = ci + 1;
                        while ri < blk.hi && ri * 2 < seg.end {
                            let rinst = f.insts[ri as usize];
                            if (rinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ri as usize] || is_remat_def_inst(f, ri) {
                                ri += 1;
                                continue;
                            }
                            let mut touches_v = false;
                            for oi in 0..tmp_occ_ids.len() {
                                if occs[tmp_occ_ids[oi] as usize].inst == ri {
                                    touches_v = true;
                                    break;
                                }
                            }
                            if touches_v {
                                break;
                            }
                            if (rinst.fl & RAF_CALL) != 0 && (rinst.clob & call_clob_check) != 0 {
                                n_holes += 1;
                                if n_holes > 8 {
                                    holes_ok = false;
                                    break;
                                }
                                ri += 1;
                                continue;
                            }
                            if (rinst.fl & RAF_COPY) != 0 && rinst.nrd == 1 && rinst.rd[0] < VREG_BASE {
                                ri += 1;
                                continue;
                            }
                            break;
                        }
                        if !holes_ok || ri >= blk.hi || ri * 2 >= seg.end || (f.insts[ri as usize].fl & RAF_DEAD) != 0 || is_deleted_copy[ri as usize] {
                            holes_ok = false;
                            break;
                        }
                        // Verify no occurrence of `v` falls inside `[scan, ri)`.
                        for oi in 0..tmp_occ_ids.len() {
                            let oinst = occs[tmp_occ_ids[oi] as usize].inst;
                            if oinst >= scan && oinst < ri {
                                holes_ok = false;
                                break;
                            }
                        }
                        if !holes_ok {
                            break;
                        }
                        n_holes += 1;
                        total_hole_freq += cfq;
                        let st_end = scan * 2;
                        if hole_reloads.len() > 0 && hole_reloads[hole_reloads.len() - 1] == scan && st_end == seg_s {
                            // Back-to-back cold calls in the same block: extend the previous hole across
                            // this call instead of reloading and immediately re-storing at `scan`.
                            hole_reloads[hole_reloads.len() - 1] = ri;
                        } else {
                            if st_end > seg_s {
                                seg_pool.push(Segment { start: seg_s, end: st_end });
                            }
                            hole_stores.push(scan | 0x80000000u32);
                            hole_reloads.push(ri);
                        }
                        seg_s = ri * 2;
                        ci = ri;
                    }
                    if !holes_ok {
                        break;
                    }
                    if seg.end > seg_s {
                        seg_pool.push(Segment { start: seg_s, end: seg.end });
                    }
                }
                if holes_ok && n_holes >= 1 && (has_loop_use || total_hole_freq * 2 < total_use_freq) && seg_pool.len() > seg_save {
                    let raw_r = Range { off: seg_save as u32, len: (seg_pool.len() - seg_save) as u32 };
                    let nlen = sort_and_coalesce_range(seg_pool, raw_r);
                    let hot_r = Range { off: seg_save as u32, len: nlen };
                    if range_has_free_reg(seg_pool, reg_ranges, phys_segs, hot_r, caller) {
                        let vspill = if v.vspill_id != NO_REG {
                            v.vspill_id
                        } else {
                            let sid = vspill_range.len() as u32;
                            vspill_range.push(v.range);
                            vspill_fp.push(v.is_fp);
                            vregs[vid as usize].vspill_id = sid;
                            out.spills += 1;
                            sid
                        };
                        let st_lo = split_stores.len() as u32;
                        for k in 0..hole_stores.len() {
                            split_stores.push(hole_stores[k]);
                        }
                        let st_hi = split_stores.len() as u32;
                        let rl_lo = split_reloads.len() as u32;
                        for k in 0..hole_reloads.len() {
                            split_reloads.push(hole_reloads[k]);
                        }
                        let rl_hi = split_reloads.len() as u32;
                        let mut v_hot = empty_dyn_vreg();
                        v_hot.is_fp = v.is_fp;
                        v_hot.split_count = 3;
                        v_hot.has_coalesced = v.has_coalesced;
                        v_hot.orig_vreg = v.orig_vreg;
                        v_hot.hint_reg = v.hint_reg;
                        v_hot.hint_w = v.hint_w;
                        v_hot.copy_partner = v.copy_partner;
                        v_hot.copy_w = v.copy_w;
                        v_hot.range = hot_r;
                        v_hot.min_pos = seg_pool[seg_save].start;
                        v_hot.max_pos = seg_pool[seg_save + nlen as usize - 1].end;
                        v_hot.vspill_id = vspill;
                        v_hot.extra_stores_lo = st_lo;
                        v_hot.extra_stores_hi = st_hi;
                        v_hot.extra_reloads_lo = rl_lo;
                        v_hot.extra_reloads_hi = rl_hi;
                        v_hot.occ_head = v.occ_head;
                        v_hot.raw_cost = v.raw_cost;
                        v_hot.weight = compute_weight(v_hot.raw_cost, range_total_len(seg_pool, hot_r));
                        let hot_id = vregs.len() as u32;
                        vregs.push(v_hot);
                        vregs[vid as usize].spilled = true;
                        vregs[vid as usize].occ_head = NO_REG;
                        out.splits += 1;
                        heap_push(heap, vregs, hot_id);
                        continue;
                    }
                }
                seg_pool.truncate(seg_save);
            }
        }

        // --- Step C: Live-Range Splitting (bounded: up to 3 sequential loop/block splits per vreg, single-def non-remat or hoisted heavy remat) ---
        if cfg.allow_split && v.split_count < 3 && (!v.is_remat || hoisted_heavy_remat) && (!v.has_coalesced || !v.is_fp) && v.def_inst != NO_REG {
            let def_i = v.def_inst;
            let def_blk = inst_blk[def_i as usize];
            tmp_occ_ids.truncate(0);
            let mut cur_o = v.occ_head;
            while cur_o != NO_REG {
                tmp_occ_ids.push(cur_o);
                cur_o = occs[cur_o as usize].next;
            }
            let mut all_in_def_blk = true;
            let mut max_use_i: u32 = def_i;
            let mut n_uses: u32 = 0;
            for oi in 0..tmp_occ_ids.len() {
                let o = occs[tmp_occ_ids[oi] as usize];
                if !o.is_wr {
                    n_uses += 1;
                    if o.inst > max_use_i {
                        max_use_i = o.inst;
                    }
                    if o.inst <= def_i || inst_blk[o.inst as usize] != def_blk {
                        all_in_def_blk = false;
                    }
                }
            }

            let mut did_split = false;

            if v.split_count == 0 && all_in_def_blk && n_uses >= 1 && max_use_i > def_i {
                let mut split_call: u32 = NO_REG;
                for ci in def_i + 1..max_use_i {
                    let cinst = f.insts[ci as usize];
                    if (cinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ci as usize] {
                        continue;
                    }
                    if (cinst.fl & RAF_CALL) != 0 || (cinst.clob & caller) == caller && caller != 0 {
                        split_call = ci;
                        break;
                    }
                }
                if split_call != NO_REG {
                    let mut pre_uses: u32 = 0;
                    let mut post_uses: u32 = 0;
                    let mut max_pre: u32 = def_i;
                    let mut min_post: u32 = 0xFFFFFFFF;
                    let mut max_post: u32 = 0;
                    for oi in 0..tmp_occ_ids.len() {
                        let o = occs[tmp_occ_ids[oi] as usize];
                        if o.is_wr {
                            continue;
                        }
                        if o.inst <= split_call {
                            pre_uses += 1;
                            if o.inst > max_pre {
                                max_pre = o.inst;
                            }
                        } else {
                            post_uses += 1;
                            if o.inst < min_post {
                                min_post = o.inst;
                            }
                            if o.inst > max_post {
                                max_post = o.inst;
                            }
                        }
                    }
                    if post_uses >= 1 && (pre_uses >= 1 || post_uses >= 2) {
                        let pre_start = def_i * 2 + 1;
                        let pre_end = if pre_uses > 0 {
                            split_read_end(f, occs, tmp_occ_ids, max_pre)
                        } else {
                            def_i * 2 + 2
                        };
                        let post_start = min_post * 2;
                        let post_end = split_read_end(f, occs, tmp_occ_ids, max_post);
                        let pre_r = append_single_seg(seg_pool, pre_start, pre_end);
                        let post_r = append_single_seg(seg_pool, post_start, post_end);
                        let check_pool = if csr_allowed {
                            pool
                        } else {
                            caller | callee & used_csr
                        };
                        let pre_ok = range_can_allocate(
                            seg_pool,
                            reg_ranges,
                            phys_segs,
                            vregs,
                            pre_r,
                            compute_weight(v.raw_cost, pre_end - pre_start),
                            check_pool,
                            confs,
                        );
                        let post_ok = range_can_allocate(
                            seg_pool,
                            reg_ranges,
                            phys_segs,
                            vregs,
                            post_r,
                            compute_weight(v.raw_cost, post_end - post_start),
                            check_pool,
                            confs,
                        );
                        if pre_ok || post_ok {
                            let vspill = vspill_range.len() as u32;
                            vspill_range.push(v.range);
                            vspill_fp.push(v.is_fp);
                            out.spills += 1;

                            let mut v_pre = empty_dyn_vreg();
                            v_pre.is_fp = v.is_fp;
                            v_pre.split_count = 3;
                            v_pre.orig_vreg = v.orig_vreg;
                            v_pre.def_inst = def_i;
                            v_pre.range = pre_r;
                            v_pre.min_pos = pre_start;
                            v_pre.max_pos = pre_end;
                            v_pre.vspill_id = vspill;
                            v_pre.split_store_inst = def_i;
                            v_pre.hint_reg = v.hint_reg;
                            v_pre.hint_w = v.hint_w;
                            v_pre.copy_partner = v.copy_partner;
                            v_pre.copy_w = v.copy_w;

                            let mut v_post = empty_dyn_vreg();
                            v_post.is_fp = v.is_fp;
                            v_post.split_count = 3;
                            v_post.orig_vreg = v.orig_vreg;
                            v_post.range = post_r;
                            v_post.min_pos = post_start;
                            v_post.max_pos = post_end;
                            v_post.vspill_id = vspill;
                            v_post.split_reload_inst = min_post;
                            v_post.hint_reg = v.hint_reg;
                            v_post.hint_w = v.hint_w;
                            v_post.copy_partner = v.copy_partner;
                            v_post.copy_w = v.copy_w;

                            let blk = blocks[def_blk as usize];
                            let freq = if blk.freq > 0 {
                                blk.freq
                            } else {
                                1u32
                            };
                            let rc: u64 = (freq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);

                            for oi in 0..tmp_occ_ids.len() {
                                let oid = tmp_occ_ids[oi];
                                let o = occs[oid as usize];
                                if o.is_wr || o.inst <= split_call {
                                    occs[oid as usize].next = v_pre.occ_head;
                                    v_pre.occ_head = oid;
                                    v_pre.raw_cost = v_pre.raw_cost.saturating_add(rc);
                                } else {
                                    occs[oid as usize].next = v_post.occ_head;
                                    v_post.occ_head = oid;
                                    v_post.raw_cost = v_post.raw_cost.saturating_add(rc);
                                }
                            }
                            v_pre.weight = compute_weight(v_pre.raw_cost, pre_end - pre_start);
                            v_post.weight = compute_weight(v_post.raw_cost, post_end - post_start);

                            let pre_id = vregs.len() as u32;
                            vregs.push(v_pre);
                            let post_id = vregs.len() as u32;
                            vregs.push(v_post);
                            vregs[vid as usize].spilled = true;
                            out.splits += 1;
                            heap_push(heap, vregs, pre_id);
                            heap_push(heap, vregs, post_id);
                            did_split = true;
                        }
                    }
                }
            }

            if !did_split && !all_in_def_blk && n_uses >= 1 && has_any_loop {
                let call_clob_check = if v.is_fp {
                    caller
                } else {
                    caller & ~(1u64 << 10 | 1u64 << 11)
                };
                let mut crosses_clob_call = false;
                if call_clob_check != 0 {
                    for s_i in 0..v.range.len as usize {
                        let seg = seg_pool[v.range.off as usize + s_i];
                        let i_lo = (seg.start / 2) as usize;
                        let i_hi = ((seg.end + 1) / 2) as usize;
                        let lim = if i_hi <= ni {
                            i_hi
                        } else {
                            ni
                        };
                        for ci in i_lo..lim {
                            let cinst = f.insts[ci];
                            if (cinst.fl & RAF_DEAD) == 0 && !is_deleted_copy[ci] && (cinst.fl & RAF_CALL) != 0 && (cinst.clob & call_clob_check) != 0 {
                                let cp = ci as u32 * 2 + 1;
                                if cp >= seg.start && cp < seg.end {
                                    crosses_clob_call = true;
                                    break;
                                }
                            }
                        }
                        if crosses_clob_call {
                            break;
                        }
                    }
                }
                let check_pool = if crosses_clob_call {
                    caller
                } else {
                    caller | callee & used_csr
                };
                let mut best_lscore: u64 = 0;
                let mut best_lrc: u64 = 0;
                best_loop_blks.truncate(0);
                best_loop_reloads.truncate(0);
                best_loop_segs.truncate(0);

                if check_pool != 0 && !split_cfg_built {
                    build_split_cfg(f, blocks, pred_at, preds, has_jtbl_pred, loop_in, pcnt, pcur);
                    split_cfg_built = true;
                }
                let hdr_hi = if check_pool != 0 {
                    nb
                } else {
                    1usize
                };
                for h in 1..hdr_hi {
                    let hd = blocks[h].loop_depth;
                    if hd == 0 || h as u32 == def_blk || has_jtbl_pred[h] {
                        continue;
                    }
                    let plo = pred_at[h] as usize;
                    let phi = pred_at[h + 1] as usize;
                    if phi - plo < 2 {
                        continue;
                    }
                    let mut has_in = false;
                    let mut has_out = false;
                    for pi in plo..phi {
                        let p = preds[pi] as usize;
                        if blocks[p].loop_depth >= hd {
                            has_in = true;
                        } else {
                            has_out = true;
                        }
                    }
                    if !has_in || !has_out {
                        continue;
                    }
                    loop_blks.truncate(0);
                    loop_q.truncate(0);
                    loop_in[h] = true;
                    loop_blks.push(h as u32);
                    let mut bad_loop = false;
                    for pi in plo..phi {
                        let p = preds[pi] as usize;
                        if blocks[p].loop_depth >= hd {
                            if p == 0 || p as u32 == def_blk || has_jtbl_pred[p] {
                                bad_loop = true;
                                break;
                            }
                            if !loop_in[p] {
                                loop_in[p] = true;
                                loop_blks.push(p as u32);
                                loop_q.push(p as u32);
                            }
                        }
                    }
                    let mut qi: usize = 0;
                    while !bad_loop && qi < loop_q.len() {
                        let u = loop_q[qi] as usize;
                        qi += 1;
                        let uplo = pred_at[u] as usize;
                        let uphi = pred_at[u + 1] as usize;
                        for pi in uplo..uphi {
                            let p = preds[pi] as usize;
                            if p == h {
                                continue;
                            }
                            if p == 0 || p as u32 == def_blk || has_jtbl_pred[p] || blocks[p].loop_depth < hd {
                                bad_loop = true;
                                break;
                            }
                            if !loop_in[p] {
                                loop_in[p] = true;
                                loop_blks.push(p as u32);
                                loop_q.push(p as u32);
                            }
                        }
                    }
                    if !bad_loop && loop_blks.len() <= 64 {
                        loop_out_preds.truncate(0);
                        if !range_contains_slot(seg_pool, v.range, blocks[h].lo * 2) {
                            bad_loop = true;
                        }
                        for pi in plo..phi {
                            if bad_loop {
                                break;
                            }
                            let p = preds[pi];
                            if loop_in[p as usize] {
                                continue;
                            }
                            let pb = blocks[p as usize];
                            if pb.hi <= pb.lo {
                                bad_loop = true;
                                break;
                            }
                            let term = if pb.succ1 != NO_REG && pb.succ1 != pb.succ0 && pb.succ0 == h as u32 {
                                if pb.hi < pb.lo + 2 {
                                    bad_loop = true;
                                    break;
                                }
                                pb.hi - 2
                            } else {
                                pb.hi - 1
                            };
                            let mut dup = false;
                            for k in 0..loop_out_preds.len() {
                                if loop_out_preds[k] == term {
                                    dup = true;
                                    break;
                                }
                            }
                            if dup {
                                continue;
                            }
                            for ti in term..pb.hi {
                                let tinst = f.insts[ti as usize];
                                if (tinst.fl & (RAF_DEAD | RAF_CALL)) != 0 || (tinst.fl & RAF_BRANCH) == 0 || tinst.nwr != 0 || tinst.nrd != 0 || tinst.clob != 0 || tinst.fix_rd != 0 || tinst.fix_wr != 0 {
                                    bad_loop = true;
                                    break;
                                }
                            }
                            if bad_loop || !range_contains_slot(seg_pool, v.range, term * 2) {
                                bad_loop = true;
                                break;
                            }
                            loop_out_preds.push(term);
                        }
                        if !bad_loop && loop_out_preds.len() >= 1 && loop_out_preds.len() <= 4 {
                            let mut l_uses: u32 = 0;
                            let mut l_rc: u64 = 0;
                            let mut l_score: u64 = 0;
                            let mut max_use_freq: u32 = 0;
                            for oi in 0..tmp_occ_ids.len() {
                                let o = occs[tmp_occ_ids[oi] as usize];
                                if !o.is_wr {
                                    let b = inst_blk[o.inst as usize];
                                    if loop_in[b as usize] {
                                        l_uses += 1;
                                        let blk = blocks[b as usize];
                                        let fq = if blk.freq > 0 {
                                            blk.freq
                                        } else {
                                            1u32
                                        };
                                        if fq > max_use_freq {
                                            max_use_freq = fq;
                                        }
                                        let rc: u64 = (fq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);
                                        l_rc = l_rc.saturating_add(rc);
                                        l_score = l_score.saturating_add(rc);
                                    }
                                }
                            }
                            if l_uses >= 1 && l_score > best_lscore {
                                loop_reloads.truncate(0);
                                let seg_save = seg_pool.len();
                                for pi in 0..loop_out_preds.len() {
                                    let term = loop_out_preds[pi];
                                    let pb = blocks[inst_blk[term as usize] as usize];
                                    loop_reloads.push(term);
                                    seg_pool.push(Segment { start: term * 2, end: pb.hi * 2 });
                                }
                                let mut n_clob_calls: u32 = 0;
                                let mut max_call_freq: u32 = 0;
                                for bi in 0..loop_blks.len() {
                                    let b = loop_blks[bi] as usize;
                                    let blk = blocks[b];
                                    if blk.hi <= blk.lo {
                                        continue;
                                    }
                                    let mut seg_s = blk.lo * 2;
                                    let mut pending_reload: u32 = NO_REG;
                                    let mut ci = blk.lo;
                                    while ci < blk.hi {
                                        let cinst = f.insts[ci as usize];
                                        let is_clob = (cinst.fl & RAF_DEAD) == 0 && !is_deleted_copy[ci as usize] && (cinst.fl & RAF_CALL) != 0 && (cinst.clob & call_clob_check) != 0;
                                        if !is_clob {
                                            ci += 1;
                                            continue;
                                        }
                                        n_clob_calls += 1;
                                        let cfq = if blk.freq > 0 {
                                            blk.freq
                                        } else {
                                            1u32
                                        };
                                        if cfq > max_call_freq {
                                            max_call_freq = cfq;
                                        }
                                        if n_clob_calls > 8 {
                                            bad_loop = true;
                                            break;
                                        }
                                        for oi in 0..tmp_occ_ids.len() {
                                            if occs[tmp_occ_ids[oi] as usize].inst == ci {
                                                bad_loop = true;
                                                break;
                                            }
                                        }
                                        if bad_loop {
                                            break;
                                        }
                                        let mut call_start_pos = ci * 2;
                                        let mut scan = ci;
                                        let mut last_read_end: u32 = 0;
                                        while scan > blk.lo && scan * 2 > seg_s {
                                            let pi_idx = scan - 1;
                                            let pinst = f.insts[pi_idx as usize];
                                            if (pinst.fl & RAF_DEAD) != 0 || is_deleted_copy[pi_idx as usize] {
                                                scan = pi_idx;
                                                continue;
                                            }
                                            let is_arg_setup = pinst.nwr == 1 && pinst.wr[0] < VREG_BASE && (pinst.fl & (RAF_CALL | RAF_BRANCH)) == 0;
                                            if !is_arg_setup {
                                                break;
                                            }
                                            if last_read_end == 0 {
                                                for oi in 0..tmp_occ_ids.len() {
                                                    if occs[tmp_occ_ids[oi] as usize].inst == pi_idx {
                                                        last_read_end = split_read_end(f, occs, tmp_occ_ids, pi_idx);
                                                        break;
                                                    }
                                                }
                                            }
                                            scan = pi_idx;
                                        }
                                        if last_read_end != 0 {
                                            call_start_pos = last_read_end;
                                        } else {
                                            call_start_pos = scan * 2;
                                        }
                                        if call_start_pos > seg_s {
                                            if pending_reload != NO_REG {
                                                loop_reloads.push(pending_reload);
                                                pending_reload = NO_REG;
                                            }
                                            seg_pool.push(Segment { start: seg_s, end: call_start_pos });
                                        } else {
                                            pending_reload = NO_REG;
                                        }
                                        let mut ri = ci + 1;
                                        while ri < blk.hi {
                                            let rinst = f.insts[ri as usize];
                                            if (rinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ri as usize] {
                                                ri += 1;
                                                continue;
                                            }
                                            if (rinst.fl & RAF_CALL) != 0 && (rinst.clob & call_clob_check) != 0 {
                                                n_clob_calls += 1;
                                                if n_clob_calls > 8 {
                                                    bad_loop = true;
                                                    break;
                                                }
                                                for oi in 0..tmp_occ_ids.len() {
                                                    if occs[tmp_occ_ids[oi] as usize].inst == ri {
                                                        bad_loop = true;
                                                        break;
                                                    }
                                                }
                                                if bad_loop {
                                                    break;
                                                }
                                                ri += 1;
                                                continue;
                                            }
                                            let mut reads_v = false;
                                            for oi in 0..tmp_occ_ids.len() {
                                                if occs[tmp_occ_ids[oi] as usize].inst == ri {
                                                    reads_v = true;
                                                    break;
                                                }
                                            }
                                            if reads_v {
                                                break;
                                            }
                                            if (rinst.fl & RAF_COPY) != 0 && rinst.nrd == 1 && rinst.rd[0] < VREG_BASE || is_remat_def_inst(
                                                f,
                                                ri,
                                            ) {
                                                ri += 1;
                                                continue;
                                            }
                                            break;
                                        }
                                        if bad_loop || ri >= blk.hi || is_remat_def_inst(f, ri) || !range_contains_slot(
                                            seg_pool,
                                            v.range,
                                            ri * 2,
                                        ) {
                                            bad_loop = true;
                                            break;
                                        }
                                        pending_reload = ri;
                                        seg_s = ri * 2;
                                        ci = ri;
                                    }
                                    if bad_loop {
                                        break;
                                    }
                                    if blk.hi * 2 > seg_s {
                                        if pending_reload != NO_REG {
                                            loop_reloads.push(pending_reload);
                                        }
                                        seg_pool.push(Segment { start: seg_s, end: blk.hi * 2 });
                                    }
                                }
                                let profitable = !bad_loop && (n_clob_calls == 0 || max_use_freq > max_call_freq || l_uses >= 2);
                                if profitable && seg_pool.len() > seg_save {
                                    let raw_r = Range { off: seg_save as u32, len: (seg_pool.len() - seg_save) as u32 };
                                    let nlen = sort_and_coalesce_range(seg_pool, raw_r);
                                    let hot_r = Range { off: seg_save as u32, len: nlen };
                                    let hot_w = v.weight;
                                    let can_alloc = if crosses_clob_call {
                                        range_can_allocate(
                                            seg_pool,
                                            reg_ranges,
                                            phys_segs,
                                            vregs,
                                            hot_r,
                                            hot_w,
                                            check_pool,
                                            confs,
                                        )
                                    } else {
                                        range_has_free_reg(seg_pool, reg_ranges, phys_segs, hot_r, check_pool)
                                    };
                                    if can_alloc {
                                        best_lscore = l_score;
                                        best_lrc = l_rc;
                                        best_loop_blks.truncate(0);
                                        for k in 0..loop_blks.len() {
                                            best_loop_blks.push(loop_blks[k]);
                                        }
                                        best_loop_reloads.truncate(0);
                                        for k in 0..loop_reloads.len() {
                                            best_loop_reloads.push(loop_reloads[k]);
                                        }
                                        best_loop_segs.truncate(0);
                                        for k in 0..nlen as usize {
                                            best_loop_segs.push(seg_pool[seg_save + k]);
                                        }
                                    }
                                }
                                seg_pool.truncate(seg_save);
                            }
                        }
                    }
                    for k in 0..loop_blks.len() {
                        loop_in[loop_blks[k] as usize] = false;
                    }
                }

                if best_lscore > 0 && best_loop_segs.len() > 0 {
                    for k in 0..best_loop_blks.len() {
                        loop_in[best_loop_blks[k] as usize] = true;
                    }
                    let vspill = if v.vspill_id != NO_REG {
                        v.vspill_id
                    } else {
                        let sid = vspill_range.len() as u32;
                        vspill_range.push(v.range);
                        vspill_fp.push(v.is_fp);
                        out.spills += 1;
                        sid
                    };

                    let seg_off = seg_pool.len() as u32;
                    for k in 0..best_loop_segs.len() {
                        seg_pool.push(best_loop_segs[k]);
                    }
                    let hot_r = Range { off: seg_off, len: best_loop_segs.len() as u32 };
                    let rel_lo = split_reloads.len() as u32;
                    for k in 0..best_loop_reloads.len() {
                        split_reloads.push(best_loop_reloads[k]);
                    }
                    let rel_hi = split_reloads.len() as u32;

                    let mut v_hot = empty_dyn_vreg();
                    v_hot.is_fp = v.is_fp;
                    v_hot.split_count = 3;
                    v_hot.orig_vreg = v.orig_vreg;
                    v_hot.range = hot_r;
                    v_hot.min_pos = best_loop_segs[0].start;
                    v_hot.max_pos = best_loop_segs[best_loop_segs.len() - 1].end;
                    v_hot.vspill_id = vspill;
                    v_hot.extra_reloads_lo = rel_lo;
                    v_hot.extra_reloads_hi = rel_hi;
                    v_hot.raw_cost = best_lrc;
                    v_hot.hint_reg = v.hint_reg;
                    v_hot.hint_w = v.hint_w;
                    v_hot.copy_partner = v.copy_partner;
                    v_hot.copy_w = v.copy_w;

                    let mut v_rest = empty_dyn_vreg();
                    v_rest.is_fp = v.is_fp;
                    v_rest.split_count = v.split_count + 1;
                    v_rest.orig_vreg = v.orig_vreg;
                    v_rest.def_inst = def_i;
                    v_rest.vspill_id = vspill;
                    v_rest.split_store_inst = def_i;
                    v_rest.hint_reg = v.hint_reg;
                    v_rest.hint_w = v.hint_w;
                    v_rest.copy_partner = v.copy_partner;
                    v_rest.copy_w = v.copy_w;

                    let mut rest_has_uses = false;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        let b = inst_blk[o.inst as usize];
                        if !o.is_wr && loop_in[b as usize] {
                            occs[oid as usize].next = v_hot.occ_head;
                            v_hot.occ_head = oid;
                        } else {
                            let blk = blocks[b as usize];
                            let fq = if blk.freq > 0 {
                                blk.freq
                            } else {
                                1u32
                            };
                            let rc: u64 = (fq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);
                            if !o.is_wr {
                                rest_has_uses = true;
                            }
                            occs[oid as usize].next = v_rest.occ_head;
                            v_rest.occ_head = oid;
                            v_rest.raw_cost = v_rest.raw_cost.saturating_add(rc);
                        }
                    }
                    for k in 0..best_loop_blks.len() {
                        loop_in[best_loop_blks[k] as usize] = false;
                    }

                    if !rest_has_uses {
                        let def_r = append_single_seg(seg_pool, def_i * 2 + 1, def_i * 2 + 2);
                        v_rest.range = def_r;
                        v_rest.min_pos = def_i * 2 + 1;
                        v_rest.max_pos = def_i * 2 + 2;
                    } else {
                        v_rest.range = v.range;
                        v_rest.min_pos = v.min_pos;
                        v_rest.max_pos = v.max_pos;
                    }
                    v_hot.weight = compute_weight(v_hot.raw_cost, range_total_len(seg_pool, v_hot.range));
                    v_rest.weight = compute_weight(v_rest.raw_cost, range_total_len(seg_pool, v_rest.range));

                    let hot_id = vregs.len() as u32;
                    vregs.push(v_hot);
                    let rest_id = vregs.len() as u32;
                    vregs.push(v_rest);
                    vregs[vid as usize].spilled = true;
                    out.splits += 1;
                    heap_push(heap, vregs, hot_id);
                    heap_push(heap, vregs, rest_id);
                    did_split = true;
                }
            }

            if !did_split && !all_in_def_blk && n_uses >= 2 {
                let mut best_blk: u32 = NO_REG;
                let mut best_score: u64 = 0;
                let mut best_first: u32 = 0;
                let mut best_last: u32 = 0;
                let check_pool = if csr_allowed {
                    pool
                } else {
                    caller | callee & used_csr
                };

                tmp_insts.truncate(0);
                for oi in 0..tmp_occ_ids.len() {
                    let o = occs[tmp_occ_ids[oi] as usize];
                    if !o.is_wr {
                        let b = inst_blk[o.inst as usize];
                        if b != def_blk {
                            let mut seen = false;
                            for k in 0..tmp_insts.len() {
                                if tmp_insts[k] == b {
                                    seen = true;
                                    break;
                                }
                            }
                            if !seen {
                                tmp_insts.push(b);
                            }
                        }
                    }
                }
                tmp_insts.sort();

                for bi in 0..tmp_insts.len() {
                    let b = tmp_insts[bi];
                    let mut cnt: u32 = 0;
                    let mut fu: u32 = 0xFFFFFFFF;
                    let mut lu: u32 = 0;
                    for oi in 0..tmp_occ_ids.len() {
                        let o = occs[tmp_occ_ids[oi] as usize];
                        if !o.is_wr && inst_blk[o.inst as usize] == b {
                            cnt += 1;
                            if o.inst < fu {
                                fu = o.inst;
                            }
                            if o.inst > lu {
                                lu = o.inst;
                            }
                        }
                    }
                    if cnt < 2 {
                        continue;
                    }
                    let mut has_call = false;
                    for ci in fu..lu {
                        let cinst = f.insts[ci as usize];
                        if (cinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ci as usize] {
                            continue;
                        }
                        if (cinst.fl & RAF_CALL) != 0 {
                            has_call = true;
                            break;
                        }
                    }
                    if has_call {
                        continue;
                    }
                    let blk = blocks[b as usize];
                    let freq: u64 = if blk.freq > 0 {
                        blk.freq
                    } else {
                        1u64
                    };
                    let score: u64 = freq * (1u64 + 8u64 * blk.loop_depth as u64) * cnt as u64;
                    if score > best_score {
                        let lu_end = split_read_end(f, occs, tmp_occ_ids, lu);
                        let hot_r = append_single_seg(seg_pool, fu * 2, lu_end);
                        let hot_rc: u64 = freq.saturating_mul((1u64 + 8u64 * blk.loop_depth as u64).saturating_mul(cnt));
                        let hot_w = compute_weight(hot_rc, lu_end - fu * 2);
                        if range_can_allocate(seg_pool, reg_ranges, phys_segs, vregs, hot_r, hot_w, check_pool, confs) {
                            best_score = score;
                            best_blk = b;
                            best_first = fu;
                            best_last = lu;
                        }
                    }
                }

                if best_blk != NO_REG {
                    let vspill = if v.vspill_id != NO_REG {
                        v.vspill_id
                    } else {
                        let sid = vspill_range.len() as u32;
                        vspill_range.push(v.range);
                        vspill_fp.push(v.is_fp);
                        out.spills += 1;
                        sid
                    };

                    let hot_start = best_first * 2;
                    let hot_end = split_read_end(f, occs, tmp_occ_ids, best_last);
                    let hot_r = append_single_seg(seg_pool, hot_start, hot_end);

                    let mut v_hot = empty_dyn_vreg();
                    v_hot.is_fp = v.is_fp;
                    v_hot.split_count = 3;
                    v_hot.orig_vreg = v.orig_vreg;
                    v_hot.range = hot_r;
                    v_hot.min_pos = hot_start;
                    v_hot.max_pos = hot_end;
                    v_hot.vspill_id = vspill;
                    v_hot.split_reload_inst = best_first;
                    v_hot.hint_reg = v.hint_reg;
                    v_hot.hint_w = v.hint_w;
                    v_hot.copy_partner = v.copy_partner;
                    v_hot.copy_w = v.copy_w;

                    let mut v_rest = empty_dyn_vreg();
                    v_rest.is_fp = v.is_fp;
                    v_rest.split_count = v.split_count + 1;
                    v_rest.orig_vreg = v.orig_vreg;
                    v_rest.def_inst = def_i;
                    v_rest.vspill_id = vspill;
                    v_rest.split_store_inst = def_i;
                    v_rest.hint_reg = v.hint_reg;
                    v_rest.hint_w = v.hint_w;
                    v_rest.copy_partner = v.copy_partner;
                    v_rest.copy_w = v.copy_w;

                    let mut rest_has_uses = false;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        let b = inst_blk[o.inst as usize];
                        let blk = blocks[b as usize];
                        let freq = if blk.freq > 0 {
                            blk.freq
                        } else {
                            1u32
                        };
                        let rc: u64 = (freq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);
                        if !o.is_wr && b == best_blk {
                            occs[oid as usize].next = v_hot.occ_head;
                            v_hot.occ_head = oid;
                            v_hot.raw_cost = v_hot.raw_cost.saturating_add(rc);
                        } else {
                            if !o.is_wr {
                                rest_has_uses = true;
                            }
                            occs[oid as usize].next = v_rest.occ_head;
                            v_rest.occ_head = oid;
                            v_rest.raw_cost = v_rest.raw_cost.saturating_add(rc);
                        }
                    }

                    if !rest_has_uses {
                        let def_r = append_single_seg(seg_pool, def_i * 2 + 1, def_i * 2 + 2);
                        v_rest.range = def_r;
                        v_rest.min_pos = def_i * 2 + 1;
                        v_rest.max_pos = def_i * 2 + 2;
                    } else {
                        v_rest.range = v.range;
                        v_rest.min_pos = v.min_pos;
                        v_rest.max_pos = v.max_pos;
                    }
                    v_hot.weight = compute_weight(v_hot.raw_cost, hot_end - hot_start);
                    v_rest.weight = compute_weight(v_rest.raw_cost, range_total_len(seg_pool, v_rest.range));

                    let hot_id = vregs.len() as u32;
                    vregs.push(v_hot);
                    let rest_id = vregs.len() as u32;
                    vregs.push(v_rest);
                    vregs[vid as usize].spilled = true;
                    out.splits += 1;
                    heap_push(heap, vregs, hot_id);
                    heap_push(heap, vregs, rest_id);
                    did_split = true;
                }
            }

            let mut did_prefix_split = false;
            if !did_split && !all_in_def_blk && (!v.is_remat && n_uses >= 1 || n_uses >= 2) && blocks[def_blk as usize].loop_depth == 0 {
                if !split_cfg_built {
                    build_split_cfg(f, blocks, pred_at, preds, has_jtbl_pred, loop_in, pcnt, pcur);
                    split_cfg_built = true;
                }
                let (ps_ok, ps_all) = try_prefix_split(
                    f,
                    blocks,
                    inst_blk,
                    pred_at,
                    preds,
                    has_jtbl_pred,
                    reg_ranges,
                    tmp_occ_ids,
                    tmp_insts,
                    occs,
                    seg_pool,
                    phys_segs,
                    vregs,
                    vspill_range,
                    vspill_fp,
                    pref_sc,
                    vid,
                    def_i,
                    def_blk,
                    n_uses,
                    caller | callee & used_csr,
                    out,
                );
                if ps_ok {
                    did_prefix_split = true;
                    v = vregs[vid as usize];
                    if ps_all {
                        did_split = true;
                    }
                }
            }

            if !did_split && !did_prefix_split && !all_in_def_blk && (!v.is_remat && n_uses >= 1 || n_uses >= 2) {
                let dblk = blocks[def_blk as usize];
                let mut first_call: u32 = dblk.hi;
                for ci in def_i + 1..dblk.hi {
                    let cinst = f.insts[ci as usize];
                    if (cinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ci as usize] {
                        continue;
                    }
                    if (cinst.fl & RAF_CALL) != 0 && cinst.clob != 0 {
                        first_call = ci;
                        break;
                    }
                }
                let mut pre_cnt: u32 = 0;
                let mut max_pre: u32 = def_i;
                let mut has_nonfold = false;
                let mut read_at_def = false;
                for oi in 0..tmp_occ_ids.len() {
                    let o = occs[tmp_occ_ids[oi] as usize];
                    if !o.is_wr {
                        if o.inst == def_i {
                            read_at_def = true;
                            break;
                        }
                        if inst_blk[o.inst as usize] == def_blk && o.inst > def_i && o.inst < first_call {
                            pre_cnt += 1;
                            if o.inst > max_pre {
                                max_pre = o.inst;
                            }
                            let rinst = f.insts[o.inst as usize];
                            if !cfg.allow_fold || rinst.fold_idx < 0 || o.op_idx != rinst.fold_idx as u8 || (rinst.fl & RAF_TIED) != 0 && o.op_idx == 0 {
                                has_nonfold = true;
                            }
                        }
                    }
                }
                if !read_at_def && (pre_cnt >= 2 || pre_cnt == 1 && has_nonfold) {
                    let pre_start = def_i * 2 + 1;
                    let pre_end = if (f.insts[max_pre as usize].fl & (RAF_TIED | RAF_EARLY_CLOB)) != 0 {
                        max_pre * 2 + 2
                    } else {
                        max_pre * 2 + 1
                    };
                    let pre_r = append_single_seg(seg_pool, pre_start, pre_end);
                    let freq: u64 = if dblk.freq > 0 {
                        dblk.freq
                    } else {
                        1u64
                    };
                    let pre_rc: u64 = freq.saturating_mul(
                        (1u64 + 8u64 * dblk.loop_depth as u64).saturating_mul(pre_cnt as u64 + 1u64),
                    );
                    let pre_w = compute_weight(pre_rc, pre_end - pre_start);
                    let pre_pool = caller | callee & used_csr;
                    if range_can_allocate(seg_pool, reg_ranges, phys_segs, vregs, pre_r, pre_w, pre_pool, confs) {
                        let vspill = if v.vspill_id != NO_REG {
                            v.vspill_id
                        } else {
                            let sid = vspill_range.len() as u32;
                            vspill_range.push(v.range);
                            vspill_fp.push(v.is_fp);
                            vregs[vid as usize].vspill_id = sid;
                            out.spills += 1;
                            sid
                        };
                        let mut v_pre = empty_dyn_vreg();
                        v_pre.is_fp = v.is_fp;
                        v_pre.split_count = 3;
                        v_pre.orig_vreg = v.orig_vreg;
                        v_pre.def_inst = def_i;
                        v_pre.range = pre_r;
                        v_pre.min_pos = pre_start;
                        v_pre.max_pos = pre_end;
                        v_pre.vspill_id = vspill;
                        v_pre.split_store_inst = def_i;
                        v_pre.raw_cost = pre_rc;
                        v_pre.weight = pre_w;
                        v_pre.hint_reg = v.hint_reg;
                        v_pre.hint_w = v.hint_w;
                        v_pre.copy_partner = v.copy_partner;
                        v_pre.copy_w = v.copy_w;

                        let mut rest_head: u32 = NO_REG;
                        for oi in 0..tmp_occ_ids.len() {
                            let oid = tmp_occ_ids[oi];
                            let o = occs[oid as usize];
                            let in_pre = o.is_wr || inst_blk[o.inst as usize] == def_blk && o.inst > def_i && o.inst <= max_pre;
                            if in_pre {
                                occs[oid as usize].next = v_pre.occ_head;
                                v_pre.occ_head = oid;
                            } else {
                                occs[oid as usize].next = rest_head;
                                rest_head = oid;
                            }
                        }
                        let pre_id = vregs.len() as u32;
                        vregs.push(v_pre);
                        out.splits += 1;
                        heap_push(heap, vregs, pre_id);
                        v.is_remat = false;
                        v.vspill_id = vspill;
                        v.occ_head = rest_head;
                        vregs[vid as usize].is_remat = false;
                        vregs[vid as usize].vspill_id = vspill;
                        vregs[vid as usize].occ_head = rest_head;
                    }
                }
            }

            if did_split {
                continue;
            }
        }

        // --- Step D: Rematerialization (never allocate a spill slot) ---
        if cfg.allow_remat && v.is_remat && v.vspill_id == NO_REG {
            let mut skip_remat = false;
            if hoisted_heavy_remat && v.def_inst < ni as u32 {
                let mut n_uses: u32 = 0;
                let mut n_deeper_uses: u32 = 0;
                let mut cur_o = v.occ_head;
                while cur_o != NO_REG {
                    let o = occs[cur_o as usize];
                    if !o.is_wr {
                        n_uses += 1;
                        if blocks[inst_blk[o.inst as usize] as usize].loop_depth > v.def_loop_depth {
                            n_deeper_uses += 1;
                        }
                    }
                    cur_o = o.next;
                }
                if n_uses > 1 || n_deeper_uses > 1 {
                    skip_remat = true;
                }
            }
            if !skip_remat {
                vregs[vid as usize].rematted = true;
                if v.def_inst != NO_REG {
                    let di = v.def_inst as usize;
                    let dinst = f.insts[di];
                    if dinst.nwr == 1 && (dinst.fl & (RAF_VOLATILE | RAF_WFLAGS | RAF_CALL | RAF_BRANCH)) == 0 {
                        is_deleted_copy[di] = true;
                    }
                }
                tmp_insts.truncate(0);
                tmp_occ_ids.truncate(0);
                let mut cur_o = v.occ_head;
                while cur_o != NO_REG {
                    let o = occs[cur_o as usize];
                    if !o.is_wr {
                        tmp_occ_ids.push(cur_o);
                        let mut seen = false;
                        for k in 0..tmp_insts.len() {
                            if tmp_insts[k] == o.inst {
                                seen = true;
                                break;
                            }
                        }
                        if !seen {
                            tmp_insts.push(o.inst);
                        }
                    }
                    cur_o = o.next;
                }
                tmp_insts.sort();

                for ii in 0..tmp_insts.len() {
                    let inst_i = tmp_insts[ii];
                    let mut tv = empty_dyn_vreg();
                    tv.is_fp = v.is_fp;
                    tv.is_split_local = true;
                    tv.split_count = 3;
                    tv.orig_vreg = v.orig_vreg;
                    let mut min_op: u8 = 4;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i {
                            if o.op_idx < min_op {
                                min_op = o.op_idx;
                            }
                            occs[oid as usize].next = tv.occ_head;
                            tv.occ_head = oid;
                        }
                    }
                    let r_end = if (f.insts[inst_i as usize].fl & RAF_EARLY_CLOB) != 0 || (f.insts[inst_i as usize].fl & RAF_TIED) != 0 && min_op >= 1 {
                        inst_i * 2 + 2
                    } else {
                        inst_i * 2 + 1
                    };
                    let r = append_single_seg(seg_pool, inst_i * 2, r_end);
                    tv.range = r;
                    tv.min_pos = inst_i * 2;
                    tv.max_pos = r_end;
                    tv.weight = WEIGHT_LOCAL;
                    tv.local_edit_kind = EDIT_REMAT;
                    tv.local_edit_inst = inst_i;
                    tv.local_edit_op_idx = if min_op < 4 {
                        min_op
                    } else {
                        0
                    };
                    let tid = vregs.len() as u32;
                    vregs.push(tv);
                    heap_push(heap, vregs, tid);
                    out.remats += 1;
                }
                continue;
            }
        }

        // Spill fallback: fold eligible read operands into `[rsp + slot]` and spawn local reload/store children.
        vregs[vid as usize].spilled = true;
        let vspill = if v.vspill_id != NO_REG {
            v.vspill_id
        } else {
            let sid = vspill_range.len() as u32;
            vspill_range.push(v.range);
            vspill_fp.push(v.is_fp);
            vregs[vid as usize].vspill_id = sid;
            out.spills += 1;
            sid
        };

        tmp_insts.truncate(0);
        tmp_occ_ids.truncate(0);
        let mut cur_o = v.occ_head;
        while cur_o != NO_REG {
            let o = occs[cur_o as usize];
            tmp_occ_ids.push(cur_o);
            let mut seen = false;
            for k in 0..tmp_insts.len() {
                if tmp_insts[k] == o.inst {
                    seen = true;
                    break;
                }
            }
            if !seen {
                tmp_insts.push(o.inst);
            }
            cur_o = o.next;
        }
        tmp_insts.sort();

        for ii in 0..tmp_insts.len() {
            let inst_i = tmp_insts[ii];
            let inst = f.insts[inst_i as usize];
            let mut rd_mask: u8 = 0;
            let mut wr_mask: u8 = 0;
            for oi in 0..tmp_occ_ids.len() {
                let o = occs[tmp_occ_ids[oi] as usize];
                if o.inst == inst_i {
                    if o.is_wr {
                        wr_mask |= 1u8 << o.op_idx;
                    } else {
                        rd_mask |= 1u8 << o.op_idx;
                    }
                }
            }

            let mut folded_k: i8 = -1;
            if cfg.allow_fold && inst.fold_idx >= 0 {
                let fk = inst.fold_idx as u8;
                if fk < 4 && (rd_mask >> fk & 1u8) != 0 && !((inst.fl & RAF_TIED) != 0 && fk == 0) {
                    let mut fold_oid: u32 = NO_REG;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i && !o.is_wr && o.op_idx == fk {
                            fold_oid = oid;
                            break;
                        }
                    }
                    if fold_oid != NO_REG {
                        folded_k = inst.fold_idx;
                        pending_folds.push(
                            PendingFold {
                                inst: inst_i,
                                op_idx: fk,
                                is_fp: v.is_fp,
                                vspill: vspill,
                                occ_id: fold_oid,
                                orig_vreg: v.orig_vreg,
                            },
                        );
                        out.folded += 1;
                        rd_mask &= ~(1u8 << fk);
                    }
                }
            }

            let tied_both = (inst.fl & RAF_TIED) != 0 && (rd_mask & 1u8) != 0 && (wr_mask & 1u8) != 0;
            if tied_both {
                let mut tv = empty_dyn_vreg();
                tv.is_fp = v.is_fp;
                tv.is_split_local = true;
                tv.split_count = 3;
                tv.orig_vreg = v.orig_vreg;
                let r = append_single_seg(seg_pool, inst_i * 2, inst_i * 2 + 2);
                tv.range = r;
                tv.min_pos = inst_i * 2;
                tv.max_pos = inst_i * 2 + 2;
                tv.weight = WEIGHT_LOCAL;
                tv.vspill_id = vspill;
                tv.local_edit_kind = LOCAL_RELOAD_AND_STORE;
                tv.local_edit_inst = inst_i;
                tv.local_edit_op_idx = 0;
                for oi in 0..tmp_occ_ids.len() {
                    let oid = tmp_occ_ids[oi];
                    let o = occs[oid as usize];
                    if o.inst == inst_i && (o.is_wr || o.op_idx as i8 != folded_k) {
                        occs[oid as usize].next = tv.occ_head;
                        tv.occ_head = oid;
                    }
                }
                let tid = vregs.len() as u32;
                vregs.push(tv);
                heap_push(heap, vregs, tid);
            } else {
                if rd_mask != 0 {
                    let mut min_rk: u8 = 4;
                    let mut tv = empty_dyn_vreg();
                    tv.is_fp = v.is_fp;
                    tv.is_split_local = true;
                    tv.split_count = 3;
                    tv.orig_vreg = v.orig_vreg;
                    let rd_end = if (inst.fl & RAF_EARLY_CLOB) != 0 || (inst.fl & RAF_TIED) != 0 && (rd_mask & ~1u8) != 0 {
                        inst_i * 2 + 2
                    } else {
                        inst_i * 2 + 1
                    };
                    let r = append_single_seg(seg_pool, inst_i * 2, rd_end);
                    tv.range = r;
                    tv.min_pos = inst_i * 2;
                    tv.max_pos = rd_end;
                    tv.weight = WEIGHT_LOCAL;
                    tv.vspill_id = vspill;
                    tv.local_edit_kind = EDIT_RELOAD;
                    tv.local_edit_inst = inst_i;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i && !o.is_wr && o.op_idx as i8 != folded_k {
                            if o.op_idx < min_rk {
                                min_rk = o.op_idx;
                            }
                            occs[oid as usize].next = tv.occ_head;
                            tv.occ_head = oid;
                        }
                    }
                    tv.local_edit_op_idx = if min_rk < 4 {
                        min_rk
                    } else {
                        0
                    };
                    let tid = vregs.len() as u32;
                    vregs.push(tv);
                    heap_push(heap, vregs, tid);
                }
                if wr_mask != 0 {
                    let mut min_wk: u8 = 2;
                    let mut tv = empty_dyn_vreg();
                    tv.is_fp = v.is_fp;
                    tv.is_split_local = true;
                    tv.split_count = 3;
                    tv.orig_vreg = v.orig_vreg;
                    let r = append_single_seg(seg_pool, inst_i * 2 + 1, inst_i * 2 + 2);
                    tv.range = r;
                    tv.min_pos = inst_i * 2 + 1;
                    tv.max_pos = inst_i * 2 + 2;
                    tv.weight = WEIGHT_LOCAL;
                    tv.vspill_id = vspill;
                    tv.local_edit_kind = EDIT_STORE;
                    tv.local_edit_inst = inst_i;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i && o.is_wr {
                            if o.op_idx < min_wk {
                                min_wk = o.op_idx;
                            }
                            occs[oid as usize].next = tv.occ_head;
                            tv.occ_head = oid;
                        }
                    }
                    tv.local_edit_op_idx = if min_wk < 2 {
                        min_wk
                    } else {
                        0
                    };
                    if (inst.fl & (RAF_TIED | RAF_COPY)) != 0 && (wr_mask & 1u8) != 0 && inst.nrd >= 1 {
                        let r0 = inst.rd[0];
                        if r0 < VREG_BASE {
                            add_hint(&mut tv, r0 as u8, 100);
                        } else if r0 != NO_REG {
                            let c0 = uf_find(uf_parent, r0 - VREG_BASE);
                            let p0 = vregs[c0 as usize].assigned_phys;
                            if p0 < VREG_BASE as u8 {
                                add_hint(&mut tv, p0, 100);
                            }
                        }
                    }
                    let tid = vregs.len() as u32;
                    vregs.push(tv);
                    heap_push(heap, vregs, tid);
                }
            }
        }
    }

    // Stage 5: promote spilled vregs back into free regs where possible and color remaining spill slots.
    let vspill_color = &mut sc.vspill_color;
    if vspill_range.len() > 0 {
        promote_and_color_spills(
            f,
            cfg,
            out,
            vregs,
            seg_pool,
            occs,
            reg_ranges,
            phys_segs,
            vspill_range,
            vspill_fp,
            pending_folds,
            confs,
            has_no_csr,
            has_no_upper,
            used_csr,
            vspill_color,
            &mut sc.sid_owner,
            &mut sc.sid_nonlocal,
            &mut sc.sid_child_head,
            &mut sc.sid_fold_cnt,
            &mut sc.child_next,
            &mut sc.promo_cands,
            &mut sc.fp_order,
            &mut sc.gp_order,
            &mut sc.color_members,
        );
    }

    // Stage 6: materialize per-instruction physical operand arrays, emit edits, and enforce tied-op copies.
    out.inst_rd.reserve(ni);
    out.inst_wr.reserve(ni);
    for i in 0..ni {
        let inst = f.insts[i];
        let mut rda: [u8; 4] = [PHYS_NONE; 4];
        let mut wra: [u8; 2] = [PHYS_NONE; 2];
        if (inst.fl & RAF_DEAD) == 0 {
            for k in 0..inst.nrd as usize {
                if inst.rd[k] < VREG_BASE {
                    rda[k] = inst.rd[k] as u8;
                }
            }
            for k in 0..inst.nwr as usize {
                if inst.wr[k] < VREG_BASE {
                    wra[k] = inst.wr[k] as u8;
                }
            }
        }
        out.inst_rd.push(rda);
        out.inst_wr.push(wra);
    }

    let inst_has_edit = &mut sc.inst_has_edit;
    inst_has_edit.assign_fill(ni, false);

    for i in 0..pending_folds.len() {
        let pf = pending_folds[i];
        if pf.vspill == NO_REG {
            continue;
        }
        let slot = vspill_color[pf.vspill as usize];
        out.inst_rd[pf.inst as usize][pf.op_idx as usize] = PHYS_FOLDED;
        inst_has_edit[pf.inst as usize] = true;
        out.edits.push(
            RaEdit {
                inst: pf.inst,
                kind: EDIT_FOLD_MEM,
                op_idx: pf.op_idx,
                phys: PHYS_FOLDED,
                phys2: PHYS_NONE,
                is_fp: pf.is_fp,
                slot: slot,
                vreg: pf.orig_vreg,
            },
        );
    }

    for vid in 0..vregs.len() {
        let v = vregs[vid];
        if v.assigned_phys == PHYS_NONE {
            continue;
        }
        let p = v.assigned_phys;
        let mut cur_o = v.occ_head;
        while cur_o != NO_REG {
            let o = occs[cur_o as usize];
            if o.is_wr {
                out.inst_wr[o.inst as usize][o.op_idx as usize] = p;
            } else {
                out.inst_rd[o.inst as usize][o.op_idx as usize] = p;
            }
            cur_o = o.next;
        }
        if v.split_store_inst != NO_REG {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.split_store_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.split_store_inst,
                    kind: EDIT_STORE,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        }
        if v.split_reload_inst != NO_REG {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.split_reload_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.split_reload_inst,
                    kind: EDIT_RELOAD,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        }
        if v.extra_stores_lo < v.extra_stores_hi {
            let slot = vspill_color[v.vspill_id as usize];
            for sk in v.extra_stores_lo..v.extra_stores_hi {
                let raw_s = split_stores[sk as usize];
                let is_before = (raw_s & 0x80000000u32) != 0;
                let sinst = raw_s & 0x7FFFFFFFu32;
                inst_has_edit[sinst as usize] = true;
                out.edits.push(
                    RaEdit {
                        inst: sinst,
                        kind: if is_before {
                            EDIT_STORE_BEFORE
                        } else {
                            EDIT_STORE
                        },
                        op_idx: 0,
                        phys: p,
                        phys2: PHYS_NONE,
                        is_fp: v.is_fp,
                        slot: slot,
                        vreg: v.orig_vreg,
                    },
                );
            }
        }
        if v.extra_reloads_lo < v.extra_reloads_hi {
            let slot = vspill_color[v.vspill_id as usize];
            for rk in v.extra_reloads_lo..v.extra_reloads_hi {
                let rinst = split_reloads[rk as usize];
                inst_has_edit[rinst as usize] = true;
                out.edits.push(
                    RaEdit {
                        inst: rinst,
                        kind: EDIT_RELOAD,
                        op_idx: 0,
                        phys: p,
                        phys2: PHYS_NONE,
                        is_fp: v.is_fp,
                        slot: slot,
                        vreg: v.orig_vreg,
                    },
                );
            }
        }
        if v.local_edit_kind == EDIT_RELOAD {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_RELOAD,
                    op_idx: v.local_edit_op_idx,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        } else if v.local_edit_kind == EDIT_STORE {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_STORE,
                    op_idx: v.local_edit_op_idx,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        } else if v.local_edit_kind == LOCAL_RELOAD_AND_STORE {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_RELOAD,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_STORE,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        } else if v.local_edit_kind == EDIT_REMAT {
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_REMAT,
                    op_idx: v.local_edit_op_idx,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: 0,
                    vreg: v.orig_vreg,
                },
            );
        }
    }

    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] || inst_has_edit[i] {
            continue;
        }
        if (inst.fl & RAF_COPY) != 0 && inst.nwr == 1 && inst.nrd == 1 {
            let wp = out.inst_wr[i][0];
            let rp = out.inst_rd[i][0];
            if wp < VREG_BASE as u8 && wp == rp {
                is_deleted_copy[i] = true;
                out.coalesced += 1;
            }
        }
    }

    for i in 0..ni {
        if is_deleted_copy[i] {
            out.edits.push(
                RaEdit {
                    inst: i as u32,
                    kind: EDIT_DEL_COPY,
                    op_idx: 0,
                    phys: PHYS_NONE,
                    phys2: PHYS_NONE,
                    is_fp: (f.insts[i].fl & RAF_FP) != 0,
                    slot: 0,
                    vreg: NO_REG,
                },
            );
        }
    }

    if !enforce_tied_ops(f, cfg, out, is_deleted_copy, seg_pool, reg_ranges, phys_segs, &mut used_csr) {
        return false;
    }

    let mut all_used: u64 = 0;
    let mut written_regs: u64 = 0;
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] {
            continue;
        }
        for k in 0..inst.nrd as usize {
            let p = out.inst_rd[i][k];
            if p < VREG_BASE as u8 {
                all_used |= 1u64 << p;
            }
        }
        for k in 0..inst.nwr as usize {
            let p = out.inst_wr[i][k];
            if p < VREG_BASE as u8 {
                all_used |= 1u64 << p;
                written_regs |= 1u64 << p;
            }
        }
    }
    for i in 0..out.edits.len() {
        let e = out.edits[i];
        if e.phys < VREG_BASE as u8 {
            all_used |= 1u64 << e.phys;
            if e.kind == EDIT_RELOAD || e.kind == EDIT_REMAT || e.kind == EDIT_COPY {
                written_regs |= 1u64 << e.phys;
            }
        }
        if e.kind == EDIT_COPY && e.phys2 < VREG_BASE as u8 {
            all_used |= 1u64 << e.phys2;
        }
    }
    out.used_regs = all_used;
    out.used_csr = written_regs & (cfg.gp_callee | cfg.fp_callee);

    sort_edits(&mut out.edits);

    for i in 0..ni {
        if (f.insts[i].fl & RAF_DEAD) != 0 {
            continue;
        }
        for k in 0..f.insts[i].nrd as usize {
            let r = f.insts[i].rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(uf_parent, r - VREG_BASE);
                f.insts[i].rd[k] = VREG_BASE + c;
            }
        }
        for k in 0..f.insts[i].nwr as usize {
            let r = f.insts[i].wr[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(uf_parent, r - VREG_BASE);
                f.insts[i].wr[k] = VREG_BASE + c;
            }
        }
    }

    return true;
}

const VAL_UNVISITED: u32 = 0xFFFFFFFD;
const VAL_EMPTY: u32 = 0xFFFFFFFE;
const VAL_CONFLICT: u32 = 0xFFFFFFFF;

const fn val_meet(a: u32, b: u32) u32 {
    if a == VAL_UNVISITED {
        return b;
    }
    if b == VAL_UNVISITED {
        return a;
    }
    if a == b {
        return a;
    }
    return VAL_CONFLICT;
}

pub(package) fn verify(f: &RaFunc, res: &RaResult, cfg: &RaConfig) bool {
    return verify_code(f, res, cfg) == 0;
}

/// Verify spill-slot alignment/non-overlap, edit ordering, operand register validity, and forward
/// CFG value-tracking soundness of `res` against `f` and `cfg`. Returns `0` on pass or an error code.
pub(package) fn verify_code(f: &RaFunc, res: &RaResult, cfg: &RaConfig) u32 {
    let ni = f.insts.len();
    if ni == 0 {
        return if res.inst_rd.len() == 0 && res.inst_wr.len() == 0 && res.edits.len() == 0 {
            0u32
        } else {
            1u32
        };
    }
    if res.inst_rd.len() != ni || res.inst_wr.len() != ni {
        return 2;
    }
    let nv = f.nvregs as usize;
    if f.vreg_fp.len() < nv || f.vreg_remat.len() < nv {
        return 3;
    }

    // Phase 1: check spill-slot sizes, natural alignments, bounds, and pairwise non-overlap.
    let nslots = res.num_slots as usize;
    if res.slot_size.len() != nslots || res.slot_off.len() != nslots {
        return 4;
    }
    for s in 0..nslots {
        let sz = res.slot_size[s];
        let off = res.slot_off[s];
        if sz != 8 && sz != 16 && sz != 32 && sz != 64 {
            return 5;
        }
        if off % sz as u32 != 0 {
            return 6;
        }
        if off + sz as u32 > res.spill_bytes {
            return 7;
        }
        for s2 in s + 1..nslots {
            let off2 = res.slot_off[s2];
            let sz2 = res.slot_size[s2] as u32;
            if off < off2 + sz2 && off2 < off + sz as u32 {
                return 8;
            }
        }
    }

    let mut is_del = Vector::<bool>::new();
    is_del.resize_default(ni);
    let mut fold_slot = Vector::<[u32; 4]>::new();
    fold_slot.reserve(ni);
    for _i in 0..ni {
        fold_slot.push([NO_REG; 4]);
    }
    let mut edit_lo = Vector::<u32>::new();
    let mut edit_hi = Vector::<u32>::new();
    edit_lo.resize_default(ni);
    edit_hi.resize_default(ni);

    // Phase 2: validate edit monotonicity, phase ordering, register classes, and per-instruction edit slices.
    let ne = res.edits.len();
    for ei in 0..ne {
        let e = res.edits[ei];
        if ei > 0 && !edit_order_ok(res.edits[ei - 1], e) {
            return 10;
        }
        if e.inst as usize >= ni {
            return 11;
        }
        let ii = e.inst as usize;
        if edit_hi[ii] == 0 {
            edit_lo[ii] = ei as u32;
        }
        edit_hi[ii] = (ei + 1) as u32;

        let fp_base = cfg_fp_base(cfg);
        if e.kind == EDIT_RELOAD || e.kind == EDIT_STORE || e.kind == EDIT_STORE_BEFORE {
            if e.phys >= VREG_BASE as u8 || e.phys >= fp_base != e.is_fp || e.slot >= res.num_slots {
                return 12;
            }
            let ssz = res.slot_size[e.slot as usize];
            let ok_sz = if e.is_fp {
                ssz == 8 || ssz == 16 || ssz == 32 || ssz == 64
            } else {
                ssz == 8
            };
            if !ok_sz {
                return 13;
            }
        } else if e.kind == EDIT_REMAT {
            if e.phys >= VREG_BASE as u8 || e.phys >= fp_base != e.is_fp {
                return 14;
            }
            if e.vreg as usize >= nv || !f.vreg_remat[e.vreg as usize] || f.vreg_fp[e.vreg as usize] != e.is_fp {
                return 15;
            }
        } else if e.kind == EDIT_COPY {
            if e.phys >= VREG_BASE as u8 || e.phys2 >= VREG_BASE as u8 || e.phys >= fp_base != e.is_fp || e.phys2 >= fp_base != e.is_fp {
                return 16;
            }
        } else if e.kind == EDIT_FOLD_MEM {
            let inst = f.insts[ii];
            if e.op_idx >= inst.nrd || e.slot >= res.num_slots {
                return 17;
            }
            if inst.fold_idx != e.op_idx as i8 || (inst.fl & RAF_TIED) != 0 && e.op_idx == 0 {
                return 18;
            }
            fold_slot[ii][e.op_idx as usize] = e.slot;
        } else if e.kind == EDIT_DEL_COPY {
            let inst = f.insts[ii];
            let ok_copy = (inst.fl & RAF_COPY) != 0;
            let ok_remat = (inst.fl & RAF_REMAT) != 0 || inst.nwr == 1 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && (inst.wr[0] - VREG_BASE) as usize < nv && f.vreg_remat[(inst.wr[0] - VREG_BASE) as usize];
            if !ok_copy && !ok_remat {
                return 19;
            }
            is_del[ii] = true;
        } else {
            return 20;
        }
    }

    // 3. Per-instruction operand validity, class/pool membership, and `RAF_TIED` check.
    let fp_base = cfg_fp_base(cfg);
    let mut has_def = Vector::<bool>::new();
    has_def.resize_default(nv);
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        if is_del[i] {
            if (inst.fl & RAF_COPY) != 0 && inst.nwr >= 1 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG {
                let dv = (inst.wr[0] - VREG_BASE) as usize;
                if dv < nv {
                    has_def[dv] = true;
                }
            }
            continue;
        }
        for k in 0..inst.nrd as usize {
            let orig = inst.rd[k];
            if orig == NO_REG {
                continue;
            }
            let p = res.inst_rd[i][k];
            if p == PHYS_FOLDED {
                if fold_slot[i][k] == NO_REG || inst.fold_idx != k as i8 || (inst.fl & RAF_TIED) != 0 && k == 0 {
                    return 21;
                }
            } else {
                if p >= VREG_BASE as u8 {
                    return 22;
                }
                if orig >= VREG_BASE {
                    let v = (orig - VREG_BASE) as usize;
                    if v >= nv || p >= fp_base != f.vreg_fp[v] {
                        return 23;
                    }
                    let pool = if f.vreg_fp[v] {
                        cfg.fp_alloc
                    } else {
                        cfg.gp_alloc
                    };
                    if (pool >> p & 1u64) == 0 {
                        return 24;
                    }
                    let tied_cold_dst = (inst.fl & RAF_TIED) != 0 && k == 0 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && f.vreg_no_csr.len() == nv && !f.vreg_no_csr[(inst.wr[0] - VREG_BASE) as usize];
                    if !tied_cold_dst && f.vreg_no_csr.len() == nv && f.vreg_no_csr[v] {
                        let callee_m = if f.vreg_fp[v] {
                            cfg.fp_callee
                        } else {
                            cfg.gp_callee
                        };
                        if (callee_m >> p & 1u64) != 0 {
                            return 41;
                        }
                    }
                    if f.vreg_no_upper.len() == nv && f.vreg_fp[v] && f.vreg_no_upper[v] && p >= 32 {
                        return 42;
                    }
                } else {
                    if p != orig as u8 && !((inst.fl & RAF_TIED) != 0 && k == 0) {
                        return 25;
                    }
                }
            }
        }
        for k in 0..inst.nwr as usize {
            let orig = inst.wr[k];
            if orig == NO_REG {
                continue;
            }
            let p = res.inst_wr[i][k];
            if p >= VREG_BASE as u8 {
                return 26;
            }
            if orig >= VREG_BASE {
                let v = (orig - VREG_BASE) as usize;
                if v >= nv || p >= fp_base != f.vreg_fp[v] {
                    return 27;
                }
                let pool = if f.vreg_fp[v] {
                    cfg.fp_alloc
                } else {
                    cfg.gp_alloc
                };
                if (pool >> p & 1u64) == 0 {
                    return 28;
                }
                if f.vreg_no_csr.len() == nv && f.vreg_no_csr[v] {
                    let callee_m = if f.vreg_fp[v] {
                        cfg.fp_callee
                    } else {
                        cfg.gp_callee
                    };
                    if (callee_m >> p & 1u64) != 0 {
                        return 41;
                    }
                }
                if f.vreg_no_upper.len() == nv && f.vreg_fp[v] && f.vreg_no_upper[v] && p >= 32 {
                    return 42;
                }
                has_def[v] = true;
            } else if p != orig as u8 {
                return 29;
            }
        }
        if (inst.fl & RAF_TIED) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
            if res.inst_wr[i][0] >= VREG_BASE as u8 || res.inst_wr[i][0] != res.inst_rd[i][0] {
                return 30;
            }
        }
        if (inst.fl & RAF_CALL) == 0 {
            let clob_only: u64 = inst.clob & ~inst.fix_wr & PHYS_MASK;
            if clob_only != 0 {
                for kw in 0..inst.nwr as usize {
                    let orig = inst.wr[kw];
                    let pw = res.inst_wr[i][kw];
                    if orig >= VREG_BASE && pw < VREG_BASE as u8 && (clob_only >> pw & 1u64) != 0 {
                        return 44;
                    }
                }
            }
        }
        if (inst.fl & RAF_EARLY_CLOB) != 0 {
            let mut forbid: u64 = (inst.clob | inst.fix_wr) & PHYS_MASK;
            for kw in 0..inst.nwr as usize {
                let pw = res.inst_wr[i][kw];
                if pw < VREG_BASE as u8 {
                    forbid |= 1u64 << pw;
                }
            }
            for kr in 0..inst.nrd as usize {
                let pr = res.inst_rd[i][kr];
                if pr < VREG_BASE as u8 && (forbid >> pr & 1u64) != 0 {
                    return 33;
                }
            }
        }
        for k1 in 0..inst.nwr as usize {
            for k2 in k1 + 1..inst.nwr as usize {
                if inst.wr[k1] != NO_REG && inst.wr[k2] != NO_REG && inst.wr[k1] != inst.wr[k2] {
                    if res.inst_wr[i][k1] == res.inst_wr[i][k2] {
                        return 31;
                    }
                }
            }
        }
        for k1 in 0..inst.nrd as usize {
            for k2 in k1 + 1..inst.nrd as usize {
                if inst.rd[k1] != NO_REG && inst.rd[k2] != NO_REG && inst.rd[k1] != inst.rd[k2] {
                    let p1 = res.inst_rd[i][k1];
                    let p2 = res.inst_rd[i][k2];
                    if p1 < VREG_BASE as u8 && p2 < VREG_BASE as u8 && p1 == p2 {
                        return 32;
                    }
                }
            }
        }
    }

    let mut blocks = Vector::<RaBlock>::new();
    if f.blocks.len() > 0 {
        blocks.reserve(f.blocks.len());
        for b in 0..f.blocks.len() {
            blocks.push(f.blocks[b]);
        }
    } else {
        blocks.push(RaBlock { lo: 0, hi: ni as u32, succ0: NO_REG, succ1: NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    }
    let nb = blocks.len();
    let state_len = 64 + nslots;

    // Phase 4: forward CFG value-tracking fixpoint over all 48 physical regs + `nslots` spill slots.
    let mut blk_in = Vector::<u32>::new();
    blk_in.reserve(nb * state_len);
    for _i in 0..nb * state_len {
        blk_in.push(VAL_UNVISITED);
    }
    // Block 0 entry: physical regs 0..63 hold themselves; spill slots are empty.
    for p in 0usize..64usize {
        blk_in[p] = p as u32;
    }
    for s in 0..nslots {
        blk_in[64 + s] = VAL_EMPTY;
    }

    let mut cur = Vector::<u32>::new();
    cur.resize_default(state_len);
    let mut blk_visited = Vector::<bool>::new();
    blk_visited.resize_default(nb);
    blk_visited[0] = true;

    let max_passes = nb * 4 + 16;
    for _pass in 0..max_passes {
        let mut changed = false;
        for b in 0..nb {
            if !blk_visited[b] {
                continue;
            }
            let base = b * state_len;
            for k in 0..state_len {
                cur[k] = blk_in[base + k];
            }
            let blk = blocks[b];
            let lo = blk.lo as usize;
            let hi = if blk.hi as usize <= ni {
                blk.hi as usize
            } else {
                ni
            };
            for i in lo..hi {
                let inst = f.insts[i];
                if (inst.fl & RAF_DEAD) != 0 {
                    continue;
                }
                let elo = edit_lo[i] as usize;
                let ehi = edit_hi[i] as usize;

                for ei in elo..ehi {
                    let e = res.edits[ei];
                    if edit_phase(e.kind) > 1 {
                        continue;
                    }
                    if e.kind == EDIT_STORE_BEFORE {
                        cur[64 + e.slot as usize] = cur[e.phys as usize];
                    } else if e.kind == EDIT_RELOAD {
                        cur[e.phys as usize] = cur[64 + e.slot as usize];
                    } else if e.kind == EDIT_REMAT {
                        cur[e.phys as usize] = VREG_BASE + e.vreg;
                    } else if e.kind == EDIT_COPY {
                        cur[e.phys as usize] = cur[e.phys2 as usize];
                    }
                }

                if is_del[i] {
                    if (inst.fl & RAF_COPY) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
                        let wp = res.inst_wr[i][0];
                        if wp < VREG_BASE as u8 && inst.wr[0] != inst.rd[0] {
                            cur[wp as usize] = inst.wr[0];
                        }
                    }
                    continue;
                }

                let mut cm = inst.clob & PHYS_MASK;
                while cm != 0 {
                    let p = cm.trailing_zeros();
                    cur[p] = VAL_EMPTY;
                    cm &= cm - 1;
                }
                for k in 0..inst.nwr as usize {
                    let orig = inst.wr[k];
                    if orig != NO_REG {
                        cur[res.inst_wr[i][k] as usize] = orig;
                    }
                }
                let mut fwm = inst.fix_wr & PHYS_MASK;
                while fwm != 0 {
                    let p = fwm.trailing_zeros();
                    cur[p] = p as u32;
                    fwm &= fwm - 1;
                }

                for ei in elo..ehi {
                    let e = res.edits[ei];
                    if e.kind == EDIT_STORE {
                        cur[64 + e.slot as usize] = cur[e.phys as usize];
                    }
                }
            }

            let succs: [u32; 2] = [blk.succ0, blk.succ1];
            for si in 0..2 {
                let s = succs[si] as usize;
                if s >= nb {
                    continue;
                }
                if !blk_visited[s] {
                    blk_visited[s] = true;
                    changed = true;
                }
                let sbase = s * state_len;
                for k in 0..state_len {
                    let nw = val_meet(blk_in[sbase + k], cur[k]);
                    if nw != blk_in[sbase + k] {
                        blk_in[sbase + k] = nw;
                        changed = true;
                    }
                }
            }
            if f.extra_succ_len.len() == nb && f.extra_succ_len[b] != 0 {
                let ex_lo = f.extra_succ_off[b] as usize;
                let ex_hi = ex_lo + f.extra_succ_len[b] as usize;
                for ei in ex_lo..ex_hi {
                    let s = f.extra_succs[ei] as usize;
                    if s >= nb {
                        continue;
                    }
                    if !blk_visited[s] {
                        blk_visited[s] = true;
                        changed = true;
                    }
                    let sbase = s * state_len;
                    for k in 0..state_len {
                        let nw = val_meet(blk_in[sbase + k], cur[k]);
                        if nw != blk_in[sbase + k] {
                            blk_in[sbase + k] = nw;
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 5: final checking pass verifying every read, fold, reload, copy, and store holds its expected SSA/phys value.
    for b in 0..nb {
        if !blk_visited[b] {
            continue;
        }
        let base = b * state_len;
        for k in 0..state_len {
            cur[k] = blk_in[base + k];
        }
        let blk = blocks[b];
        let lo = blk.lo as usize;
        let hi = if blk.hi as usize <= ni {
            blk.hi as usize
        } else {
            ni
        };
        for i in lo..hi {
            let inst = f.insts[i];
            if (inst.fl & RAF_DEAD) != 0 {
                continue;
            }
            let elo = edit_lo[i] as usize;
            let ehi = edit_hi[i] as usize;

            for ei in elo..ehi {
                let e = res.edits[ei];
                if edit_phase(e.kind) > 1 {
                    continue;
                }
                if e.kind == EDIT_STORE_BEFORE {
                    let rv = cur[e.phys as usize];
                    if rv == VAL_EMPTY || rv == VAL_CONFLICT || rv == VAL_UNVISITED {
                        return 38;
                    }
                    cur[64 + e.slot as usize] = rv;
                } else if e.kind == EDIT_RELOAD {
                    let sv = cur[64 + e.slot as usize];
                    if sv == VAL_EMPTY || sv == VAL_CONFLICT || sv == VAL_UNVISITED {
                        return 33;
                    }
                    cur[e.phys as usize] = sv;
                } else if e.kind == EDIT_REMAT {
                    cur[e.phys as usize] = VREG_BASE + e.vreg;
                } else if e.kind == EDIT_COPY {
                    let cv = cur[e.phys2 as usize];
                    if cv == VAL_EMPTY || cv == VAL_CONFLICT || cv == VAL_UNVISITED {
                        return 43;
                    }
                    cur[e.phys as usize] = cv;
                }
            }

            if is_del[i] {
                if (inst.fl & RAF_COPY) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
                    let wp = res.inst_wr[i][0];
                    let rp = res.inst_rd[i][0];
                    if wp < VREG_BASE as u8 && rp < VREG_BASE as u8 && wp == rp && inst.wr[0] != inst.rd[0] {
                        let expected = inst.rd[0];
                        let check_src = expected < VREG_BASE || has_def[(expected - VREG_BASE) as usize];
                        if check_src && cur[rp as usize] != expected {
                            return 34;
                        }
                        cur[wp as usize] = inst.wr[0];
                    }
                }
                continue;
            }

            for k in 0..inst.nrd as usize {
                let orig = inst.rd[k];
                if orig == NO_REG {
                    continue;
                }
                if orig >= VREG_BASE && !has_def[(orig - VREG_BASE) as usize] && !f.vreg_remat[(orig - VREG_BASE) as usize] {
                    return 39;
                }
                let p = res.inst_rd[i][k];
                if p == PHYS_FOLDED {
                    let slot = fold_slot[i][k];
                    if cur[64 + slot as usize] != orig {
                        return 35;
                    }
                } else if cur[p as usize] != orig {
                    return 36;
                }
            }
            let mut frm = inst.fix_rd & PHYS_MASK;
            while frm != 0 {
                let p = frm.trailing_zeros();
                if cur[p] != p as u32 {
                    return 37;
                }
                frm &= frm - 1;
            }

            let mut cm = inst.clob & PHYS_MASK;
            while cm != 0 {
                let p = cm.trailing_zeros();
                cur[p] = VAL_EMPTY;
                cm &= cm - 1;
            }
            for k in 0..inst.nwr as usize {
                let orig = inst.wr[k];
                if orig != NO_REG {
                    cur[res.inst_wr[i][k] as usize] = orig;
                }
            }
            let mut fwm = inst.fix_wr & PHYS_MASK;
            while fwm != 0 {
                let p = fwm.trailing_zeros();
                cur[p] = p as u32;
                fwm &= fwm - 1;
            }

            for ei in elo..ehi {
                let e = res.edits[ei];
                if e.kind == EDIT_STORE {
                    let rv = cur[e.phys as usize];
                    if rv == VAL_EMPTY || rv == VAL_CONFLICT || rv == VAL_UNVISITED {
                        return 38;
                    }
                    cur[64 + e.slot as usize] = rv;
                }
            }
        }
    }

    return 0;
}
