// LIR loop optimization pipeline driver, peeling, rotation, fusion, and dead-loop elimination.
import lir::loops::core as *;
import lir::loops::final_values as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_emit as *;
import lir::loops::linearize as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::scalar_opt as *;
import lir::loops::nest as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::eval as le;
import lir::verify as lv;
import ast::ast as ast;

extend LoopOpt {
    /// Run innermost-loop transforms (final values, fusion, tiling, unswitching, full/partial
    /// unrolling, versioning, vectorization, prefetching) on `b` under `bu`. Returns true if any
    /// loop changed; caller must rebuild/renumber `b`.
    pub(package) fn run(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        fmath: u8,
        vec: u32,
        bu: Budgets,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
    ) bool {
        self.candidates(b, inner, lparent, preh, iblk, pblk, dpre, dpost, false);
        let mut nt: u32 = 0;
        let mut seen: u32 = 0;
        self.vbytes = vec;
        self.vmax = vec;
        self.vnv = bu.vector;
        self.exposed = false;
        self.no_dup = false;
        // Phase 1: outer-loop collapse, header trap hoisting, adjacent loop fusion, and closed-form elimination.
        if bu.fin != 0 && self.collapse_outer(b, ptr, inner, lparent, preh, lb_at, lbs) {
            self.exposed = true;
            return true;
        }
        if bu.unswitch != 0 && self.hoist_header_traps(b, preh, iblk, pblk, dpre, dpost) {
            self.exposed = true;
            self.no_dup = true;
            return true;
        }
        if (bu.fin != 0 || bu.vector != 0) && self.fuse_adjacent(b, ptr, inner, lparent, preh, lb_at, lbs, dpre, cl) {
            self.exposed = true;
            self.no_dup = true;
            return true;
        }
        if bu.fin != 0 {
            for c in 0..self.cand_buf.len() {
                if c != 0 {
                    let prev = self.cand_buf[c - 1];
                    self.close_step(prev, nt != seen, b.blocks.len() as u32, lb_at, lbs, preh, true);
                    seen = nt;
                    self.xcur = b.blocks.len() as u32;
                }
                let h = self.cand_buf[c];
                let p = preh[h as usize];
                let size = self.shape(b, lb_at, lbs, h);
                let r = lb_at[h as usize];
                if self.lblocks.len() == (r as u32 - (r >> 32) as u32) as usize && self.elide_countdown(
                    b,
                    ptr,
                    h,
                    p,
                    inner,
                    dpre,
                    dpost,
                ) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
                if size == 0 {
                    continue;
                }
                if self.dead_loop(b, ptr, h, p, size, dpre, dpost) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
                if self.collapse_empty_counted(b, ptr, h, p, size, dpre, dpost) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
                if self.final_values(b, ptr, h, p, size, bu.fin, dpre, dpost, cl) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
            }
            if nt != 0 {
                self.no_dup = true;
                return true;
            }
            let nb_out = b.blocks.len();
            fill(&mut self.ot_has_inner, nb_out, false);
            for k_i in 0..nb_out {
                if lparent[k_i] != NONE {
                    self.ot_has_inner[lparent[k_i] as usize] = true;
                }
            }
            for h_i in 0..nb_out {
                if inner[h_i] != h_i as u32 || preh[h_i] == NONE || !self.ot_has_inner[h_i] {
                    continue;
                }
                let r = lb_at[h_i];
                let lo = (r >> 32) as u32;
                let hi = r as u32;
                if hi <= lo {
                    continue;
                }
                fill(&mut self.inl, nb_out, false);
                self.inl_at.truncate(0);
                self.lblocks.truncate(0);
                for q in lo..hi {
                    let k = lbs[q as usize];
                    self.inl[k as usize] = true;
                    self.inl_at.push(k);
                    self.lblocks.push(k);
                }
                if self.elide_countdown(b, ptr, h_i as u32, preh[h_i], inner, dpre, dpost) {
                    self.exposed = true;
                    self.no_dup = true;
                    return true;
                }
            }
        }
        // Phase 2: per-candidate versioning, idiom vectorization, general SIMD vectorization, unrolling, and unswitching.
        self.mark_simd_tails(b, ptr, vec, lb_at, lbs, preh, dpre, dpost);
        let mut nodup_nt: u32 = 0;
        for c in 0..self.cand_buf.len() {
            if c != 0 {
                let prev = self.cand_buf[c - 1];
                self.close_step(prev, nt != seen, b.blocks.len() as u32, lb_at, lbs, preh, true);
                seen = nt;
                self.xcur = b.blocks.len() as u32;
            }
            let h = self.cand_buf[c];
            let p = preh[h as usize];
            let size = self.shape(b, lb_at, lbs, h);
            if size == 0 {
                continue;
            }
            let u = self.latch;
            let pgo_have = b.counts.len() == b.blocks.len() && b.counts.len() != 0 && b.counts[0] != 0;
            let pgo_h = if pgo_have {
                b.counts[h as usize]
            } else {
                0u64
            };
            let pgo_p = if pgo_have {
                b.counts[p as usize]
            } else {
                0u64
            };
            let pgo_trip = if pgo_have && pgo_h != 0 {
                pgo_h / pgo_p.max(1u64)
            } else {
                0u64
            };
            let pgo_cold_loop = pgo_have && pgo_h == 0;
            let low_rem = h as usize < self.rem_cap.len() && self.rem_cap[h as usize] != 0 && self.rem_cap[h as usize] < 4;
            let pgo_low_trip = pgo_have && (pgo_h == 0 || pgo_p != 0 && pgo_trip <= 2) || low_rem;
            let pgo_hot_loop = pgo_have && pgo_h >= 64 && pgo_trip >= 4;
            let peel_bu = if pgo_hot_loop && bu.peel != 0 {
                bu.peel + bu.peel / 2
            } else {
                bu.peel
            };
            let part_bu = if pgo_hot_loop && bu.partial != 0 {
                bu.partial + bu.partial / 2
            } else {
                bu.partial
            };
            let g = if bu.unswitch != 0 {
                self.invariant_branch(b)
            } else {
                VNONE
            };
            if g != VNONE && self.merge_sides(b, h, p, g) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && self.carry_forward(
                b,
                ptr,
                h,
                p,
                u,
                inner,
                dpre,
                dpost,
                cl,
            ) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && self.promote_local_slot(
                b,
                ptr,
                h,
                p,
                u,
                lparent,
                preh,
                lb_at,
                lbs,
            ) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && self.strength_reduce_urem(
                b,
                h,
                p,
                u,
            ) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && self.prove_bounded_addo(
                b,
                h,
                p,
                u,
            ) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && self.prove_nofull(
                b,
                ptr,
                h,
                p,
                u,
                dpre,
                dpost,
            ) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && !pgo_low_trip {
                let hr = self.hoist_div_reciprocal(b, ptr, h, p, u, dpre, dpost);
                if hr != 0 {
                    self.exposed = true;
                    nt += 1;
                    if hr == 1 {
                        nodup_nt += 1;
                    }
                    continue;
                }
            }
            if (bu.vector != 0 || bu.partial != 0 || bu.fin != 0) && !pgo_cold_loop && (self.normalize_converging(
                b,
                ptr,
                h,
                p,
                u,
            ) || self.normalize_dual_bound(b, ptr, h, p, u)) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && self.dead_memset_before_loop(
                b,
                ptr,
                h,
                p,
                u,
                cl,
            ) {
                self.exposed = true;
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_cold_loop && self.reroll(b, ptr, h, p, u) {
                nt += 1;
                continue;
            }
            if (bu.partial != 0 || bu.vector != 0 || bu.fin != 0) && !pgo_cold_loop && lparent[h as usize] != NONE && (self.lblocks.len() == 2 || self.lblocks.len() == 3) {
                if self.incrementalize_prefix_sum(b, ptr, inner, lparent, preh, h, u, lb_at, lbs, cl) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
            }
            if bu.vector != 0 && !pgo_cold_loop && !pgo_low_trip && vec >= VBYTES && lparent[h as usize] != NONE && self.lblocks.len() == 2 {
                if self.nest_memory_opt(b, ptr, inner, lparent, preh, h, u, lb_at, lbs, cl) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
            }
            if !pgo_cold_loop && size <= peel_bu {
                let mut n = self.trip(b, ptr, h, p, u, h);
                let mut last: u32 = 1;
                if n == 0 && u != h {
                    n = self.trip(b, ptr, h, p, u, u);
                    last = 0;
                }
                let mut warm_calls: u32 = 0;
                let mut has_cold_call = false;
                let mut has_atomic_sync = false;
                if n != 0 && n - last > 1 {
                    for j in 0..self.lblocks.len() {
                        let lk = self.lblocks[j];
                        let bk = b.blocks[lk as usize];
                        let te = b.insts[(bk.start + bk.len - 1) as usize].op;
                        let rare = (bk.flags & BLOCK_RARE) != 0 || te == O_PANIC || te == O_UNREACHABLE;
                        for i in bk.start..bk.start + bk.len - 1 {
                            let t = b.insts[i as usize];
                            let op = t.op;
                            if is_atomic_sync(op) {
                                has_atomic_sync = true;
                                break;
                            }
                            if op == O_CALL || op == O_CALLIND || op == O_ASM || is_volatile_mem(t) {
                                if rare {
                                    has_cold_call = true;
                                } else {
                                    warm_calls += 1;
                                }
                            }
                        }
                        if has_atomic_sync {
                            break;
                        }
                    }
                }
                let mut res_cost: u32 = 0;
                let mut warm_ok = warm_calls == 0;
                if n != 0 && !has_atomic_sync && (!has_cold_call || n - last <= 8) {
                    res_cost = self.peel_cost(b);
                    if !warm_ok && n - last <= 4 && warm_calls * (n - last) <= 12 {
                        // Allow tiny warm-call loops to peel only when fixing the counter
                        // resolves a read-only indexed load or a non-exit branch/select.
                        let mut specializes = false;
                        for j in 0..self.lblocks.len() {
                            let lk = self.lblocks[j];
                            let bk = b.blocks[lk as usize];
                            for i in bk.start..bk.start + bk.len - 1 {
                                let ti = b.insts[i as usize];
                                if ti.op == O_SELECT && self.decided(b, ti.a) {
                                    specializes = true;
                                    break;
                                }
                                if ti.op == O_LOAD && (ti.aux & MEM_VOLATILE) == 0 && (ti.a & (VPARAM | VFLAG)) == 0 && self.fixed[ti.a as usize] {
                                    // Follow `O_PTRADD` chain to base; require invariant local slot or symbol not written in loop.
                                    let mut base = ti.a;
                                    for _ in 0..4 {
                                        if is_op(b, base, O_PTRADD) {
                                            base = b.insts[base as usize].a;
                                        } else {
                                            break;
                                        }
                                    }
                                    if is_op(b, base, O_SLOTADDR) || is_op(b, base, O_SYMADDR) {
                                        let mut written = false;
                                        for j2 in 0..self.lblocks.len() {
                                            let bk2 = b.blocks[self.lblocks[j2] as usize];
                                            for i2 in bk2.start..bk2.start + bk2.len - 1 {
                                                let w = b.insts[i2 as usize];
                                                if w.op == O_STORE || w.op == O_MEMSET || w.op == O_MEMCPY {
                                                    let mut wb = w.a;
                                                    for _ in 0..4 {
                                                        if is_op(b, wb, O_PTRADD) {
                                                            wb = b.insts[wb as usize].a;
                                                        } else {
                                                            break;
                                                        }
                                                    }
                                                    if wb == base || !is_op(b, wb, O_SLOTADDR) && !is_op(
                                                        b,
                                                        base,
                                                        O_SLOTADDR,
                                                    ) {
                                                        written = true;
                                                        break;
                                                    }
                                                } else if w.op == O_CALL || w.op == O_CALLIND || w.op == O_ASM {
                                                    if is_op(b, base, O_SYMADDR) {
                                                        written = true;
                                                        break;
                                                    }
                                                    for qa in 0..w.aux {
                                                        let mut av = b.pool[(w.c + qa) as usize];
                                                        for _ in 0..4 {
                                                            if is_op(b, av, O_PTRADD) {
                                                                av = b.insts[av as usize].a;
                                                            } else {
                                                                break;
                                                            }
                                                        }
                                                        if av == base {
                                                            written = true;
                                                            break;
                                                        }
                                                    }
                                                    if written {
                                                        break;
                                                    }
                                                }
                                            }
                                            if written {
                                                break;
                                            }
                                        }
                                        if !written {
                                            specializes = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if specializes {
                                break;
                            }
                            let term = b.insts[(bk.start + bk.len - 1) as usize];
                            if lk != h && lk != u && (term.op == O_BR || term.op == O_SWITCH) && self.decided(b, term.a) {
                                specializes = true;
                                break;
                            }
                        }
                        if specializes {
                            warm_ok = true;
                            let disc = warm_calls * 8;
                            res_cost = if res_cost > disc {
                                (res_cost - disc).max(1)
                            } else {
                                1
                            };
                        }
                    }
                }
                if n != 0 && !has_atomic_sync && warm_ok && (!has_cold_call || n - last <= 8) && (n - last) * res_cost + last <= peel_bu {
                    let vok = bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && (b.blocks[h as usize].flags & (BLOCK_EPI | BLOCK_NOVEC)) == 0;
                    if vok {
                        let planned = self.vplan(b, ptr, fmath, h, p, u, cl, false);
                        if (planned || self.vord_cost_fail) && !self.vone && n - last >= 2 * self.vlanes {
                            let jam_res = self.try_jam_vord(
                                b,
                                ptr,
                                fmath,
                                inner,
                                lparent,
                                preh,
                                lb_at,
                                lbs,
                                h,
                                p,
                                u,
                                cl,
                                part_bu,
                            );
                            if jam_res != 0 {
                                nt += (jam_res == 1) as u32;
                                continue;
                            }
                        }
                        if planned && !self.vone && n - last >= 2 * self.vlanes {
                            self.vectorize(
                                b,
                                h,
                                p,
                                u,
                                self.vcopies(b, self.const_cap(b, h, p, bu.vector.min((n - last) / self.vlanes))),
                            );
                            nt += 1;
                            continue;
                        }
                    }
                    if self.close(b, h, dpre, dpost) {
                        self.peel(b, h, p, n);
                        self.exposed = true;
                        nt += 1;
                    }
                    continue;
                }
            }
            if !pgo_cold_loop && self.peel_oneshot_phi(b, ptr, h, p, size, peel_bu, dpre, dpost) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && size <= bu.version && self.narrow_head(b, h, u) {
                if self.close(b, h, dpre, dpost) {
                    self.fixes.truncate(0);
                    self.fside.truncate(0);
                    self.gx.truncate(0);
                    self.gclip = false;
                    self.version(b, h, p, VNONE);
                    self.narrowed = true;
                    self.exposed = true;
                    nt += 1;
                }
                self.wq = NONE;
                continue;
            }
            if (b.blocks[h as usize].flags & (BLOCK_EPI | BLOCK_NOVEC)) == BLOCK_EPI {
                if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.vplan(b, ptr, fmath, h, p, u, cl, false) {
                    let (main_step, rem_max) = self.epi_bounds(b, p);
                    let mtail = self.masked_tail(b, u, 1);
                    let ok_epi = (main_step == 0 || self.vlanes < main_step || mtail) && (rem_max == u64::MAX || self.vlanes as u64 <= rem_max || mtail);
                    if ok_epi {
                        self.epi_rem_max = rem_max;
                        self.vectorize(b, h, p, u, 1);
                        self.epi_rem_max = u64::MAX;
                        nt += 1;
                    } else {
                        b.blocks.index_mut(h as usize).flags ^= BLOCK_EPI | BLOCK_NOVEC;
                    }
                } else {
                    b.blocks.index_mut(h as usize).flags ^= BLOCK_EPI | BLOCK_NOVEC;
                }
                continue;
            }
            if !pgo_low_trip && size <= bu.version && self.checks(b, ptr, h, p, u) && self.gchecks <= bu.version_checks {
                if self.all_guards_assumed(b, p) {
                    for j in 0..self.fixes.len() {
                        fix_branch(b, self.fixes[j], self.fside[j]);
                    }
                    self.exposed = true;
                    nt += 1;
                } else if self.close(b, h, dpre, dpost) {
                    if self.report {
                        self.bce_versioned.push(b.lines[b.locs[b.blocks[h as usize].start as usize] as usize]);
                    }
                    self.gclip = self.ginv.len() == 0 && self.clip_ok(b, h, u, dpre, dpost);
                    self.gu = u;
                    self.version(b, h, p, VNONE);
                    self.exposed = true;
                    nt += 1;
                }
                continue;
            }
            if !pgo_low_trip && size <= bu.version && self.version_square_bound(b, h, p, u, dpre, dpost) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && size <= bu.version && (b.blocks[h as usize].flags & BLOCK_NOVEC) == 0 {
                if self.version_bounded_addo(b, h, p, u, dpre, dpost) || self.widen_checked_sum(b, h, p, u, dpre, dpost) {
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
            }
            let hloc = if self.report {
                b.lines[b.locs[b.blocks[h as usize].start as usize] as usize]
            } else {
                Loc {}
            };
            // Idiom vectorizers (lane count, aligned search scan, compress-store) precede general `vplan` vectorization.
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.count_lanes(b, ptr, h, p, u) {
                self.vec_cand = true;
                self.vec_done = true;
                if self.report {
                    self.unreject(hloc);
                    self.vectorized.push(VecEvent { loc: hloc, lanes: self.vlanes, copies: 1, kind: "count_lanes" });
                }
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.aligned_scan(b, h, p, u, ptr, dpre, dpost) {
                self.vec_cand = true;
                self.vec_done = true;
                if self.report {
                    self.unreject(hloc);
                    self.vectorized.push(VecEvent { loc: hloc, lanes: self.vlanes, copies: 1, kind: "aligned_scan" });
                }
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.compress_loop(b, h, p, u, ptr) {
                self.vec_cand = true;
                self.vec_done = true;
                if self.report {
                    self.unreject(hloc);
                    self.vectorized.push(VecEvent { loc: hloc, lanes: self.vlanes, copies: 1, kind: "compress" });
                }
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES {
                let planned = self.vplan(b, ptr, fmath, h, p, u, cl, false);
                if planned || self.vord_cost_fail {
                    let jam_res = self.try_jam_vord(
                        b,
                        ptr,
                        fmath,
                        inner,
                        lparent,
                        preh,
                        lb_at,
                        lbs,
                        h,
                        p,
                        u,
                        cl,
                        part_bu,
                    );
                    if jam_res != 0 {
                        if jam_res == 1 {
                            self.vec_done = true;
                        }
                        nt += (jam_res == 1) as u32;
                        continue;
                    }
                }
                if planned {
                    let mut vcap = bu.vector;
                    if self.vred.len() == 1 && self.vdr[0] != 0 && self.vaccs >= 8 && self.vacc.len() <= 2 && b.blocks[u as usize].len <= 12 {
                        vcap = vcap.max(8);
                    }
                    self.vectorize(b, h, p, u, self.vcopies(b, self.const_cap(b, h, p, vcap)));
                    self.vec_done = true;
                    nt += 1;
                    continue;
                }
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && size <= bu.version && (b.blocks[h as usize].flags & BLOCK_NOVEC) == 0 && self.apart_plan(
                b,
                h,
                u,
            ) {
                if self.close(b, h, dpre, dpost) {
                    self.fixes.truncate(0);
                    self.fside.truncate(0);
                    self.gclip = false;
                    self.asink = true;
                    self.version(b, h, p, VNONE);
                    self.asink = false;
                    self.exposed = true;
                    nt += 1;
                }
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && (self.lblocks.len() > 2 || self.split_store(
                b,
                h,
                p,
                u,
            )) {
                let nb = self.linearize(b, h, p, u);
                if nb != NONE {
                    if self.vplan(b, ptr, fmath, h, p, nb, cl, false) {
                        if self.lcs.len() == 0 && !self.lkeep {
                            self.commit_linear(b, u);
                            self.vectorize(b, h, p, nb, self.vcopies(b, self.const_cap(b, h, p, bu.vector)));
                            self.lsplit = NONE;
                        } else {
                            let e = self.lsave[4];
                            let ein = self.ledge;
                            self.lsave = [0, 0, 0, 0, 0, 0];
                            self.vectorize(b, h, p, nb, self.vcopies(b, self.const_cap(b, h, p, bu.vector)));
                            self.lcs.truncate(0);
                            self.lcb.truncate(0);
                            self.lcl.truncate(0);
                            self.lkeep = false;
                            self.lsplit = NONE;
                            b.pool[ein as usize] = e;
                            let nbk = b.blocks[nb as usize];
                            b.insts[(nbk.start + nbk.len - 1) as usize] = Inst {
                                op: O_UNREACHABLE,
                                ty: T_NONE,
                                aux: 0,
                                a: VNONE,
                                b: VNONE,
                                c: VNONE,
                            };
                        }
                        nt += 1;
                        continue;
                    }
                    self.unlinearize(b);
                }
            }
            if self.report && bu.vector != 0 && vec >= VBYTES && (b.blocks[h as usize].flags & BLOCK_NOVEC) == 0 {
                let mut s = String::from_str(self.why);
                if self.why_op != 0 {
                    s.format_into(" (`{}`)", op_info(self.why_op).name);
                }
                let l = b.lines[b.locs[b.blocks[h as usize].start as usize] as usize];
                let k = self.refusal(l);
                if k == NONE {
                    self.rejected.push((l, s));
                    self.rkept.push(false);
                } else if !self.rkept[k as usize] {
                    self.rejected.index_mut(k as usize).1 = s;
                }
            }
            // Fall back to scalar interleaving, unroll-and-jam, software prefetching, partial unrolling, and unswitching.
            if bu.vector != 0 && !pgo_low_trip && bu.interleave > 1 && u != h && b.blocks[u as usize].len <= ILV_SIZE && self.vplan(
                b,
                ptr,
                fmath,
                h,
                p,
                u,
                cl,
                true,
            ) {
                let nv = if self.all_powers(b, u) {
                    2 * bu.interleave
                } else {
                    bu.interleave
                };
                self.vectorize(b, h, p, u, nv);
                self.keep_refusal(b, h);
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && part_bu != 0 && vec >= VBYTES {
                let k = self.jam_factor(b, inner, lparent, preh, h, u, cl, 2 * part_bu);
                if k != 0 {
                    self.keep_refusal(b, h);
                    self.jam(b, k);
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
                let _ = self.shape(b, lb_at, lbs, h);
            }
            if self.sw_prefetch && bu.vector != 0 && !pgo_cold_loop && !pgo_low_trip && size <= 48 && self.prefetch_indirect(
                b,
                h,
                p,
                u,
                cl,
            ) {
                nt += 1;
                nodup_nt += 1;
                continue;
            }
            if part_bu != 0 && !pgo_low_trip && (b.blocks[h as usize].flags & BLOCK_EPI) == 0 {
                if self.counted(b, h, u) {
                    let k = self.unroll_factor(b, ptr, fmath, h, u, part_bu);
                    if k != 0 {
                        self.keep_refusal(b, h);
                        self.unroll(b, h, p, u, k);
                        self.exposed = true;
                        nt += 1;
                        continue;
                    }
                }
                if self.trap_chain(b, h, u) {
                    let k = self.unroll_chain_factor(b, h, u, part_bu);
                    if k != 0 {
                        self.keep_refusal(b, h);
                        self.unroll_chain(b, h, p, u, k);
                        self.exposed = true;
                        nt += 1;
                        continue;
                    }
                }
            }
            let ubu = if self.unswitches == 0 {
                bu.unswitch
            } else {
                bu.unswitch / 2
            };
            if !pgo_low_trip && self.unswitches < 2 && size <= ubu {
                let g = self.unswitch_branch(b, h, dpre, dpost);
                if g != VNONE && self.close(b, h, dpre, dpost) {
                    self.version(b, h, p, g);
                    self.unswitches += 1;
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
            }
        }
        if nt == 0 && bu.peel != 0 && self.peel_small_outer(
            b,
            ptr,
            inner,
            lparent,
            preh,
            iblk,
            pblk,
            lb_at,
            lbs,
            dpre,
            dpost,
            bu.peel,
        ) {
            return true;
        }
        if nt != 0 && nodup_nt == nt {
            self.no_dup = true;
        }
        return nt != 0;
    }

    fn peel_small_outer(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        iblk: []u32,
        pblk: []u32,
        lb_at: []u64,
        lbs: []u32,
        dpre: []u32,
        dpost: []u32,
        peel_bu: u32,
    ) bool {
        let nb = b.blocks.len();
        if !self.init_ot_has_inner(nb, lparent) {
            return false;
        }
        self.candidates(b, inner, lparent, preh, iblk, pblk, dpre, dpost, true);
        let pgo_have = b.counts.len() == nb && nb != 0 && b.counts[0] != 0;
        for c in 0..self.cand_buf.len() {
            let h = self.cand_buf[c];
            if !self.ot_has_inner[h as usize] || preh[h as usize] == NONE {
                continue;
            }
            if pgo_have && b.counts[h as usize] == 0 {
                continue;
            }
            let p = preh[h as usize];
            if term(b, p).op != O_JMP || b.edge_target(term(b, p).a) != h {
                continue;
            }
            let size = self.shape(b, lb_at, lbs, h);
            if size == 0 || size > peel_bu {
                continue;
            }
            let mut ok = true;
            for j in 0..self.lblocks.len() {
                let k = self.lblocks[j];
                if inner[k as usize] == k && k != h {
                    if self.ot_has_inner[k as usize] {
                        ok = false;
                        break;
                    }
                    // Skip outer peeling when an inner loop has multiple non-cold exits (e.g. a
                    // data-dependent early break): peeling both loops creates O(n^2) branch ladders
                    // and edge-split trampoline stubs.
                    let mut inner_exits: u32 = 0;
                    for m in 0..self.lblocks.len() {
                        let mk = self.lblocks[m];
                        if inner[mk as usize] != k {
                            continue;
                        }
                        b.succ_edges(term(b, mk), &mut self.edges);
                        for ei in 0..self.edges.len() {
                            let tg = b.edge_target(self.edges[ei]);
                            if inner[tg as usize] == k {
                                continue;
                            }
                            let tb = b.blocks[tg as usize];
                            let top = b.insts[(tb.start + tb.len - 1) as usize].op;
                            if (tb.flags & BLOCK_COLD) == 0 && top != O_PANIC && top != O_UNREACHABLE {
                                inner_exits += 1;
                            }
                        }
                    }
                    if inner_exits > 1 {
                        ok = false;
                        break;
                    }
                }
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    if blocks_unroll(b.insts[i as usize]) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok {
                continue;
            }
            let u = self.latch;
            let mut n = self.trip(b, ptr, h, p, u, h);
            let mut last: u32 = 1;
            if n == 0 && u != h {
                n = self.trip(b, ptr, h, p, u, u);
                last = 0;
            }
            if n < 2 || n - last > 8 || (n - last) * self.peel_cost(b) + last > peel_bu {
                continue;
            }
            let ctr = self.ctr;
            let mut inner_dep = false;
            for j in 0..self.lblocks.len() {
                let k = self.lblocks[j];
                let ik = inner[k as usize];
                if ik != NONE && lparent[ik as usize] == h {
                    let bk = b.blocks[k as usize];
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        if t.op == O_ICMP && (ctr_derived(b, t.a, ctr) || ctr_derived(b, t.b, ctr)) {
                            inner_dep = true;
                            break;
                        }
                    }
                } else {
                    b.succ_edges(term(b, k), &mut self.edges);
                    for ei in 0..self.edges.len() {
                        let e = self.edges[ei];
                        let tg = b.edge_target(e);
                        if tg != h && inner[tg as usize] == tg && lparent[tg as usize] == h {
                            for q in 0..b.edge_nargs(e) {
                                if ctr_derived(b, b.edge_arg(e, q), ctr) {
                                    inner_dep = true;
                                    break;
                                }
                            }
                        }
                        if inner_dep {
                            break;
                        }
                    }
                }
                if inner_dep {
                    break;
                }
            }
            if !inner_dep {
                continue;
            }
            if self.close(b, h, dpre, dpost) {
                self.peel(b, h, p, n);
                self.exposed = true;
                return true;
            }
        }
        return false;
    }

    /// Rotate qualifying header-tested loops into bottom-tested form guarded by a preheader check
    /// (up to `max` header instructions duplicated). Run after counted-loop transforms that inspect
    /// header tests.
    pub(package) fn rotate(
        self: &mut Self,
        b: &mut Body,
        max: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        let nb0 = b.blocks.len();
        self.candidates(b, inner, lparent, preh, iblk, pblk, dpre, dpost, true);
        fill(&mut self.ot_has_inner, nb0, false);
        for k in 0..nb0 {
            if lparent[k] != NONE {
                self.ot_has_inner[lparent[k] as usize] = true;
            }
        }
        let mut nt: u32 = 0;
        let mut seen: u32 = 0;
        for c in 0..self.cand_buf.len() {
            if c != 0 {
                let prev = self.cand_buf[c - 1];
                self.close_step(prev, nt != seen, b.blocks.len() as u32, lb_at, lbs, preh, false);
                seen = nt;
                self.xcur = b.blocks.len() as u32;
            }
            let h = self.cand_buf[c];
            let backs = self.rotate_shape(b, lb_at, lbs, dpre, dpost, h);
            if backs == 0 {
                continue;
            }
            let p = preh[h as usize];
            let pgo_have = b.counts.len() == b.blocks.len() && b.counts.len() != 0 && b.counts[0] != 0;
            let mut rot_max = max;
            if pgo_have {
                let ph = b.counts[h as usize];
                if ph == 0 {
                    continue;
                }
                if p != NONE {
                    let pp = b.counts[p as usize];
                    let trip = ph / pp.max(1u64);
                    if pp != 0 && trip <= 1 {
                        continue;
                    }
                    if ph >= 64 && trip >= 4 {
                        rot_max = max + max / 2;
                    }
                }
            }
            let outer_or_multi = self.ot_has_inner[h as usize] || backs > 1;
            if outer_or_multi && rot_max > 8 {
                rot_max = 8;
            }
            let (body, single) = self.rotatable(b, h, rot_max, outer_or_multi);
            if body != NONE && self.close(b, h, dpre, dpost) {
                self.rotate_loop(b, h, body, single);
                nt += 1;
            }
        }
        return nt != 0;
    }

    pub(module) fn candidates(
        self: &mut Self,
        b: &Body,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
        all_loops: bool,
    ) {
        let nb = b.blocks.len();
        self.proxy.truncate(0);
        for k in 0..nb {
            self.proxy.push(k as u32);
        }
        self.owner.truncate(0);
        self.owner.extend_from_slice(iblk);
        self.powner.truncate(0);
        self.powner.extend_from_slice(pblk);
        let mut cand = replace(&mut self.cand_buf, Vector::<u32>::new());
        cand.truncate(0);
        if all_loops {
            fill(&mut self.xord, nb, NONE);
            for h in 1..nb {
                if inner[h] == h as u32 && h < dpre.len() && (dpre[h] != 0 || dpost[h] != 0) && dpre[h] as usize < nb {
                    self.xord[dpre[h] as usize] = h as u32;
                }
            }
            for n in 0..nb {
                if self.xord[n] != NONE {
                    cand.push(self.xord[n]);
                }
            }
        } else {
            fill(&mut self.inl, nb, false);
            for k in 0..nb {
                if lparent[k] != NONE {
                    self.inl[lparent[k] as usize] = true;
                }
            }
            for h in 0..nb {
                if inner[h] == h as u32 && !self.inl[h] && preh[h] != NONE {
                    cand.push(h as u32);
                }
            }
        }
        self.close_index(b, inner, lparent, &cand, dpre, dpost, all_loops);
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        self.cand_buf = cand;
    }

    fn close_index(
        self: &mut Self,
        b: &Body,
        inner: []u32,
        lparent: []u32,
        cand: []u32,
        dpre: []u32,
        dpost: []u32,
        all_loops: bool,
    ) {
        let nb = b.blocks.len();
        self.xnb = nb as u32;
        self.xdone.truncate(0);
        self.xb.truncate(0);
        fill(&mut self.xof, nb, NONE);
        self.xchain.truncate(0);
        self.xloose.truncate(0);
        self.xseen.truncate(0);
        self.xcur = nb as u32;
        fill(&mut self.xs_at, nb + 1, 0);
        self.xs.truncate(0);
        fill(&mut self.ps_at, nb + 1, 0);
        self.ps.truncate(0);
        if cand.len() == 0 {
            return;
        }
        fill(&mut self.inl, nb, false);
        for c in 0..cand.len() {
            self.inl[cand[c] as usize] = true;
        }
        fill(&mut self.tgt_of, nb, NONE);
        fill(&mut self.tused, nb, false);
        self.tblk.truncate(0);
        self.bmask.truncate(0);
        fill(&mut self.xdom, nb, false);
        fill(&mut self.xord, nb, NONE);
        for k in 0..nb {
            if k < dpre.len() && (k == 0 || dpre[k] != 0 || dpost[k] != 0) {
                self.xord[dpre[k] as usize] = k as u32;
            } else {
                self.xdom[k] = true;
            }
        }
        for n in 0..nb {
            let x = self.xord[n];
            if x == NONE {
                continue;
            }
            while self.xs.len() != 0 && dpost[x as usize] > dpost[self.xs[self.xs.len() - 1] as usize] {
                let _ = self.xs.pop();
            }
            if self.inl[x as usize] {
                self.xs.push(x);
            }
            self.xdom[x as usize] = self.xs.len() != 0;
        }
        self.xs.truncate(0);
        self.ci_pairs.truncate(0);
        self.ci_preds.truncate(0);
        for k in 0..nb {
            let bk = b.blocks[k];
            let start = ast::pick(self.xdom[k], bk.start, bk.start + bk.len);
            for i in start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if v == VNONE {
                        continue;
                    }
                    let o = if (v & VPARAM) != 0 {
                        self.powner[(v & ~VPARAM) as usize]
                    } else {
                        self.owner[(v & ~VFLAG) as usize]
                    };
                    let mut l = inner[o as usize];
                    while l != NONE {
                        if self.inl[l as usize] {
                            let mut in_l = inner[k] == l;
                            if !in_l && all_loops {
                                let mut m = inner[k];
                                while m != NONE && m != l {
                                    m = lparent[m as usize];
                                }
                                in_l = m == l;
                            }
                            if in_l || self.tgt_of[l as usize] == k as u32 {
                                break;
                            }
                            self.tgt_of[l as usize] = k as u32;
                            self.xs_at[l as usize + 1] += 1;
                            self.ci_pairs.push((l, k as u32));
                        }
                        if !all_loops {
                            break;
                        }
                        l = lparent[l as usize];
                    }
                }
            }
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                let s = b.edge_target(self.edges[e]) as usize;
                if !self.tused[s] {
                    self.tused[s] = true;
                    self.ps_at[s + 1] += 1;
                    self.ci_preds.push((s as u32, k as u32));
                }
            }
            for e in 0..self.edges.len() {
                self.tused[b.edge_target(self.edges[e]) as usize] = false;
            }
        }
        for k in 0..nb {
            self.xs_at[k + 1] += self.xs_at[k];
            self.ps_at[k + 1] += self.ps_at[k];
        }
        self.ps.resize_default(self.ci_preds.len());
        fill(&mut self.tgt_of, nb, 0);
        for q in 0..self.ci_preds.len() {
            let (s, k) = self.ci_preds[q];
            self.ps[(self.ps_at[s as usize] + self.tgt_of[s as usize]) as usize] = k;
            self.tgt_of[s as usize] += 1;
        }
        self.xs.resize_default(self.ci_pairs.len());
        fill(&mut self.tgt_of, nb, 0);
        for q in 0..self.ci_pairs.len() {
            let (l, k) = self.ci_pairs[q];
            self.xs[(self.xs_at[l as usize] + self.tgt_of[l as usize]) as usize] = k;
            self.tgt_of[l as usize] += 1;
        }
        fill(&mut self.tgt_of, nb, NONE);
        fill(&mut self.tused, nb, false);
    }

    pub(module) fn close_step(
        self: &mut Self,
        h: u32,
        changed: bool,
        nb: u32,
        lb_at: []u64,
        lbs: []u32,
        preh: []u32,
        touch_preh: bool,
    ) {
        if !changed && nb == self.xcur {
            return;
        }
        let x = h as usize;
        let b0 = self.xb.len() as u32;
        let e = self.xdone.len() as u32;
        let mut parent = NONE;
        if changed {
            let r = lb_at[x];
            if !touch_preh {
                parent = self.xof[x];
            }
            for q in (r >> 32) as u32..r as u32 {
                self.xb.push(lbs[q as usize]);
            }
            if touch_preh && preh[x] != NONE {
                self.xb.push(preh[x]);
            }
            for j in b0..self.xb.len() as u32 {
                self.xof[self.xb[j as usize] as usize] = e;
            }
        } else {
            self.xloose.push(e);
        }
        self.xdone.push((h, b0, self.xb.len() as u32, self.xcur, nb));
        self.xchain.push(parent);
        self.xseen.push(0);
    }

    pub(module) fn close_scan(self: &mut Self, h: u32, nb: usize, dpre: []u32, dpost: []u32) bool {
        if h >= self.xnb || h as usize >= dpre.len() {
            return false;
        }
        self.xscan.truncate(0);
        self.xstamp += 1;
        let (hpre, hpost) = (dpre[h as usize], dpost[h as usize]);
        let mut enc = self.xof[h as usize];
        while enc != NONE && self.xseen[enc as usize] != self.xstamp {
            self.xseen[enc as usize] = self.xstamp;
            self.close_took(enc);
            enc = self.xchain[enc as usize];
        }
        let r1 = self.xs_at[h as usize + 1];
        for q in self.xs_at[h as usize]..r1 {
            let k = self.xs[q as usize];
            self.xscan.push(k);
            let mut e = self.xof[k as usize];
            while e != NONE && self.xseen[e as usize] != self.xstamp {
                self.xseen[e as usize] = self.xstamp;
                if self.close_under(e, hpre, hpost, dpre, dpost) {
                    self.close_took(e);
                }
                e = self.xchain[e as usize];
            }
        }
        for q in 0..self.xloose.len() {
            let e = self.xloose[q];
            if self.close_under(e, hpre, hpost, dpre, dpost) {
                self.close_took(e);
            }
        }
        for k in self.xcur..nb as u32 {
            self.xscan.push(k);
        }
        self.xscan.sort();
        return true;
    }

    const fn close_under(self: &Self, e: u32, hpre: u32, hpost: u32, dpre: []u32, dpost: []u32) bool {
        let x = self.xdone[e as usize].0 as usize;
        return x >= dpre.len() || x != 0 && dpre[x] == 0 && dpost[x] == 0 || hpre <= dpre[x] && dpost[x] <= hpost;
    }

    pub(module) fn close_took(self: &mut Self, e: u32) {
        let (_, b0, b1, n0, n1) = self.xdone[e as usize];
        for j in b0..b1 {
            self.xscan.push(self.xb[j as usize]);
        }
        for k in n0..n1 {
            self.xscan.push(k);
        }
    }

    // Fuses two back-to-back counted single-body loops with identical trip counts when the first
    // loop writes a non-escaping buffer read solely by the second loop, forwarding stored values
    // directly in SSA and eliminating intermediate memory traffic.
    // Soundness: verifies alias disjointness via `cl`, pure/non-volatile bodies, and no side exits.
    fn fuse_adjacent(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        dpre: []u32,
        cl: Classes,
    ) bool {
        if self.cand_buf.len() < 2 || b.slots.len() == 0 && self.alloc_fresh_mask == 0 {
            return false;
        }
        let nb = b.blocks.len();
        let mut pred_ready = false;
        for c1 in 0..self.cand_buf.len() {
            let h1 = self.cand_buf[c1];
            let p1 = preh[h1 as usize];
            if p1 == NONE {
                continue;
            }
            let r1 = lb_at[h1 as usize];
            let r1_lo = (r1 >> 32) as u32;
            if r1 as u32 - r1_lo != 2 {
                continue;
            }
            let hb1 = b.blocks[h1 as usize];
            if hb1.param_len != 1 {
                continue;
            }
            let tp1 = term(b, p1);
            if tp1.op != O_JMP || b.edge_target(tp1.a) != h1 {
                continue;
            }
            let u1_peek = ast::pick(lbs[r1_lo as usize] == h1, lbs[(r1_lo + 1) as usize], lbs[r1_lo as usize]);
            let u1b_peek = b.blocks[u1_peek as usize];
            if u1b_peek.param_len != 0 || u1b_peek.len < 2 || u1b_peek.len > 64 {
                continue;
            }
            let mut has_store = false;
            for i in u1b_peek.start..u1b_peek.start + u1b_peek.len - 1 {
                if b.insts[i as usize].op == O_STORE {
                    has_store = true;
                    break;
                }
            }
            if !has_store {
                continue;
            }
            let size1 = self.shape(b, lb_at, lbs, h1);
            if size1 == 0 || self.lblocks.len() != 2 {
                continue;
            }
            let u1 = ast::pick(self.lblocks[0] == h1, self.lblocks[1], self.lblocks[0]);
            if !self.counted(b, h1, u1) || self.vrev || self.vexit {
                continue;
            }
            let iv1 = self.viv;
            let n1 = self.vn;
            let sg1 = self.vsigned;
            let ne1 = self.vne;
            let qt1 = b.params[(iv1 & ~VPARAM) as usize];
            let init1 = b.edge_arg(tp1.a, 0);
            let tu1 = term(b, u1);
            if tu1.op != O_JMP || b.edge_target(tu1.a) != h1 || !fuse_step_one(b, b.edge_arg(tu1.a, 0), iv1) {
                continue;
            }
            let th1 = term(b, h1);
            let out1_edge = ast::pick(b.edge_target(th1.b) == u1, th1.c, th1.b);
            if b.edge_nargs(out1_edge) != 0 {
                continue;
            }
            if !pred_ready {
                fill(&mut self.fuse_pred, nb, 0u32);
                for k in 0..nb {
                    b.succ_edges(term(b, k as u32), &mut self.edges);
                    for e in 0..self.edges.len() {
                        let tg = b.edge_target(self.edges[e]) as usize;
                        if tg < nb {
                            self.fuse_pred[tg] += 1;
                        }
                    }
                }
                pred_ready = true;
            }
            let exit1 = b.edge_target(out1_edge);
            let mut cur = exit1;
            let mut p2 = NONE;
            let mut h2 = NONE;
            for _ in 0..5 {
                if cur as usize >= nb || self.fuse_pred[cur as usize] != 1 {
                    break;
                }
                let cb = b.blocks[cur as usize];
                if cb.param_len != 0 {
                    break;
                }
                let mut pure_ok = true;
                for i in cb.start..cb.start + cb.len - 1 {
                    if !cf_pure(b, b.insts[i as usize]) {
                        pure_ok = false;
                        break;
                    }
                }
                if !pure_ok {
                    break;
                }
                let tc = term(b, cur);
                if tc.op != O_JMP {
                    break;
                }
                let nxt = b.edge_target(tc.a);
                if nxt != h1 && nxt as usize < nb && inner[nxt as usize] == nxt && preh[nxt as usize] == cur && lparent[nxt as usize] == lparent[h1 as usize] {
                    let mut is_cand = false;
                    for c2 in 0..self.cand_buf.len() {
                        if self.cand_buf[c2] == nxt {
                            is_cand = true;
                            break;
                        }
                    }
                    if is_cand {
                        p2 = cur;
                        h2 = nxt;
                    }
                    break;
                }
                if b.edge_nargs(tc.a) != 0 {
                    break;
                }
                cur = nxt;
            }
            if h2 == NONE || p2 == NONE {
                continue;
            }
            let u1b = b.blocks[u1 as usize];
            if u1b.param_len != 0 || u1b.len < 2 || u1b.len > 64 {
                continue;
            }
            let mut st_idx = NONE;
            let mut u1_loads = StaticVector::<u32, 16>::new();
            let mut u1_ok = true;
            for i in u1b.start..u1b.start + u1b.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_STORE {
                    if st_idx != NONE || (t.aux & MEM_VOLATILE) != 0 {
                        u1_ok = false;
                        break;
                    }
                    st_idx = i;
                } else if t.op == O_LOAD {
                    if (t.aux & MEM_VOLATILE) != 0 || u1_loads.len() >= 16 {
                        u1_ok = false;
                        break;
                    }
                    u1_loads.push(i);
                } else if !cf_pure(b, t) {
                    u1_ok = false;
                    break;
                }
            }
            if !u1_ok || st_idx == NONE {
                continue;
            }
            let st = b.insts[st_idx as usize];
            let elem_ty = b.type_of(st.b);
            if !(is_int(elem_ty) && elem_ty != T_I128 || is_float(elem_ty)) {
                continue;
            }
            let st_addr = st.a;
            if st_addr == VNONE || (st_addr & (VPARAM | VFLAG)) != 0 || st_addr < u1b.start || st_addr >= u1b.start + u1b.len - 1 {
                continue;
            }
            let sa = b.insts[st_addr as usize];
            if sa.op != O_PTRADD || scale_of(sa) != type_bytes(elem_ty, ptr) {
                continue;
            }
            let buf = sa.a;
            if buf == VNONE || (buf & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            if buf >= u1b.start && buf < u1b.start + u1b.len || buf >= hb1.start && buf < hb1.start + hb1.len {
                continue;
            }
            let buf_inst = b.insts[buf as usize];
            let is_slot = buf_inst.op == O_SLOTADDR;
            let slot_id = ast::pick(is_slot, buf_inst.a, NONE);
            if !is_slot {
                if buf_inst.op != O_CALL || buf_inst.ty != T_PTR || buf_inst.a >= 64 || (self.alloc_fresh_mask >> buf_inst.a as u64 & 1) == 0 {
                    continue;
                }
            }
            let idx1 = sa.b;
            if idx1 != iv1 {
                if idx1 == VNONE || (idx1 & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let ix1 = b.insts[idx1 as usize];
                if ix1.op != O_ZEXT && ix1.op != O_SEXT || ix1.a != iv1 {
                    continue;
                }
            }
            let scale1 = scale_of(sa);
            let st_off = (sa.c as i32) as i64 + (st.c as i32) as i64;
            let r2 = lb_at[h2 as usize];
            let n_l2 = r2 as u32 - (r2 >> 32) as u32;
            if n_l2 < 2 || n_l2 > 8 {
                continue;
            }
            let mut l2_blks = StaticVector::<u32, 8>::new();
            for q in (r2 >> 32) as u32..r2 as u32 {
                l2_blks.push(lbs[q as usize]);
            }
            if !self.header_counts(b, h2) {
                continue;
            }
            let hb2 = b.blocks[h2 as usize];
            let th2 = term(b, h2);
            let in2_b = fuse_in_slice(&l2_blks, b.edge_target(th2.b));
            let in2_c = fuse_in_slice(&l2_blks, b.edge_target(th2.c));
            if in2_b == in2_c {
                continue;
            }
            let in2_edge = ast::pick(in2_b, th2.b, th2.c);
            if b.edge_nargs(in2_edge) != 0 {
                continue;
            }
            let e2 = b.edge_target(in2_edge);
            if e2 == h2 || b.blocks[e2 as usize].param_len != 0 {
                continue;
            }
            let ci2 = b.insts[th2.a as usize];
            let pa2 = (ci2.a & VPARAM) != 0 && (ci2.a & ~VPARAM) >= hb2.param_start && (ci2.a & ~VPARAM) < hb2.param_start + hb2.param_len as u32;
            let ne2 = in2_b && ci2.aux == C_NE || !in2_b && ci2.aux == C_EQ;
            let (iv2, n2, cond2) = loop_lt_cmp(ci2, in2_b, ne2, pa2);
            if iv2 == VNONE || (iv2 & VPARAM) == 0 || (iv2 & ~VPARAM) < hb2.param_start || (iv2 & ~VPARAM) >= hb2.param_start + hb2.param_len as u32 {
                continue;
            }
            let sg2 = cond2 == C_SLT;
            let qt2 = b.params[(iv2 & ~VPARAM) as usize];
            if qt2 != qt1 || sg2 != sg1 || ne2 != ne1 || !fuse_same_val(b, n1, n2) {
                continue;
            }
            let iv2_pos = (iv2 & ~VPARAM) - hb2.param_start;
            let tp2 = term(b, p2);
            let init2 = b.edge_arg(tp2.a, iv2_pos);
            if !fuse_same_val(b, init1, init2) {
                continue;
            }
            let mut l2_ok = true;
            let mut l2_back = 0u32;
            let mut l2_stores = StaticVector::<u32, 16>::new();
            let mut l2_unknown_write = false;
            for j in 0..l2_blks.len() {
                let k = l2_blks[j];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len - 1 {
                    let t = b.insts[i as usize];
                    if t.op == O_STORE {
                        if (t.aux & MEM_VOLATILE) != 0 || l2_stores.len() >= 16 {
                            l2_unknown_write = true;
                        } else {
                            l2_stores.push(i);
                        }
                    } else if t.op == O_CALL || t.op == O_CALLIND || t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_ASM || t.op == O_ARMW || t.op == O_ACAS || t.op == O_FENCE {
                        l2_unknown_write = true;
                    }
                }
                if k == h2 {
                    continue;
                }
                let tk = term(b, k);
                if tk.op != O_JMP && tk.op != O_BR && tk.op != O_SWITCH {
                    l2_ok = false;
                    break;
                }
                b.succ_edges(tk, &mut self.edges);
                for e in 0..self.edges.len() {
                    let ed = self.edges[e];
                    let tg = b.edge_target(ed);
                    if !fuse_in_slice(&l2_blks, tg) {
                        l2_ok = false;
                        break;
                    }
                    if tg == h2 {
                        l2_back += 1;
                        if !fuse_step_one(b, b.edge_arg(ed, iv2_pos), iv2) {
                            l2_ok = false;
                            break;
                        }
                    }
                }
                if !l2_ok {
                    break;
                }
            }
            if !l2_ok || l2_back == 0 {
                continue;
            }
            if u1_loads.len() > 0 && l2_unknown_write {
                continue;
            }
            if u1_loads.len() > 0 && l2_stores.len() > 0 {
                if cl.acc.len() == 0 {
                    continue;
                }
                fill(&mut self.inl, nb, false);
                self.inl_at.truncate(0);
                self.inl[h1 as usize] = true;
                self.inl_at.push(h1);
                self.inl[u1 as usize] = true;
                self.inl_at.push(u1);
                for j in 0..l2_blks.len() {
                    let k = l2_blks[j];
                    self.inl[k as usize] = true;
                    self.inl_at.push(k);
                }
                let mut alias_ok = true;
                for s in 0..l2_stores.len() {
                    for l in 0..u1_loads.len() {
                        if !self.apart(cl, l2_stores[s], u1_loads[l]) {
                            alias_ok = false;
                            break;
                        }
                    }
                    if !alias_ok {
                        break;
                    }
                }
                for z in 0..self.inl_at.len() {
                    self.inl[self.inl_at[z] as usize] = false;
                }
                self.inl_at.truncate(0);
                if !alias_ok {
                    continue;
                }
            }
            let e2b = b.blocks[e2 as usize];
            if e2b.len < 2 {
                continue;
            }
            let mut ld_addrs = StaticVector::<u32, 8>::new();
            let mut ld_insts = StaticVector::<u32, 8>::new();
            let mut first_ld = NONE;
            let mut e2_ok = true;
            for i in e2b.start..e2b.start + e2b.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD && fuse_is_buf(b, t.a, buf, is_slot, slot_id) {
                    if scale_of(t) != scale1 || !fuse_idx_match(b, idx1, iv1, t.b, iv2) || ld_addrs.len() >= 8 {
                        e2_ok = false;
                        break;
                    }
                    ld_addrs.push(i);
                } else if t.op == O_LOAD && fuse_in_slice(&ld_addrs, t.a) {
                    let pa = b.insts[t.a as usize];
                    let off = (pa.c as i32) as i64 + (t.c as i32) as i64;
                    if (t.aux & MEM_VOLATILE) != 0 || t.ty != elem_ty || off != st_off || ld_insts.len() >= 8 {
                        e2_ok = false;
                        break;
                    }
                    if first_ld == NONE {
                        first_ld = i;
                    }
                    ld_insts.push(i);
                }
            }
            if !e2_ok || first_ld == NONE || ld_addrs.len() == 0 {
                continue;
            }
            let mut excl_ok = true;
            for k in 0..nb {
                let bk = b.blocks[k];
                let ku = k as u32;
                let in_l1 = ku == h1 || ku == u1;
                let in_l2 = fuse_in_slice(&l2_blks, ku);
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    self.outside_uses(b, t);
                    for u in 0..self.uses.len() {
                        let v = self.uses[u];
                        if !in_l1 {
                            if v == iv1 {
                                excl_ok = false;
                                break;
                            }
                            if (v & VPARAM) == 0 && v != VNONE {
                                let id = v & ~VFLAG;
                                if id >= hb1.start && id < hb1.start + hb1.len || id >= u1b.start && id < u1b.start + u1b.len {
                                    excl_ok = false;
                                    break;
                                }
                            }
                        }
                        if v == st_addr && i != st_idx {
                            excl_ok = false;
                            break;
                        }
                        if fuse_in_slice(&ld_addrs, v) && !fuse_in_slice(&ld_insts, i) {
                            excl_ok = false;
                            break;
                        }
                        if fuse_is_buf(b, v, buf, is_slot, slot_id) {
                            let ok_st = i == st_addr;
                            let ok_ld = fuse_in_slice(&ld_addrs, i);
                            let ok_ms = t.op == O_MEMSET && t.a == v && (t.aux & MEM_VOLATILE) == 0 && !in_l1 && !in_l2 && k < dpre.len() && dpre[k] != 0 && dpre[k] < dpre[h1 as usize];
                            let ok_free = !is_slot && t.op == O_CALL && t.aux >= 1 && b.pool[t.c as usize] == v && t.a < 64 && (self.alloc_free_mask >> t.a as u64 & 1) != 0 && !in_l1 && !in_l2;
                            let ok_null = !is_slot && t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (is_const(
                                b,
                                t.a,
                            ) && raw_const(b, t.a) == 0 || is_const(b, t.b) && raw_const(b, t.b) == 0);
                            if !ok_st && !ok_ld && !ok_ms && !ok_free && !ok_null {
                                excl_ok = false;
                                break;
                            }
                        }
                    }
                    if !excl_ok {
                        break;
                    }
                }
                if !excl_ok {
                    break;
                }
            }
            if !excl_ok {
                continue;
            }
            let e2_new = b.blocks.len() as u32;
            let new_start = b.insts.len() as u32;
            let mut u1_map = Vector::<Value>::new();
            fill(&mut u1_map, u1b.len as usize, VNONE);
            let mut e2_map = Vector::<Value>::new();
            fill(&mut e2_map, e2b.len as usize, VNONE);
            let mut fused_val = VNONE;
            for i in e2b.start..e2b.start + e2b.len {
                if i == first_ld {
                    for j in u1b.start..u1b.start + u1b.len - 1 {
                        if j == st_idx || j == st_addr {
                            continue;
                        }
                        let mut nj = fuse_rw_inst(b, b.insts[j as usize], u1b.start, u1b.len - 1, &u1_map, iv1, iv2);
                        if nj.op == O_LOAD {
                            nj = unguarded(nj);
                        }
                        u1_map[(j - u1b.start) as usize] = b.push_at(nj, j);
                    }
                    fused_val = fuse_map_val(st.b, u1b.start, u1b.len - 1, &u1_map, iv1, iv2);
                }
                if fuse_in_slice(&ld_addrs, i) {
                    e2_map[(i - e2b.start) as usize] = VNONE;
                    continue;
                }
                if fuse_in_slice(&ld_insts, i) {
                    e2_map[(i - e2b.start) as usize] = fused_val;
                    continue;
                }
                let ni = fuse_rw_inst(b, b.insts[i as usize], e2b.start, e2b.len, &e2_map, VNONE, VNONE);
                e2_map[(i - e2b.start) as usize] = b.push_at(ni, i);
            }
            b.blocks.push(
                Block {
                    start: new_start,
                    len: b.insts.len() as u32 - new_start,
                    param_start: e2b.param_start,
                    param_len: e2b.param_len,
                    flags: e2b.flags,
                },
            );
            push_count(b, e2);
            let noargs: []Value = [];
            let new_in2 = b.edge(e2_new, noargs);
            let h2_ti = hb2.start + hb2.len - 1;
            if in2_b {
                b.insts[h2_ti as usize].b = new_in2;
            } else {
                b.insts[h2_ti as usize].c = new_in2;
            }
            for j in 0..l2_blks.len() {
                let k = l2_blks[j];
                if k == h2 || k == e2 {
                    continue;
                }
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let ni = fuse_rw_inst(b, b.insts[i as usize], e2b.start, e2b.len, &e2_map, VNONE, VNONE);
                    b.insts[i as usize] = ni;
                }
            }
            let p1b = b.blocks[p1 as usize];
            let p1_ti = p1b.start + p1b.len - 1;
            let skip_edge = b.edge(exit1, noargs);
            b.insts[p1_ti as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: skip_edge, b: VNONE, c: VNONE };
            fill(&mut self.inl, nb, false);
            self.inl_at.truncate(0);
            self.lblocks.truncate(0);
            return true;
        }
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        return false;
    }

    fn collapse_outer(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
    ) bool {
        let nb = b.blocks.len();
        if !self.init_ot_has_inner(nb, lparent) {
            return false;
        }
        for h in 0..nb {
            if inner[h] == h as u32 && self.ot_has_inner[h] && preh[h] != NONE {
                if self.single_trip_outer(b, ptr, h as u32, preh[h], inner, lb_at, lbs) {
                    return true;
                }
            }
        }
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        return false;
    }

    // Collapses an outer loop proved to execute at most one trip by symbolically evaluating constant
    // header parameters down to the inner loop header and verifying the outer back-edge exits on iteration 1.
    // Rewires outer header/latch branches into straight-line entry/exit CFG without duplicating the inner loop.
    fn single_trip_outer(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        inner: []u32,
        lb_at: []u64,
        lbs: []u32,
    ) bool {
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let nb = b.blocks.len();
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        let r = lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let k = lbs[q as usize];
            self.inl[k as usize] = true;
            self.inl_at.push(k);
            self.lblocks.push(k);
        }
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE {
            return false;
        }
        let hb = b.blocks[h as usize];
        if th.a < hb.start || th.a >= hb.start + hb.len - 1 {
            return false;
        }
        let ci = b.insts[th.a as usize];
        if ci.op != O_ICMP {
            return false;
        }
        let in_b = self.inl[b.edge_target(th.b) as usize];
        let in_c = self.inl[b.edge_target(th.c) as usize];
        if in_b == in_c {
            return false;
        }
        let in_edge = ast::pick(in_b, th.b, th.c);
        let out_edge = ast::pick(in_b, th.c, th.b);
        let (hp, h_kv, h_cmp) = if is_const(b, ci.b) {
            (ci.a, ci.b, ci.aux)
        } else if is_const(b, ci.a) {
            (ci.b, ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        if (hp & VPARAM) == 0 || (hp & ~VPARAM) < hb.param_start || (hp & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        let hp_idx = (hp & ~VPARAM) - hb.param_start;
        let h_ty = b.params[(hp & ~VPARAM) as usize];
        if !is_int(h_ty) || h_ty == T_I128 {
            return false;
        }
        let h_k = raw_const(b, h_kv) & mask_of(type_bits(h_ty, ptr));
        let h_exits = ast::pick(in_b, opposite(h_cmp), h_cmp);
        let mut env_k = StaticVector::<Value, 96>::new();
        let mut env_v = StaticVector::<u64, 96>::new();
        let mut any_const = false;
        for q in 0..hb.param_len as u32 {
            let arg = b.edge_arg(tp.a, q);
            if is_const(b, arg) {
                let pty = b.params[(hb.param_start + q) as usize];
                if is_int(pty) && pty != T_I128 && env_k.len() < 96 {
                    env_k.push(VPARAM | hb.param_start + q);
                    env_v.push(raw_const(b, arg) & mask_of(type_bits(pty, ptr)));
                    any_const = true;
                }
            }
        }
        if !any_const {
            return false;
        }
        let mut chain_blks = StaticVector::<u32, 16>::new();
        let mut chain_edges = StaticVector::<u32, 16>::new();
        let mut chain_is_br = StaticVector::<bool, 16>::new();
        let mut cur = h;
        let mut ih = NONE;
        for _ in 0..16 {
            let bk = b.blocks[cur as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                let (ok, val) = eval_inst_env(b, ptr, t, &env_k, &env_v);
                if ok && env_k.len() < 96 {
                    env_k.push(i);
                    env_v.push(val);
                }
            }
            let tk = term(b, cur);
            let mut next_edge = NONE;
            let mut is_br = false;
            if tk.op == O_JMP {
                next_edge = tk.a;
            } else if tk.op == O_BR {
                let (cok, cv) = lookup_env(b, ptr, tk.a, &env_k, &env_v);
                if !cok {
                    return false;
                }
                next_edge = ast::pick(cv != 0, tk.b, tk.c);
                is_br = true;
                if cur == h && next_edge != in_edge {
                    return false;
                }
            } else {
                return false;
            }
            chain_blks.push(cur);
            chain_edges.push(next_edge);
            chain_is_br.push(is_br);
            let nxt = b.edge_target(next_edge);
            if !self.inl[nxt as usize] || nxt == h || chain_blks.contains(&nxt) {
                return false;
            }
            if inner[nxt as usize] == nxt && nxt != h {
                ih = nxt;
                break;
            }
            let nbk = b.blocks[nxt as usize];
            let na = b.edge_nargs(next_edge);
            for q in 0..na {
                let (aok, av) = lookup_env(b, ptr, b.edge_arg(next_edge, q), &env_k, &env_v);
                if aok && env_k.len() < 96 {
                    let pty = b.params[(nbk.param_start + q) as usize];
                    if is_int(pty) && pty != T_I128 {
                        env_k.push(VPARAM | nbk.param_start + q);
                        env_v.push(av & mask_of(type_bits(pty, ptr)));
                    }
                }
            }
            cur = nxt;
        }
        if ih == NONE {
            return false;
        }
        fill(&mut self.ot_reach, nb, false);
        fill(&mut self.ot_pred_cnt, nb, 0);
        fill(&mut self.ot_pred_of, nb, NONE);
        self.ot_q.truncate(0);
        self.ot_reach[ih as usize] = true;
        self.ot_q.push(ih);
        let mut back_src = StaticVector::<u32, 8>::new();
        let mut back_edge = StaticVector::<u32, 8>::new();
        let mut qi: usize = 0;
        while qi < self.ot_q.len() && qi < nb {
            let u = self.ot_q[qi];
            qi += 1;
            let tu = term(b, u);
            b.succ_edges(tu, &mut self.edges);
            for e in 0..self.edges.len() {
                let ed = self.edges[e];
                let s = b.edge_target(ed);
                if s == h {
                    if tu.op != O_JMP && tu.op != O_BR || back_src.len() == 8 {
                        return false;
                    }
                    back_src.push(u);
                    back_edge.push(ed);
                } else if self.inl[s as usize] {
                    if chain_blks.contains(&s) {
                        return false;
                    }
                    self.ot_pred_cnt[s as usize] += 1;
                    self.ot_pred_of[s as usize] = u;
                    if !self.ot_reach[s as usize] {
                        self.ot_reach[s as usize] = true;
                        self.ot_q.push(s);
                    }
                }
            }
        }
        self.ot_pred_cnt[ih as usize] += 1;
        for j in 0..back_src.len() {
            let src = back_src[j];
            let ed = back_edge[j];
            let arg_hp = b.edge_arg(ed, hp_idx);
            let (cok, cv) = lookup_env(b, ptr, arg_hp, &env_k, &env_v);
            let mut proven = cok && le::icmp(h_exits, h_ty, ptr, cv, h_k);
            let tsrc = term(b, src);
            if !proven && tsrc.op == O_BR && tsrc.b != tsrc.c {
                let want_true = tsrc.b == ed;
                if branch_implies_exit(b, ptr, tsrc.a, want_true, arg_hp, h_exits, h_k, h_ty, &env_k, &env_v) {
                    proven = true;
                }
            }
            if !proven {
                let mut cur_b = src;
                for _ in 0..4 {
                    if self.ot_pred_cnt[cur_b as usize] != 1 {
                        break;
                    }
                    let pr = self.ot_pred_of[cur_b as usize];
                    if pr == NONE {
                        break;
                    }
                    let tpr = term(b, pr);
                    if tpr.op == O_BR && b.edge_target(tpr.b) != b.edge_target(tpr.c) {
                        let want_true = b.edge_target(tpr.b) == cur_b;
                        if branch_implies_exit(b, ptr, tpr.a, want_true, arg_hp, h_exits, h_k, h_ty, &env_k, &env_v) {
                            proven = true;
                            break;
                        }
                    }
                    if tpr.op != O_JMP {
                        break;
                    }
                    cur_b = pr;
                }
            }
            if !proven {
                return false;
            }
        }
        let eb = b.edge_target(out_edge);
        let ebk = b.blocks[eb as usize];
        let mut exit_tgt = eb;
        let mut exit_tmpl = out_edge;
        let mut skip_blk = NONE;
        if ebk.param_len == 0 && ebk.len == 1 && term(b, eb).op == O_JMP && b.edge_nargs(out_edge) == 0 && !self.inl[b.edge_target(
            term(b, eb).a,
        ) as usize] {
            exit_tgt = b.edge_target(term(b, eb).a);
            exit_tmpl = term(b, eb).a;
            skip_blk = eb;
        }
        let ena = b.edge_nargs(exit_tmpl);
        for q_i in 0..ena {
            let a = b.edge_arg(exit_tmpl, q_i);
            let is_hp = (a & VPARAM) != 0 && (a & ~VPARAM) >= hb.param_start && (a & ~VPARAM) < hb.param_start + hb.param_len as u32;
            if !is_hp && self.defined_in(a) {
                return false;
            }
        }
        for k in 0..nb {
            if skip_blk != NONE && k as u32 != h {
                b.succ_edges(term(b, k as u32), &mut self.edges);
                for e in 0..self.edges.len() {
                    if b.edge_target(self.edges[e]) == skip_blk {
                        return false;
                    }
                }
            }
            if self.inl[k] || k as u32 == skip_blk {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
                for u_i in 0..self.uses.len() {
                    let v = self.uses[u_i];
                    if (v & VPARAM) != 0 {
                        let po = v & ~VPARAM;
                        if po >= hb.param_start && po < hb.param_start + hb.param_len as u32 {
                            return false;
                        }
                    } else if v != VNONE && (v & ~VFLAG) >= hb.start && (v & ~VFLAG) < hb.start + hb.len {
                        return false;
                    }
                }
            }
        }
        for j in 0..chain_blks.len() {
            if chain_is_br[j] {
                let bk = b.blocks[chain_blks[j] as usize];
                b.insts[(bk.start + bk.len - 1) as usize] = Inst {
                    op: O_JMP,
                    ty: T_NONE,
                    aux: 0,
                    a: chain_edges[j],
                    b: VNONE,
                    c: VNONE,
                };
            }
        }
        for j in 0..back_src.len() {
            let src = back_src[j];
            let ed = back_edge[j];
            self.args.truncate(0);
            for q_i in 0..ena {
                let a = b.edge_arg(exit_tmpl, q_i);
                if (a & VPARAM) != 0 && (a & ~VPARAM) >= hb.param_start && (a & ~VPARAM) < hb.param_start + hb.param_len as u32 {
                    self.args.push(b.edge_arg(ed, (a & ~VPARAM) - hb.param_start));
                } else {
                    self.args.push(a);
                }
            }
            let ne = b.edge(exit_tgt, &self.args);
            let sbk = b.blocks[src as usize];
            let ti = (sbk.start + sbk.len - 1) as usize;
            if b.insts[ti].op == O_JMP {
                b.insts[ti].a = ne;
            } else if b.insts[ti].op == O_BR {
                if b.insts[ti].b == ed {
                    b.insts[ti].b = ne;
                }
                if b.insts[ti].c == ed {
                    b.insts[ti].c = ne;
                }
            }
        }
        return true;
    }

    // Eliminates redundant bit-clearing (`x &= x - 1`) or monotonic countdown/stepped induction loops
    // whose trip count is statically bounded and whose side-effecting/exit state can be folded or peeled.
    // Soundness: checks that the exiting branch dominates every back-edge and no overflow wraps past the bound.
    fn elide_countdown(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, inner: []u32, dpre: []u32, dpost: []u32) bool {
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let mut back_src = StaticVector::<u32, 8>::new();
        let mut back_edge = StaticVector::<u32, 8>::new();
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    if back_src.len() == 8 {
                        return false;
                    }
                    back_src.push(k);
                    back_edge.push(self.edges[e]);
                }
            }
        }
        if back_src.len() == 0 {
            return false;
        }
        let hb = b.blocks[h as usize];
        let mut best_m = NONE;
        let mut best_eb = NONE;
        for qi in 0..hb.param_len as u32 {
            let iv = VPARAM | hb.param_start + qi;
            let ty = b.params[(hb.param_start + qi) as usize];
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let wbits = type_bits(ty, ptr);
            let wmask = mask_of(wbits);
            let mut is_bitclr = true;
            let mut bc_next_same = VNONE;
            for bi in 0..back_edge.len() {
                let nv = b.edge_arg(back_edge[bi], qi);
                if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
                    is_bitclr = false;
                    break;
                }
                let si = b.insts[nv as usize];
                if si.op != O_AND {
                    is_bitclr = false;
                    break;
                }
                let other = if si.a == iv {
                    si.b
                } else if si.b == iv {
                    si.a
                } else {
                    VNONE
                };
                if other == VNONE || (other & (VPARAM | VFLAG)) != 0 {
                    is_bitclr = false;
                    break;
                }
                let oi = b.insts[other as usize];
                let is_dec = (oi.op == O_SUB || oi.op == O_SUBO) && oi.a == iv && is_const(b, oi.b) && (raw_const(
                    b,
                    oi.b,
                ) & wmask) == 1 || (oi.op == O_ADD || oi.op == O_ADDO) && (oi.a == iv && is_const(b, oi.b) && (raw_const(
                    b,
                    oi.b,
                ) & wmask) == wmask || oi.b == iv && is_const(b, oi.a) && (raw_const(b, oi.a) & wmask) == wmask);
                if !is_dec {
                    is_bitclr = false;
                    break;
                }
                if bi == 0 {
                    bc_next_same = nv;
                } else if nv != bc_next_same {
                    bc_next_same = VNONE;
                }
            }
            if is_bitclr {
                for j in 0..self.lblocks.len() {
                    let eb = self.lblocks[j];
                    if inner[eb as usize] != h {
                        continue;
                    }
                    let (epre, epost) = (dpre[eb as usize], dpost[eb as usize]);
                    let mut doms_all = true;
                    for bi in 0..back_src.len() {
                        let s = back_src[bi] as usize;
                        if !(epre <= dpre[s] && dpost[s] <= epost) {
                            doms_all = false;
                            break;
                        }
                    }
                    if !doms_all {
                        continue;
                    }
                    let te = term(b, eb);
                    if te.op != O_BR || (te.a & (VPARAM | VFLAG)) != 0 || te.a == VNONE {
                        continue;
                    }
                    let out_taken = !self.inl[b.edge_target(te.b) as usize];
                    let out_other = !self.inl[b.edge_target(te.c) as usize];
                    if out_taken == out_other {
                        continue;
                    }
                    let ci = b.insts[te.a as usize];
                    if ci.op != O_ICMP {
                        continue;
                    }
                    let (x, kv, swap) = if is_const(b, ci.b) {
                        (ci.a, ci.b, false)
                    } else if is_const(b, ci.a) {
                        (ci.b, ci.a, true)
                    } else {
                        continue;
                    };
                    if x != iv && (x != bc_next_same || bc_next_same == VNONE) {
                        continue;
                    }
                    let cmp_op = ast::pick(swap, mirror(ci.aux), ci.aux);
                    let kv_val = raw_const(b, kv) & wmask;
                    if kv_val == 0 && (cmp_op == C_EQ && out_taken || cmp_op == C_NE && !out_taken) {
                        if best_m == NONE || wbits < best_m {
                            best_m = wbits;
                            best_eb = eb;
                        }
                    }
                }
                continue;
            }
            let init = b.edge_arg(tp.a, qi);
            if !is_const(b, init) {
                continue;
            }
            let mut iv_op: u8 = 0;
            let mut iv_step: u64 = 0;
            let mut iv_next_same = VNONE;
            let mut ok_iv = true;
            for bi in 0..back_edge.len() {
                let nv = b.edge_arg(back_edge[bi], qi);
                if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
                    ok_iv = false;
                    break;
                }
                let si = b.insts[nv as usize];
                let (sop, sv) = if step_op(si.op) && si.a == iv && is_const(b, si.b) {
                    (base_op(si.op), si.b)
                } else if (si.op == O_ADD || si.op == O_ADDO) && si.b == iv && is_const(b, si.a) {
                    (O_ADD, si.a)
                } else {
                    ok_iv = false;
                    break;
                };
                let sc = raw_const(b, sv) & mask_of(type_bits(ty, ptr));
                if bi == 0 {
                    iv_op = sop;
                    iv_step = sc;
                    iv_next_same = nv;
                } else if sop != iv_op || sc != iv_step {
                    ok_iv = false;
                    break;
                } else if nv != iv_next_same {
                    iv_next_same = VNONE;
                }
            }
            if !ok_iv {
                continue;
            }
            let v0 = raw_const(b, init) & mask_of(type_bits(ty, ptr));
            for j in 0..self.lblocks.len() {
                let eb = self.lblocks[j];
                if inner[eb as usize] != h {
                    continue;
                }
                let (epre, epost) = (dpre[eb as usize], dpost[eb as usize]);
                let mut doms_all = true;
                for bi in 0..back_src.len() {
                    let s = back_src[bi] as usize;
                    if !(epre <= dpre[s] && dpost[s] <= epost) {
                        doms_all = false;
                        break;
                    }
                }
                if !doms_all {
                    continue;
                }
                let te = term(b, eb);
                if te.op != O_BR || (te.a & (VPARAM | VFLAG)) != 0 || te.a == VNONE {
                    continue;
                }
                let out_taken = !self.inl[b.edge_target(te.b) as usize];
                let out_other = !self.inl[b.edge_target(te.c) as usize];
                if out_taken == out_other {
                    continue;
                }
                let mut cmps = StaticVector::<Value, 2>::new();
                let cond_i = b.insts[te.a as usize];
                if cond_i.op == O_ICMP {
                    cmps.push(te.a);
                } else if !out_taken && cond_i.op == O_AND || out_taken && cond_i.op == O_OR {
                    if (cond_i.a & (VPARAM | VFLAG)) == 0 && cond_i.a != VNONE && b.insts[cond_i.a as usize].op == O_ICMP {
                        cmps.push(cond_i.a);
                    }
                    if (cond_i.b & (VPARAM | VFLAG)) == 0 && cond_i.b != VNONE && b.insts[cond_i.b as usize].op == O_ICMP {
                        cmps.push(cond_i.b);
                    }
                }
                for ci_idx in 0..cmps.len() {
                    let ci = b.insts[cmps[ci_idx] as usize];
                    let (x, kv, swap) = if is_const(b, ci.b) {
                        (ci.a, ci.b, false)
                    } else if is_const(b, ci.a) {
                        (ci.b, ci.a, true)
                    } else {
                        continue;
                    };
                    let mut post_step = false;
                    if x != iv {
                        if x != iv_next_same || iv_next_same == VNONE {
                            continue;
                        }
                        post_step = true;
                    }
                    let cmp_op = ast::pick(swap, mirror(ci.aux), ci.aux);
                    let kv_val = raw_const(b, kv) & mask_of(type_bits(ty, ptr));
                    let mut v = v0;
                    for k in 0..4096u32 {
                        let mut xv = v;
                        if post_step && le::int_fold(iv_op, ty, ptr, v, iv_step, &mut xv) != le::FOLD_OK {
                            break;
                        }
                        if le::icmp(cmp_op, ty, ptr, xv, kv_val) == out_taken {
                            let m_body = ast::pick(eb == h, k, k + 1);
                            if best_m == NONE || m_body < best_m {
                                best_m = m_body;
                                best_eb = eb;
                            }
                            break;
                        }
                        let mut nx: u64 = 0;
                        if le::int_fold(iv_op, ty, ptr, v, iv_step, &mut nx) != le::FOLD_OK {
                            break;
                        }
                        v = nx;
                    }
                }
            }
        }
        if best_m == NONE {
            return false;
        }
        let nb = b.blocks.len();
        for qi in 0..hb.param_len as u32 {
            let tk = VPARAM | hb.param_start + qi;
            let ty = b.params[(hb.param_start + qi) as usize];
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let init = b.edge_arg(tp.a, qi);
            if !is_const(b, init) {
                continue;
            }
            let bits = type_bits(ty, ptr);
            let mask = mask_of(bits);
            let c_init = raw_const(b, init) & mask;
            for j in 0..self.lblocks.len() {
                let br_blk = self.lblocks[j];
                if inner[br_blk as usize] != h {
                    continue;
                }
                let br_t = term(b, br_blk);
                if br_t.op != O_BR || br_t.b == br_t.c || (br_t.a & (VPARAM | VFLAG)) != 0 || br_t.a == VNONE {
                    continue;
                }
                let ci = b.insts[br_t.a as usize];
                if ci.op != O_ICMP {
                    continue;
                }
                let (tk_next, rel) = if is_const(b, ci.b) && (raw_const(b, ci.b) & mask) == 0 {
                    (ci.a, ci.aux)
                } else if is_const(b, ci.a) && (raw_const(b, ci.a) & mask) == 0 {
                    (ci.b, mirror(ci.aux))
                } else {
                    continue;
                };
                if (tk_next & (VPARAM | VFLAG)) != 0 || tk_next == VNONE || !self.defined_in(tk_next) || inner[self.owner[tk_next as usize] as usize] != h || b.type_of(
                    tk_next,
                ) != ty {
                    continue;
                }
                let st = b.insts[tk_next as usize];
                let step = if (st.op == O_SUB || st.op == O_SUBO) && st.a == tk && is_const(b, st.b) {
                    raw_const(b, st.b) & mask
                } else if (st.op == O_ADD || st.op == O_ADDO) && st.a == tk && is_const(b, st.b) {
                    0u64.wrapping_sub(raw_const(b, st.b)) & mask
                } else if (st.op == O_ADD || st.op == O_ADDO) && st.b == tk && is_const(b, st.a) {
                    0u64.wrapping_sub(raw_const(b, st.a)) & mask
                } else {
                    0u64
                };
                if step == 0 {
                    continue;
                }
                let (dead_edge, live_edge, kind) = if rel == C_EQ {
                    (br_t.b, br_t.c, 0u8)
                } else if rel == C_NE {
                    (br_t.c, br_t.b, 0u8)
                } else if rel == C_SLE {
                    (br_t.b, br_t.c, 1u8)
                } else if rel == C_SGT {
                    (br_t.c, br_t.b, 1u8)
                } else if rel == C_SLT {
                    (br_t.b, br_t.c, 2u8)
                } else if rel == C_SGE {
                    (br_t.c, br_t.b, 2u8)
                } else {
                    continue;
                };
                let n_max = ast::pick(best_eb == h && br_blk == h, best_m + 1, best_m);
                if !countdown_safe(c_init, step, bits, n_max, kind) {
                    continue;
                }
                fill(&mut self.ot_reach, nb, false);
                self.ot_q.truncate(0);
                self.ot_reach[h as usize] = true;
                self.ot_q.push(h);
                let mut q_i: usize = 0;
                while q_i < self.ot_q.len() && q_i < nb {
                    let u = self.ot_q[q_i];
                    q_i += 1;
                    b.succ_edges(term(b, u), &mut self.edges);
                    for e in 0..self.edges.len() {
                        let ed = self.edges[e];
                        if u == br_blk && ed == dead_edge {
                            continue;
                        }
                        let s = b.edge_target(ed);
                        if self.inl[s as usize] && s != h && !self.ot_reach[s as usize] {
                            self.ot_reach[s as usize] = true;
                            self.ot_q.push(s);
                        }
                    }
                }
                if !self.ot_reach[br_blk as usize] {
                    continue;
                }
                let mut ind_ok = true;
                for bi in 0..back_src.len() {
                    if !self.ot_reach[back_src[bi] as usize] {
                        continue;
                    }
                    let ba = b.edge_arg(back_edge[bi], qi);
                    if ba == tk_next {
                        continue;
                    }
                    if (ba & VPARAM) == 0 {
                        ind_ok = false;
                        break;
                    }
                    let jb = self.powner[(ba & ~VPARAM) as usize];
                    if jb == h || !self.inl[jb as usize] {
                        ind_ok = false;
                        break;
                    }
                    let jpi = (ba & ~VPARAM) - b.blocks[jb as usize].param_start;
                    for ri in 0..self.ot_q.len() {
                        let u = self.ot_q[ri];
                        b.succ_edges(term(b, u), &mut self.edges);
                        for e in 0..self.edges.len() {
                            let ed = self.edges[e];
                            if u == br_blk && ed == dead_edge {
                                continue;
                            }
                            if b.edge_target(ed) == jb {
                                let ea = b.edge_arg(ed, jpi);
                                if ea != tk_next && ea != ba {
                                    ind_ok = false;
                                    break;
                                }
                            }
                        }
                        if !ind_ok {
                            break;
                        }
                    }
                    if !ind_ok {
                        break;
                    }
                }
                if !ind_ok {
                    continue;
                }
                let bbk = b.blocks[br_blk as usize];
                b.insts[(bbk.start + bbk.len - 1) as usize] = Inst {
                    op: O_JMP,
                    ty: T_NONE,
                    aux: 0,
                    a: live_edge,
                    b: VNONE,
                    c: VNONE,
                };
                return true;
            }
        }
        return false;
    }

    // Deletes a pure side-effect-free loop whose computed values are unused outside the loop
    // (including dead exit-block parameters, which are replaced by typed zeros).
    // Soundness: requires either `PF_TOTAL` or a finite-termination proof on a latch-dominating exit branch.
    fn dead_loop(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, size: u32, dpre: []u32, dpost: []u32) bool {
        if size > 4 * CF_SIZE || term(b, p).op != O_JMP || b.edge_target(term(b, p).a) != h {
            return false;
        }
        let mut exit_b = NONE;
        let mut exit_edge = NONE;
        let mut dead_arg = Vector::<bool>::new();
        let mut any_dead_arg = false;
        let mut exit_brs = Vector::<u32>::new();
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let u = b.insts[i as usize];
                let sp_call = u.op == O_CALL && (self.preempt_sym != NONE && u.a == self.preempt_sym || self.cancel_sym != NONE && u.a == self.cancel_sym);
                if !dead_pure(b, u) && !sp_call {
                    return false;
                }
            }
            let t = term(b, k);
            if t.op != O_JMP && t.op != O_BR && t.op != O_SWITCH {
                return false;
            }
            let can_ed = self.cancel_exit_edge(b, h, t);
            let mut has_in = false;
            let mut has_out = false;
            b.succ_edges(t, &mut self.edges);
            for e in 0..self.edges.len() {
                let ed = self.edges[e];
                if ed == can_ed {
                    continue;
                }
                let x = b.edge_target(ed);
                if self.inl[x as usize] {
                    has_in = true;
                    continue;
                }
                has_out = true;
                if exit_b == NONE {
                    exit_b = x;
                    exit_edge = ed;
                    let na = b.edge_nargs(ed);
                    fill(&mut dead_arg, na as usize, false);
                    for q in 0..na {
                        if self.defined_in(b.edge_arg(ed, q)) {
                            dead_arg[q as usize] = true;
                            any_dead_arg = true;
                        }
                    }
                } else {
                    if x != exit_b || b.edge_nargs(ed) != b.edge_nargs(exit_edge) {
                        return false;
                    }
                    for q in 0..b.edge_nargs(ed) {
                        if !dead_arg[q as usize] && b.edge_arg(ed, q) != b.edge_arg(exit_edge, q) {
                            dead_arg[q as usize] = true;
                            any_dead_arg = true;
                        }
                    }
                }
            }
            if has_in && has_out && t.op == O_BR {
                let dom_latch = k == h || k == self.latch || k as usize < dpre.len() && self.latch as usize < dpre.len() && (k == 0 || dpre[k as usize] != 0) && dpre[k as usize] <= dpre[self.latch as usize] && dpost[self.latch as usize] <= dpost[k as usize];
                if dom_latch {
                    exit_brs.push(k);
                }
            }
        }
        if exit_b == NONE || exit_brs.len() == 0 {
            return false;
        }
        let ex_ps = b.blocks[exit_b as usize].param_start;
        if any_dead_arg {
            for q in 0..dead_arg.len() {
                if !dead_arg[q] {
                    continue;
                }
                let ty = b.params[ex_ps as usize + q];
                if !(is_int(ty) && ty != T_I128 || ty == T_PTR || ty == T_F32 || ty == T_F64) {
                    return false;
                }
            }
        }
        let mut finite = (b.pflags & PF_TOTAL) != 0;
        for q in 0..exit_brs.len() {
            let eb = exit_brs[q];
            if self.cf_test(b, ptr, h, p, eb) && !self.cf_guard || self.dead_finite_extra(b, ptr, h, p, eb) {
                finite = true;
                break;
            }
        }
        if !finite {
            return false;
        }
        let scanned = !any_dead_arg && self.close_scan(h, b.blocks.len(), dpre, dpost);
        let nscan = if scanned {
            self.xscan.len()
        } else {
            b.blocks.len()
        };
        let na_u32 = dead_arg.len() as u32;
        for j in 0..nscan {
            let k = if scanned {
                self.xscan[j] as usize
            } else {
                j
            };
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for u in 0..self.uses.len() {
                    let v = self.uses[u];
                    if self.defined_in(v) {
                        return false;
                    }
                    if any_dead_arg && (v & VPARAM) != 0 && (v & VFLAG) == 0 && v != VNONE {
                        let pid = v & ~VPARAM;
                        if pid >= ex_ps && pid < ex_ps + na_u32 && dead_arg[(pid - ex_ps) as usize] {
                            return false;
                        }
                    }
                }
            }
        }
        let pb = b.blocks[p as usize];
        let at = pb.start + pb.len - 1;
        let new_edge = if !any_dead_arg {
            exit_edge
        } else {
            let xb = b.blocks.len() as u32;
            let start = b.insts.len() as u32;
            self.args.truncate(0);
            for q in 0..dead_arg.len() {
                if !dead_arg[q] {
                    self.args.push(b.edge_arg(exit_edge, q as u32));
                } else {
                    let ty = b.params[ex_ps as usize + q];
                    let ci = if ty == T_F32 || ty == T_F64 {
                        Inst { op: O_FCONST, ty: ty, aux: 0, a: 0, b: 0, c: VNONE }
                    } else {
                        iconst_of(ty, 0)
                    };
                    self.args.push(b.push_at(ci, at));
                }
            }
            let to_exit = b.edge(exit_b, &self.args);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_exit, b: VNONE, c: VNONE }, at);
            b.blocks.push(
                Block {
                    start: start,
                    len: b.insts.len() as u32 - start,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            self.proxy.push(p);
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
            let noargs: []Value = [];
            b.edge(xb, noargs)
        };
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: new_edge, b: VNONE, c: VNONE };
        return true;
    }

    const fn is_cancel_val(self: &Self, b: &Body, h: u32, v: Value) bool {
        if self.cancel_sym == NONE || v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if (v & VPARAM) == 0 {
            let u = b.insts[v as usize];
            return u.op == O_CALL && u.a == self.cancel_sym;
        }
        let pid = v & ~VPARAM;
        let bk = self.powner[pid as usize];
        if bk == h || !self.inl[bk as usize] {
            return false;
        }
        let qi = pid - b.blocks[bk as usize].param_start;
        let mut saw_call = false;
        for j in 0..self.lblocks.len() {
            let s = self.lblocks[j];
            let ts = term(b, s);
            if ts.op == O_JMP {
                if b.edge_target(ts.a) == bk {
                    let a = b.edge_arg(ts.a, qi);
                    if is_const(b, a) && raw_const(b, a) == 0 {
                        continue;
                    }
                    if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_CALL && b.insts[a as usize].a == self.cancel_sym {
                        saw_call = true;
                        continue;
                    }
                    return false;
                }
            } else if ts.op == O_BR {
                for side in 0..2 {
                    let ed = ast::pick(side == 0, ts.b, ts.c);
                    if b.edge_target(ed) == bk {
                        let a = b.edge_arg(ed, qi);
                        if is_const(b, a) && raw_const(b, a) == 0 {
                            continue;
                        }
                        if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_CALL && b.insts[a as usize].a == self.cancel_sym {
                            saw_call = true;
                            continue;
                        }
                        return false;
                    }
                }
            } else if ts.op == O_SWITCH {
                return false;
            }
        }
        return saw_call;
    }

    const fn cancel_exit_edge(self: &Self, b: &Body, h: u32, t: Inst) u32 {
        if self.cancel_sym == NONE || t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return NONE;
        }
        let ci = b.insts[t.a as usize];
        if ci.op != O_ICMP || ci.aux != C_NE && ci.aux != C_EQ {
            return NONE;
        }
        let mut can_on_true = false;
        if is_const(b, ci.b) && self.is_cancel_val(b, h, ci.a) {
            let k = raw_const(b, ci.b);
            if k == 0 {
                can_on_true = ci.aux == C_NE;
            } else if k == 1 && ci.aux == C_EQ {
                can_on_true = true;
            } else {
                return NONE;
            }
        } else if is_const(b, ci.a) && self.is_cancel_val(b, h, ci.b) {
            let k = raw_const(b, ci.a);
            if k == 0 {
                can_on_true = ci.aux == C_NE;
            } else if k == 1 && ci.aux == C_EQ {
                can_on_true = true;
            } else {
                return NONE;
            }
        } else {
            return NONE;
        }
        let can_ed = ast::pick(can_on_true, t.b, t.c);
        let stay_ed = ast::pick(can_on_true, t.c, t.b);
        if !self.inl[b.edge_target(can_ed) as usize] && self.inl[b.edge_target(stay_ed) as usize] {
            return can_ed;
        }
        return NONE;
    }

    fn dead_finite_extra(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, eb: u32) bool {
        let hb = b.blocks[h as usize];
        let pe = term(b, p).a;
        b.succ_edges(term(b, self.latch), &mut self.edges);
        let mut be = NONE;
        for j in 0..self.edges.len() {
            if b.edge_target(self.edges[j]) == h {
                be = self.edges[j];
            }
        }
        if be == NONE {
            return false;
        }
        self.cf_h = h;
        self.cf_init.truncate(0);
        self.cf_next.truncate(0);
        for j in 0..hb.param_len as u32 {
            self.cf_init.push(b.edge_arg(pe, j));
            self.cf_next.push(b.edge_arg(be, j));
        }
        let t = term(b, eb);
        let stay_true = self.inl[b.edge_target(t.b) as usize];
        return self.dead_finite_cond(b, ptr, h, stay_true, t.a, 0);
    }

    fn dead_finite_cond(self: &Self, b: &Body, ptr: u32, h: u32, stay_true: bool, cond: Value, depth: u32) bool {
        if depth > 4 || (cond & (VPARAM | VFLAG)) != 0 || cond == VNONE || !self.defined_in(cond) {
            return false;
        }
        let ci = b.insts[cond as usize];
        if stay_true {
            if ci.op == O_AND {
                return self.dead_finite_cond(b, ptr, h, true, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    true,
                    ci.b,
                    depth + 1,
                );
            }
            if ci.op == O_SELECT && is_const(b, ci.c) && raw_const(b, ci.c) == 0 {
                return self.dead_finite_cond(b, ptr, h, true, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    true,
                    ci.b,
                    depth + 1,
                );
            }
        } else {
            if ci.op == O_OR {
                return self.dead_finite_cond(b, ptr, h, false, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    false,
                    ci.b,
                    depth + 1,
                );
            }
            if ci.op == O_SELECT && is_const(b, ci.b) && raw_const(b, ci.b) != 0 {
                return self.dead_finite_cond(b, ptr, h, false, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    false,
                    ci.c,
                    depth + 1,
                );
            }
        }
        if ci.op != O_ICMP {
            return false;
        }
        let hb = b.blocks[h as usize];
        let (x, bound, pred) = if self.defined_in(ci.a) && !self.defined_in(ci.b) {
            (ci.a, ci.b, ci.aux)
        } else if self.defined_in(ci.b) && !self.defined_in(ci.a) {
            (ci.b, ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        let stay = if stay_true {
            pred
        } else {
            opposite(pred)
        };
        let mut q = VNONE;
        if self.header_param(x) {
            q = x;
        } else {
            for j in 0..hb.param_len as u32 {
                if self.cf_next[j as usize] == x {
                    q = VPARAM | hb.param_start + j;
                    break;
                }
            }
        }
        if !self.header_param(q) {
            return false;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        let ty = b.params[(q & ~VPARAM) as usize];
        let nv = self.cf_next[qi as usize];
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE || !self.defined_in(nv) {
            return false;
        }
        let si = b.insts[nv as usize];
        if ty == T_PTR && si.op == O_PTRADD && si.a == q {
            if si.b != VNONE && !is_const(b, si.b) {
                return false;
            }
            let ix = if si.b == VNONE {
                0i64
            } else {
                raw_const(b, si.b) as i64 * scale_of(si) as i64
            };
            let disp = ix + (si.c as i32) as i64;
            let inb = (si.aux & PTR_INBOUNDS) != 0;
            return stay == C_ULT && disp > 0 && (disp == 1 || inb) || stay == C_UGT && disp < 0 && (disp == -1 || inb) || stay == C_NE && (disp == 1 || disp == -1);
        }
        if !is_int(ty) || ty == T_I128 {
            return false;
        }
        let w = type_bits(ty, ptr);
        if si.op == O_ADDO || si.op == O_SUBO || si.op == O_ADD || si.op == O_SUB {
            let mut step: u64 = 0;
            if (si.op == O_ADDO || si.op == O_ADD) && si.a == q && is_const(b, si.b) {
                step = raw_const(b, si.b);
            } else if (si.op == O_ADDO || si.op == O_ADD) && si.b == q && is_const(b, si.a) {
                step = raw_const(b, si.a);
            } else if (si.op == O_SUBO || si.op == O_SUB) && si.a == q && is_const(b, si.b) {
                step = 0u64.wrapping_sub(raw_const(b, si.b));
            } else {
                return false;
            }
            let s = sign_extend(step, w);
            return s == 1 && (stay == C_ULT || stay == C_SLT || stay == C_NE) || s == -1 && (stay == C_UGT || stay == C_SGT || stay == C_NE);
        }
        if is_const(b, bound) && raw_const(b, bound) == 0 && (stay == C_NE || stay == C_UGT) {
            if si.op == O_LSHR && si.a == q && is_const(b, si.b) {
                let k = raw_const(b, si.b) & mask_of(w);
                return k >= 1 && k < w as u64;
            }
            if si.op == O_UDIV && si.a == q && is_const(b, si.b) {
                let d = raw_const(b, si.b) & mask_of(w);
                return d >= 2;
            }
        }
        return false;
    }

    const fn epi_bounds(self: &Self, b: &Body, p: u32) (u32, u64) {
        let _ = self;
        let nb = b.blocks.len() as u32;
        let mut main_step: u32 = 0;
        let mut g_blk = NONE;
        for k in 0..nb {
            let t = term(b, k);
            if t.op == O_BR {
                let tb = b.edge_target(t.b) == p;
                let tc = b.edge_target(t.c) == p;
                if tb != tc {
                    let st = epi_branch_step(b, t.a, tb);
                    if st != 0 {
                        main_step = main_step.max(st);
                        g_blk = k;
                    }
                }
            }
        }
        let mut all_bounded = main_step != 0;
        for k in 0..nb {
            let t = term(b, k);
            if t.op == O_BR {
                let tb = b.edge_target(t.b) == p;
                let tc = b.edge_target(t.c) == p;
                if !tb && !tc {
                    continue;
                }
                if tb && tc {
                    all_bounded = false;
                    continue;
                }
                let st = epi_branch_step(b, t.a, tb);
                if st != 0 {
                    continue;
                }
                // Allow outer-chunk exit `br full, g, sp` whose other edge loops back to `g_blk`.
                let other = ast::pick(tb, b.edge_target(t.c), b.edge_target(t.b));
                if other == g_blk && g_blk != NONE {
                    continue;
                }
                all_bounded = false;
            } else if t.op == O_SWITCH {
                for s in 0..t.aux as u32 + 1 {
                    if b.edge_target(b.pool[(t.c + s) as usize]) == p {
                        all_bounded = false;
                    }
                }
            }
        }
        let rem_max = if all_bounded && main_step != 0 {
            (main_step - 1) as u64
        } else {
            u64::MAX
        };
        return main_step, rem_max;
    }

    fn mark_simd_tails(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        vec: u32,
        lb_at: []u64,
        lbs: []u32,
        preh: []u32,
        dpre: []u32,
        dpost: []u32,
    ) {
        let nb = b.blocks.len();
        fill(&mut self.rem_cap, nb, 0u32);
        let mut in_h1 = Vector::<bool>::new();
        in_h1.resize_default(nb);
        for h1 in 0..nb {
            let r1 = lb_at[h1];
            let lo1 = (r1 >> 32) as u32;
            let hi1 = r1 as u32;
            if hi1 <= lo1 {
                continue;
            }
            let mut has_vec = false;
            for q in lo1..hi1 {
                let bk = b.blocks[lbs[q as usize] as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if is_vec(t.ty) || t.op == O_STORE && is_vec(b.type_of(t.b)) {
                        has_vec = true;
                        break;
                    }
                }
                if has_vec {
                    break;
                }
            }
            if !has_vec {
                continue;
            }
            for q in lo1..hi1 {
                in_h1[lbs[q as usize] as usize] = true;
            }
            let mut iv_exit = VNONE;
            let mut bound = VNONE;
            let mut max_rem: u32 = 0;
            let mut out_blk = NONE;
            for q in lo1..hi1 {
                let k = lbs[q as usize];
                let t = term(b, k);
                if t.op != O_BR {
                    continue;
                }
                let tb = b.edge_target(t.b);
                let tc = b.edge_target(t.c);
                let in_b = in_h1[tb as usize];
                let in_c = in_h1[tc as usize];
                if in_b == in_c {
                    continue;
                }
                let cand_out = ast::pick(in_b, tc, tb);
                let to_out = term(b, cand_out);
                if to_out.op == O_PANIC || to_out.op == O_UNREACHABLE || (b.blocks[cand_out as usize].flags & BLOCK_COLD) != 0 {
                    continue;
                }
                let (iv, bd, rem) = simd_exit_rem(b, t.a, in_b);
                if rem != 0 && iv != VNONE {
                    let out_edge = ast::pick(in_b, t.c, t.b);
                    let mut mapped = iv;
                    for a_i in 0..b.edge_nargs(out_edge) {
                        if b.edge_arg(out_edge, a_i) == iv {
                            let p_val = VPARAM | b.blocks[cand_out as usize].param_start + a_i;
                            mapped = if same_simd_exit(b, p_val, cand_out, iv, bd, rem) {
                                p_val
                            } else {
                                VNONE
                            };
                            break;
                        }
                    }
                    if mapped != VNONE {
                        iv_exit = mapped;
                        bound = bd;
                        max_rem = rem;
                        out_blk = cand_out;
                        break;
                    }
                }
            }
            if max_rem != 0 && out_blk != NONE {
                // Follow up to 2 unconditional `jmp` hops (e.g. versioned fast/slow exit edges into a join block).
                for _ in 0..2 {
                    let to = term(b, out_blk);
                    if to.op != O_JMP {
                        break;
                    }
                    let nxt = b.edge_target(to.a);
                    if nxt == out_blk || in_h1[nxt as usize] || lb_at[nxt as usize] != 0 {
                        break;
                    }
                    let mut mapped = iv_exit;
                    for a_i in 0..b.edge_nargs(to.a) {
                        if b.edge_arg(to.a, a_i) == iv_exit {
                            mapped = VPARAM | b.blocks[nxt as usize].param_start + a_i;
                            break;
                        }
                    }
                    // Only step into a join block if every incoming edge to `nxt` has a bounded exit arg.
                    if mapped != iv_exit && !same_simd_exit(b, mapped, nxt, iv_exit, bound, max_rem) {
                        break;
                    }
                    out_blk = nxt;
                    iv_exit = mapped;
                }
            }
            if max_rem != 0 && out_blk != NONE && out_blk as usize < dpre.len() {
                let (opre, opost) = (dpre[out_blk as usize], dpost[out_blk as usize]);
                for c in 0..self.cand_buf.len() {
                    let h2 = self.cand_buf[c];
                    if h2 as usize == h1 || in_h1[h2 as usize] || h2 as usize >= dpre.len() {
                        continue;
                    }
                    if !(opre <= dpre[h2 as usize] && dpost[h2 as usize] <= opost) {
                        continue;
                    }
                    let p2 = preh[h2 as usize];
                    if p2 == NONE {
                        continue;
                    }
                    if !tail_matches_simd(b, h2, p2, lb_at[h2 as usize], lbs, out_blk, iv_exit, bound, max_rem) {
                        continue;
                    }
                    let prev = self.rem_cap[h2 as usize];
                    if prev == 0 || max_rem < prev {
                        self.rem_cap[h2 as usize] = max_rem;
                    }
                    let r2 = lb_at[h2 as usize];
                    let lo2 = (r2 >> 32) as u32;
                    let hi2 = r2 as u32;
                    let mut max_eb: u32 = 0;
                    for q2 in lo2..hi2 {
                        let bk2 = b.blocks[lbs[q2 as usize] as usize];
                        for i in bk2.start..bk2.start + bk2.len - 1 {
                            let ti = b.insts[i as usize];
                            if ti.op == O_LOAD {
                                let eb = type_bytes(ti.ty, ptr);
                                if eb <= 8 && eb > max_eb {
                                    max_eb = eb;
                                }
                            } else if ti.op == O_STORE {
                                let eb = type_bytes(b.type_of(ti.b), ptr);
                                if eb <= 8 && eb > max_eb {
                                    max_eb = eb;
                                }
                            }
                        }
                    }
                    if max_eb == 0 {
                        max_eb = 4;
                    }
                    if max_rem < (vec / max_eb).max(2) {
                        b.blocks.index_mut(h2 as usize).flags |= BLOCK_NOVEC;
                    }
                }
            }
            for q in lo1..hi1 {
                in_h1[lbs[q as usize] as usize] = false;
            }
        }
    }

    fn peel_cost(self: &mut Self, b: &Body) u32 {
        let mut cost = self.residual(b);
        let multi = self.lblocks.len() > 2;
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if !self.fixed[i as usize] && is_volatile_mem(b.insts[i as usize]) {
                    cost += 15;
                }
            }
            let term_i = b.insts[(bk.start + bk.len - 1) as usize];
            if term_i.op == O_BR && !self.decided(b, term_i.a) {
                if is_panic_target(b, b.edge_target(term_i.b)) || is_panic_target(b, b.edge_target(term_i.c)) {
                    cost += 6;
                } else if multi {
                    cost += 3;
                }
            } else if term_i.op == O_SWITCH && !self.decided(b, term_i.a) && multi {
                cost += 4;
            }
        }
        return cost;
    }
}

const fn is_panic_target(b: &Body, tg: u32) bool {
    let t = term(b, tg);
    if t.op == O_PANIC {
        return true;
    }
    if t.op == O_JMP {
        return term(b, b.edge_target(t.a)).op == O_PANIC;
    }
    return false;
}

const fn epi_branch_step(b: &Body, cond: Value, p_on_true: bool) u32 {
    if cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
        return 0;
    }
    let ci = b.insts[cond as usize];
    if ci.op != O_ICMP {
        return 0;
    }
    let bits = type_bits(b.type_of(ci.a), 8);
    let m = mask_of(bits);
    if ci.aux == C_NE && !p_on_true || ci.aux == C_EQ && p_on_true {
        let mut x = VNONE;
        if is_const(b, ci.b) && (raw_const(b, ci.b) & m) == 0 {
            x = ci.a;
        } else if is_const(b, ci.a) && (raw_const(b, ci.a) & m) == 0 {
            x = ci.b;
        }
        if x != VNONE && (x & (VPARAM | VFLAG)) == 0 {
            let ax = b.insts[x as usize];
            if ax.op == O_AND {
                let mut kv: u64 = 0;
                if is_const(b, ax.b) {
                    kv = raw_const(b, ax.b) & m;
                } else if is_const(b, ax.a) {
                    kv = raw_const(b, ax.a) & m;
                }
                if kv != 0 {
                    let st = 0u64.wrapping_sub(kv) & m;
                    if st >= 2 && st <= 256 && st.is_power_of_two() {
                        return st as u32;
                    }
                }
            }
        }
    }
    if ci.aux == C_UGE && !p_on_true || ci.aux == C_ULT && p_on_true {
        if is_const(b, ci.b) {
            let st = raw_const(b, ci.b) & m;
            if st >= 2 && st <= 256 {
                return st as u32;
            }
        }
    }
    if ci.aux == C_ULE && !p_on_true || ci.aux == C_UGT && p_on_true {
        if is_const(b, ci.a) {
            let st = raw_const(b, ci.a) & m;
            if st >= 2 && st <= 256 {
                return st as u32;
            }
        }
    }
    return 0;
}

const fn inv_icmp(cc: u16) u16 {
    if cc == C_EQ {
        return C_NE;
    }
    if cc == C_NE {
        return C_EQ;
    }
    if cc == C_SLT {
        return C_SGE;
    }
    if cc == C_SLE {
        return C_SGT;
    }
    if cc == C_SGT {
        return C_SLE;
    }
    if cc == C_SGE {
        return C_SLT;
    }
    if cc == C_ULT {
        return C_UGE;
    }
    if cc == C_ULE {
        return C_UGT;
    }
    if cc == C_UGT {
        return C_ULE;
    }
    if cc == C_UGE {
        return C_ULT;
    }
    return cc;
}

const fn unwrap_clamp_rem(b: &Body, v: Value, m: u64) (Value, u32) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return VNONE, 0;
    }
    let mut x = v;
    let t = b.insts[x as usize];
    if t.op == O_SELECT {
        if is_const(b, t.c) && (raw_const(b, t.c) & m) == 0 {
            x = t.b;
        } else if is_const(b, t.b) && (raw_const(b, t.b) & m) == 0 {
            x = t.c;
        } else {
            return VNONE, 0;
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return VNONE, 0;
        }
    }
    let ri = b.insts[x as usize];
    if ri.op == O_AND {
        let mut nv = VNONE;
        let mut kv: u64 = 0;
        if is_const(b, ri.b) {
            nv = ri.a;
            kv = raw_const(b, ri.b) & m;
        } else if is_const(b, ri.a) {
            nv = ri.b;
            kv = raw_const(b, ri.a) & m;
        }
        if nv != VNONE && kv != 0 {
            let w = 0u64.wrapping_sub(kv) & m;
            if w >= 2 && w <= 64 && w.is_power_of_two() {
                return nv, (w - 1) as u32;
            }
        }
    } else if ri.op == O_SUB && is_const(b, ri.b) {
        let k = raw_const(b, ri.b) & m;
        if k >= 1 && k <= 63 {
            return ri.a, k as u32;
        }
    }
    return VNONE, 0;
}

const fn simd_exit_rem(b: &Body, cond: Value, stay_on_true: bool) (Value, Value, u32) {
    if cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
        return VNONE, VNONE, 0;
    }
    let ci = b.insts[cond as usize];
    if ci.op != O_ICMP {
        return VNONE, VNONE, 0;
    }
    let stay = ast::pick(stay_on_true, ci.aux, inv_icmp(ci.aux));
    let bits = type_bits(b.type_of(ci.a), 8);
    let m = mask_of(bits);
    if stay == C_NE {
        let mut x = VNONE;
        if is_const(b, ci.b) && (raw_const(b, ci.b) & m) == 0 {
            x = ci.a;
        } else if is_const(b, ci.a) && (raw_const(b, ci.a) & m) == 0 {
            x = ci.b;
        }
        if x != VNONE {
            let (nv, rem) = unwrap_clamp_rem(b, x, m);
            if rem != 0 {
                return VNONE, nv, rem;
            }
        }
        return VNONE, VNONE, 0;
    }
    let (lhs, rhs, le) = if stay == C_ULE || stay == C_SLE {
        (ci.a, ci.b, true)
    } else if stay == C_UGE || stay == C_SGE {
        (ci.b, ci.a, true)
    } else if stay == C_ULT || stay == C_SLT {
        (ci.a, ci.b, false)
    } else if stay == C_UGT || stay == C_SGT {
        (ci.b, ci.a, false)
    } else {
        return VNONE, VNONE, 0;
    };
    if !le {
        let (nv, rem) = unwrap_clamp_rem(b, rhs, m);
        if rem != 0 {
            return lhs, nv, rem;
        }
    }
    if is_const(b, lhs) {
        let w = raw_const(b, lhs) & m;
        if le && w >= 2 && w <= 64 {
            return VNONE, rhs, (w - 1) as u32;
        }
        if !le && w >= 1 && w <= 63 {
            return VNONE, rhs, w as u32;
        }
    }
    if lhs != VNONE && (lhs & (VPARAM | VFLAG)) == 0 {
        let li = b.insts[lhs as usize];
        if li.op == O_ADD || li.op == O_ADDO {
            let mut iv = VNONE;
            let mut w: u64 = 0;
            if is_const(b, li.b) {
                iv = li.a;
                w = raw_const(b, li.b) & m;
            } else if is_const(b, li.a) {
                iv = li.b;
                w = raw_const(b, li.a) & m;
            }
            if iv != VNONE && w >= 2 && w <= 64 {
                return iv, rhs, ast::pick(le, (w - 1) as u32, w as u32);
            }
        }
    }
    // `sub(N, iv) >= W` (i.e. `W <= sub(N, iv)` after normalization above) -> `rem < W`.
    if rhs != VNONE && (rhs & (VPARAM | VFLAG)) == 0 && is_const(b, lhs) {
        let ri = b.insts[rhs as usize];
        if ri.op == O_SUB {
            let w = raw_const(b, lhs) & m;
            if le && w >= 2 && w <= 64 {
                return ri.b, ri.a, (w - 1) as u32;
            }
            if !le && w >= 1 && w <= 63 {
                return ri.b, ri.a, w as u32;
            }
        }
    }
    return VNONE, VNONE, 0;
}

const fn preheader_arg(b: &Body, p: u32, h: u32, idx: u32) Value {
    let tp = term(b, p);
    if tp.op == O_JMP && b.edge_target(tp.a) == h && idx < b.edge_nargs(tp.a) {
        return b.edge_arg(tp.a, idx);
    }
    if tp.op == O_BR {
        if b.edge_target(tp.b) == h && idx < b.edge_nargs(tp.b) {
            return b.edge_arg(tp.b, idx);
        }
        if b.edge_target(tp.c) == h && idx < b.edge_nargs(tp.c) {
            return b.edge_arg(tp.c, idx);
        }
    }
    return VNONE;
}

const fn exit_arg_bounded(b: &Body, k: u32, on_true: bool, a: Value, iv_exit: Value, bound: Value, max_rem: u32) bool {
    if a == iv_exit {
        return true;
    }
    let t = term(b, k);
    if t.op == O_BR {
        let (iv2, bd2, rem2) = simd_exit_rem(b, t.a, !on_true);
        if rem2 != 0 && rem2 <= max_rem && bd2 == bound {
            if iv2 == a {
                return true;
            }
            if is_const(b, a) && raw_const(b, a) == 0 && (iv2 == VNONE || is_const(b, iv2) && raw_const(b, iv2) == 0) {
                return true;
            }
        }
    }
    return false;
}

const fn jmp_pred_bounded(b: &Body, k: u32, a: Value, bound: Value, max_rem: u32) bool {
    let mut saw = false;
    let a_zero = is_const(b, a) && raw_const(b, a) == 0;
    for p in 0..b.blocks.len() as u32 {
        let tp = term(b, p);
        if tp.op == O_BR {
            if b.edge_target(tp.b) == k {
                let (iv2, bd2, rem2) = simd_exit_rem(b, tp.a, false);
                let ok_iv = iv2 == a || a_zero && (iv2 == VNONE || is_const(b, iv2) && raw_const(b, iv2) == 0);
                if !(rem2 != 0 && rem2 <= max_rem && ok_iv && bd2 == bound) {
                    return false;
                }
                saw = true;
            }
            if b.edge_target(tp.c) == k {
                let (iv2, bd2, rem2) = simd_exit_rem(b, tp.a, true);
                let ok_iv = iv2 == a || a_zero && (iv2 == VNONE || is_const(b, iv2) && raw_const(b, iv2) == 0);
                if !(rem2 != 0 && rem2 <= max_rem && ok_iv && bd2 == bound) {
                    return false;
                }
                saw = true;
            }
        } else if tp.op == O_JMP && b.edge_target(tp.a) == k {
            return false;
        }
    }
    return saw;
}

const fn same_simd_exit(b: &Body, v: Value, out_blk: u32, iv_exit: Value, bound: Value, max_rem: u32) bool {
    if v == iv_exit {
        return true;
    }
    let ob = b.blocks[out_blk as usize];
    let idx = param_in_block(ob, v);
    if idx == NONE {
        return false;
    }
    let mut saw_exit = false;
    for k in 0..b.blocks.len() as u32 {
        let t = term(b, k);
        if t.op == O_JMP && b.edge_target(t.a) == out_blk {
            let a = b.edge_arg(t.a, idx);
            if a == iv_exit {
                saw_exit = true;
            } else if jmp_pred_bounded(b, k, a, bound, max_rem) {
                // Bounded by skip guard or sibling SIMD loop exit.
            } else {
                return false;
            }
        } else if t.op == O_BR {
            if b.edge_target(t.b) == out_blk {
                let a = b.edge_arg(t.b, idx);
                if !exit_arg_bounded(b, k, true, a, iv_exit, bound, max_rem) {
                    return false;
                }
                saw_exit = saw_exit || a == iv_exit;
            }
            if b.edge_target(t.c) == out_blk {
                let a = b.edge_arg(t.c, idx);
                if !exit_arg_bounded(b, k, false, a, iv_exit, bound, max_rem) {
                    return false;
                }
                saw_exit = saw_exit || a == iv_exit;
            }
        }
    }
    return saw_exit;
}

const fn tail_matches_simd(
    b: &Body,
    h2: u32,
    p2: u32,
    r2: u64,
    lbs: []u32,
    out_blk: u32,
    iv_exit: Value,
    bound: Value,
    max_rem: u32,
) bool {
    let hb = b.blocks[h2 as usize];
    let lo = (r2 >> 32) as u32;
    let hi = r2 as u32;
    for q in lo..hi {
        let k = lbs[q as usize];
        let tk = term(b, k);
        if tk.op != O_BR || tk.a == VNONE || (tk.a & (VPARAM | VFLAG)) != 0 {
            continue;
        }
        let ci = b.insts[tk.a as usize];
        if ci.op != O_ICMP {
            continue;
        }
        let tb = b.edge_target(tk.b);
        let tc = b.edge_target(tk.c);
        let mut in_b = false;
        let mut in_c = false;
        for q2 in lo..hi {
            let x = lbs[q2 as usize];
            in_b = in_b || x == tb;
            in_c = in_c || x == tc;
        }
        if in_b == in_c {
            continue;
        }
        let stay = ast::pick(in_b, ci.aux, inv_icmp(ci.aux));
        let (lhs, rhs) = if stay == C_ULT || stay == C_SLT || stay == C_NE {
            (ci.a, ci.b)
        } else if stay == C_UGT || stay == C_SGT {
            (ci.b, ci.a)
        } else {
            continue;
        };
        let mut pv = lhs;
        if param_in_block(hb, pv) == NONE && pv != VNONE && (pv & (VPARAM | VFLAG)) == 0 {
            let li = b.insts[pv as usize];
            if (li.op == O_ADD || li.op == O_ADDO) && param_in_block(hb, li.a) != NONE && is_const(b, li.b) && raw_const(
                b,
                li.b,
            ) == 1 {
                pv = li.a;
            } else if li.op == O_PTRADD && param_in_block(hb, li.a) != NONE && li.b == VNONE && li.c != 0 {
                pv = li.a;
            }
        }
        let idx = param_in_block(hb, pv);
        if idx == NONE {
            continue;
        }
        let init2 = preheader_arg(b, p2, h2, idx);
        if init2 == VNONE {
            continue;
        }
        if rhs == bound && same_simd_exit(b, init2, out_blk, iv_exit, bound, max_rem) {
            return true;
        }
        // Pointer-IV tail: `init2 = ptradd(base, iv_exit * s)` and `rhs = ptradd(base, bound * s)`.
        if (init2 & (VPARAM | VFLAG)) == 0 && (rhs & (VPARAM | VFLAG)) == 0 && rhs != VNONE {
            let ia = b.insts[init2 as usize];
            let ra = b.insts[rhs as usize];
            if ia.op == O_PTRADD && ra.op == O_PTRADD && ia.a == ra.a && ia.c == ra.c && scale_of(ia) == scale_of(ra) && scale_of(
                ia,
            ) != 0 && ra.b == bound && same_simd_exit(b, ia.b, out_blk, iv_exit, bound, max_rem) {
                return true;
            }
        }
    }
    return false;
}

const fn ctr_derived(b: &Body, v: Value, ctr: Value) bool {
    if v == ctr {
        return true;
    }
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    return t.a == ctr || t.b == ctr;
}

const fn fuse_same_val(b: &Body, x: Value, y: Value) bool {
    if x == y {
        return true;
    }
    if is_const(b, x) && is_const(b, y) && b.type_of(x) == b.type_of(y) {
        return raw_const(b, x) == raw_const(b, y);
    }
    return false;
}

const fn fuse_step_one(b: &Body, next_v: Value, iv: Value) bool {
    if next_v == VNONE || (next_v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[next_v as usize];
    if t.op != O_ADD {
        return false;
    }
    return t.a == iv && is_const(b, t.b) && raw_const(b, t.b) == 1 || t.b == iv && is_const(b, t.a) && raw_const(b, t.a) == 1;
}

const fn fuse_idx_match(b: &Body, i1: Value, iv1: Value, i2: Value, iv2: Value) bool {
    if i1 == iv1 && i2 == iv2 {
        return true;
    }
    if i1 == VNONE || i2 == VNONE || ((i1 | i2) & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t1 = b.insts[i1 as usize];
    let t2 = b.insts[i2 as usize];
    return (t1.op == O_ZEXT || t1.op == O_SEXT) && t1.op == t2.op && t1.ty == t2.ty && t1.a == iv1 && t2.a == iv2;
}

const fn fuse_in_slice(xs: []u32, x: u32) bool {
    for i in 0..xs.len() {
        if xs[i] == x {
            return true;
        }
    }
    return false;
}

const fn fuse_is_buf(b: &Body, v: Value, buf: Value, is_slot: bool, slot_id: u32) bool {
    if v == buf {
        return true;
    }
    if !is_slot || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    return t.op == O_SLOTADDR && t.a == slot_id;
}

const fn fuse_map_val(v: Value, base: u32, len: u32, tbl: []Value, iv1: Value, iv2: Value) Value {
    if v == VNONE {
        return v;
    }
    if iv1 != VNONE && v == iv1 {
        return iv2;
    }
    if (v & VPARAM) == 0 {
        let fl = v & VFLAG;
        let id = v & ~VFLAG;
        if id >= base && id < base + len {
            let r = tbl[(id - base) as usize];
            if r != VNONE {
                return r | fl;
            }
        }
    }
    return v;
}

fn fuse_rw_edge(b: &mut Body, e: u32, base: u32, len: u32, tbl: []Value, iv1: Value, iv2: Value) u32 {
    let na = b.edge_nargs(e);
    let mut ch = false;
    for q in 0..na {
        let a = b.edge_arg(e, q);
        if fuse_map_val(a, base, len, tbl, iv1, iv2) != a {
            ch = true;
            break;
        }
    }
    if !ch {
        return e;
    }
    let mut args = Vector::<Value>::new();
    for q in 0..na {
        args.push(fuse_map_val(b.edge_arg(e, q), base, len, tbl, iv1, iv2));
    }
    return b.edge(b.edge_target(e), &args);
}

fn fuse_rw_inst(b: &mut Body, t0: Inst, base: u32, len: u32, tbl: []Value, iv1: Value, iv2: Value) Inst {
    let mut t = t0;
    let f = op_form(t.op);
    if lv::operand_a(f) {
        t.a = fuse_map_val(t.a, base, len, tbl, iv1, iv2);
    }
    if lv::operand_b(f) {
        t.b = fuse_map_val(t.b, base, len, tbl, iv1, iv2);
    }
    if lv::operand_c(f) {
        t.c = fuse_map_val(t.c, base, len, tbl, iv1, iv2);
    }
    if f == F_CALL || f == F_CALLIND {
        let mut ch = false;
        for q in 0..t.aux as u32 {
            let a = b.pool[(t.c + q) as usize];
            if fuse_map_val(a, base, len, tbl, iv1, iv2) != a {
                ch = true;
                break;
            }
        }
        if ch {
            let at = b.pool.len() as u32;
            for q in 0..t.aux as u32 {
                let a = fuse_map_val(b.pool[(t.c + q) as usize], base, len, tbl, iv1, iv2);
                b.pool.push(a);
            }
            t.c = at;
        }
    } else if f == F_VOP || f == F_ASM {
        let mut ch = false;
        for q in 0..t.b {
            let a = b.pool[(t.a + q) as usize];
            if fuse_map_val(a, base, len, tbl, iv1, iv2) != a {
                ch = true;
                break;
            }
        }
        if ch {
            let at = b.pool.len() as u32;
            for q in 0..t.b {
                let a = fuse_map_val(b.pool[(t.a + q) as usize], base, len, tbl, iv1, iv2);
                b.pool.push(a);
            }
            t.a = at;
        }
    } else if f == F_JMP {
        t.a = fuse_rw_edge(b, t.a, base, len, tbl, iv1, iv2);
    } else if f == F_BR {
        t.b = fuse_rw_edge(b, t.b, base, len, tbl, iv1, iv2);
        t.c = fuse_rw_edge(b, t.c, base, len, tbl, iv1, iv2);
    } else if f == F_SWITCH {
        let mut ch = false;
        for s in 0..t.aux as u32 + 1 {
            let old_e = b.pool[(t.c + s) as usize];
            if fuse_rw_edge(b, old_e, base, len, tbl, iv1, iv2) != old_e {
                ch = true;
                break;
            }
        }
        if ch {
            let at = b.pool.len() as u32;
            for _ in 0..t.aux as u32 + 1 {
                b.pool.push(0);
            }
            for s in 0..t.aux as u32 + 1 {
                let old_e = b.pool[(t.c + s) as usize];
                b.pool[(at + s) as usize] = fuse_rw_edge(b, old_e, base, len, tbl, iv1, iv2);
            }
            t.c = at;
        }
    }
    return t;
}
