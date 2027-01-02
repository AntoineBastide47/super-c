// LIR dominator-tree GVN walk, in-place results, zero-fills, and diamond if-conversion.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::ranges as *;
import lir::opt::joins_order as *;
import lir::opt::thread as *;
import lir::opt::visit as *;
import lir::opt::combines as *;
import lir::opt::heap_alloc as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::ir as ir;
import lir::verify as lv;
import ast::ast as ast;

extend Opt {
    pub(module) fn walk(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let body_ops = self.body_ops;
        let nb = b.blocks.len();
        self.his_ready = false;
        self.his_pre_end = 0;
        self.his_pre_slot.truncate(0);
        self.fresh(b);
        self.kept &= KB_CFG | KB_PREDS | KB_DOM | KB_NEST;
        self.wuse_ok = false;
        self.made.clear_keeping(KEEP_SLOTS);
        self.selected = false;
        self.has_select = (body_ops & OF_SELECT) != 0;
        self.refold = false;
        self.exits = false;
        self.unstored = false;
        for x in 0..self.textra.len() {
            let i = self.textra[x];
            self.extra.push(i);
            self.blk_of[i as usize] = 0;
            self.made.insert(hash(b.insts[i as usize]), i);
        }
        self.textra.truncate(0);
        for x in 0..self.trepl.len() {
            let r = self.trepl[x];
            self.repl[(r >> 32) as usize] = r as u32;
        }
        self.trepl.truncate(0);
        self.pure.clear_keeping(16384);
        self.mem.clear_keeping(16384);
        self.cond.clear_keeping(16384);
        self.rel.clear_keeping(16384);
        self.srel.clear_keeping(16384);
        self.ub.clear_keeping(16384);
        self.nsigned = 0;
        self.nkzero = 0;
        self.ub_tags = 0;
        self.ub_bloom = 0;
        self.lb_bloom = 0;
        self.sr_bloom = 0;
        self.kzero_bloom = 0;
        self.eqs.clear_keeping(16384);
        self.log.truncate(0);
        self.seed_entry_facts(pk, b);
        self.entry_loads.truncate(0);
        for q in 0..self.efload_dirty.len() {
            self.entry_fload[self.efload_dirty[q] as usize] = 0;
        }
        self.efload_dirty.truncate(0);
        self.fr_params = 0;
        self.frel_params = 0;
        if b.field_ranges.len() != 0 {
            for x in 0..b.field_ranges.len() / 3 {
                let pk_i = (b.field_ranges[3 * x] >> 40) as u32;
                self.fr_params |= if pk_i < 64 {
                    1u64 << pk_i as u64
                } else {
                    ~0u64
                };
            }
        }
        if b.field_rels.len() != 0 {
            for x in 0..b.field_rels.len() / 2 {
                let w0 = b.field_rels[2 * x];
                let w1 = b.field_rels[2 * x + 1];
                if (w0 & FREL_IS_FIELD) != 0 {
                    let k1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
                    let m1 = if k1 < 64 {
                        1u64 << k1 as u64
                    } else {
                        ~0u64
                    };
                    self.fr_params |= m1;
                    self.frel_params |= m1;
                }
                if (w1 & FREL_IS_FIELD) != 0 {
                    let k2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
                    let m2 = if k2 < 64 {
                        1u64 << k2 as u64
                    } else {
                        ~0u64
                    };
                    self.fr_params |= m2;
                    self.frel_params |= m2;
                }
            }
        }
        self.places.truncate(0);
        for q in 0..self.jdirty.len() {
            let idx = self.jdirty[q] as usize;
            self.jat[idx] = 0;
            self.jcnt[idx] = 0;
        }
        self.jdirty.truncate(0);
        self.jfacts.truncate(0);
        self.aggregs = if pk.arg_copy >= 16 {
            32
        } else {
            pk.arg_copy
        };
        self.aggp = self.agg_params(b);
        self.aggload = [NONE; 64];
        self.result_slots(pk, b);
        if unlikely(self.ub_end.len() < nb) {
            self.ub_end.resize_default(nb);
        }
        // Precompute per-block TBAA write bitmasks so dominator-tree descent knows which tags clobber.
        if nb > 1 {
            if (body_ops & OF_MEM_WRITE) == 0 {
                fill(&mut self.bwrites, nb, 0);
            } else {
                if unlikely(self.bwrites.len() < nb) {
                    self.bwrites.resize_default(nb);
                }
                for k in 0..nb {
                    if (self.blk_ops[k] & OF_MEM_WRITE) == 0 {
                        self.bwrites[k] = 0;
                        continue;
                    }
                    let bk = b.blocks[k];
                    let mut bw: u16 = 0;
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        if (op_flags(t.op) & OF_MEM_WRITE) != 0 && self.writes_inst(pk, b, t) && !self.private(t) {
                            let g = if (t.aux & MEM_VOLATILE) != 0 && (t.op == O_LOAD || t.op == O_STORE) {
                                0usize
                            } else {
                                write_tag(pk, b, t)
                            };
                            if g < TBAA_TAGS {
                                bw |= 1u16 << g as u16;
                            }
                        }
                    }
                    self.bwrites[k] = bw;
                }
            }
        } else if self.bwrites.len() != 0 {
            self.bwrites[0] = 0;
        }
        let fp_body = nb <= 128 && (body_ops & (OF_MEM_WRITE | OF_FP)) == (OF_MEM_WRITE | OF_FP);
        self.recent_cap = ast::pick(fp_body, RECENT_FP_MAX, RECENT_MAX);
        self.pend_cap = ast::pick(fp_body, PEND_FP_MAX, PEND_MAX);
        let mut states: u32 = 0;
        self.rewrote = false;
        self.wide_mask = 0;
        for q in 0..self.copy_dirty.len() {
            let idx = self.copy_dirty[q] as usize;
            self.copy_st[idx] = 0;
            self.copy_pst[idx] = 0;
        }
        self.copy_dirty.truncate(0);
        self.fed_key.truncate(0);
        self.fed_ty.truncate(0);
        self.fed_v.truncate(0);
        // Iterative dominator-tree DFS: even entries enter block `k`, odd entries unwind scoped logs.
        let mut changed = self.param_cycles(b);
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let x = self.stack.pop().unwrap();
            if (x & 1) != 0 {
                self.unwind((x >> 33) as usize);
                continue;
            }
            let k = (x >> 1 & 0xFFFFFFFF) as usize;
            let dep = (x >> 33) as usize;
            self.stack.push(self.log.len() as u64 << 33 | 1);
            self.recent.truncate(0);
            if k != 0 {
                let base_r = (dep - 1) * RECENT_MAX;
                if base_r + RECENT_MAX <= self.end_recent.len() {
                    let er = self.end_recent.as_slice();
                    for r in 0..RECENT_MAX {
                        let at = er[base_r + r];
                        if at == NONE {
                            break;
                        }
                        self.recent.push(at);
                    }
                }
            }
            self.pre_dom = NONE;
            self.pre_cold = NONE;
            self.pre_d_args.truncate(0);
            self.pre_c_args.truncate(0);
            self.pre_j_writes.truncate(0);
            if k != 0 && self.pred_at[k + 1] - self.pred_at[k] == 1 && self.preds[self.pred_at[k] as usize] == self.idom[k] {
                let d = (dep - 1) * TBAA_TAGS;
                if d + TBAA_TAGS <= self.end_state.len() {
                    let es = self.end_state.as_slice();
                    for g in 0..TBAA_TAGS {
                        self.tstate[g] = es[d + g];
                    }
                }
                if dep - 1 < self.end_pstate.len() {
                    self.pstate = self.end_pstate[dep - 1];
                }
                changed = self.forward_params(b, k as u32) || changed;
                let t = term(b, self.idom[k]);
                if t.op == O_BR && b.edge_target(t.b) != b.edge_target(t.c) && int_bits(b, t.a).is_none() {
                    let taken: u32 = ast::pick(b.edge_target(t.b) == k as u32, 1, 0);
                    self.enter(LOG_COND, t.a, taken);
                    self.cond_parts(pk, b, t.a, taken != 0, MIN_DEPTH);
                }
            } else if k != 0 {
                changed = self.same_args(b, k as u32) || changed;
                self.join_in(pk, b, k as u32);
                let w = self.between_writes(k as u32);
                let mut loop_pre = self.inner[k] == k as u32;
                if loop_pre {
                    let dom = self.idom[k];
                    for pe in self.pred_at[k]..self.pred_at[k + 1] {
                        let pr = self.preds[pe as usize];
                        if pr != dom && !self.in_loop(k as u32, pr) {
                            loop_pre = false;
                            break;
                        }
                    }
                }
                states += 1;
                self.pstate = if loop_pre && !self.pwrite[k] && dep - 1 < self.end_pstate.len() {
                    self.end_pstate[dep - 1]
                } else {
                    states
                };
                let d = (dep - 1) * TBAA_TAGS;
                if d + TBAA_TAGS <= self.end_state.len() {
                    let es = self.end_state.as_slice();
                    for g in 0..TBAA_TAGS {
                        let kept = w != WRITES_ALL && (w & 1) == 0 && (g == 0 && (w & ~(1u32 << TBAA_COUNT as u32)) == 0 || g != 0 && (w >> g as u32 & 1) == 0);
                        self.tstate[g] = if kept {
                            es[d + g]
                        } else {
                            states
                        };
                    }
                }
                if w != WRITES_ALL && w != 0 && self.inner[k] != k as u32 && self.recent.len() != 0 {
                    self.join_carry(pk, b, k as u32, d);
                } else if loop_pre && self.recent.len() != 0 {
                    self.loop_carry(pk, b, k as u32, d);
                }
                if (b.blocks[k].flags & BLOCK_RARE) == 0 && self.inner[k] != k as u32 && self.pred_at[k + 1] - self.pred_at[k] == 2 {
                    let dom = self.idom[k];
                    let p0 = self.preds[self.pred_at[k] as usize];
                    let p1 = self.preds[self.pred_at[k] as usize + 1];
                    let cold = if p0 == dom {
                        p1
                    } else if p1 == dom {
                        p0
                    } else {
                        NONE
                    };
                    if dom != NONE && cold != NONE && cold != dom && cold != k as u32 && b.blocks[dom as usize].len != 0 && b.blocks[cold as usize].len != 0 && (b.blocks[cold as usize].flags & BLOCK_RARE) != 0 && self.pred_at[cold as usize + 1] - self.pred_at[cold as usize] == 1 && self.preds[self.pred_at[cold as usize] as usize] == dom {
                        let td_i = b.blocks[dom as usize].start + b.blocks[dom as usize].len - 1;
                        let tc_i = b.blocks[cold as usize].start + b.blocks[cold as usize].len - 1;
                        let td = b.insts[td_i as usize];
                        let tc = b.insts[tc_i as usize];
                        let br_ok = td.op == O_BR && self.repl[td_i as usize] == VNONE && (b.edge_target(td.b) == k as u32 && b.edge_target(
                            td.c,
                        ) == cold || b.edge_target(td.c) == k as u32 && b.edge_target(td.b) == cold);
                        let jmp_ok = self.repl[tc_i as usize] == VNONE && (tc.op == O_JMP && b.edge_target(tc.a) == k as u32 || tc.op == O_BR && b.edge_target(
                            tc.b,
                        ) == k as u32 != (b.edge_target(tc.c) == k as u32));
                        if br_ok && jmp_ok {
                            let ed = ast::pick(b.edge_target(td.b) == k as u32, td.b, td.c);
                            let ec = if tc.op == O_JMP {
                                tc.a
                            } else {
                                ast::pick(b.edge_target(tc.b) == k as u32, tc.b, tc.c)
                            };
                            if b.blocks[k].param_len != 0 {
                                self.remember_diamond_params(pk, b, k as u32, cold, ed, ec, d);
                            }
                            let old_n = b.blocks[k].param_len as u32;
                            if old_n == 0 || old_n <= 4 && self.inner[k] != NONE && b.edge_nargs(ed) == old_n && b.edge_nargs(
                                ec,
                            ) == old_n {
                                self.pre_dom = dom;
                                self.pre_cold = cold;
                                self.pre_d = d;
                            }
                        }
                    }
                }
            } else {
                states += 1;
                self.tstate = [states; TBAA_TAGS];
                self.pstate = states;
            }
            let bk = b.blocks[k];
            if self.inner[k] != NONE {
                changed = self.index_ivs(b, k as u32) || changed;
            }
            if self.inner[k] == k as u32 {
                changed = self.same_params(b, k as u32) || changed;
                changed = self.offset_params(b, k as u32) || changed;
                changed = self.offset_test(pk, b, k as u32) || changed;
                self.param_bounds(pk, b, k as u32);
            }
            if k != 0 {
                changed = self.address_params(pk, b, k as u32) || changed;
            }
            self.pend.truncate(0);
            let mut called = false;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op <= O_SLOTADDR && (t.op != O_SYMADDR || !tls_addr(pk, b, t)) {
                    if !self.moved[i as usize] {
                        if self.repl[i as usize] == VNONE {
                            changed = self.number(pk, b, k as u32, i) || changed;
                        } else {
                            changed = true;
                        }
                    }
                    continue;
                }
                let fl = op_flags(t.op);
                let mut wr = false;
                let mut private = false;
                let pbefore = self.pstate;
                if (fl & OF_MEM_WRITE) != 0 {
                    let g = write_tag(pk, b, t);
                    private = self.private(t);
                    self.prior = if private {
                        pbefore
                    } else if g < TBAA_TAGS {
                        self.tstate[g]
                    } else {
                        self.tstate[0]
                    };
                    self.pprior = pbefore;
                    self.tprior = self.tstate[0];
                    wr = g < TBAA_TAGS && self.writes_inst(pk, b, t);
                    if wr {
                        states += 1;
                        if private {
                            self.pstate = states;
                        } else if g == 0 || (t.aux & MEM_VOLATILE) != 0 {
                            self.tbefore = self.tstate;
                            let ds = self.tstate[TBAA_COUNT_DELTA as usize];
                            self.tstate = [states; TBAA_TAGS];
                            let no_migrate = t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 || t.op == O_CALL && {
                                let sy = pk.syms[b.syms[t.a as usize] as usize];
                                let cfx = self.call_fx(pk, b, t);
                                (cfx & FX_PREEMPT) == 0 && ((cfx & FX_WRITE) == 0 || no_preempt_libc(pk.spell(sy.name)))
                            };
                            if no_migrate {
                                self.tstate[TBAA_COUNT_DELTA as usize] = ds;
                            }
                        } else {
                            self.tbefore = self.tstate;
                            self.tstate[g] = states;
                            if g != TBAA_COUNT as usize {
                                self.tstate[0] = states;
                            }
                        }
                    }
                    self.state = if private {
                        self.pstate
                    } else if g < TBAA_TAGS {
                        self.tstate[g]
                    } else {
                        self.tstate[0]
                    };
                }
                if self.moved[i as usize] {
                    continue;
                }
                if likely(self.repl[i as usize] == VNONE) {
                    if t.op <= O_WCONST || t.op == O_SLOTADDR {
                        if self.number(pk, b, k as u32, i) {
                            changed = true;
                        }
                        continue;
                    }
                    // Dispatch instruction/terminator simplification and post-visit peepholes (`ret_chunks`, `select_loads`, `merge_exits`).
                    let np = self.pre.len();
                    let ni_before = b.insts.len();
                    changed = if i + 1 == bk.start + bk.len && (fl & OF_TERM) != 0 {
                        self.visit_term(pk, b, k as u32, i)
                    } else {
                        self.visit(pk, b, k as u32, i)
                    } || changed;
                    if unlikely(self.pre.len() != np) {
                        self.pend.truncate(0);
                    }
                    let u = b.insts[i as usize];
                    if unlikely(!self.has_select && (u.op == O_SELECT || self.selected || b.insts.len() != ni_before)) {
                        self.has_select = true;
                    }
                    let ufl = op_flags(u.op);
                    if (ufl & OF_WALK_POST) != 0 {
                        switch u.op {
                            ir::O_STORE | ir::O_MEMSET => {
                                if self.repl[i as usize] == VNONE && i + 1 < bk.start + bk.len && b.insts[i as usize + 1].op == O_RET {
                                    changed = self.ret_chunks(pk, b, k as u32, i) || changed;
                                }
                            },
                            ir::O_ICMP => {
                                if self.repl[i as usize] == VNONE && (u.aux == C_EQ || u.aux == C_NE) && int_bits(
                                    b,
                                    u.b,
                                ) == Some(0u64) && self.null_test(pk, b, k as u32, i) {
                                    changed = true;
                                    self.refold = true;
                                }
                            },
                            ir::O_SELECT => {
                                if self.repl[i as usize] == VNONE && self.select_loads(pk, b, k as u32, i) {
                                    changed = true;
                                }
                                if self.repl[i as usize] == VNONE && is_int(u.ty) && u.ty != T_PTR && u.ty != T_I128 {
                                    if self.select_step(b, k as u32, i) {
                                        changed = true;
                                        self.refold = true;
                                    }
                                }
                                if b.insts[i as usize].op == O_SELECT && self.repl[i as usize] == VNONE {
                                    let d = self.cond_at(b, k as u32, u.a, THREAD_DEPTH);
                                    if d != 0 {
                                        if u.ty == T_PTR && (self.der_slot(b, u.b) != NONE || self.der_slot(b, u.c) != NONE) {
                                            self.refold = true;
                                        }
                                        self.repl[i as usize] = ast::pick(d == 1, u.b, u.c);
                                        changed = true;
                                    }
                                }
                            },
                            ir::O_LOAD => {
                                if self.repl[i as usize] == VNONE && self.load_select_slot(pk, b, k as u32, i) {
                                    changed = true;
                                    self.pend.truncate(0);
                                    self.refold = true;
                                } else if self.repl[i as usize] == VNONE {
                                    if is_op(b, u.a, O_SLOTADDR) && self.rslot[b.insts[u.a as usize].a as usize] != NONE {
                                        changed = self.res_chunk(pk, b, k as u32, i, u) || changed;
                                    }
                                    if self.aggp != 0 && self.repl[i as usize] == VNONE && (u.a & VPARAM) != 0 {
                                        let p = u.a & ~VPARAM;
                                        let ep0 = b.blocks[0].param_start;
                                        if p >= ep0 && p - ep0 < 64 && (self.aggp >> (p - ep0) as u64 & 1) != 0 {
                                            changed = self.agg_chunk(pk, b, k as u32, i, u, p - ep0) || changed;
                                            if self.repl[i as usize] == VNONE && !self.moved[i as usize] && (k != 0 || called) {
                                                self.moved[i as usize] = true;
                                                self.blk_of[i as usize] = 0;
                                                self.extra.push(i);
                                                changed = true;
                                            }
                                        }
                                    }
                                    if self.repl[i as usize] == VNONE && self.fr_params != 0 && (u.aux & MEM_VOLATILE) == 0 && (is_int(
                                        u.ty,
                                    ) && u.ty != T_I128 || u.ty == T_PTR) && (u.a & VPARAM) != 0 && (u.a & VFLAG) == 0 {
                                        let e0 = b.blocks[0];
                                        let p = u.a & ~VPARAM;
                                        if p >= e0.param_start && p < e0.param_start + e0.param_len as u32 {
                                            let pk_idx = p - e0.param_start;
                                            if (pk_idx >= 64 || (self.fr_params >> pk_idx as u64 & 1) != 0) && (i as usize < self.frz.len() && self.frz[i as usize] || self.tstate[0] == 1 && (k >= self.inner.len() || self.inner[k] == NONE)) {
                                                if let Some(cv) = self.seed_field_load(
                                                    pk,
                                                    b,
                                                    k as u32,
                                                    i,
                                                    pk_idx,
                                                    u.c,
                                                    u.ty,
                                                ) {
                                                    self.repl[i as usize] = self.constant(b, u.ty, cv);
                                                    changed = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            },
                            ir::O_RET => {
                                if is_op(b, u.a, O_ICMP) {
                                    let d = self.cond_at(b, k as u32, u.a, THREAD_DEPTH);
                                    if d != 0 {
                                        let c = self.constant(b, b.type_of(u.a), ast::pick(d == 1, 1u64, 0u64));
                                        b.insts.index_mut(i as usize).a = c;
                                        changed = true;
                                    }
                                }
                            },
                            ir::O_BR => {
                                if self.repl[i as usize] == VNONE && u.b != u.c {
                                    if (u.a & (VPARAM | VFLAG)) == 0 && u.a != VNONE {
                                        let ca = b.insts[u.a as usize];
                                        if ca.op == O_XOR && int_bits(b, ca.b) == Some(1) && zero_one(b, ca.a, ZO_DEPTH) {
                                            b.insts[i as usize] = Inst {
                                                op: O_BR,
                                                ty: T_NONE,
                                                aux: br_swap(u.aux),
                                                a: ca.a,
                                                b: u.c,
                                                c: u.b,
                                            };
                                            changed = true;
                                        }
                                    }
                                    let ub = b.insts[i as usize];
                                    if b.edge_nargs(ub.b) != 0 || b.edge_nargs(ub.c) != 0 {
                                        changed = self.edge_selects(b, i) || changed;
                                    }
                                    if (ub.a & (VPARAM | VFLAG)) == 0 && ub.a != VNONE && self.merge_exits(
                                        pk,
                                        b,
                                        k as u32,
                                        i,
                                    ) {
                                        changed = true;
                                        self.refold = true;
                                        self.exits = true;
                                    }
                                }
                            },
                            ir::O_CALL => {
                                called = true;
                                if self.repl[i as usize] == VNONE && u.ty != T_NONE && is_int(u.ty) && u.ty != T_I128 && u.a as usize < self.has_csum.len() && self.has_csum[u.a as usize] {
                                    let cs = self.csums[u.a as usize];
                                    if (cs.ret_flags & RET_REL) != 0 {
                                        self.seed_call_ret_rel(pk, b, i, u, cs.rel0);
                                    }
                                    if (cs.ret_flags & RET_REL2) != 0 {
                                        self.seed_call_ret_rel(pk, b, i, u, cs.rel1);
                                    }
                                }
                            },
                            ir::O_CALLIND => {
                                called = true;
                            },
                            _ => {},
                        }
                    }
                    if (fl & OF_MEM_WRITE) != 0 {
                        if t.op == O_STORE && self.repl[i as usize] == DROPPED {
                            if !private {
                                self.tstate = self.tbefore;
                            }
                            self.pstate = pbefore;
                            self.unstored = self.unstored || self.inner[k] != NONE;
                        } else if private && wr {
                            if self.recent.len() != 0 {
                                self.carry_private(pk, b, i, pbefore);
                            }
                        } else if !private && wr {
                            if self.pre_cold != NONE && self.pre_j_writes.len() <= 16 {
                                self.pre_j_writes.push(i);
                            }
                            if self.recent.len() != 0 {
                                self.carry(pk, b, k as u32, i);
                            }
                        }
                    }
                    if self.repl[i as usize] == VNONE {
                        let uop = b.insts[i as usize].op;
                        if self.pend.len() != 0 && (op_flags(uop) & OF_PURE_NOTRAP) == 0 || uop == O_STORE || uop == O_MEMSET {
                            changed = self.overwrite(pk, b, i) || changed;
                        }
                    }
                } else {
                    changed = true;
                }
            }
            self.pre_d_args.truncate(0);
            self.pre_c_args.truncate(0);
            self.pre_dom = NONE;
            self.pre_cold = NONE;
            self.ub_end[k] = self.ub.len() as u32;
            let (k0, k1) = (self.kid_at[k], self.kid_at[k + 1]);
            if k0 == k1 {
                continue;
            }
            if unlikely(self.end_pstate.len() <= dep) {
                self.end_state.resize_default((dep + 1) * TBAA_TAGS);
                self.end_recent.resize_default((dep + 1) * RECENT_MAX);
                self.end_pstate.resize_default(dep + 1);
            }
            let ds_base = dep * TBAA_TAGS;
            if ds_base + TBAA_TAGS <= self.end_state.len() {
                for g in 0..TBAA_TAGS {
                    self.end_state[ds_base + g] = self.tstate[g];
                }
            }
            let rlen = self.recent.len().min(RECENT_MAX);
            let base_r = dep * RECENT_MAX;
            if base_r + RECENT_MAX <= self.end_recent.len() {
                for r in 0..rlen {
                    self.end_recent[base_r + r] = self.recent[r];
                }
                if rlen < RECENT_MAX {
                    self.end_recent[base_r + rlen] = NONE;
                }
            }
            if dep < self.end_pstate.len() {
                self.end_pstate[dep] = self.pstate;
            }
            if k1 - k0 == 1 {
                let x = self.kids[k0 as usize];
                self.stack.push((dep + 1) as u64 << 33 | x as u64 << 1);
                continue;
            }
            for late in 0..2u32 {
                for c in 0..k1 - k0 {
                    let x = self.kids[ast::pick(late == 0, k1 - 1 - c, k0 + c) as usize];
                    let np = self.pred_at[x as usize + 1] - self.pred_at[x as usize];
                    let join = (b.blocks[x as usize].param_len != 0 || np == 2 && (b.blocks[x as usize].flags & BLOCK_RARE) == 0) && np >= 2 && np <= JOIN_PREDS && self.inner[x as usize] != x;
                    if join == (late == 0) {
                        self.stack.push((dep + 1) as u64 << 33 | x as u64 << 1);
                    }
                }
            }
        }
        if b.slots.len() != 0 && (body_ops & OF_MEMBLOCK) != 0 && self.sink_copies(pk, b) {
            changed = true;
        }
        return changed || self.rewrote;
    }

    @always_inline
    fn overwrite(self: &mut Self, pk: &Package, b: &Body, i: u32) bool {
        let t = b.insts[i as usize];
        let op = t.op;
        if self.pend.len() == 0 {
            if op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                self.pend.push(i);
                return false;
            }
            if op != O_MEMSET {
                return false;
            }
        } else if pure_op(op) && op != O_SYMADDR && (op < O_SDIV || op > O_UREM) {
            return false;
        }
        return self.overwrite_slow(pk, b, i);
    }

    @noinline
    fn overwrite_slow(self: &mut Self, pk: &Package, b: &Body, i: u32) bool {
        let t = b.insts[i as usize];
        if pure_op(t.op) && !tls_addr(pk, b, t) && (t.op < O_SDIV || t.op > O_UREM) {
            return false;
        }
        if t.op == O_CALL || t.op == O_CALLIND {
            let wb = self.write_bits(pk, b, i) | self.sbits;
            let back = t.op == O_CALL && (self.call_fx(pk, b, t) & FX_STALL) == 0;
            let mut x: usize = 0;
            while x < self.pend.len() {
                let j = self.pend[x];
                let s = b.insts[j as usize];
                if s.op == O_MEMSET {
                    let _ = self.pend.swap_remove(x);
                    continue;
                }
                let c = self.acc(b, j, s.a);
                let lo = (s.c as i32) as i64;
                if back && (c >= CL_NOALIAS && c < CL_FROZEN && (class_bit(c) & wb) == 0 || self.call_apart(
                    pk,
                    b,
                    i,
                    t,
                    self.val(s.a),
                    lo,
                    lo + type_bytes(b.type_of(s.b), pk.ptr_bytes) as i64,
                )) {
                    x += 1;
                } else {
                    let _ = self.pend.swap_remove(x);
                }
            }
            return false;
        }
        let n = if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 {
            int_bits(b, t.c).unwrap_or(0)
        } else {
            0
        };
        if n != 0 && n <= FILL_MAX as u64 {
            self.pend.truncate(0);
            self.pend.push(i);
            fill(&mut self.fillc, (n as usize + 63) / 64, 0);
            return false;
        }
        if t.op == O_LOAD && self.pend.len() == 0 {
            return false;
        }
        if t.op == O_LOAD && (t.aux & (MEM_VOLATILE | MEM_BLOCK)) == 0 {
            let a = self.val(t.a);
            let lo = (t.c as i32) as i64;
            let hi = lo + type_bytes(t.ty, pk.ptr_bytes) as i64;
            let mi = self.member(i);
            let cl = self.acc(b, i, t.a);
            let mut x: usize = 0;
            while x < self.pend.len() {
                let j = self.pend[x];
                let s = b.insts[j as usize];
                let (slo, shi) = if s.op == O_MEMSET {
                    (0i64, int_bits(b, s.c).unwrap_or(0) as i64)
                } else {
                    let o = (s.c as i32) as i64;
                    (o, o + type_bytes(b.type_of(s.b), pk.ptr_bytes) as i64)
                };
                let both = mi & self.member(j);
                let cl2 = self.base_at(cl, both, self.sbits);
                let cs2 = self.base_at(self.acc(b, j, s.a), both, self.sbits);
                if self.val(s.a) == a && (hi <= slo || shi <= lo) || cs2 < CL_MANY && cl2 < CL_MANY && cs2 != cl2 || self.slot_apart(
                    pk,
                    b,
                    i,
                    t,
                    s.a,
                    slo,
                    shi,
                ) {
                    x += 1;
                } else {
                    let _ = self.pend.swap_remove(x);
                }
            }
            return false;
        }
        if t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 {
            self.pend.truncate(0);
            return false;
        }
        let a = self.val(t.a);
        let lo = (t.c as i32) as i64;
        let hi = lo + type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
        let mut dropped = false;
        let mut x: usize = 0;
        while x < self.pend.len() {
            let j = self.pend[x];
            let s = b.insts[j as usize];
            if s.op == O_MEMSET {
                let fl = int_bits(b, s.c).unwrap_or(0) as i64;
                if self.repl[j as usize] != VNONE || self.val(s.a) != a {
                    x += 1;
                    continue;
                }
                for q in lo.max(0)..hi.min(fl) {
                    self.fillc[(q / 64) as usize] |= 1u64 << (q % 64) as u64;
                }
                let mut all = true;
                for q in 0..fl {
                    all = all && (self.fillc[(q / 64) as usize] >> (q % 64) as u64 & 1) != 0;
                }
                if all {
                    self.repl[j as usize] = DROPPED;
                    dropped = true;
                    let _ = self.pend.swap_remove(x);
                } else {
                    x += 1;
                }
                continue;
            }
            let slo = (s.c as i32) as i64;
            if self.repl[j as usize] == VNONE && self.val(s.a) == a && lo <= slo && slo + type_bytes(
                b.type_of(s.b),
                pk.ptr_bytes,
            ) as i64 <= hi {
                self.repl[j as usize] = DROPPED;
                dropped = true;
                for x in j + 1..i {
                    self.unstored = self.unstored || b.insts[x as usize].op == O_CALL;
                }
                let last = self.pend.len() - 1;
                self.pend[x] = self.pend[last];
                self.pend.truncate(last);
            } else {
                x += 1;
            }
        }
        if self.pend.len() as u32 >= self.pend_cap {
            let mut fp = NONE;
            for x in 0..self.pend.len() {
                if b.insts[self.pend[x] as usize].op == O_MEMSET {
                    fp = self.pend[x];
                }
            }
            self.pend.truncate(0);
            if fp != NONE {
                self.pend.push(fp);
            }
        }
        self.pend.push(i);
        return dropped;
    }

    /// Eliminate whole-slot `O_MEMCPY` staging copies by constructing the source slot directly in
    /// the destination slot, return out-pointer (`sret`), or non-aliasing external buffer (via
    /// `emplace_ext_slot`) whenever alignment, bounds, and intervening memory liveness permit.
    pub(package) fn results_in_place(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let ni = b.insts.len();
        let ns = b.slots.len();
        if b.naked || ns == 0 || (self.kept & KB_INSTS) != 0 && ((self.body_ops & OF_SLOTADDR) == 0 || (self.body_ops & OF_MEMBLOCK) == 0 && (self.body_ops & (OF_LOAD | OF_STORE)) != (OF_LOAD | OF_STORE)) || !whole_slot_copy(
            b,
        ) {
            return false;
        }
        self.tables(pk, b, K_NEST);
        self.fresh(b);
        let mut rp = VNONE;
        let mut ralign: u32 = 0;
        if b.sig != NONE && (b.pool[b.sig as usize + 2] & AGG) != 0 && b.blocks[0].param_len as u32 > b.pool[b.sig as usize] {
            rp = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
            ralign = b.pool[(b.pool[b.sig as usize + 2] & ~AGG) as usize + 1];
        }
        self.ip_rp = rp;
        fill(&mut self.ip_base, ni, NONE);
        fill(&mut self.ip_off, ni, 0);
        fill(&mut self.ip_ok, ns + 1, true);
        fill(&mut self.ip_call, ns + 1, false);
        fill(&mut self.ip_copy, ns, NONE);
        self.ip_wcopies.truncate(0);
        fill(&mut self.ip_head, ns + 1, NONE);
        fill(&mut self.ip_tail, ns + 1, NONE);
        self.ip_acc.truncate(0);
        let mut cand = false;
        for r in 0..self.order.len() {
            let bk = b.blocks[self.order[r] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SLOTADDR {
                    self.ip_base[i as usize] = t.a;
                    continue;
                }
                if t.op == O_PTRADD && t.b == VNONE && self.mem_of(t.a) != NONE {
                    self.ip_base[i as usize] = self.mem_of(t.a);
                    self.ip_off[i as usize] = self.off_of(t.a) + (t.c as i32) as i64;
                    continue;
                }
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && is_op(b, t.b, O_LOAD) {
                    let ld = b.insts[t.b as usize];
                    if (ld.aux & MEM_VOLATILE) == 0 && self.blk_of[t.b as usize] == self.blk_of[i as usize] {
                        let ls = self.mem_of(ld.a);
                        let ds = self.mem_of(t.a);
                        if ls as usize < ns && ds as usize < ns && ls != ds {
                            self.ip_wcopies.push((t.b, i));
                            cand = true;
                        }
                    }
                }
                lv::uses_edges(b, t, &mut self.uses);
                for u in 0..self.uses.len() {
                    let v = self.uses[u];
                    let x = self.mem_of(v);
                    if x == NONE {
                        continue;
                    }
                    let mut n: u32 = 0;
                    for q in 0..self.uses.len() {
                        n += (self.uses[q] == v) as u32;
                    }
                    let access = t.op == O_LOAD || t.op == O_STORE && t.b != v || t.op == O_MEMSET && t.b != v && t.c != v || t.op == O_MEMCPY && t.c != v;
                    let sret_call = self.result_arg(pk, b, t) == v && n == 1;
                    let no_esc_call = x as usize < ns && t.op == O_CALL && self.call_no_escape(pk, b, t, v);
                    if !access && !sret_call && !no_esc_call || (t.aux & MEM_VOLATILE) != 0 && t.op != O_CALL {
                        self.ip_ok[x as usize] = false;
                    } else if no_esc_call && !sret_call {
                        self.ip_call[x as usize] = true;
                    }
                    self.ip_link(x, i);
                    if x as usize >= ns || t.op != O_MEMCPY || v != t.b || t.a == v {
                        continue;
                    }
                    let whole = self.off_of(v) == 0 && int_bits(b, t.c) == Option::<u64>::Some(b.slots[x as usize].size);
                    self.ip_copy[x as usize] = ast::pick(whole && self.ip_copy[x as usize] == NONE, i, BAD_USE);
                    cand = cand || whole;
                }
            }
        }
        if !cand {
            return false;
        }
        let mut work = IN_PLACE_WORK;
        let mut any = false;
        let empty_sts: [u32; 0] = [];
        for r in 0..2 * ns {
            let s = (r % ns) as u32;
            if !self.ip_ok[s as usize] || work < ni as u32 {
                continue;
            }
            let i = self.ip_copy[s as usize];
            if i == BAD_USE {
                continue;
            }
            if i == NONE {
                if self.ip_wcopies.len() != 0 && self.ip_word_copy(pk, b, s, &mut work) {
                    any = true;
                }
                continue;
            }
            let m = b.insts[i as usize];
            let d = self.mem_of(m.a);
            let off = self.off_of(m.a);
            let size = b.slots[s as usize].size as i64;
            let al = b.slots[s as usize].align_log2 as u32;
            if d == NONE {
                if !self.ip_call[s as usize] && size >= 64 && self.emplace_ext_slot(pk, b, s, i, &mut work) {
                    any = true;
                }
                continue;
            }
            if d == s || self.ip_call[s as usize] && d as usize >= ns {
                continue;
            }
            let (dalign, dsize) = if d as usize == ns {
                (ralign, b.pool[(b.pool[b.sig as usize + 2] & ~AGG) as usize] as i64)
            } else {
                (b.slots[d as usize].align_log2 as u32, b.slots[d as usize].size as i64)
            };
            let bump_al = d as usize < ns && off == 0 && al > dalign;
            if !bump_al && al > dalign || (off & (1i64 << al) - 1) != 0 || off < 0 || off + size > dsize {
                continue;
            }
            let (kc, j) = self.ip_slot_dom_first(b, s);
            if kc == NONE {
                continue;
            }
            if !self.clear_between(pk, b, j, i, (d, off, size), &mut work) || !self.ip_held(s, j, i) || self.ip_again(
                b,
                i,
                kc,
            ) {
                continue;
            }
            if !self.ip_ok[d as usize] {
                if d as usize >= ns || !self.ip_dead_before(b, d, i, i, empty_sts[0..0]) || self.ip_again(
                    b,
                    i,
                    self.blk_of[i as usize],
                ) {
                    continue;
                }
            }
            let mut sa: u64 = 0;
            for x in 0..ni {
                sa += (self.ip_base[x] == s && b.insts[x].op == O_SLOTADDR) as u64;
            }
            let cost = ni as u64 * (1 + ast::pick(d as usize < ns && off != 0, 2 * sa, 0));
            if cost > work as u64 {
                continue;
            }
            work -= cost as u32;
            let mut based = true;
            for x in 0..ni as u32 {
                based = based && (self.ip_base[x as usize] != s || b.insts[x as usize].op != O_SLOTADDR || self.dest_addr(
                    b,
                    d,
                    off,
                    x,
                ) != NONE);
            }
            if !based {
                continue;
            }
            if bump_al {
                b.slots.index_mut(d as usize).align_log2 = al as u8;
            }
            for x in 0..ni as u32 {
                if self.ip_base[x as usize] != s {
                    continue;
                }
                if b.insts[x as usize].op == O_SLOTADDR {
                    let a = self.dest_addr(b, d, off, x);
                    b.insts[x as usize] = if a == x {
                        Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: d, b: VNONE, c: VNONE }
                    } else {
                        Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: a, b: VNONE, c: (off as i32) as u32 }
                    };
                }
                self.ip_base[x as usize] = d;
                self.ip_off[x as usize] += off;
            }
            self.ip_call[d as usize] = self.ip_call[d as usize] || self.ip_call[s as usize];
            if self.ip_head[d as usize] == NONE {
                self.ip_head[d as usize] = self.ip_head[s as usize];
            } else {
                self.ip_acc.index_mut(self.ip_tail[d as usize] as usize).1 = self.ip_head[s as usize];
            }
            self.ip_tail[d as usize] = self.ip_tail[s as usize];
            self.ip_head[s as usize] = NONE;
            self.ip_tail[s as usize] = NONE;
            self.repl[i as usize] = DROPPED;
            self.ip_copy[s as usize] = NONE;
            any = true;
        }
        if any {
            self.rebuild(pk, b);
        }
        return any;
    }

    const fn ip_dead_before(self: &Self, b: &Body, d: u32, first: u32, last: u32, skip: []u32) bool {
        let km = self.blk_of[last as usize];
        let mut q = self.ip_head[d as usize];
        while q != NONE {
            let (x, next) = self.ip_acc[q as usize];
            q = next;
            if self.repl[x as usize] != VNONE {
                continue;
            }
            let mut is_skip = x == last && skip.len() == 0;
            for k in 0..skip.len() {
                if skip[k] == x {
                    is_skip = true;
                    break;
                }
            }
            if is_skip {
                continue;
            }
            let kx = self.blk_of[x as usize];
            if kx == km {
                if x <= last {
                    return false;
                }
            } else if !self.dominates(km, kx) {
                return false;
            }
        }
        let _ = first;
        let _ = b;
        return true;
    }

    fn ip_word_copy(self: &mut Self, pk: &Package, b: &mut Body, s: u32, work: &mut u32) bool {
        let ns = b.slots.len();
        let ni = b.insts.len();
        let size = b.slots[s as usize].size as i64;
        if size <= 0 || size > 64 {
            return false;
        }
        let ptr = pk.ptr_bytes;
        let mut target_d = NONE;
        let mut target_km = NONE;
        let mut target_off: i64 = 0;
        let mut lds: [u32; 8] = [0; 8];
        let mut sts: [u32; 8] = [0; 8];
        let mut nc: usize = 0;
        let mut mask: u64 = 0;
        for q in 0..self.ip_wcopies.len() {
            let (ld_i, st_i) = self.ip_wcopies[q];
            if self.repl[ld_i as usize] != VNONE || self.repl[st_i as usize] != VNONE {
                continue;
            }
            let ld = b.insts[ld_i as usize];
            let st = b.insts[st_i as usize];
            if self.mem_of(ld.a) != s {
                continue;
            }
            let d = self.mem_of(st.a);
            if d as usize >= ns || d == s {
                continue;
            }
            let km = self.blk_of[st_i as usize];
            if self.blk_of[ld_i as usize] != km {
                continue;
            }
            let lsz = type_bytes(ld.ty, ptr) as i64;
            if lsz <= 0 || lsz != type_bytes(b.type_of(st.b), ptr) as i64 {
                continue;
            }
            let lo = self.off_of(ld.a) + (ld.c as i32) as i64;
            let so = self.off_of(st.a) + (st.c as i32) as i64;
            let bo = so - lo;
            if lo < 0 || lo + lsz > size {
                continue;
            }
            if target_d == NONE {
                target_d = d;
                target_km = km;
                target_off = bo;
            } else if d != target_d || km != target_km || bo != target_off {
                return false;
            }
            if nc >= 8 {
                return false;
            }
            let bits: u64 = if lsz == 64 {
                ~0u64
            } else {
                (1u64 << lsz as u64) - 1 << lo as u64
            };
            if (mask & bits) != 0 {
                return false;
            }
            mask |= bits;
            lds[nc] = ld_i;
            sts[nc] = st_i;
            nc += 1;
        }
        let full: u64 = if size == 64 {
            ~0u64
        } else {
            (1u64 << size as u64) - 1
        };
        if target_d == NONE || mask != full {
            return false;
        }
        let d = target_d;
        let km = target_km;
        let off = target_off;
        let al = b.slots[s as usize].align_log2 as u32;
        let dalign = b.slots[d as usize].align_log2 as u32;
        let dsize = b.slots[d as usize].size as i64;
        let bump_al = off == 0 && al > dalign;
        if !bump_al && al > dalign || (off & (1i64 << al) - 1) != 0 || off < 0 || off + size > dsize {
            return false;
        }
        let mut first_ld = lds[0];
        let mut last_st = sts[0];
        for k in 0..nc {
            if lds[k] >= sts[k] {
                return false;
            }
            if lds[k] < first_ld {
                first_ld = lds[k];
            }
            if sts[k] > last_st {
                last_st = sts[k];
            }
        }
        let (kc, j) = self.ip_slot_dom_first(b, s);
        if kc == NONE {
            return false;
        }
        // Ensure no access to `s` in `[first_ld, last_st]` except our collected loads.
        let mut sq = self.ip_head[s as usize];
        while sq != NONE {
            let (x, next) = self.ip_acc[sq as usize];
            sq = next;
            if self.repl[x as usize] != VNONE {
                continue;
            }
            if self.blk_of[x as usize] == km && x >= first_ld && x <= last_st {
                let mut is_ld = false;
                for k in 0..nc {
                    if lds[k] == x {
                        is_ld = true;
                        break;
                    }
                }
                if !is_ld {
                    return false;
                }
            }
        }
        if !self.clear_between(pk, b, j, first_ld, (d, off, size), work) || !self.ip_held(s, j, last_st) || self.ip_again(
            b,
            last_st,
            kc,
        ) {
            return false;
        }
        // Ensure nothing in `[first_ld, last_st]` touches `d` except our collected stores.
        for x in first_ld..last_st + 1 {
            if self.repl[x as usize] != VNONE {
                continue;
            }
            let mut is_st = false;
            for k in 0..nc {
                if sts[k] == x {
                    is_st = true;
                    break;
                }
            }
            if is_st {
                continue;
            }
            if !self.clear_range(pk, b, x, x + 1, (d, off, size), work) {
                return false;
            }
        }
        if !self.ip_ok[d as usize] {
            if !self.ip_dead_before(b, d, first_ld, last_st, sts[0..nc]) || self.ip_again(b, last_st, km) {
                return false;
            }
        }
        let mut sa: u64 = 0;
        for x in 0..ni {
            sa += (self.ip_base[x] == s && b.insts[x].op == O_SLOTADDR) as u64;
        }
        let cost = ni as u64 * (1 + ast::pick(off != 0, 2 * sa, 0));
        if cost > (*work) as u64 {
            return false;
        }
        *work -= cost as u32;
        for x in 0..ni as u32 {
            if self.ip_base[x as usize] == s && b.insts[x as usize].op == O_SLOTADDR && self.dest_addr(b, d, off, x) == NONE {
                return false;
            }
        }
        if bump_al {
            b.slots.index_mut(d as usize).align_log2 = al as u8;
        }
        for x in 0..ni as u32 {
            if self.ip_base[x as usize] != s {
                continue;
            }
            if b.insts[x as usize].op == O_SLOTADDR {
                let a = self.dest_addr(b, d, off, x);
                b.insts[x as usize] = if a == x {
                    Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: d, b: VNONE, c: VNONE }
                } else {
                    Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: a, b: VNONE, c: (off as i32) as u32 }
                };
            }
            self.ip_base[x as usize] = d;
            self.ip_off[x as usize] += off;
        }
        self.ip_call[d as usize] = self.ip_call[d as usize] || self.ip_call[s as usize];
        if self.ip_head[d as usize] == NONE {
            self.ip_head[d as usize] = self.ip_head[s as usize];
        } else {
            self.ip_acc.index_mut(self.ip_tail[d as usize] as usize).1 = self.ip_head[s as usize];
        }
        self.ip_tail[d as usize] = self.ip_tail[s as usize];
        self.ip_head[s as usize] = NONE;
        self.ip_tail[s as usize] = NONE;
        for k in 0..nc {
            self.repl[sts[k] as usize] = DROPPED;
        }
        return true;
    }

    fn ip_link(self: &mut Self, x: u32, i: u32) {
        let q = self.ip_acc.len() as u32;
        self.ip_acc.push((i, NONE));
        if self.ip_head[x as usize] == NONE {
            self.ip_head[x as usize] = q;
        } else {
            self.ip_acc.index_mut(self.ip_tail[x as usize] as usize).1 = q;
        }
        self.ip_tail[x as usize] = q;
    }

    const fn ip_held(self: &Self, s: u32, j: u32, i: u32) bool {
        let kc = self.blk_of[j as usize];
        let km = self.blk_of[i as usize];
        let mut q = self.ip_head[s as usize];
        while q != NONE {
            let (x, next) = self.ip_acc[q as usize];
            q = next;
            if self.repl[x as usize] != VNONE {
                continue;
            }
            let k = self.blk_of[x as usize];
            let held = if k == km && k == kc {
                x >= j && x <= i
            } else if k == km {
                x <= i
            } else if k == kc {
                x >= j
            } else {
                km != kc && self.ip_seen[k as usize]
            };
            if !held {
                return false;
            }
        }
        return true;
    }

    const fn dest_addr(self: &Self, b: &Body, d: u32, off: i64, x: u32) u32 {
        if d as usize == b.slots.len() {
            return self.ip_rp;
        }
        if off == 0 {
            return x;
        }
        let k = self.blk_of[x as usize];
        for y in 0..self.ip_base.len() as u32 {
            let t = b.insts[y as usize];
            let ky = self.blk_of[y as usize];
            if t.op == O_SLOTADDR && t.a == d && self.ip_base[y as usize] == d && (ky == k && y < x || ky != k && self.dominates(
                ky,
                k,
            )) {
                return y;
            }
        }
        return NONE;
    }

    fn ip_again(self: &mut Self, b: &Body, i: u32, kc: u32) bool {
        fill(&mut self.ip_seen, b.blocks.len(), false);
        self.ip_todo.truncate(0);
        self.ip_todo.push(self.blk_of[i as usize]);
        while self.ip_todo.len() > 0 {
            let x = self.ip_todo.pop().unwrap();
            b.succ_edges(term(b, x), &mut self.edges);
            for g in 0..self.edges.len() {
                let y = b.edge_target(self.edges[g]);
                if y == kc {
                    return true;
                }
                if !self.ip_seen[y as usize] {
                    self.ip_seen[y as usize] = true;
                    self.ip_todo.push(y);
                }
            }
        }
        return false;
    }

    const fn mem_of(self: &Self, v: Value) u32 {
        if v == self.ip_rp && v != VNONE {
            return self.ip_ok.len() as u32 - 1;
        }
        if (v & (VPARAM | VFLAG)) != 0 || v as usize >= self.ip_base.len() {
            return NONE;
        }
        return self.ip_base[v as usize];
    }

    pub(module) const fn off_of(self: &Self, v: Value) i64 {
        if (v & (VPARAM | VFLAG)) != 0 || v as usize >= self.ip_off.len() {
            return 0;
        }
        return self.ip_off[v as usize];
    }

    fn clear_between(self: &mut Self, pk: &Package, b: &Body, j: u32, i: u32, w: (u32, i64, i64), work: &mut u32) bool {
        return self.clear_between_cfg(pk, b, j, i, false, w, VNONE, NONE, false, work);
    }

    pub(module) fn note_ptr_edges(self: &mut Self, b: &Body, ti: u32) {
        if self.ops_arg[ti as usize] == self.ops_at[ti as usize + 1] {
            return;
        }
        let tm = b.insts[ti as usize];
        let nec = edge_count(tm);
        for ex in 0..nec {
            let ed = edge_of(b, tm, ex);
            let ps = b.blocks[b.edge_target(ed) as usize].param_start as usize;
            let na = b.edge_nargs(ed) as usize;
            for q in 0..na {
                if b.params[ps + q] == T_PTR {
                    self.cf_work.push(CF_EDGES | ti);
                    return;
                }
            }
        }
    }

    pub(module) fn classify_esc_inst(self: &mut Self, b: &Body, i: u32, t: Inst, fl: u32, has_slots: bool) {
        if (fl & OF_ESC_ALWAYS) != 0 {
            if !(t.op == O_SYS && sys_is_prefetch(t.aux)) {
                self.esc_work.push(i);
            }
            return;
        }
        switch t.op {
            ir::O_SLOTADDR => {
                if has_slots && t.a < self.sclass.len() as u32 && self.sclass[t.a as usize] != NONE {
                    self.slot_pins.push(i);
                }
            },
            ir::O_STORE => {
                if b.type_of(t.b) == T_PTR {
                    self.esc_work.push(i);
                }
            },
            ir::O_RET => {
                if t.a != VNONE && b.type_of(t.a) == T_PTR {
                    self.esc_work.push(i);
                }
            },
            ir::O_CALL => {
                if t.aux != 0 {
                    self.esc_work.push(i);
                }
            },
            _ => {},
        }
    }

    const fn ip_slot_dom_first(self: &Self, b: &Body, s: u32) (u32, u32) {
        let mut kc = NONE;
        let mut q = self.ip_head[s as usize];
        while q != NONE {
            let (x, next) = self.ip_acc[q as usize];
            q = next;
            if self.repl[x as usize] != VNONE {
                continue;
            }
            kc = self.reader(kc, self.blk_of[x as usize]);
        }
        if kc == NONE || kc == MULTI {
            return (NONE, NONE);
        }
        let mut j = b.blocks[kc as usize].start + b.blocks[kc as usize].len;
        q = self.ip_head[s as usize];
        while q != NONE {
            let (x, next) = self.ip_acc[q as usize];
            q = next;
            if self.repl[x as usize] != VNONE {
                continue;
            }
            if self.blk_of[x as usize] == kc {
                j = j.min(x);
            }
        }
        j = j.min(b.blocks[kc as usize].start + b.blocks[kc as usize].len - 1);
        return (kc, j);
    }

    pub(module) const fn update_dom_lca(self: &Self, nb: usize, cur_blk: u32, cur_first: u32, uk: u32, uj: u32) (
        u32,
        u32
    ) {
        if cur_blk == NONE {
            return (uk, uj);
        }
        if cur_blk == uk {
            return (cur_blk, ast::pick(cur_first == NONE || uj < cur_first, uj, cur_first));
        }
        let mut cur = cur_blk;
        for _ in 0..nb {
            if self.dominates(cur, uk) {
                break;
            }
            cur = self.idom[cur as usize];
        }
        if cur != cur_blk {
            return (cur, ast::pick(cur == uk, uj, NONE));
        }
        return (cur_blk, cur_first);
    }

    fn clear_between_cfg(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        j: u32,
        i: u32,
        is_ext: bool,
        w: (u32, i64, i64),
        root: Value,
        root_pid: u32,
        is_buf: bool,
        work: &mut u32,
    ) bool {
        let kc = self.blk_of[j as usize];
        let km = self.blk_of[i as usize];
        if kc == km {
            return i >= j && if is_ext {
                self.ext_clear_range(pk, b, j, i, root, root_pid, is_buf, w.1, w.2, work)
            } else {
                self.clear_range(pk, b, j, i, w, work)
            };
        }
        if !self.dominates(kc, km) || self.inner[kc as usize] != self.inner[km as usize] {
            return false;
        }
        let bc = b.blocks[kc as usize];
        let c0 = if is_ext {
            self.ext_clear_range(pk, b, j, bc.start + bc.len, root, root_pid, is_buf, w.1, w.2, work)
        } else {
            self.clear_range(pk, b, j, bc.start + bc.len, w, work)
        };
        if !c0 {
            return false;
        }
        fill(&mut self.ip_seen, b.blocks.len(), false);
        self.ip_todo.truncate(0);
        self.ip_todo.push(kc);
        while self.ip_todo.len() > 0 {
            let x = self.ip_todo.pop().unwrap();
            if x != kc {
                if self.ip_seen[x as usize] {
                    continue;
                }
                self.ip_seen[x as usize] = true;
                let bx = b.blocks[x as usize];
                let to = ast::pick(x == km, i, bx.start + bx.len);
                let ok = if is_ext {
                    self.ext_clear_range(pk, b, bx.start, to, root, root_pid, is_buf, w.1, w.2, work)
                } else {
                    self.clear_range(pk, b, bx.start, to, w, work)
                };
                if !ok {
                    return false;
                }
                if x == km {
                    continue;
                }
            }
            let tx = term(b, x);
            b.succ_edges(tx, &mut self.edges);
            if self.edges.len() == 0 && (is_ext || tx.op == O_RET) {
                return false;
            }
            for g in 0..self.edges.len() {
                let y = b.edge_target(self.edges[g]);
                if y == kc {
                    return false;
                }
                self.ip_todo.push(y);
            }
        }
        return true;
    }

    const fn clear_range(self: &Self, pk: &Package, b: &Body, from: u32, to: u32, w: (u32, i64, i64), work: &mut u32) bool {
        if to - from > *work {
            return false;
        }
        *work -= to - from;
        for x in from..to {
            let t = b.insts[x as usize];
            if self.repl[x as usize] != VNONE || pure_op(t.op) {
                continue;
            }
            if t.op == O_CALL {
                let np = b.pool[t.b as usize];
                let rt = b.pool[t.b as usize + 2];
                let agg_ret = (rt & AGG) != 0;
                let rsz = if agg_ret {
                    b.pool[(rt & ~AGG) as usize] as i64
                } else {
                    0
                };
                for q in 0..t.aux as u32 {
                    let a = b.pool[(t.c + q) as usize];
                    if agg_ret && q == np {
                        if self.touches(a, 0, rsz, w) {
                            return false;
                        }
                    } else if self.mem_of(a) == w.0 {
                        return false;
                    }
                }
                continue;
            }
            let ptr = pk.ptr_bytes;
            let n: i64 = if t.op == O_LOAD {
                type_bytes(t.ty, ptr)
            } else if t.op == O_STORE {
                type_bytes(b.type_of(t.b), ptr)
            } else if t.op == O_MEMSET || t.op == O_MEMCPY {
                int_bits(b, t.c).unwrap_or(u64::MAX >> 2) as i64
            } else {
                0
            };
            let a = t.a;
            let c = ast::pick(t.op == O_MEMCPY, t.b, VNONE);
            let at: i64 = ast::pick(t.op == O_LOAD || t.op == O_STORE, t.c as i32, 0);
            if self.touches(a, at, n, w) || self.touches(c, 0, n, w) {
                return false;
            }
        }
        return true;
    }

    const fn touches(self: &Self, a: Value, at: i64, n: i64, w: (u32, i64, i64)) bool {
        let (d, off, size) = w;
        if a == VNONE || self.mem_of(a) != d {
            return false;
        }
        let o = self.off_of(a) + at;
        return o < off + size && off < o + n;
    }

    const fn ext_from_root(b: &Body, v0: Value, root: Value) (bool, i64, bool) {
        let mut v = v0;
        let mut off: i64 = 0;
        let mut exact = true;
        for _ in 0..8u32 {
            if v == root {
                return (true, off, exact);
            }
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return (false, 0, false);
            }
            let t = b.insts[v as usize];
            if t.op == O_PTRADD {
                if t.b == VNONE {
                    off += t.c as i32;
                } else {
                    exact = false;
                }
                v = t.a;
                continue;
            }
            return (false, 0, false);
        }
        return (false, 0, false);
    }

    const fn ext_dom_inst(self: &Self, b: &Body, def: Value, use_i: u32) bool {
        if def == VNONE {
            return false;
        }
        if (def & VPARAM) != 0 {
            let pid = def & ~VPARAM;
            let kb = Opt::pblk_of(b, pid);
            if kb == NONE {
                return false;
            }
            let ku = self.blk_of[use_i as usize];
            return kb == ku || self.dominates(kb, ku);
        }
        if (def & VFLAG) != 0 {
            return false;
        }
        let kd = self.blk_of[def as usize];
        let ku = self.blk_of[use_i as usize];
        return kd == ku && def < use_i || kd != ku && self.dominates(kd, ku);
    }

    pub(module) const fn pblk_of(b: &Body, pid: u32) u32 {
        if b.blocks.len() != 0 {
            let e0 = b.blocks[0];
            if pid >= e0.param_start && pid < e0.param_start + e0.param_len as u32 {
                return 0;
            }
        }
        for k in 1..b.blocks.len() {
            let bk = b.blocks[k];
            if pid >= bk.param_start && pid < bk.param_start + bk.param_len as u32 {
                return k as u32;
            }
        }
        return NONE;
    }

    fn ext_root_unaliased(self: &mut Self, b: &Body, root: Value, root_pid: u32, is_buf: bool) bool {
        let owner = if is_buf && b.blocks.len() != 0 {
            VPARAM | b.blocks[0].param_start + root_pid
        } else {
            VNONE
        };
        for i in 0..b.insts.len() as u32 {
            if self.repl[i as usize] != VNONE {
                continue;
            }
            let t = b.insts[i as usize];
            if t.op == O_PTRADD || t.op == O_LOAD || t.op == O_ICMP || t.op == O_ICONST || t.op == O_FCONST || t.op == O_WCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR || t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op == O_AND || t.op == O_OR || t.op == O_XOR || t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR || t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC {
                continue;
            }
            if t.op == O_STORE {
                if t.b != VNONE && (t.b & VFLAG) == 0 && b.type_of(t.b) == T_PTR {
                    let (der, _, _) = Opt::ext_from_root(b, t.b, root);
                    if der {
                        return false;
                    }
                    if is_buf {
                        let (der_o, _, _) = Opt::ext_from_root(b, t.b, owner);
                        if der_o {
                            return false;
                        }
                        if (t.b & VPARAM) == 0 {
                            let st = b.insts[t.b as usize];
                            if st.op == O_LOAD && Opt::ext_from_root(b, st.a, owner).0 {
                                return false;
                            }
                        }
                    }
                }
                continue;
            }
            lv::uses_edges(b, t, &mut self.uses);
            for u in 0..self.uses.len() {
                let v = self.uses[u];
                if v == VNONE || (v & VFLAG) != 0 || b.type_of(v) != T_PTR {
                    continue;
                }
                let (der, _, _) = Opt::ext_from_root(b, v, root);
                if der {
                    let ok_use = t.op == O_MEMCPY && t.c != v || t.op == O_MEMSET && t.a == v && t.b != v && t.c != v;
                    if !ok_use {
                        return false;
                    }
                    continue;
                }
                if is_buf {
                    let (der_o, _, _) = Opt::ext_from_root(b, v, owner);
                    if der_o && t.op != O_CALL && t.op != O_MEMCPY && t.op != O_MEMSET {
                        return false;
                    }
                    if (v & VPARAM) == 0 {
                        let vt = b.insts[v as usize];
                        if vt.op == O_LOAD && Opt::ext_from_root(b, vt.a, owner).0 {
                            let ok_use = t.op == O_MEMCPY && t.c != v || t.op == O_MEMSET && t.a == v && t.b != v && t.c != v;
                            if !ok_use {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        return true;
    }

    const fn ext_ptr_disjoint(
        self: &Self,
        b: &Body,
        a: Value,
        at: i64,
        n: i64,
        root: Value,
        root_pid: u32,
        is_buf: bool,
        off: i64,
        size: i64,
    ) bool {
        if a == VNONE {
            return true;
        }
        let m = self.mem_of(a);
        if m != NONE {
            return true;
        }
        let (der, doff, exact) = Opt::ext_from_root(b, a, root);
        if der {
            if is_buf || !exact {
                return false;
            }
            let o = doff + at;
            return !(o < off + size && off < o + n);
        }
        let e0 = b.blocks[0];
        let mut cur = a;
        for _ in 0..6u32 {
            if (cur & (VPARAM | VFLAG)) == VPARAM {
                let p_raw = cur & ~VPARAM;
                if p_raw >= e0.param_start && p_raw < e0.param_start + e0.param_len as u32 {
                    let pid = p_raw - e0.param_start;
                    if pid as usize < b.refs.len() {
                        let rf = b.refs[pid as usize];
                        if (rf & REF_READONLY) != 0 {
                            return true;
                        }
                        if (rf & REF_NOALIAS) != 0 && (pid != root_pid || is_buf) {
                            return true;
                        }
                    }
                }
                return false;
            }
            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let ct = b.insts[cur as usize];
            if ct.op == O_PTRADD {
                cur = ct.a;
                continue;
            }
            if ct.op == O_LOAD && ct.ty == T_PTR {
                let mut lp = ct.a;
                for _ in 0..4u32 {
                    if (lp & (VPARAM | VFLAG)) == VPARAM {
                        let p_raw = lp & ~VPARAM;
                        if p_raw >= e0.param_start && p_raw < e0.param_start + e0.param_len as u32 {
                            let pid = p_raw - e0.param_start;
                            if pid as usize < b.refs.len() && (b.refs[pid as usize] & (REF_INNER | REF_READONLY)) == (REF_INNER | REF_READONLY) {
                                return true;
                            }
                        }
                        break;
                    }
                    if lp == VNONE || (lp & (VPARAM | VFLAG)) != 0 || b.insts[lp as usize].op != O_PTRADD {
                        break;
                    }
                    lp = b.insts[lp as usize].a;
                }
            }
            return false;
        }
        return false;
    }

    const fn ext_clear_range(
        self: &Self,
        pk: &Package,
        b: &Body,
        from: u32,
        to: u32,
        root: Value,
        root_pid: u32,
        is_buf: bool,
        off: i64,
        size: i64,
        work: &mut u32,
    ) bool {
        if to - from > *work {
            return false;
        }
        *work -= to - from;
        let ptr = pk.ptr_bytes;
        for x in from..to {
            let t = b.insts[x as usize];
            if self.repl[x as usize] != VNONE {
                continue;
            }
            if t.op == O_PANIC || t.op == O_UNREACHABLE || t.op == O_CALLIND || t.op == O_ASM || t.op == O_SYS || t.op >= O_ALOAD && t.op <= O_FENCE || t.op == O_UDIV || t.op == O_SDIV || t.op == O_UREM || t.op == O_SREM {
                return false;
            }
            if pure_op(t.op) || t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
                continue;
            }
            if t.op == O_RET {
                return false;
            }
            if t.op == O_CALL {
                let fx = self.call_fx(pk, b, t);
                if (fx & FX_STALL) != 0 || is_buf && (fx & (FX_READ | FX_WRITE | FX_PREEMPT)) != 0 {
                    return false;
                }
                let owner = if is_buf && b.blocks.len() != 0 {
                    VPARAM | b.blocks[0].param_start + root_pid
                } else {
                    VNONE
                };
                for q in 0..t.aux as u32 {
                    let arg = b.pool[(t.c + q) as usize];
                    let (der, _, _) = Opt::ext_from_root(b, arg, root);
                    if der {
                        return false;
                    }
                    if is_buf {
                        let (der_o, _, _) = Opt::ext_from_root(b, arg, owner);
                        if der_o {
                            return false;
                        }
                        let mut p = arg;
                        for _ in 0..4u32 {
                            if p == VNONE || (p & (VPARAM | VFLAG)) != 0 {
                                break;
                            }
                            let pt = b.insts[p as usize];
                            if pt.op == O_PTRADD {
                                p = pt.a;
                                continue;
                            }
                            if pt.op == O_LOAD && Opt::ext_from_root(b, pt.a, owner).0 {
                                return false;
                            }
                            break;
                        }
                    }
                }
                continue;
            }
            if t.op == O_LOAD {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let n = type_bytes(t.ty, ptr);
                if !self.ext_ptr_disjoint(b, t.a, t.c as i32, n, root, root_pid, is_buf, off, size) {
                    return false;
                }
                continue;
            }
            if t.op == O_STORE {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let n = type_bytes(b.type_of(t.b), ptr);
                if !self.ext_ptr_disjoint(b, t.a, t.c as i32, n, root, root_pid, is_buf, off, size) {
                    return false;
                }
                continue;
            }
            if t.op == O_MEMSET {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let n = int_bits(b, t.c).unwrap_or(u64::MAX >> 2) as i64;
                if !self.ext_ptr_disjoint(b, t.a, 0, n, root, root_pid, is_buf, off, size) {
                    return false;
                }
                continue;
            }
            if t.op == O_MEMCPY {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let n = int_bits(b, t.c).unwrap_or(u64::MAX >> 2) as i64;
                if !self.ext_ptr_disjoint(b, t.a, 0, n, root, root_pid, is_buf, off, size) || !self.ext_ptr_disjoint(
                    b,
                    t.b,
                    0,
                    n,
                    root,
                    root_pid,
                    is_buf,
                    off,
                    size,
                ) {
                    return false;
                }
                continue;
            }
            return false;
        }
        return true;
    }

    fn ext_clear_between(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        j: u32,
        i: u32,
        root: Value,
        root_pid: u32,
        is_buf: bool,
        off: i64,
        size: i64,
        work: &mut u32,
    ) bool {
        return self.clear_between_cfg(pk, b, j, i, true, (NONE, off, size), root, root_pid, is_buf, work);
    }

    // Emplaces a `>= 64`-byte local staging slot `s` copied by `O_MEMCPY` `i` directly into a
    // `REF_NOALIAS` writable external parameter or owned-buffer element when alignment, bounds,
    // and CFG interference checks (`clear_between_ext`) prove the destination is unused until `i`.
    fn emplace_ext_slot(self: &mut Self, pk: &Package, b: &mut Body, s: u32, i: u32, work: &mut u32) bool {
        let ni = b.insts.len();
        let size = b.slots[s as usize].size as i64;
        let al = b.slots[s as usize].align_log2 as u32;
        if size < 64 || al > 4 {
            return false;
        }
        let m = b.insts[i as usize];
        let dst = m.a;
        let e0 = b.blocks[0];
        let align_mask = (1i64 << al) - 1;
        let mut is_buf = false;
        let mut root = VNONE;
        let mut root_pid: u32 = NONE;
        let mut off: i64 = 0;
        {
            let mut cur = dst;
            let mut coff: i64 = 0;
            let mut ok_c = true;
            for _ in 0..6u32 {
                if (cur & (VPARAM | VFLAG)) == VPARAM {
                    let p_raw = cur & ~VPARAM;
                    if p_raw >= e0.param_start && p_raw < e0.param_start + e0.param_len as u32 {
                        let pid = p_raw - e0.param_start;
                        if pid as usize < b.refs.len() {
                            let rf = b.refs[pid as usize];
                            let rbytes = (rf & REF_BYTES) as i64;
                            if (rf & REF_NOALIAS) != 0 && (rf & (REF_READONLY | REF_INNER)) == 0 && coff >= 0 && (rbytes == 0 || coff + size <= rbytes) && (coff & align_mask) == 0 {
                                root = cur;
                                root_pid = pid;
                                off = coff;
                            }
                        }
                    }
                    break;
                }
                if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 {
                    ok_c = false;
                    break;
                }
                let ct = b.insts[cur as usize];
                if ct.op == O_PTRADD && ct.b == VNONE {
                    coff += ct.c as i32;
                    cur = ct.a;
                    continue;
                }
                ok_c = false;
                break;
            }
            if !ok_c {
                root = VNONE;
            }
        }
        if root == VNONE {
            let mut cur = dst;
            let mut coff: i64 = 0;
            let mut stride_ok = true;
            let mut saw_dyn = false;
            for _ in 0..6u32 {
                if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 {
                    break;
                }
                let ct = b.insts[cur as usize];
                if ct.op == O_PTRADD {
                    coff += ct.c as i32;
                    if ct.b != VNONE {
                        saw_dyn = true;
                        let sc = scale_of(ct) as i64;
                        if sc == 0 || (sc & align_mask) != 0 {
                            let mut mul_ok = false;
                            if sc == 1 && (ct.b & (VPARAM | VFLAG)) == 0 {
                                let bt = b.insts[ct.b as usize];
                                if bt.op == O_MUL {
                                    if let Some(k) = int_bits(b, bt.b) {
                                        mul_ok = (k as i64 & align_mask) == 0;
                                    } else if let Some(k) = int_bits(b, bt.a) {
                                        mul_ok = (k as i64 & align_mask) == 0;
                                    }
                                } else if bt.op == O_SHL {
                                    if let Some(sh) = int_bits(b, bt.b) {
                                        mul_ok = sh >= al as u64;
                                    }
                                }
                            }
                            if !mul_ok {
                                stride_ok = false;
                                break;
                            }
                        }
                    }
                    cur = ct.a;
                    continue;
                }
                break;
            }
            if saw_dyn && stride_ok && (coff & align_mask) == 0 && cur != VNONE && (cur & (VPARAM | VFLAG)) == 0 {
                let bt = b.insts[cur as usize];
                if bt.op == O_LOAD && bt.ty == T_PTR {
                    let mut lp = bt.a;
                    let mut foff: i64 = bt.c as i32;
                    for _ in 0..4u32 {
                        if (lp & (VPARAM | VFLAG)) == VPARAM {
                            let p_raw = lp & ~VPARAM;
                            if p_raw >= e0.param_start && p_raw < e0.param_start + e0.param_len as u32 {
                                let pid = p_raw - e0.param_start;
                                if pid as usize < b.refs.len() {
                                    let rf = b.refs[pid as usize];
                                    if (rf & REF_NOALIAS) != 0 && (rf & REF_READONLY) == 0 {
                                        if (rf & REF_INNER) != 0 && foff == 0 {
                                            root = cur;
                                            root_pid = pid;
                                            is_buf = true;
                                        } else if foff >= 0 {
                                            let key = pid as u64 << 32 | foff as u64;
                                            for oi in 0..b.owned.len() {
                                                if b.owned[oi] == key {
                                                    root = cur;
                                                    root_pid = pid;
                                                    is_buf = true;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            break;
                        }
                        if lp == VNONE || (lp & (VPARAM | VFLAG)) != 0 || b.insts[lp as usize].op != O_PTRADD || b.insts[lp as usize].b != VNONE {
                            break;
                        }
                        foff += b.insts[lp as usize].c as i32;
                        lp = b.insts[lp as usize].a;
                    }
                } else if bt.op == O_CALL && bt.ty == T_PTR && call_alloc(pk, b, bt) == ALLOC_FRESH {
                    root = cur;
                    is_buf = true;
                }
            }
        }
        if root == VNONE {
            return false;
        }
        let (kc, j) = self.ip_slot_dom_first(b, s);
        if kc == NONE {
            return false;
        }
        let mut q: u32 = NONE;
        if is_buf {
            if !self.ext_dom_inst(b, dst, j) {
                return false;
            }
            for x in 0..ni as u32 {
                if self.ip_base[x as usize] == s && b.insts[x as usize].op != O_SLOTADDR && !self.ext_dom_inst(
                    b,
                    dst,
                    x,
                ) {
                    return false;
                }
            }
            q = self.ip_head[s as usize];
            while q != NONE {
                let (x, next) = self.ip_acc[q as usize];
                if x != i && !self.ext_dom_inst(b, dst, x) {
                    return false;
                }
                q = next;
            }
        }
        if !self.ext_clear_between(pk, b, j, i, root, root_pid, is_buf, off, size, work) || !self.ip_held(s, j, i) || self.ip_again(
            b,
            i,
            kc,
        ) || !self.ext_root_unaliased(b, root, root_pid, is_buf) {
            return false;
        }
        for x in 0..ni as u32 {
            if self.ip_base[x as usize] != s {
                continue;
            }
            if b.insts[x as usize].op == O_SLOTADDR {
                if is_buf {
                    self.repl[x as usize] = dst;
                } else if off == 0 {
                    self.repl[x as usize] = root;
                } else {
                    b.insts[x as usize] = Inst {
                        op: O_PTRADD,
                        ty: T_PTR,
                        aux: 0,
                        a: root,
                        b: VNONE,
                        c: (off as i32) as u32,
                    };
                }
            }
            self.ip_base[x as usize] = NONE;
        }
        self.repl[i as usize] = DROPPED;
        self.ip_copy[s as usize] = NONE;
        return true;
    }

    /// Merge contiguous zero-store runs in `b` into `O_MEMSET` for codegen; must run post-inlining, not on inlineable forms.
    pub(package) fn zero_fills(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked {
            return false;
        }
        self.tables(pk, b, K_GRAPH);
        self.fresh(b);
        let mut any = false;
        for k in 0..b.blocks.len() as u32 {
            let bk = b.blocks[k as usize];
            let end = bk.start + bk.len;
            let mut i = bk.start;
            while i < end {
                if !zero_store(pk, b, i) {
                    i += 1;
                    continue;
                }
                let a = b.insts[i as usize].a;
                let next = zero_window(pk, b, i, end, &mut self.zrun);
                fill_ranges(b, a, pk.store_pairs, pk.fill_inline, &self.zrun, &mut self.zsort, &mut self.zfill);
                for f in 0..self.zfill.len() {
                    let (lo, hi, first) = self.zfill[f];
                    let addr = if lo == 0 {
                        a
                    } else {
                        self.before(
                            b,
                            k,
                            first,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: a, b: VNONE, c: (lo as i32) as u32 },
                        )
                    };
                    let byte = self.before(b, k, first, iconst(T_I8, 0));
                    let len = self.before(
                        b,
                        k,
                        first,
                        iconst(ast::pick(pk.ptr_bytes == 8, T_I64, T_I32), (hi - lo) as u64),
                    );
                    b.insts[first as usize] = Inst { op: O_MEMSET, ty: T_NONE, aux: 0, a: addr, b: byte, c: len };
                    for x in 0..self.zrun.len() {
                        let (q, slo, shi, zero) = self.zrun[x];
                        if zero && q != first && slo >= lo && shi <= hi {
                            self.repl[q as usize] = DROPPED;
                        }
                    }
                    any = true;
                }
                i = next;
            }
        }
        if any {
            self.rebuild(pk, b);
        }
        return any;
    }

    fn between_writes(self: &mut Self, k: u32) u32 {
        let nb = self.idom.len();
        if unlikely(self.rmark.len() < nb) {
            self.rmark.resize_default(nb);
        }
        self.rmark_gen += 1;
        if unlikely(self.rmark_gen == 0) {
            fill(&mut self.rmark, self.rmark.len(), 0);
            self.rmark_gen = 1;
        }
        let stamp = self.rmark_gen;
        let d = self.idom[k as usize];
        let mut w: u32 = 0;
        let mut n: u32 = 0;
        self.rstack.truncate(0);
        self.bw_blks.truncate(0);
        for q in self.pred_at[k as usize]..self.pred_at[k as usize + 1] {
            self.rstack.push(self.preds[q as usize]);
        }
        while self.rstack.len() != 0 {
            let x = self.rstack.pop().unwrap();
            if x == d || self.rmark[x as usize] == stamp {
                continue;
            }
            self.rmark[x as usize] = stamp;
            n += 1;
            if unlikely(n > BETWEEN_MAX) {
                self.bw_blks.truncate(0);
                return WRITES_ALL;
            }
            let bw = self.bwrites[x as usize];
            if bw != 0 {
                self.bw_blks.push(x);
                w |= bw;
            }
            for q in self.pred_at[x as usize]..self.pred_at[x as usize + 1] {
                self.rstack.push(self.preds[q as usize]);
            }
        }
        return w;
    }

    pub(module) fn diamond(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) u32 {
        let budget = ast::pick(k as usize < self.inner.len() && self.inner[k as usize] != NONE, SPEC_LOOP, SPEC_MAX);
        let (e0, s0) = self.arm(b, k, t.b, budget);
        let (e1, s1) = self.arm(b, k, t.c, budget);
        let j = b.edge_target(e0);
        let rare = (b.blocks[s0 as usize].flags | b.blocks[s1 as usize].flags) & ~b.blocks[k as usize].flags & BLOCK_RARE;
        if j != b.edge_target(e1) || j == k || rare != 0 || self.speculated(pk, b, k, s0) + self.speculated(
            pk,
            b,
            k,
            s1,
        ) > budget {
            return NONE;
        }
        let p0 = self.preds[self.pred_at[j as usize] as usize];
        let p1 = self.preds[self.pred_at[j as usize] as usize + 1];
        let only = self.pred_at[j as usize + 1] - self.pred_at[j as usize] == 2 && (p0 == s0 && p1 == s1 || p0 == s1 && p1 == s0);
        let jb = b.blocks[j as usize];
        let in_loop = k as usize < self.inner.len() && self.inner[k as usize] != NONE;
        if !self.selectable(b, e0, e1, true, in_loop) {
            return NONE;
        }
        self.selected = true;
        self.speculate(b, k, s0);
        self.speculate(b, k, s1);
        let mut args = Vector::<Value>::with_capacity(jb.param_len as usize);
        let mut seen_t: [u8; 8] = [0; 8];
        let mut seen_x: [Value; 8] = [VNONE; 8];
        let mut seen_y: [Value; 8] = [VNONE; 8];
        let mut seen_v: [Value; 8] = [VNONE; 8];
        let mut nseen: u32 = 0;
        for q in 0..jb.param_len as u32 {
            let x = self.val(b.edge_arg(e0, q));
            let y = self.val(b.edge_arg(e1, q));
            let mut v = x;
            if x != y {
                let ty = b.params[(jb.param_start + q) as usize];
                let mut found = false;
                for s in 0..nseen {
                    if seen_t[s as usize] == ty && seen_x[s as usize] == x && seen_y[s as usize] == y {
                        v = seen_v[s as usize];
                        found = true;
                        break;
                    }
                }
                if !found {
                    v = self.side_select(pk, b, k, i, ty, t.a, x, y);
                    if nseen < 8 {
                        seen_t[nseen as usize] = ty;
                        seen_x[nseen as usize] = x;
                        seen_y[nseen as usize] = y;
                        seen_v[nseen as usize] = v;
                        nseen += 1;
                    }
                }
            }
            if only {
                self.prepl[(jb.param_start + q) as usize] = v;
            }
            args.push(v);
        }
        return b.edge(j, &args);
    }

    pub(module) fn common_true(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t0: Inst) Inst {
        let mut t = t0;
        let mut from = k;
        let ty = b.type_of(t.a);
        for _ in 0..b.blocks.len() {
            let x = b.edge_target(t.c);
            let xb = b.blocks[x as usize];
            if x == k || x == b.edge_target(t.b) || b.edge_nargs(t.c) != 0 || xb.param_len != 0 || self.pred_at[x as usize + 1] - self.pred_at[x as usize] != 1 || self.preds[self.pred_at[x as usize] as usize] != from || (xb.flags & ~b.blocks[k as usize].flags & BLOCK_RARE) != 0 {
                break;
            }
            let u = term(b, x);
            let sc = self.speculated(pk, b, k, x);
            let mut flag_chain = sc > 1 && sc <= 3;
            if flag_chain {
                for ix in xb.start..xb.start + xb.len - 1 {
                    let op = b.insts[ix as usize].op;
                    if op != O_ICONST && op != O_FCONST && op != O_ICMP && !(op == O_AND && is_int(
                        b.insts[ix as usize].ty,
                    ) && b.insts[ix as usize].ty != T_I128 || b.insts[ix as usize].ty == T_I8 && op == O_OR) {
                        flag_chain = false;
                        break;
                    }
                }
            }
            if u.op != O_BR || b.edge_target(u.b) != b.edge_target(t.b) || b.edge_target(u.c) == b.edge_target(t.b) || sc > 1 && !flag_chain {
                break;
            }
            let mut same = true;
            for q in 0..b.edge_nargs(t.b) {
                same = same && self.val(b.edge_arg(u.b, q)) == b.edge_arg(t.b, q);
            }
            let c = self.val(u.a);
            if !same || is_vec(ty) || b.type_of(c) != ty || (t.a & VFLAG) != 0 || (c & VFLAG) != 0 {
                break;
            }
            self.selected = true;
            self.speculate(b, k, x);
            for q in 0..b.edge_nargs(u.c) {
                let at = (u.c + 2 + q) as usize;
                b.pool[at] = self.val(b.pool[at]);
            }
            let mut args = Vector::<Value>::with_capacity(b.edge_nargs(u.c) as usize);
            for q in 0..b.edge_nargs(u.c) {
                args.push(b.edge_arg(u.c, q));
            }
            let e = b.edge(b.edge_target(u.c), &args);
            b.insts[(xb.start + xb.len - 1) as usize] = jump(e);
            let v = self.placed(b, k, i, Inst { op: O_OR, ty: ty, aux: 0, a: t.a, b: c, c: VNONE }, false);
            let r = simplify(pk, b, v);
            let aux = if t.aux != 0 && u.aux != 0 {
                let (p, q) = ((t.aux - 1) as u64, (u.aux - 1) as u64);
                (p + (BR_ODDS as u64 - p) * q / BR_ODDS as u64 + 1) as u16
            } else {
                0u16
            };
            t = Inst { op: O_BR, ty: t.ty, aux: aux, a: ast::pick(r != VNONE, r, v), b: t.b, c: u.c };
            from = x;
        }
        return t;
    }

    pub(module) const fn selectable(self: &Self, b: &Body, e0: u32, e1: u32, walk: bool, in_loop: bool) bool {
        let jt = b.edge_target(e0);
        let jb = b.blocks[jt as usize];
        let limit = ast::pick(in_loop && term(b, jt).op != O_JMP, MAX_SELECTS + 1, MAX_SELECTS);
        let mut seen_t: [u8; 8] = [0; 8];
        let mut seen_x: [Value; 8] = [VNONE; 8];
        let mut seen_y: [Value; 8] = [VNONE; 8];
        let mut nsel: u32 = 0;
        for q in 0..jb.param_len as u32 {
            let (x, y) = if walk {
                (self.val(b.edge_arg(e0, q)), self.val(b.edge_arg(e1, q)))
            } else {
                (b.edge_arg(e0, q), b.edge_arg(e1, q))
            };
            if x != y {
                let ty = b.params[(jb.param_start + q) as usize];
                if !(is_int(ty) && ty != T_I128 || ty == T_PTR || ty == T_F32 || ty == T_F64) {
                    return false;
                }
                let mut dup = false;
                for s in 0..nsel {
                    if seen_t[s as usize] == ty && seen_x[s as usize] == x && seen_y[s as usize] == y {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    if nsel >= limit {
                        return false;
                    }
                    seen_t[nsel as usize] = ty;
                    seen_x[nsel as usize] = x;
                    seen_y[nsel as usize] = y;
                    nsel += 1;
                }
            }
        }
        return nsel != 0;
    }

    pub(module) fn ret_diamond(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) u32 {
        let s0 = b.edge_target(t.b);
        let s1 = b.edge_target(t.c);
        if s0 == s1 || s0 == k || s1 == k {
            return NONE;
        }
        let r0 = self.ret_arm(b, t.b);
        let r1 = self.ret_arm(b, t.c);
        if r0 == VNONE || r1 == VNONE {
            return NONE;
        }
        let ty = b.type_of(r0);
        let rare = (b.blocks[s0 as usize].flags | b.blocks[s1 as usize].flags) & ~b.blocks[k as usize].flags & BLOCK_RARE;
        if !(is_int(ty) && ty != T_I128 || ty == T_PTR || ty == T_F32 || ty == T_F64) || rare != 0 || self.speculated(
            pk,
            b,
            k,
            s0,
        ) + self.speculated(pk, b, k, s1) > SPEC_MAX {
            return NONE;
        }
        self.selected = true;
        self.speculate(b, k, s0);
        self.speculate(b, k, s1);
        let x = self.val(r0);
        let y = self.val(r1);
        if x == y {
            return x;
        }
        return self.side_select(pk, b, k, i, ty, t.a, x, y);
    }

    fn side_select(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, ty: u8, c: Value, x: Value, y: Value) Value {
        let v = self.placed_at(b, k, i, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y });
        let r = simplify(pk, b, v);
        let s = ast::pick(r != VNONE, r, v);
        let q = self.range_placed(pk, b, k, i, s);
        return ast::pick(q != VNONE, q, s);
    }

    pub(module) fn twin_sides(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) u32 {
        let s0 = b.edge_target(t.b);
        let s1 = b.edge_target(t.c);
        if s0 == s1 || s0 == k || s1 == k || b.edge_nargs(t.b) != 0 || b.edge_nargs(t.c) != 0 {
            return NONE;
        }
        let x = b.blocks[s0 as usize];
        let y = b.blocks[s1 as usize];
        let rare = (x.flags | y.flags) & ~b.blocks[k as usize].flags & BLOCK_RARE;
        let one0 = self.pred_at[s0 as usize + 1] - self.pred_at[s0 as usize] == 1;
        let one1 = self.pred_at[s1 as usize + 1] - self.pred_at[s1 as usize] == 1;
        if rare != 0 || !one0 || !one1 || x.len != y.len || x.len > TWIN_MAX || x.param_len != 0 || y.param_len != 0 {
            return NONE;
        }
        let mut diffs = StaticVector::<u32, 2>::new();
        for j in 0..x.len {
            let s = b.insts[(x.start + j) as usize];
            let u = b.insts[(y.start + j) as usize];
            if s.op != u.op || s.ty != u.ty || s.aux != u.aux {
                return NONE;
            }
            let f = op_form(s.op);
            if f == F_JMP {
                if b.edge_target(s.a) != b.edge_target(u.a) {
                    return NONE;
                }
                for q in 0..b.edge_nargs(s.a) {
                    if !twin_val(x, y, b.edge_arg(s.a, q), b.edge_arg(u.a, q)) {
                        return NONE;
                    }
                }
                continue;
            }
            if f > F_STORE && f != F_OVF && f != F_RET {
                return NONE;
            }
            for q in 0..3u32 {
                let (v, w, val) = if q == 0 {
                    (s.a, u.a, lv::operand_a(f))
                } else if q == 1 {
                    (s.b, u.b, lv::operand_b(f))
                } else {
                    (s.c, u.c, lv::operand_c(f))
                };
                if !val && v == w || val && twin_val(x, y, v, w) {
                    continue;
                }
                let ty = if val && v != VNONE && w != VNONE && b.type_of(v) == b.type_of(w) {
                    b.type_of(v)
                } else {
                    T_NONE
                };
                let sel = is_int(ty) && ty != T_I128 || ty == T_PTR || ty == T_F32 || ty == T_F64;
                if !sel || in_block(b, v & ~VFLAG, s0) || in_block(b, w & ~VFLAG, s1) || diffs.len() as u32 == MAX_SELECTS || f == F_RET {
                    return NONE;
                }
                diffs.push(j << 2 | q);
            }
        }
        if diffs.len() == 0 {
            return NONE;
        }
        for d in 0..diffs.len() {
            let at = (x.start + (diffs[d] >> 2)) as usize;
            let q = diffs[d] & 3;
            let s = b.insts[at];
            let u = b.insts[(y.start + (diffs[d] >> 2)) as usize];
            let (v, w) = if q == 0 {
                (s.a, u.a)
            } else if q == 1 {
                (s.b, u.b)
            } else {
                (s.c, u.c)
            };
            let c = self.side_select(pk, b, k, i, b.type_of(v), t.a, self.val(v), self.val(w));
            if q == 0 {
                b.insts.index_mut(at).a = c;
            } else if q == 1 {
                b.insts.index_mut(at).b = c;
            } else {
                b.insts.index_mut(at).c = c;
            }
        }
        self.selected = true;
        return t.b;
    }

    const fn ret_arm(self: &Self, b: &Body, e: u32) Value {
        let a = b.edge_target(e);
        let ab = b.blocks[a as usize];
        let ta = term(b, a);
        let own = ta.op == O_RET && ab.len == 1 && ta.a != VNONE && (ta.a & VPARAM) != 0 && (ta.a & ~VPARAM) >= ab.param_start && (ta.a & ~VPARAM) < ab.param_start + ab.param_len as u32;
        if ab.len > SPEC_MAX + 1 || !own && self.pred_at[a as usize + 1] - self.pred_at[a as usize] != 1 || ab.param_len != 0 && (ab.len != 1 || ta.op != O_RET) {
            return VNONE;
        }
        if ta.op == O_RET && ta.a != VNONE && (ta.a & VPARAM) != 0 && (ta.a & ~VPARAM) >= ab.param_start && (ta.a & ~VPARAM) < ab.param_start + ab.param_len as u32 {
            return b.edge_arg(e, (ta.a & ~VPARAM) - ab.param_start);
        }
        if ta.op == O_RET {
            return ta.a;
        }
        if ta.op != O_JMP {
            return VNONE;
        }
        let (ok, r) = ret_through(b, ta.a);
        let x = r & ~VFLAG;
        if !ok || r == VNONE || (r & VPARAM) == 0 && x as usize < self.blk_of.len() && self.blk_of[x as usize] == b.edge_target(
            ta.a,
        ) {
            return VNONE;
        }
        return r;
    }

    pub(module) const fn arm(self: &Self, b: &Body, k: u32, e: u32, budget: u32) (u32, u32) {
        let a = b.edge_target(e);
        let ab = b.blocks[a as usize];
        let ta = term(b, a);
        if a != k && ab.param_len == 0 && ab.len <= budget + 1 && ta.op == O_JMP && self.pred_at[a as usize + 1] - self.pred_at[a as usize] == 1 {
            return (ta.a, a);
        }
        return (e, k);
    }

    fn safe_shift(self: &Self, pk: &Package, b: &Body, t: Inst) bool {
        if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || is_vec(t.ty) || t.ty == T_I128 {
            return false;
        }
        let hi = self.ubound(pk, b, t.b, UB_DEPTH);
        return hi.is_some() && hi.unwrap() < type_bits(t.ty, pk.ptr_bytes) as u64;
    }

    const fn has_rem_in(self: &Self, b: &Body, k: u32, t: Inst) bool {
        if t.op != O_UDIV && t.op != O_SDIV || is_vec(t.ty) || t.ty == T_I128 {
            return false;
        }
        let want = ast::pick(t.op == O_UDIV, O_UREM, O_SREM);
        let kb = b.blocks[k as usize];
        for i in kb.start..kb.start + kb.len - 1 {
            if self.moved[i as usize] {
                continue;
            }
            let u = b.insts[i as usize];
            if u.op == want && u.ty == t.ty && self.val(u.a) == t.a && self.val(u.b) == t.b {
                return true;
            }
        }
        return false;
    }

    fn speculated(self: &Self, pk: &Package, b: &Body, k: u32, a: u32) u32 {
        if a == k {
            return 0;
        }
        let ab = b.blocks[a as usize];
        let mut n: u32 = 0;
        let mut has_load = false;
        for x in ab.start..ab.start + ab.len - 1 {
            let mut t = b.insts[x as usize];
            if t.op == O_ICONST || t.op == O_FCONST {
                continue;
            }
            let f = op_form(t.op);
            if lv::operand_a(f) {
                t.a = self.val(t.a);
            }
            if lv::operand_b(f) {
                t.b = self.val(t.b);
            }
            let mut paired_div = false;
            let ok = if t.op == O_LOAD {
                has_load = true;
                (t.aux & MEM_VOLATILE) == 0 && !is_vec(t.ty) && self.safe_load(pk, b, t)
            } else if !has_load && self.has_rem_in(b, k, t) {
                paired_div = true;
                true
            } else {
                pure_op(t.op) && (speculable(pk, b, t) || !has_load && self.safe_shift(pk, b, t))
            };
            if !ok {
                return SPEC_LOOP + 1;
            }
            if paired_div {
                continue;
            }
            n += if t.op == O_FDIV || t.op == O_FSQRT || t.ty == T_I128 {
                SPEC_LOOP + 1
            } else if t.op == O_MUL || t.op == O_FMUL || t.op == O_FMA || t.op == O_LOAD {
                2
            } else {
                1
            };
        }
        return n;
    }

    const fn ub_ne_const_at(self: &Self, b: &Body, v: Value, w: u32, target: i64, limit: u32) bool {
        if self.ub.nodes.len() == 0 || !self.ub_has(NE_KEY) || limit == 0 {
            return false;
        }
        let k = NE_KEY | v as u64;
        let bkt = ((k ^ k >> 32).wrapping_mul(0x9e3779b97f4a7c15) >> self.ub.shift as u64) as usize;
        let mut cur = self.ub.head[bkt];
        while cur != NONE {
            let n = &self.ub.nodes[cur as usize];
            if (limit == NONE || cur < limit) && n.key == k {
                if let Some(c) = int_bits(b, n.val) {
                    if sign_extend(c, w) == target {
                        return true;
                    }
                }
            }
            cur = n.prev;
        }
        return false;
    }

    fn val_nonzero_at(self: &Self, pk: &Package, b: &Body, v: Value, w: u32, m: u64, limit: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if let Some(c) = int_bits(b, v) {
            return (c & m) != 0;
        }
        if (v & VPARAM) == 0 {
            let x = b.insts[v as usize];
            if x.op == O_OR {
                if let Some(ca) = int_bits(b, x.a) {
                    if (ca & m) != 0 {
                        return true;
                    }
                }
                if let Some(cb) = int_bits(b, x.b) {
                    if (cb & m) != 0 {
                        return true;
                    }
                }
            }
        } else if b.ranges.len() != 0 {
            if let Some((sg, plo, phi)) = param_range(b, v) {
                if !sg && plo >= 1 || sg && (sign_extend(plo, w) >= 1 || sign_extend(phi, w) <= -1) {
                    return true;
                }
            }
        }
        if limit == NONE {
            if let Some(lb) = self.lbound(pk, b, v, UB_DEPTH) {
                if lb >= 1 {
                    return true;
                }
            }
            if let Some(sr) = self.srange(pk, b, v, UB_DEPTH) {
                if sr.0 <= sr.1 && (sr.0 >= 1 || sr.1 <= -1) {
                    return true;
                }
            }
            return false;
        }
        if (self.lb_bloom & bloom_bit(v)) != 0 {
            if self.ub_has(NZ_KEY) && self.ub.get_before(&(NZ_KEY | v as u64), limit).is_some() {
                return true;
            }
            if self.ub_has(LB_KEY) {
                if let Some(f) = self.ub.get_before(&(LB_KEY | v as u64), limit) {
                    let c = int_bits(b, *f >> 1).unwrap() & width_mask(b.type_of(*f >> 1), pk.ptr_bytes);
                    if c >= 1 || (*f & 1) != 0 {
                        return true;
                    }
                }
            }
        }
        if self.nsigned != 0 && (self.sr_bloom & bloom_bit(v)) != 0 {
            if let Some(f) = self.ub.get_before(&(SLO_KEY | v as u64), limit) {
                if signed_bound(b, *f, w) >= 1 {
                    return true;
                }
            }
            if let Some(f) = self.ub.get_before(&(SHI_KEY | v as u64), limit) {
                if signed_bound(b, *f, w) <= -1 {
                    return true;
                }
            }
        }
        return false;
    }

    fn signed_range_at(self: &Self, pk: &Package, b: &Body, v: Value, w: u32, tmin: i64, tmax: i64, limit: u32) (
        i64,
        i64
    ) {
        let mut lo = tmin;
        let mut hi = tmax;
        if v == VNONE || (v & VFLAG) != 0 {
            return (lo, hi);
        }
        if let Some(c) = int_bits(b, v) {
            let sc = sign_extend(c, w);
            return (sc, sc);
        }
        if (v & VPARAM) == 0 {
            let x = b.insts[v as usize];
            if x.op == O_ZEXT {
                let sw = type_bits(b.type_of(x.a), pk.ptr_bytes);
                if sw > 0 && sw < w {
                    lo = lo.max(0);
                }
            }
        } else if b.ranges.len() != 0 {
            if let Some((sg, plo, phi)) = param_range(b, v) {
                if sg {
                    lo = lo.max(sign_extend(plo, w));
                    hi = hi.min(sign_extend(phi, w));
                } else if phi <= tmax as u64 {
                    lo = lo.max(plo as i64);
                    hi = hi.min(phi as i64);
                }
            }
        }
        if limit == NONE {
            if let Some(sr) = self.srange(pk, b, v, UB_DEPTH) {
                lo = lo.max(sr.0);
                hi = hi.min(sr.1);
            }
        } else if self.nsigned != 0 && (self.sr_bloom & bloom_bit(v)) != 0 {
            if let Some(f) = self.ub.get_before(&(SLO_KEY | v as u64), limit) {
                lo = lo.max(clamp_i64(signed_bound(b, *f, w), tmin, tmax));
            }
            if let Some(f) = self.ub.get_before(&(SHI_KEY | v as u64), limit) {
                hi = hi.min(clamp_i64(signed_bound(b, *f, w), tmin, tmax));
            }
        }
        return (lo, hi);
    }

    @noinline
    pub(module) fn safe_div_at(self: &Self, pk: &Package, b: &Body, t: Inst, limit: u32) bool {
        if t.op < O_SDIV || t.op > O_UREM || is_vec(t.ty) || t.ty == T_I128 || !is_int(t.ty) {
            return false;
        }
        let w = type_bits(t.ty, pk.ptr_bytes);
        if w == 0 || w > 64 {
            return false;
        }
        let m = mask_of(w);
        let d = self.val_known(t.b);
        if t.op == O_UDIV || t.op == O_UREM {
            return self.val_nonzero_at(pk, b, d, w, m, limit);
        }
        let tmax = (m >> 1) as i64;
        let tmin = -tmax - 1;
        let (dlo, dhi) = self.signed_range_at(pk, b, d, w, tmin, tmax, limit);
        if dlo > dhi {
            return false;
        }
        let d_nz = dlo >= 1 || dhi <= -1 || self.val_nonzero_at(pk, b, d, w, m, limit);
        if !d_nz {
            return false;
        }
        if dlo >= 0 || dhi <= -2 || self.ub_ne_const_at(b, d, w, -1, limit) {
            return true;
        }
        let a = self.val_known(t.a);
        let (alo, ahi) = self.signed_range_at(pk, b, a, w, tmin, tmax, limit);
        return alo <= ahi && (alo > tmin || self.ub_ne_const_at(b, a, w, tmin, limit));
    }

    pub(module) fn arm_barrier_free(self: &Self, pk: &Package, b: &Body, x: Inst) bool {
        if x.op <= O_SLOTADDR || x.op == O_ASSUME {
            return true;
        }
        if x.op == O_LOAD {
            return (x.aux & MEM_VOLATILE) == 0 && self.safe_load(pk, b, x);
        }
        return pure_op(x.op) && (speculable(pk, b, x) || self.safe_shift(pk, b, x) || self.safe_div_at(pk, b, x, NONE));
    }

    const fn store_apart_load(self: &Self, pk: &Package, b: &Body, s: Inst, u: Inst) bool {
        let sa = self.val(s.a);
        let (sbase, soff) = address_of(b, sa);
        let (ubase, uoff) = address_of(b, u.a);
        if sbase == ubase && sbase != VNONE {
            let slo = soff + (s.c as i32) as i64;
            let shi = slo + type_bytes(b.type_of(s.b), pk.ptr_bytes) as i64;
            let ulo = uoff + (u.c as i32) as i64;
            let uhi = ulo + type_bytes(u.ty, pk.ptr_bytes) as i64;
            if shi <= ulo || uhi <= slo {
                return true;
            }
        }
        let pu_known = (u.a & (VPARAM | VFLAG)) != 0 || u.a as usize < self.pder.len();
        let ps_known = (sa & (VPARAM | VFLAG)) != 0 || sa as usize < self.pder.len();
        if pu_known && ps_known {
            let su = Inst { op: s.op, ty: s.ty, aux: s.aux, a: sa, b: s.b, c: s.c };
            let pu = self.private(u);
            let ps = self.private(su);
            if pu != ps {
                return true;
            }
            if pu && ps && self.pder[u.a as usize] != self.pder[sa as usize] {
                return true;
            }
        }
        let st = tbaa(s);
        let ut = tbaa(u);
        return st != 0 && ut != 0 && st != ut && st < TBAA_COUNT_DELTA as usize && ut < TBAA_COUNT_DELTA as usize;
    }

    fn inst_blocks_load(self: &Self, pk: &Package, b: &Body, w: Inst, u: Inst, safe_ld: bool) bool {
        if w.op == O_CALL || w.op == O_CALLIND || w.op == O_ASM || w.op == O_SYS && !sys_is_prefetch(w.aux) || w.op == O_VAARG || w.op == O_VASTART || w.op == O_VAEND || w.op == O_ALOAD || w.op == O_ASTORE || w.op == O_ARMW || w.op == O_ACAS || w.op == O_FENCE {
            return true;
        }
        if self.writes_inst(pk, b, w) {
            if !safe_ld || w.op != O_STORE || (w.aux & MEM_VOLATILE) != 0 {
                return true;
            }
            return !self.store_apart_load(pk, b, w, u);
        }
        return !safe_ld && !self.arm_barrier_free(pk, b, w);
    }

    fn arm_load_clear(self: &Self, pk: &Package, b: &Body, lo: u32, hi: u32, u: Inst, safe_ld: bool) bool {
        for p in lo..hi {
            if self.moved[p as usize] || self.repl[p as usize] != VNONE {
                continue;
            }
            if self.inst_blocks_load(pk, b, b.insts[p as usize], u, safe_ld) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn hoist_common(self: &mut Self, pk: &Package, b: &mut Body, k: u32, t: Inst) {
        if t.op == O_BR {
            let s0 = b.edge_target(t.b);
            let s1 = b.edge_target(t.c);
            if s0 == s1 || s0 == k || s1 == k || b.edge_nargs(t.b) != 0 || b.edge_nargs(t.c) != 0 {
                return;
            }
            if b.blocks[s0 as usize].param_len != 0 || b.blocks[s1 as usize].param_len != 0 {
                return;
            }
            let p0 = self.pred_at[s0 as usize];
            let p1 = self.pred_at[s0 as usize + 1];
            if p0 == p1 {
                return;
            }
            for p in p0..p1 {
                if self.preds[p as usize] != k {
                    return;
                }
            }
            let q0 = self.pred_at[s1 as usize];
            let q1 = self.pred_at[s1 as usize + 1];
            if q0 == q1 {
                return;
            }
            for p in q0..q1 {
                if self.preds[p as usize] != k {
                    return;
                }
            }
            self.hoist_common_slow(pk, b, k, t);
        } else if t.op == O_SWITCH {
            self.hoist_common_slow(pk, b, k, t);
        }
    }

    // Hoists identical pure instructions, non-volatile loads, and pure calls common to every
    // single-predecessor arm of an `O_BR` or `O_SWITCH` into block `k` (intersecting load alignment
    // and TBAA/range flags across arms, and preserving trapping/memory barrier ordering).
    @noinline
    fn hoist_common_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, t: Inst) {
        let mut arms: [u32; COMMON_ARMS_MAX] = [NONE; COMMON_ARMS_MAX];
        let mut narms: usize = 0;
        if t.op == O_BR {
            let s0 = b.edge_target(t.b);
            let s1 = b.edge_target(t.c);
            if s0 == s1 || s0 == k || s1 == k || b.edge_nargs(t.b) != 0 || b.edge_nargs(t.c) != 0 {
                return;
            }
            arms[0] = s0;
            arms[1] = s1;
            narms = 2;
        } else if t.op == O_SWITCH {
            let ne = t.aux as u32 + 1;
            for q in 0..ne {
                let e = b.switch_edge(t, q);
                if b.edge_nargs(e) != 0 {
                    return;
                }
                let s = b.edge_target(e);
                if s == k {
                    return;
                }
                let mut seen = false;
                for a in 0..narms {
                    if arms[a] == s {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    if narms == COMMON_ARMS_MAX {
                        return;
                    }
                    arms[narms] = s;
                    narms += 1;
                }
            }
            if narms < 2 {
                return;
            }
        } else {
            return;
        }
        let k_loop = if k as usize < self.inner.len() {
            self.inner[k as usize]
        } else {
            NONE
        };
        let mut cross_loop = false;
        for a in 0..narms {
            let s = arms[a];
            if b.blocks[s as usize].param_len != 0 {
                return;
            }
            if s as usize < self.inner.len() && self.inner[s as usize] != k_loop {
                cross_loop = true;
            }
            let p0 = self.pred_at[s as usize];
            let p1 = self.pred_at[s as usize + 1];
            if p0 == p1 {
                return;
            }
            for p in p0..p1 {
                if self.preds[p as usize] != k {
                    return;
                }
            }
        }
        let x = b.blocks[arms[0] as usize];
        let term_mem = self.member(b.blocks[k as usize].start + b.blocks[k as usize].len - 1);
        let mut twins: [u32; COMMON_ARMS_MAX] = [NONE; COMMON_ARMS_MAX];
        let mut arm0_eff = false;
        let mut arm0_call = false;
        for i in x.start..x.start + (x.len - 1).min(COMMON_MAX) {
            if self.moved[i as usize] || self.repl[i as usize] != VNONE {
                continue;
            }
            let raw = b.insts[i as usize];
            let mut u = raw;
            if u.op == O_LOAD {
                if cross_loop || (u.aux & (MEM_VOLATILE | MEM_BLOCK)) != 0 || is_vec(u.ty) {
                    arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                    continue;
                }
                u.a = self.val(u.a);
                if !self.avail(u.a, k) {
                    arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                    continue;
                }
                let safe_ld = self.safe_load(pk, b, u);
                if !safe_ld && arm0_eff || !self.arm_load_clear(pk, b, x.start, i, u, safe_ld) {
                    arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                    continue;
                }
                let word = view_word(b, u);
                let kept = word || i as usize < self.acls.len() && self.acls[i as usize] == CL_FROZEN && u.a == raw.a;
                let priv_ld = self.private(u);
                let tag0 = ast::pick(kept || priv_ld, 0u8, tbaa(u) as u8);
                let st0 = if kept {
                    KEPT_STATE
                } else if priv_ld {
                    self.pstate
                } else if tag0 as usize < TBAA_TAGS {
                    self.tstate[tag0 as usize]
                } else {
                    self.tstate[0]
                };
                if self.recall(u.a, u.c, u.ty, st0, tag0) != VNONE || tag0 != 0 && tag0 < TBAA_COUNT_DELTA as u8 && self.recall(
                    u.a,
                    u.c,
                    u.ty,
                    self.tstate[0],
                    0,
                ) != VNONE {
                    arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                    continue;
                }
                let mut align = u.aux & 15;
                let mut tbaa_ok = true;
                let mut bound_ok = true;
                let mut any_eff = arm0_eff;
                let mut all_ok = true;
                for a in 1..narms {
                    let y = b.blocks[arms[a] as usize];
                    let mut found = NONE;
                    let mut arm_eff = false;
                    for j in y.start..y.start + (y.len - 1).min(COMMON_MAX) {
                        if self.moved[j as usize] || self.repl[j as usize] != VNONE {
                            continue;
                        }
                        let w = b.insts[j as usize];
                        if w.op == O_LOAD && w.ty == u.ty && (w.aux & (MEM_VOLATILE | MEM_BLOCK)) == 0 && w.c == u.c && self.val(
                            w.a,
                        ) == u.a {
                            if !safe_ld && arm_eff {
                                break;
                            }
                            found = j;
                            align = align.min(w.aux & 15);
                            tbaa_ok = tbaa_ok && (w.aux & MEM_TBAA) == (u.aux & MEM_TBAA);
                            bound_ok = bound_ok && (w.aux & (MEM_BOOL | MEM_RANGE)) == (u.aux & (MEM_BOOL | MEM_RANGE)) && w.b == u.b;
                            any_eff = any_eff || arm_eff;
                            break;
                        }
                        if self.inst_blocks_load(pk, b, w, u, safe_ld) {
                            break;
                        }
                        arm_eff = arm_eff || !self.arm_barrier_free(pk, b, w);
                        if !safe_ld && arm_eff {
                            break;
                        }
                    }
                    if found == NONE {
                        all_ok = false;
                        break;
                    }
                    twins[a] = found;
                }
                if !all_ok {
                    arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                    continue;
                }
                let mut aux = align;
                if tbaa_ok {
                    aux |= u.aux & MEM_TBAA;
                }
                if bound_ok && !any_eff {
                    aux |= u.aux & (MEM_BOOL | MEM_RANGE);
                } else {
                    u.b = VNONE;
                }
                u.aux = aux;
                b.insts[i as usize] = u;
                self.moved[i as usize] = true;
                self.blk_of[i as usize] = k;
                self.hoisted.push(k as u64 << 32 | i as u64);
                for a in 1..narms {
                    self.repl[twins[a] as usize] = i;
                }
                self.rewrote = true;
                let rtag = ast::pick(kept || priv_ld, 0u8, tbaa(u) as u8);
                let rst = if kept {
                    KEPT_STATE
                } else if priv_ld {
                    self.pstate
                } else if rtag as usize < TBAA_TAGS {
                    self.tstate[rtag as usize]
                } else {
                    self.tstate[0]
                };
                self.remember(u.a, u.c, u.ty, i, rst, self.member(i) & term_mem, rtag);
                continue;
            }
            let is_call0 = raw.op == O_CALL || raw.op == O_CALLIND || raw.op == O_ASM || raw.op == O_SYS && !sys_is_prefetch(
                raw.aux,
            );
            if !pure_op(u.op) || u.op == O_ICONST || u.op == O_FCONST || u.op == O_WCONST || is_vec(u.ty) {
                arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                arm0_call = arm0_call || is_call0;
                continue;
            }
            let f = op_form(u.op);
            if f != F_UN && f != F_BIN && f != F_CMP && f != F_TRI && f != F_PTRADD {
                arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                continue;
            }
            if lv::operand_a(f) {
                u.a = self.val(u.a);
            }
            if lv::operand_b(f) {
                u.b = self.val(u.b);
            }
            if lv::operand_c(f) {
                u.c = self.val(u.c);
            }
            let avail_ok = (!lv::operand_a(f) || self.avail(u.a, k)) && (!lv::operand_b(f) || self.avail(u.b, k)) && (!lv::operand_c(
                f,
            ) || self.avail(u.c, k));
            let is_div = u.op >= O_SDIV && u.op <= O_UREM;
            let spec = speculable(pk, b, u) || self.safe_shift(pk, b, u) || self.safe_div_at(pk, b, u, NONE);
            let trap_div = !spec && is_div;
            if !avail_ok || is_div && cross_loop || !spec && !trap_div || trap_div && arm0_eff || is_div && arm0_call {
                arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                continue;
            }
            let h0 = value_hash(b, u);
            if let Some(prev) = self.pure.get(&h0) {
                if same_value(b, as_plain(b.insts[(*prev) as usize]), u) {
                    arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                    continue;
                }
            }
            let comm = u.op == O_ADD || u.op == O_MUL || u.op == O_AND || u.op == O_OR || u.op == O_XOR || u.op == O_FADD || u.op == O_FMUL;
            let flag_aux = u.op == O_ADD || u.op == O_SUB || u.op == O_MUL || u.op == O_SHL || u.op == O_NEG || u.op == O_SDIV || u.op == O_UDIV || u.op == O_LSHR || u.op == O_CLZ || u.op == O_CTZ;
            let mut merged_aux = u.aux;
            let mut any_eff = arm0_eff;
            let mut all_ok = true;
            for a in 1..narms {
                let y = b.blocks[arms[a] as usize];
                let mut found = NONE;
                let mut arm_eff = false;
                let mut arm_call = false;
                for j in y.start..y.start + (y.len - 1).min(COMMON_MAX) {
                    if self.moved[j as usize] || self.repl[j as usize] != VNONE {
                        continue;
                    }
                    let mut w = b.insts[j as usize];
                    let aux_ok = if u.op == O_PTRADD {
                        (w.aux & PTR_SCALE) == (u.aux & PTR_SCALE)
                    } else if flag_aux {
                        true
                    } else {
                        w.aux == u.aux
                    };
                    if w.op == u.op && w.ty == u.ty && aux_ok {
                        if lv::operand_a(f) {
                            w.a = self.val(w.a);
                        }
                        if lv::operand_b(f) {
                            w.b = self.val(w.b);
                        }
                        if lv::operand_c(f) {
                            w.c = self.val(w.c);
                        }
                        if w.a == u.a && w.b == u.b && w.c == u.c || comm && w.a == u.b && w.b == u.a && w.c == u.c {
                            if trap_div && arm_eff || is_div && arm_call {
                                break;
                            }
                            found = j;
                            merged_aux &= w.aux;
                            any_eff = any_eff || arm_eff;
                            break;
                        }
                    }
                    let wraw = b.insts[j as usize];
                    arm_eff = arm_eff || !self.arm_barrier_free(pk, b, wraw);
                    arm_call = arm_call || wraw.op == O_CALL || wraw.op == O_CALLIND || wraw.op == O_ASM || wraw.op == O_SYS && !sys_is_prefetch(
                        wraw.aux,
                    );
                    if trap_div && arm_eff || is_div && arm_call {
                        break;
                    }
                }
                if found == NONE {
                    all_ok = false;
                    break;
                }
                twins[a] = found;
            }
            if !all_ok {
                arm0_eff = arm0_eff || !self.arm_barrier_free(pk, b, raw);
                continue;
            }
            if u.op == O_PTRADD {
                u.aux = ast::pick(any_eff, u.aux & PTR_SCALE, merged_aux);
            } else if flag_aux {
                u.aux = ast::pick(any_eff, 0u16, merged_aux);
            }
            b.insts[i as usize] = u;
            self.moved[i as usize] = true;
            self.blk_of[i as usize] = k;
            self.hoisted.push(k as u64 << 32 | i as u64);
            for a in 1..narms {
                self.repl[twins[a] as usize] = i;
            }
            self.rewrote = true;
            self.enter(LOG_PURE, value_hash(b, u), i);
        }
    }

    const fn avail(self: &Self, v: Value, k: u32) bool {
        if v == VNONE {
            return true;
        }
        let d = self.def_blk(v);
        return d != NONE && (d == k || self.dominates(d, k));
    }

    @always_inline
    pub(module) const fn remap_inst_ops(self: &Self, t0: Inst) Inst {
        let mut t = t0;
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            t.a = self.val(t.a);
        }
        if (m & lv::U_B) != 0 {
            t.b = self.val(t.b);
        }
        if (m & lv::U_C) != 0 {
            t.c = self.val(t.c);
        }
        return t;
    }

    fn speculate(self: &mut Self, b: &mut Body, k: u32, a: u32) {
        if a == k {
            return;
        }
        let ab = b.blocks[a as usize];
        for x in ab.start..ab.start + ab.len - 1 {
            b.insts[x as usize] = unguarded(self.remap_inst_ops(b.insts[x as usize]));
            self.moved[x as usize] = true;
            self.blk_of[x as usize] = k;
            self.hoisted.push(k as u64 << 32 | x as u64);
        }
    }
}

const fn slot_of_ptr(b: &Body, v0: Value) u32 {
    let mut v = v0;
    for _ in 0..8u32 {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return NONE;
        }
        let t = b.insts[v as usize];
        if t.op == O_SLOTADDR {
            return t.a;
        }
        if t.op != O_PTRADD {
            return NONE;
        }
        v = t.a;
    }
    return NONE;
}

const fn whole_slot_copy(b: &Body) bool {
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_MEMCPY && is_op(b, t.b, O_SLOTADDR) && int_bits(b, t.c) == Option::<u64>::Some(
            b.slots[b.insts[t.b as usize].a as usize].size,
        ) {
            return true;
        }
        if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && is_op(b, t.b, O_LOAD) {
            let ld = b.insts[t.b as usize];
            if (ld.aux & MEM_VOLATILE) == 0 {
                let s = slot_of_ptr(b, ld.a);
                let d = slot_of_ptr(b, t.a);
                if s != NONE && d != NONE && s != d {
                    return true;
                }
            }
        }
    }
    return false;
}

pub(module) const fn zero_store(pk: &Package, b: &Body, i: u32) bool {
    let t = b.insts[i as usize];
    return t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && type_bytes(b.type_of(t.b), pk.ptr_bytes) <= 8 && const_bits(
        b,
        t.b,
    ).unwrap_or(1) == 0;
}

pub(module) fn zero_window(pk: &Package, b: &Body, i: u32, end: u32, w: &mut Vector<(u32, i64, i64, bool)>) u32 {
    let a = b.insts[i as usize].a;
    w.truncate(0);
    let mut j = i;
    while j < end {
        let u = b.insts[j as usize];
        if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 && u.a == a {
            let lo = (u.c as i32) as i64;
            w.push((j, lo, lo + type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64, zero_store(pk, b, j)));
        } else if !pure_op(u.op) || is_tls_sym(pk, b, u) || u.op >= O_SDIV && u.op <= O_UREM {
            break;
        }
        j += 1;
    }
    return j;
}

pub(module) fn fill_ranges(
    b: &Body,
    a: Value,
    pairs: bool,
    inline: bool,
    w: &Vector<(u32, i64, i64, bool)>,
    z: &mut Vector<u64>,
    out: &mut Vector<(i64, i64, u32)>,
) {
    z.truncate(0);
    out.truncate(0);
    for x in 0..w.len() {
        let (_, lo, _, zero) = w[x];
        if zero {
            z.push((lo + (1i64 << 31)) as u64 << 32 | x as u64);
        }
    }
    z.sort();
    let mut s: usize = 0;
    while s < z.len() {
        let (q0, lo, h0, _) = w[(z[s] & 0xFFFFFFFF) as usize];
        let mut hi = h0;
        let mut first = q0;
        let mut e = s + 1;
        while e < z.len() {
            let (q, slo, shi, _) = w[(z[e] & 0xFFFFFFFF) as usize];
            if slo > hi {
                break;
            }
            hi = hi.max(shi);
            first = first.min(q);
            e += 1;
        }
        let mut crossed = false;
        let mut small = !pairs;
        for x in 0..w.len() {
            let (_, ol, oh, zero) = w[x];
            crossed = crossed || !zero && ol < hi && oh > lo;
            small = small || zero && ol >= lo && oh <= hi && oh - ol < 8;
        }
        let n = hi - lo;
        let big = n >= FILL_CALL || inline && n >= 256;
        if e - s >= 2 && n >= RUN_FILL && (n <= FILL_INLINE && inline || big || !pairs && inline) && (lo == 0 || !pairs || big || is_op(
            b,
            a,
            O_SLOTADDR,
        )) && !crossed && (small || big) {
            out.push((lo, hi, first));
        }
        s = e;
    }
}
