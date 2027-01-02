// LIR CFG, dominators, alias classes, escape/freeze analysis, and entry param slots.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::promote as *;
import lir::opt::walk_ifconv as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import ir::core as core;
import lir::verify as lv;
import lir::inline as il;
import ast::ast as ast;

extend Opt {
    pub(module) fn cfg(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.succ_at.truncate(0);
        self.succs.truncate(0);
        if nb == 1 {
            let t0 = term(b, 0);
            if t0.op != O_JMP && t0.op != O_BR && t0.op != O_SWITCH {
                self.succ_at.push(0);
                self.succ_at.push(0);
                self.rpo.truncate(0);
                self.rpo.push(0);
                self.cfg_cyclic = false;
                self.order.truncate(0);
                self.order.push(0);
                return;
            }
        }
        self.succ_at.reserve(nb + 1);
        for k in 0..nb {
            self.succ_at.push(self.succs.len() as u32);
            let t = term(b, k as u32);
            if t.op == O_BR {
                self.succs.push(b.edge_target(t.b));
                self.succs.push(b.edge_target(t.c));
            } else if t.op == O_JMP {
                self.succs.push(b.edge_target(t.a));
            } else if unlikely(t.op == O_SWITCH) {
                let nec = edge_count(t);
                for e in 0..nec {
                    self.succs.push(b.edge_target(edge_of(b, t, e)));
                }
            }
        }
        self.succ_at.push(self.succs.len() as u32);
        fill(&mut self.rpo, nb, NONE);
        self.cfg_cyclic = false;
        self.work.truncate(0);
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let x = self.stack.pop().unwrap();
            let k = (x >> 1) as usize;
            if (x & 1) != 0 {
                self.rpo[k] = 1;
                self.work.push(k as u32);
                continue;
            }
            if self.rpo[k] != NONE {
                continue;
            }
            self.rpo[k] = 0;
            self.stack.push(k as u64 << 1 | 1);
            for e in self.succ_at[k]..self.succ_at[k + 1] {
                let s = self.succs[e as usize];
                let sr = self.rpo[s as usize];
                if sr == NONE {
                    self.stack.push(s as u64 << 1);
                } else if sr == 0 {
                    self.cfg_cyclic = true;
                }
            }
        }
        self.order.truncate(0);
        let mut w = self.work.len();
        self.order.reserve(w);
        let mut i: u32 = 0;
        while w > 0 {
            w -= 1;
            let k = self.work[w];
            self.rpo[k as usize] = i;
            self.order.push(k);
            i += 1;
        }
    }

    pub(module) fn pred_lists(self: &mut Self, nb: usize) {
        fill(&mut self.pred_at, nb + 1, 0);
        for k in 0..nb {
            if self.rpo[k] != NONE {
                for e in self.succ_at[k]..self.succ_at[k + 1] {
                    self.pred_at[self.succs[e as usize] as usize + 1] += 1;
                }
            }
        }
        for k in 0..nb {
            self.pred_at[k + 1] += self.pred_at[k];
        }
        fill(&mut self.preds, self.pred_at[nb] as usize, 0);
        fill(&mut self.work, nb, 0);
        for k in 0..nb {
            if self.rpo[k] != NONE {
                for e in self.succ_at[k]..self.succ_at[k + 1] {
                    let s = self.succs[e as usize] as usize;
                    self.preds[(self.pred_at[s] + self.work[s]) as usize] = k as u32;
                    self.work[s] += 1;
                }
            }
        }
    }

    pub(module) fn operands(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        self.ops_at.truncate(0);
        self.ops_at.reserve(ni + 1);
        self.ops_arg.truncate(0);
        self.ops_arg.reserve(ni);
        self.ops.truncate(0);
        self.ops.reserve(ni * 2);
        fill(&mut self.blk_ops, b.blocks.len(), 0);
        self.rcall = false;
        self.counted = false;
        let mut body_ops: u32 = 0;
        let mut body_ext: u32 = 0;
        for q in 0..b.params.len() {
            body_ext |= ty_ext_flags(b.params[q]);
        }
        let mut cur_bk = NONE;
        let mut cur_mask: u32 = 0;
        for i in 0..ni {
            let fl = self.operands_of(b, i);
            body_ops |= fl;
            body_ext |= inst_ext_flags(b.insts[i]);
            let bk = self.blk_of[i];
            if bk == cur_bk {
                cur_mask |= fl;
            } else {
                if cur_bk != NONE {
                    self.blk_ops[cur_bk as usize] |= cur_mask;
                }
                cur_bk = bk;
                cur_mask = fl;
            }
        }
        if cur_bk != NONE {
            self.blk_ops[cur_bk as usize] |= cur_mask;
        }
        self.body_ops = body_ops;
        self.body_ext = body_ext;
        self.ops_at.push(self.ops.len() as u32);
    }

    pub(module) fn readers(self: &mut Self, b: &Body) {
        if self.counted {
            return;
        }
        self.counted = true;
        let ni = self.ops_at.len() - 1;
        fill(&mut self.icount, ni, 0);
        let ops_p = self.ops.as_slice();
        let ic_p = self.icount.as_mut_slice();
        for u in 0..self.ops.len() {
            let v = ops_p[u];
            if (v & VPARAM) != 0 {
                continue;
            }
            let x = (v & ~VFLAG) as usize;
            let c = ic_p[x];
            ic_p[x] = c + (c < 2) as u8;
        }
        if (self.body_ops & OF_OR) == 0 {
            self.in_or.truncate(0);
            return;
        }
        fill(&mut self.in_or, ni, false);
        let or_p = self.in_or.as_mut_slice();
        let nb = b.blocks.len().min(self.blk_ops.len());
        for k in 0..nb {
            if (self.blk_ops[k] & OF_OR) == 0 {
                continue;
            }
            let bk = b.blocks[k];
            let end = (bk.start + bk.len).min(ni as u32);
            for i in bk.start..end {
                if b.insts[i as usize].op != O_OR {
                    continue;
                }
                for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = ops_p[u as usize];
                    if (v & VPARAM) == 0 {
                        or_p[(v & ~VFLAG) as usize] = true;
                    }
                }
            }
        }
    }

    @always_inline
    pub(module) fn operands_of(self: &mut Self, b: &Body, i: usize) u32 {
        let t = b.insts[i];
        self.ops_at.push(self.ops.len() as u32);
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 && t.a != VNONE {
            self.ops.push(t.a);
        }
        if (m & lv::U_B) != 0 && t.b != VNONE {
            self.ops.push(t.b);
        }
        if (m & (lv::U_C | lv::U_POOL | lv::U_EDGE)) != 0 {
            self.operands_of_extra(b, t, m);
        } else {
            self.ops_arg.push(self.ops.len() as u32);
        }
        return op_flags(t.op);
    }

    @noinline
    fn operands_of_extra(self: &mut Self, b: &Body, t: Inst, m: u8) {
        if (m & lv::U_C) != 0 && t.c != VNONE {
            self.ops.push(t.c);
        }
        if (m & lv::U_POOL) != 0 {
            if t.op == O_CALL || t.op == O_CALLIND {
                let rt = b.pool[t.b as usize + 2];
                if (rt & AGG) != 0 && b.pool[(rt & ~AGG) as usize] <= 32 {
                    self.rcall = true;
                }
                let n = t.aux as usize;
                if n != 0 {
                    let s = t.c as usize;
                    self.ops.extend_from_slice(b.pool[s..s + n]);
                }
            } else {
                let n = t.b as usize;
                if n != 0 {
                    let s = t.a as usize;
                    self.ops.extend_from_slice(b.pool[s..s + n]);
                }
            }
        }
        self.ops_arg.push(self.ops.len() as u32);
        if (m & lv::U_EDGE) != 0 {
            let nec = edge_count(t);
            for e in 0..nec {
                let ed = edge_of(b, t, e);
                let na = b.edge_nargs(ed) as usize;
                if na != 0 {
                    let s = ed as usize + 2;
                    self.ops.extend_from_slice(b.pool[s..s + na]);
                }
            }
        }
    }

    pub(module) fn block_map(self: &mut Self, b: &Body) {
        fill(&mut self.pblock, b.params.len(), NONE);
        fill(&mut self.blk_of, b.insts.len(), NONE);
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                self.pblock[q as usize] = k as u32;
            }
            for i in bk.start..bk.start + bk.len {
                self.blk_of[i as usize] = k as u32;
            }
        }
    }

    pub(module) fn dominators(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let n = self.order.len();
        fill(&mut self.idom, nb, NONE);
        self.idom[0] = 0;
        fill(&mut self.work, n, NONE);
        self.work[0] = 0;
        let mut saw_back = false;
        let mut changed = true;
        let mut passes: usize = 0;
        while changed && passes <= nb {
            changed = false;
            passes += 1;
            for i in 1..n {
                let k = self.order[i] as usize;
                let p0 = self.pred_at[k];
                let p1 = self.pred_at[k + 1];
                let mut d = NONE;
                if p1 - p0 == 1 {
                    let qr = self.rpo[self.preds[p0 as usize] as usize];
                    if self.work[qr as usize] != NONE {
                        d = qr;
                    } else {
                        saw_back = true;
                    }
                } else {
                    for p in p0..p1 {
                        let qr = self.rpo[self.preds[p as usize] as usize];
                        if qr >= i as u32 {
                            saw_back = true;
                        }
                        if self.work[qr as usize] == NONE {
                            continue;
                        }
                        if d == NONE {
                            d = qr;
                        } else {
                            let mut a = d;
                            let mut c = qr;
                            while a != c {
                                while a > c {
                                    a = self.work[a as usize];
                                }
                                while c > a {
                                    c = self.work[c as usize];
                                }
                            }
                            d = a;
                        }
                    }
                }
                if d != self.work[i] {
                    self.work[i] = d;
                    changed = true;
                }
            }
            if passes == 1 && !saw_back {
                break;
            }
        }
        for i in 1..n {
            let d = self.work[i];
            if d != NONE {
                self.idom[self.order[i] as usize] = self.order[d as usize];
            }
        }
        self.dom_tree(nb);
    }

    pub(module) fn dom_tree(self: &mut Self, nb: usize) {
        fill(&mut self.kid_at, nb + 1, 0);
        for i in 1..self.order.len() {
            self.kid_at[self.idom[self.order[i] as usize] as usize + 1] += 1;
        }
        for k in 0..nb {
            self.kid_at[k + 1] += self.kid_at[k];
        }
        fill(&mut self.kids, self.order.len(), 0);
        fill(&mut self.work, nb, 0);
        for i in 1..self.order.len() {
            let k = self.order[i];
            let d = self.idom[k as usize] as usize;
            self.kids[(self.kid_at[d] + self.work[d]) as usize] = k;
            self.work[d] += 1;
        }
        fill(&mut self.dpre, nb, 0);
        fill(&mut self.dpost, nb, 0);
        let mut pre: u32 = 0;
        let mut post: u32 = 0;
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let x = self.stack.pop().unwrap();
            let k = (x >> 1) as usize;
            if (x & 1) != 0 {
                self.dpost[k] = post;
                post += 1;
                continue;
            }
            self.dpre[k] = pre;
            pre += 1;
            self.stack.push(k as u64 << 1 | 1);
            for c in self.kid_at[k]..self.kid_at[k + 1] {
                self.stack.push(self.kids[c as usize] as u64 << 1);
            }
        }
    }

    // Computes alias classes (`CL_NOALIAS`, inlined `Body.scopes`, `ALLOC_FRESH`, and non-escaping slots).
    // Scope classes apply only inside their inlined copy and for loops outside the scope's roots.
    pub(module) fn classes(self: &mut Self, pk: &Package, b: &Body) {
        let ni = b.insts.len();
        let mut has_write = false;
        let mut has_mem = false;
        if (self.body_ops & OF_CLASSES_MEM) != 0 && (self.body_ops & OF_MEM_WRITE) != 0 {
            for k in 0..b.blocks.len() {
                if (self.blk_ops[k] & (OF_CLASSES_MEM | OF_MEM_WRITE)) == 0 {
                    continue;
                }
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    let fl = op_flags(t.op);
                    if (fl & (OF_CLASSES_MEM | OF_MEM_WRITE)) == 0 {
                        continue;
                    }
                    if (fl & OF_PRIVATE_OP) != 0 && self.private(t) {
                        continue;
                    }
                    if (fl & OF_CLASSES_MEM) != 0 {
                        has_mem = true;
                    }
                    if (fl & OF_MEM_WRITE) != 0 && self.writes_inst(pk, b, t) {
                        has_write = true;
                    }
                    if has_write && has_mem {
                        break;
                    }
                }
                if has_write && has_mem {
                    break;
                }
            }
        }
        if !has_write || !has_mem {
            fill(&mut self.icls, ni, CL_OTHER);
            fill(&mut self.pcls, b.params.len(), CL_OTHER);
            self.sbits = 0;
            self.fbits = 0;
            self.obits = 0;
            self.imem.truncate(0);
            self.oload.truncate(0);
            self.ostore.truncate(0);
            self.oload_pins.truncate(0);
            return;
        }
        // Seed disjoint base classes (noalias params, sret, slots, fresh allocs, owned fields, scopes).
        fill(&mut self.csite, CL_MANY as usize, NONE);
        fill(&mut self.croot, CL_MANY as usize, NONE);
        self.sbits = 0;
        self.fbits = 0;
        self.obits = 0;
        self.imem.truncate(0);
        let e = b.blocks[0];
        self.cnext = e.param_len;
        let mut seeds: u64 = 0;
        for k in 0..b.refs.len() {
            if (b.refs[k] & REF_NOALIAS) != 0 && k < (CL_FROZEN - CL_NOALIAS) as usize && k < e.param_len as usize {
                seeds |= 1u64 << k as u64;
            }
        }
        let np = b.pool[b.sig as usize];
        if (b.pool[b.sig as usize + 2] & AGG) != 0 && np < (CL_FROZEN - CL_NOALIAS) as u32 && np < e.param_len as u32 {
            seeds |= 1u64 << np as u64;
        }
        let use_slots = b.slots.len() != 0 && (self.body_ops & OF_SLOTADDR) != 0;
        let mut early: u64 = 0;
        if use_slots {
            fill(&mut self.sclass, b.slots.len(), NONE);
            early = self.slot_seeds(b, self.cnext, true);
            self.cnext += early.count_ones() as u32;
            seeds |= early;
        }
        let mut fresh: u64 = if (self.body_ops & OF_CALL) != 0 {
            self.fresh_seeds(pk, b)
        } else {
            0
        };
        let owned: u64 = if b.owned.len() != 0 && (self.body_ops & OF_LOAD) != 0 {
            self.owned_seeds(pk, b, seeds, self.cnext, &mut fresh)
        } else {
            self.oload.truncate(0);
            self.ostore.truncate(0);
            self.oload_pins.truncate(0);
            0
        };
        seeds |= fresh | owned;
        let mut cand: u64 = 0;
        if b.scopes.len() != 0 {
            cand = self.scope_seeds(b, seeds);
        }
        seeds |= cand;
        let late: u64 = if use_slots {
            self.slot_seeds(b, self.cnext, false)
        } else {
            0
        };
        seeds |= late;
        self.view_pins.truncate(0);
        if seeds != 0 && any_inner(b) {
            let mut vesc: u64 = 0;
            for i in 0..ni {
                let t = b.insts[i];
                let op = t.op;
                let u0 = self.ops_at[i];
                for u in 0..self.ops_at[i + 1] - u0 {
                    let v = self.ops[(u0 + u) as usize];
                    let k = entry_param(b, v);
                    if k < 63 && inner(b, k) && !(op == O_LOAD && u == 0 && t.a == v) {
                        vesc |= 1u64 << k as u64;
                    }
                }
                if op == O_LOAD && t.ty == T_PTR && t.c == 0 {
                    let k = entry_param(b, t.a);
                    if k < 64 && (seeds >> k as u64 & 1) != 0 && inner(b, k) {
                        self.view_pins.push(i as u64 << 32 | k as u64);
                    }
                }
            }
            seeds &= ~vesc;
        }
        if seeds == 0 {
            fill(&mut self.icls, ni, CL_OTHER);
            fill(&mut self.pcls, b.params.len(), CL_OTHER);
            self.sbits = 0;
            return;
        }
        // Propagate class membership through pointer arithmetic/selects and prune escaped classes.
        self.cf_work.truncate(0);
        self.slot_pins.truncate(0);
        self.esc_work.truncate(0);
        let has_slots = (early | late) != 0;
        if self.order.len() == b.blocks.len() {
            let scan_mask = OF_PTRADD | OF_SELECT | OF_ESC_CHECK;
            for o in 0..self.order.len() {
                let k = self.order[o] as usize;
                let bk = b.blocks[k];
                if (self.blk_ops[k] & scan_mask) != 0 {
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        let fl = op_flags(t.op);
                        if unlikely((fl & scan_mask) != 0) {
                            if (fl & (OF_PTRADD | OF_SELECT)) != 0 {
                                if t.op == O_PTRADD || t.ty == T_PTR {
                                    self.cf_work.push(i);
                                }
                            } else {
                                self.classify_esc_inst(b, i, t, fl, has_slots);
                            }
                        }
                    }
                }
                self.note_ptr_edges(b, bk.start + bk.len - 1);
            }
        } else {
            for o in 0..self.order.len() {
                let k = self.order[o] as usize;
                let bk = b.blocks[k];
                if (self.blk_ops[k] & (OF_PTRADD | OF_SELECT)) != 0 {
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        if t.op == O_PTRADD || t.op == O_SELECT && t.ty == T_PTR {
                            self.cf_work.push(i);
                        }
                    }
                }
                self.note_ptr_edges(b, bk.start + bk.len - 1);
            }
            if (self.body_ops & OF_ESC_CHECK) != 0 {
                for i in 0..ni {
                    let t = b.insts[i];
                    let fl = op_flags(t.op);
                    if (fl & OF_ESC_CHECK) != 0 {
                        self.classify_esc_inst(b, i as u32, t, fl, has_slots);
                    }
                }
            }
        }
        for _ in 0..CL_MANY {
            if seeds == 0 || !self.class_flow(b, seeds, fresh) {
                fill(&mut self.icls, ni, CL_OTHER);
                fill(&mut self.pcls, b.params.len(), CL_OTHER);
                self.sbits = 0;
                return;
            }
            let mut kept = seeds & ~self.escaped(pk, b, cand << 1, fresh << 1);
            for idx in 0..(CL_FROZEN - CL_NOALIAS) as u64 {
                if (owned >> idx & 1) != 0 && (kept >> self.oparam[idx as usize] as u64 & 1) == 0 {
                    kept &= ~(1u64 << idx);
                }
            }
            if kept == seeds {
                self.sbits = (seeds & cand) << 1;
                self.fbits = (seeds & fresh) << 1;
                self.obits = (seeds & owned) << 1;
                return;
            }
            seeds = kept;
        }
        assert(false, "opt: the escape passes do not settle");
    }

    @noinline
    fn scope_seeds(self: &mut Self, b: &Body, params: u64) u64 {
        let ni = b.insts.len();
        fill(&mut self.cgroup, CL_MANY as usize, NONE);
        let first = self.cnext;
        let mut next = first;
        let mut out: u64 = 0;
        fill(&mut self.sgroup, b.scopes.len(), NONE);
        for x in 0..b.scopes.len() {
            let sc = b.scopes[x];
            let r = sc.root;
            let blk = if r == VNONE {
                NONE
            } else if (r & VPARAM) != 0 {
                self.pblock[(r & ~VPARAM) as usize]
            } else {
                self.blk_of[(r & ~VFLAG) as usize]
            };
            let k = entry_param(b, r);
            let mut idx = NONE;
            for c in CL_NOALIAS as u32 + first..CL_NOALIAS as u32 + next {
                if self.csite[c as usize] == sc.site && self.cgroup[c as usize] == sc.group {
                    idx = c - CL_NOALIAS as u32;
                }
            }
            if idx == NONE && next < (CL_FROZEN - CL_NOALIAS) as u32 {
                idx = next;
                next += 1;
                out |= 1u64 << idx as u64;
                self.csite[(CL_NOALIAS as u32 + idx) as usize] = sc.site;
                self.cgroup[(CL_NOALIAS as u32 + idx) as usize] = sc.group;
                self.croot[(CL_NOALIAS as u32 + idx) as usize] = blk;
            }
            self.sgroup[x] = idx;
            self.cnext = next;
            let is_excl_slot = r != VNONE && (r & (VPARAM | VFLAG)) == 0 && b.insts[r as usize].op == O_SLOTADDR && b.insts[r as usize].a as usize < self.sclass.len() && self.sclass[b.insts[r as usize].a as usize] != NONE && (params >> self.sclass[b.insts[r as usize].a as usize] as u64 & 1) != 0;
            if idx != NONE && (blk == NONE || self.croot[(CL_NOALIAS as u32 + idx) as usize] != blk || k < 64 && (params >> k as u64 & 1) != 0 || is_excl_slot) {
                out &= ~(1u64 << idx as u64);
            }
        }
        let mut root_of = [VNONE; CL_MANY as usize];
        let mut multi_of = [false; CL_MANY as usize];
        for x in 0..b.scopes.len() {
            let idx = self.sgroup[x];
            let r = b.scopes[x].root;
            if idx == NONE || (out >> idx as u64 & 1) == 0 {
                continue;
            }
            let c = (CL_NOALIAS as u32 + idx) as usize;
            if r == VNONE {
                multi_of[c] = true;
            } else if root_of[c] == VNONE {
                root_of[c] = r;
            } else if root_of[c] != r {
                multi_of[c] = true;
            }
        }
        self.sroots.truncate(0);
        for x in 0..b.scopes.len() {
            let r = b.scopes[x].root;
            if self.sgroup[x] != NONE && r != VNONE {
                self.sroots.push(r as u64 << 32 | self.sgroup[x] as u64);
            }
        }
        self.sroots.sort();
        for q in 1..self.sroots.len() {
            let (lo, hi) = (self.sroots[q - 1], self.sroots[q]);
            if lo >> 32 == hi >> 32 && lo != hi {
                let ilo = (lo & 0xFFFFFFFF) as u32;
                let ihi = (hi & 0xFFFFFFFF) as u32;
                let clo = (CL_NOALIAS as u32 + ilo) as usize;
                let chi = (CL_NOALIAS as u32 + ihi) as usize;
                if (out >> ilo as u64 & 1) != 0 && (out >> ihi as u64 & 1) != 0 && !multi_of[clo] && !multi_of[chi] && self.croot[clo] == self.croot[chi] {
                    for x in 0..b.scopes.len() {
                        if self.sgroup[x] == ihi {
                            self.sgroup[x] = ilo;
                        }
                    }
                    out &= ~(1u64 << ihi as u64);
                    self.sroots[q] = lo;
                } else {
                    out &= ~(1u64 << ilo as u64) & ~(1u64 << ihi as u64);
                }
            }
        }
        if out == 0 || b.inl.len() != ni {
            return 0;
        }
        fill(&mut self.site_cls, b.lines.len(), 0);
        for x in 0..b.scopes.len() {
            let idx = self.sgroup[x];
            if idx != NONE && (out >> idx as u64 & 1) != 0 {
                let c = CL_NOALIAS + idx as u8;
                self.site_cls[b.scopes[x].site as usize] |= class_bit(c);
            }
        }
        fill(&mut self.imem, ni, 0);
        for i in 0..ni {
            self.imem[i] = self.site_cls[b.inl[i] as usize];
        }
        return out;
    }

    fn slot_seeds(self: &mut Self, b: &Body, start: u32, looped: bool) u64 {
        let ns = b.slots.len().min(self.pesc.len());
        let top: u32 = CL_FROZEN - CL_NOALIAS;
        if ns == 0 || start >= top || self.pder.len() == 0 {
            return 0;
        }
        let mut any_esc = false;
        for k in 0..ns {
            if self.pesc[k] && self.sclass[k] == NONE {
                any_esc = true;
                break;
            }
        }
        if !any_esc {
            return 0;
        }
        let mut out: u64 = 0;
        let mut next = start;
        let end = ast::pick(looped, (start + SLOT_LOOP_CLASSES).min(top), top);
        if looped {
            if self.lbs.len() == 0 {
                return 0;
            }
            fill(&mut self.sloop, ns, false);
            for bk_i in 0..b.blocks.len() {
                if self.inner[bk_i] == NONE || (self.blk_ops[bk_i] & OF_LOAD) == 0 {
                    continue;
                }
                let bk = b.blocks[bk_i];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_LOAD && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.pder[t.a as usize] != NONE {
                        let k = self.pder[t.a as usize] as usize;
                        if k < ns {
                            self.sloop[k] = true;
                        }
                    }
                }
            }
        }
        for k in 0..ns {
            if next >= end {
                break;
            }
            if self.pesc[k] && self.sclass[k] == NONE && (!looped || self.sloop[k]) {
                self.sclass[k] = next;
                out |= 1u64 << next as u64;
                next += 1;
            }
        }
        return out;
    }

    @noinline
    fn fresh_seeds(self: &mut Self, pk: &Package, b: &Body) u64 {
        fill(&mut self.fcall, CL_MANY as usize, NONE);
        let mut out: u64 = 0;
        let mut next = self.cnext;
        for bk_i in 0..b.blocks.len() {
            if next >= (CL_FROZEN - CL_NOALIAS) as u32 {
                break;
            }
            if (self.blk_ops[bk_i] & OF_CALL) == 0 {
                continue;
            }
            let bk = b.blocks[bk_i];
            for i in bk.start..bk.start + bk.len {
                if next >= (CL_FROZEN - CL_NOALIAS) as u32 {
                    break;
                }
                let t = b.insts[i as usize];
                if t.op == O_CALL && t.ty == T_PTR && call_alloc(pk, b, t) == ALLOC_FRESH {
                    self.fcall[next as usize] = i;
                    out |= 1u64 << next as u64;
                    next += 1;
                }
            }
        }
        self.cnext = next;
        return out;
    }

    fn owned_seeds(self: &mut Self, pk: &Package, b: &Body, params: u64, start: u32, fresh: &mut u64) u64 {
        self.oload.truncate(0);
        self.ostore.truncate(0);
        self.oload_pins.truncate(0);
        if b.owned.len() == 0 || start >= (CL_FROZEN - CL_NOALIAS) as u32 {
            return 0;
        }
        let mut active_params: u64 = 0;
        for x in 0..b.owned.len() {
            let k = (b.owned[x] >> 32) as u32;
            if k < 64 && (params >> k as u64 & 1) != 0 && !inner(b, k) {
                active_params |= 1u64 << k as u64;
            }
        }
        if active_params == 0 {
            return 0;
        }
        return self.owned_seeds_slow(pk, b, active_params, start, fresh);
    }

    @noinline
    fn owned_seeds_init_oder(self: &mut Self, ni: usize) {
        fill(&mut self.oder, ni, NONE);
        if self.ooffs.len() < ni {
            self.ooffs.resize_default(ni);
        }
    }

    @noinline
    fn owned_seeds_unreach(self: &mut Self, b: &Body, active_params: u64) {
        let ni = b.insts.len();
        fill(&mut self.oder, ni, NONE);
        fill(&mut self.ooffs, ni, OFF_ANY);
        for _ in 0..ni + 1 {
            let mut changed = false;
            let mut ahead = false;
            for i in 0..ni {
                let t = b.insts[i];
                if t.op != O_PTRADD || self.oder[i] != NONE {
                    continue;
                }
                let (k, o) = self.param_at(b, t.a);
                if k == NONE || k >= 64 || (active_params >> k as u64 & 1) == 0 {
                    ahead = ahead || (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize > i && b.insts[t.a as usize].op == O_PTRADD;
                    continue;
                }
                let n = if t.b == VNONE {
                    Option::<u64>::Some(0)
                } else {
                    int_bits(b, t.b)
                };
                self.oder[i] = k;
                self.ooffs[i] = if o == OFF_ANY || n.is_none() {
                    OFF_ANY
                } else {
                    o + n.unwrap() as i64 * scale_of(t) as i64 + (t.c as i32) as i64
                };
                changed = true;
            }
            if !changed || !ahead {
                break;
            }
        }
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_LOAD && t.ty == T_PTR {
                let (k, o) = self.param_at(b, t.a);
                if k != NONE && k < 64 && (active_params >> k as u64 & 1) != 0 && o != OFF_ANY {
                    let at = o + (t.c as i32) as i64;
                    if at >= 0 && at <= 0xFFFFFFFF {
                        self.okeys.push(k as u64 << 32 | at as u64);
                    }
                }
            }
        }
    }

    // Scans all instructions to bind loads/stores of owned pointer fields (`Body.owned`) to their
    // owning parameter class and invalidates any owned field whose base pointer escapes or aliases
    // an opaque call/offset write. Returns the bitmask of surviving owned-field classes.
    @noinline
    fn owned_seeds_scan(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        out: u64,
        oder_init: bool,
        ep0: u32,
        ep1: u32,
        fresh: &mut u64,
    ) u64 {
        let ni = b.insts.len();
        fill(&mut self.oload, ni, NONE);
        fill(&mut self.ostore, ni, NONE);
        if unlikely(self.opmask.len() < 64) {
            self.opmask.resize_default(64);
        }
        let mut active_out: u64 = 0;
        let mut om = out;
        while om != 0 {
            let idx = om.trailing_zeros();
            om &= om - 1;
            let pk_i = self.oparam[idx];
            self.opmask[pk_i as usize] |= 1u64 << idx as u64;
            active_out |= 1u64 << pk_i as u64;
        }
        let mut lost: u64 = 0;
        let mut gone: u64 = 0;
        let insts = b.insts.as_slice();
        for i in 0..ni {
            let t = insts[i];
            let op = t.op;
            if (op_flags(op) & OF_OWNED_SKIP) != 0 {
                continue;
            }
            let u0 = self.ops_at[i];
            let u1 = self.ops_at[i + 1];
            for u in u0..u1 {
                let v = self.ops[u as usize];
                if (v & VFLAG) != 0 || v == VNONE {
                    continue;
                }
                let mut k = NONE;
                let mut o: i64 = 0;
                if (v & VPARAM) != 0 {
                    let p = v & ~VPARAM;
                    if p >= ep0 && p < ep1 {
                        k = p - ep0;
                    }
                } else if oder_init {
                    k = self.oder[v as usize];
                    if k != NONE {
                        o = self.ooffs[v as usize];
                    }
                }
                if k == NONE || (active_out >> k as u64 & 1) == 0 {
                    continue;
                }
                let addr = op == O_LOAD && t.a == v && u == u0 || op == O_STORE && t.a == v && t.b != v || op == O_PTRADD && t.a == v && t.b != v || op == O_ICMP;
                if !addr && op != O_CALL {
                    lost |= 1u64 << k as u64;
                    continue;
                }
                if op == O_CALL {
                    let cfx = self.call_fx(pk, b, t);
                    let can_leak = (cfx & (FX_WRITE | FX_ARG)) != 0 || t.ty == T_PTR || t.ty != T_NONE && !is_float(
                        t.ty,
                    ) && type_bytes(t.ty, pk.ptr_bytes) >= pk.ptr_bytes;
                    if can_leak {
                        let q = u - u0;
                        let sy = pk.syms[b.syms[t.a as usize] as usize].span;
                        let s = if sy != NONE && q as u64 < pk.spans[sy as usize] {
                            pk.spans[(sy + 1 + q) as usize]
                        } else {
                            SPAN_ANY
                        };
                        if s != SPAN_NONE {
                            let known = s != SPAN_ANY && o != OFF_ANY;
                            let mut m = self.opmask[k as usize];
                            while m != 0 {
                                let idx = m.trailing_zeros();
                                m &= m - 1;
                                let f = self.ooff[idx] as i64;
                                if !known || span_lo(s) + o < f + pk.ptr_bytes as i64 && f < span_hi(s) + o {
                                    gone |= 1u64 << idx as u64;
                                }
                            }
                        }
                    }
                    continue;
                }
                if !addr || op != O_LOAD && op != O_STORE {
                    continue;
                }
                let ty = if op == O_LOAD {
                    t.ty
                } else {
                    b.type_of(t.b)
                };
                if o == OFF_ANY {
                    if ty == T_PTR || is_vec(ty) {
                        gone |= self.opmask[k as usize];
                    }
                    continue;
                }
                let at = o + (t.c as i32) as i64;
                let n = type_bytes(ty, 8) as i64;
                let mut m = self.opmask[k as usize];
                while m != 0 {
                    let idx = m.trailing_zeros();
                    m &= m - 1;
                    let f = self.ooff[idx] as i64;
                    if at == f && op == O_LOAD && ty == T_PTR {
                        if self.oload[i] == NONE {
                            self.oload_pins.push(i as u32);
                        }
                        self.oload[i] = idx as u32;
                    } else if at == f && op == O_STORE && ty == T_PTR {
                        let sv = t.b;
                        let is_const = sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && insts[sv as usize].op == O_ICONST;
                        let is_fresh = sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && insts[sv as usize].op == O_CALL && call_alloc(
                            pk,
                            b,
                            insts[sv as usize],
                        ) == ALLOC_FRESH;
                        if is_const {
                            self.ostore[i] = idx as u32;
                        } else if is_fresh {
                            let prev = self.oload[sv as usize];
                            if prev == NONE || prev == idx as u32 {
                                if prev == NONE {
                                    self.oload_pins.push(sv);
                                }
                                self.oload[sv as usize] = idx as u32;
                                self.ostore[i] = idx as u32;
                                let mut fm = *fresh;
                                while fm != 0 {
                                    let fi = fm.trailing_zeros();
                                    fm &= fm - 1;
                                    if self.fcall[fi] == sv {
                                        *fresh &= ~(1u64 << fi as u64);
                                        break;
                                    }
                                }
                            } else {
                                gone |= 1u64 << idx as u64 | 1u64 << prev as u64;
                            }
                        } else {
                            gone |= 1u64 << idx as u64;
                        }
                    } else if at < f + 8 && f < at + n {
                        gone |= 1u64 << idx as u64;
                    }
                }
            }
        }
        let mut lm = lost & active_out;
        while lm != 0 {
            let k = lm.trailing_zeros();
            lm &= lm - 1;
            gone |= self.opmask[k];
        }
        let mut cm = active_out;
        while cm != 0 {
            let k = cm.trailing_zeros();
            cm &= cm - 1;
            self.opmask[k] = 0;
        }
        return out & ~gone;
    }

    @noinline
    fn owned_seeds_slow(self: &mut Self, pk: &Package, b: &Body, active_params: u64, start: u32, fresh: &mut u64) u64 {
        let ni = b.insts.len();
        let e0 = b.blocks[0];
        let ep0 = e0.param_start;
        let ep1 = ep0 + e0.param_len.min(64);
        let mut oder_init = false;
        self.okeys.truncate(0);
        if likely(self.order.len() == b.blocks.len()) {
            let insts = b.insts.as_slice();
            for o in 0..self.order.len() {
                let k = self.order[o] as usize;
                if (self.blk_ops[k] & (OF_PTRADD | OF_LOAD)) == 0 {
                    continue;
                }
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    let t = insts[i as usize];
                    if unlikely(t.op == O_PTRADD || t.op == O_LOAD && t.ty == T_PTR) {
                        let mut pk_k = NONE;
                        let mut off: i64 = 0;
                        let a = t.a;
                        if (a & VPARAM) != 0 && (a & VFLAG) == 0 && a != VNONE {
                            let p = a & ~VPARAM;
                            if p >= ep0 && p < ep1 && (active_params >> (p - ep0) as u64 & 1) != 0 {
                                pk_k = p - ep0;
                            }
                        } else if oder_init && (a & (VPARAM | VFLAG)) == 0 && a != VNONE {
                            pk_k = self.oder[a as usize];
                            if pk_k != NONE {
                                off = self.ooffs[a as usize];
                            }
                        }
                        if pk_k != NONE {
                            if t.op == O_PTRADD {
                                if !oder_init {
                                    self.owned_seeds_init_oder(ni);
                                    oder_init = true;
                                }
                                let n = if t.b == VNONE {
                                    Option::<u64>::Some(0)
                                } else {
                                    int_bits(b, t.b)
                                };
                                self.oder[i as usize] = pk_k;
                                self.ooffs[i as usize] = if off == OFF_ANY || n.is_none() {
                                    OFF_ANY
                                } else {
                                    off + n.unwrap() as i64 * scale_of(t) as i64 + (t.c as i32) as i64
                                };
                            } else if off != OFF_ANY {
                                let at = off + (t.c as i32) as i64;
                                if at >= 0 && at <= 0xFFFFFFFF {
                                    self.okeys.push(pk_k as u64 << 32 | at as u64);
                                }
                            }
                        }
                    }
                }
            }
        } else {
            self.owned_seeds_unreach(b, active_params);
            oder_init = true;
        }
        if self.okeys.len() == 0 {
            return 0;
        }
        self.okeys.sort();
        fill(&mut self.oparam, CL_MANY as usize, NONE);
        fill(&mut self.ooff, CL_MANY as usize, 0);
        let mut out: u64 = 0;
        let mut next = start;
        for x in 0..b.owned.len() {
            let k = (b.owned[x] >> 32) as u32;
            if next >= (CL_FROZEN - CL_NOALIAS) as u32 {
                break;
            }
            if k < 64 && (active_params >> k as u64 & 1) != 0 && self.okeys.binary_search(&b.owned[x]).is_ok() {
                self.oparam[next as usize] = k;
                self.ooff[next as usize] = b.owned[x] as u32;
                out |= 1u64 << next as u64;
                next += 1;
            }
        }
        if out == 0 {
            return 0;
        }
        self.cnext = next;
        return self.owned_seeds_scan(pk, b, out, oder_init, ep0, ep1, fresh);
    }

    const fn param_at(self: &Self, b: &Body, v: Value) (u32, i64) {
        let k = entry_param(b, v);
        if k != NONE {
            return (k, 0i64);
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= self.oder.len() {
            return (NONE, 0i64);
        }
        return (self.oder[v as usize], self.ooffs[v as usize]);
    }

    pub(module) const fn member(self: &Self, i: u32) u64 {
        return if i as usize < self.imem.len() {
            self.imem[i as usize]
        } else {
            0u64
        };
    }

    pub(module) const fn acc(self: &Self, b: &Body, i: u32, a: Value) u8 {
        let c = self.class(a);
        if c < CL_MANY && (class_bit(c) & self.sbits) != 0 {
            return self.base_at(c, self.member(i), self.sbits);
        }
        let m = self.member(i) & self.sbits;
        if m == 0 {
            return c;
        }
        return self.acc_root(b, a, c, m);
    }

    const fn acc_root(self: &Self, b: &Body, a: Value, c: u8, m: u64) u8 {
        let (base, _) = address_of(b, a);
        let mut left = m & ~class_bit(CL_OTHER);
        while left != 0 {
            let s = left.trailing_zeros();
            if self.smulti[s] || self.sroot[s] == base {
                return s as u8;
            }
            left &= left - 1;
        }
        return c;
    }

    pub(module) const fn base_at(self: &Self, c: u8, m: u64, scoped: u64) u8 {
        let mut x = c;
        for _ in 0..CL_MANY {
            if x >= CL_MANY {
                return CL_MANY;
            }
            if (class_bit(x) & scoped) == 0 || (m & class_bit(x)) != 0 {
                return x;
            }
            x = self.cbase[x as usize];
        }
        return CL_MANY;
    }

    pub(module) const fn loop_acc(self: &Self, i: u32, h: u32) u8 {
        let c = if i as usize < self.acls.len() {
            self.acls[i as usize]
        } else {
            CL_MANY
        };
        if c < CL_MANY && (class_bit(c) & self.sbits) != 0 && (self.croot[c as usize] == NONE || self.in_loop(
            h,
            self.croot[c as usize],
        )) {
            return CL_MANY;
        }
        return c;
    }

    @noinline
    fn class_flow(self: &mut Self, b: &Body, seeds: u64, fresh: u64) bool {
        let e = b.blocks[0];
        fill(&mut self.icls, b.insts.len(), CL_OTHER);
        for w in 0..self.cf_work.len() {
            let x = self.cf_work[w];
            if (x & CF_EDGES) == 0 {
                self.icls[x as usize] = CL_UNSET;
            }
        }
        fill(&mut self.pcls, b.params.len(), CL_UNSET);
        for q in e.param_start..e.param_start + e.param_len as u32 {
            let k = q - e.param_start;
            self.pcls[q as usize] = if k < 64 && (seeds >> k as u64 & 1) != 0 && !inner(b, k) {
                CL_NOALIAS + k as u8
            } else {
                CL_OTHER
            };
        }
        fill(&mut self.ipin, b.insts.len(), false);
        fill(&mut self.ppin, b.params.len(), false);
        for x in 0..b.scopes.len() {
            let idx = self.sgroup[x];
            let r = b.scopes[x].root;
            if idx == NONE || (seeds >> idx as u64 & 1) == 0 || r == VNONE || (r & VFLAG) != 0 {
                continue;
            }
            let c = CL_NOALIAS + idx as u8;
            if (r & VPARAM) != 0 {
                if !self.ppin[(r & ~VPARAM) as usize] {
                    self.pcls[(r & ~VPARAM) as usize] = c;
                    self.ppin[(r & ~VPARAM) as usize] = true;
                }
            } else if !self.ipin[r as usize] {
                self.icls[r as usize] = c;
                self.ipin[r as usize] = true;
            }
        }
        for idx in 0..(CL_FROZEN - CL_NOALIAS) as u32 {
            if ((seeds & fresh) >> idx as u64 & 1) != 0 {
                let i = self.fcall[idx as usize] as usize;
                self.icls[i] = CL_NOALIAS + idx as u8;
                self.ipin[i] = true;
            }
        }
        for q in 0..self.slot_pins.len() {
            let i = self.slot_pins[q] as usize;
            let sc = self.sclass[b.insts[i].a as usize];
            if (seeds >> sc as u64 & 1) != 0 {
                self.icls[i] = CL_NOALIAS + sc as u8;
                self.ipin[i] = true;
            }
        }
        for q in 0..self.oload_pins.len() {
            let i = self.oload_pins[q] as usize;
            let idx = self.oload[i];
            if idx != NONE && (seeds >> idx as u64 & 1) != 0 {
                self.icls[i] = CL_NOALIAS + idx as u8;
                self.ipin[i] = true;
            }
        }
        for q in 0..self.view_pins.len() {
            let vp = self.view_pins[q];
            let k = vp as u32;
            if (seeds >> k as u64 & 1) != 0 {
                self.icls[(vp >> 32) as usize] = CL_NOALIAS + k as u8;
            }
        }
        for _ in 0..CLASS_ROUNDS {
            let mut changed = false;
            for w in 0..self.cf_work.len() {
                let x = self.cf_work[w];
                if (x & CF_EDGES) != 0 {
                    let ti = (x & ~CF_EDGES) as usize;
                    let term = b.insts[ti];
                    let nec = edge_count(term);
                    for e in 0..nec {
                        let ed = edge_of(b, term, e);
                        let ps = b.blocks[b.edge_target(ed) as usize].param_start as usize;
                        let na = b.edge_nargs(ed);
                        for q in 0..na {
                            let pq = ps + q as usize;
                            if b.params[pq] != T_PTR {
                                continue;
                            }
                            let c = join(self.pcls[pq], self.class(b.edge_arg(ed, q)));
                            if c != self.pcls[pq] && !self.ppin[pq] {
                                self.pcls[pq] = c;
                                changed = true;
                            }
                        }
                    }
                    continue;
                }
                let t = b.insts[x as usize];
                let c = if t.op == O_PTRADD {
                    self.class(t.a)
                } else {
                    join(self.class(t.b), self.class(t.c))
                };
                if c != self.icls[x as usize] && !self.ipin[x as usize] {
                    self.icls[x as usize] = c;
                    changed = true;
                }
            }
            if !changed {
                for w in 0..self.cf_work.len() {
                    let x = self.cf_work[w];
                    if (x & CF_EDGES) == 0 && self.icls[x as usize] == CL_UNSET {
                        self.icls[x as usize] = CL_OTHER;
                    }
                }
                for q in 0..self.pcls.len() {
                    if self.pcls[q] == CL_UNSET {
                        self.pcls[q] = CL_OTHER;
                    }
                }
                self.root_bases(b, seeds);
                return true;
            }
        }
        return false;
    }

    fn root_bases(self: &mut Self, b: &Body, seeds: u64) {
        fill(&mut self.cbase, CL_MANY as usize, CL_UNSET);
        fill(&mut self.sroot, CL_MANY as usize, VNONE);
        fill(&mut self.smulti, CL_MANY as usize, false);
        for x in 0..b.scopes.len() {
            let idx = self.sgroup[x];
            let r = b.scopes[x].root;
            if idx == NONE || (seeds >> idx as u64 & 1) == 0 || r == VNONE || (r & VFLAG) != 0 {
                continue;
            }
            let s = CL_NOALIAS as usize + idx as usize;
            self.cbase[s] = join(self.cbase[s], self.unpinned(b, r, seeds));
            let (base, _) = address_of(b, r);
            if base != r {
                self.smulti[s] = self.smulti[s] || self.sroot[s] != VNONE && self.sroot[s] != base;
                self.sroot[s] = base;
            }
        }
    }

    const fn unpinned(self: &Self, b: &Body, r: Value, seeds: u64) u8 {
        if (r & VPARAM) != 0 {
            let k = entry_param(b, r);
            if k == NONE {
                return CL_MANY;
            }
            if k < 64 && (seeds >> k as u64 & 1) != 0 && !inner(b, k) {
                return CL_NOALIAS + k as u8;
            }
            return CL_OTHER;
        }
        let t = b.insts[r as usize];
        if t.op == O_SLOTADDR && t.a as usize < self.sclass.len() {
            let sc = self.sclass[t.a as usize];
            if sc != NONE && (seeds >> sc as u64 & 1) != 0 {
                return CL_NOALIAS + sc as u8;
            }
        }
        if t.op == O_PTRADD {
            return self.class(t.a);
        }
        if t.op == O_SELECT {
            return join(self.class(t.b), self.class(t.c));
        }
        return CL_OTHER;
    }

    const fn escape_bits(self: &Self, c: u8, foreign: u64) u64 {
        let mut x = c;
        for _ in 0..CL_MANY {
            if x >= CL_MANY || (class_bit(x) & foreign) == 0 {
                return class_bit(x) & ~foreign;
            }
            x = self.cbase[x as usize];
        }
        return class_bit(CL_MANY) & ~foreign;
    }

    const fn exact_many_escape(self: &Self, b: &Body, v0: Value, foreign: u64) u64 {
        let mut stk: [Value; 64] = [VNONE; 64];
        let mut seen: [Value; 64] = [VNONE; 64];
        let mut sp: usize = 0;
        let mut nseen: usize = 0;
        stk[0] = v0;
        sp = 1;
        seen[0] = v0;
        nseen = 1;
        let mut out: u64 = 0;
        while sp > 0 {
            sp -= 1;
            let v = stk[sp];
            let c = self.class(v);
            if c < CL_MANY {
                out |= self.escape_bits(c, foreign);
                continue;
            }
            if v == VNONE || (v & VFLAG) != 0 {
                return self.escape_bits(CL_MANY, foreign);
            }
            if (v & VPARAM) != 0 {
                let p = v & ~VPARAM;
                if p as usize >= self.pblock.len() {
                    return self.escape_bits(CL_MANY, foreign);
                }
                let bk = self.pblock[p as usize];
                if bk == 0 || bk as usize >= b.blocks.len() || bk as usize + 1 >= self.pred_at.len() {
                    return self.escape_bits(CL_MANY, foreign);
                }
                let pi = p - b.blocks[bk as usize].param_start;
                for pe in self.pred_at[bk as usize]..self.pred_at[bk as usize + 1] {
                    let pk_b = self.preds[pe as usize];
                    let tm = term(b, pk_b);
                    for ei in 0..edge_count(tm) {
                        let ed = edge_of(b, tm, ei);
                        if b.edge_target(ed) != bk {
                            continue;
                        }
                        if pi >= b.edge_nargs(ed) {
                            return self.escape_bits(CL_MANY, foreign);
                        }
                        let a = b.edge_arg(ed, pi);
                        let mut dup = false;
                        for si in 0..nseen {
                            if seen[si] == a {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            if nseen >= 64 || sp >= 64 {
                                return self.escape_bits(CL_MANY, foreign);
                            }
                            seen[nseen] = a;
                            nseen += 1;
                            stk[sp] = a;
                            sp += 1;
                        }
                    }
                }
                continue;
            }
            if v as usize >= b.insts.len() {
                return self.escape_bits(CL_MANY, foreign);
            }
            let t = b.insts[v as usize];
            if t.op == O_PTRADD {
                let a = t.a;
                let mut dup = false;
                for si in 0..nseen {
                    if seen[si] == a {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    if nseen >= 64 || sp >= 64 {
                        return self.escape_bits(CL_MANY, foreign);
                    }
                    seen[nseen] = a;
                    nseen += 1;
                    stk[sp] = a;
                    sp += 1;
                }
            } else if t.op == O_SELECT {
                let pair: [Value; 2] = [t.b, t.c];
                for qi in 0..2 {
                    let a = pair[qi];
                    let mut dup = false;
                    for si in 0..nseen {
                        if seen[si] == a {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        if nseen >= 64 || sp >= 64 {
                            return self.escape_bits(CL_MANY, foreign);
                        }
                        seen[nseen] = a;
                        nseen += 1;
                        stk[sp] = a;
                        sp += 1;
                    }
                }
            } else {
                return self.escape_bits(CL_MANY, foreign);
            }
        }
        return out;
    }

    @noinline
    const fn escaped(self: &mut Self, pk: &Package, b: &Body, scoped: u64, fresh: u64) u64 {
        let mut out: u64 = 0;
        for w in 0..self.esc_work.len() {
            let i = self.esc_work[w] as usize;
            let t = b.insts[i];
            let op = t.op;
            let foreign = scoped & ~self.member(i as u32);
            if op == O_STORE {
                let c = self.class(t.b);
                if c != CL_OTHER {
                    let own_home = c >= CL_NOALIAS && c < CL_FROZEN && i < self.ostore.len() && self.ostore[i] == (c - CL_NOALIAS) as u32;
                    if !own_home {
                        out |= if c == CL_MANY {
                            self.exact_many_escape(b, t.b, foreign)
                        } else {
                            self.escape_bits(c, foreign)
                        };
                    }
                }
                continue;
            }
            let u0 = self.ops_at[i];
            let nu = self.ops_arg[i] - u0;
            let freed = ast::pick(op == O_RET || op == O_CALL && call_alloc(pk, b, t) == ALLOC_FREE, fresh, 0u64);
            let kept = if op == O_CALL {
                ~self.call_esc(pk, b, t)
            } else {
                0u64
            };
            for u in 0..nu {
                let uv = self.ops[(u0 + u) as usize];
                let c = self.class(uv);
                if c == CL_OTHER || u < 64 && (kept >> u as u64 & 1) != 0 && (class_bit(
                    self.base_at(c, self.member(i as u32), scoped),
                ) & scoped) == 0 {
                    continue;
                }
                let eb = if c == CL_MANY {
                    self.exact_many_escape(b, uv, foreign)
                } else {
                    self.escape_bits(c, foreign)
                };
                out |= eb & ~freed;
            }
        }
        return out >> 1;
    }

    pub(module) const fn class(self: &Self, v: Value) u8 {
        if v == VNONE || (v & VFLAG) != 0 {
            return CL_OTHER;
        }
        if (v & VPARAM) != 0 {
            let q = (v & ~VPARAM) as usize;
            return if q < self.pcls.len() {
                self.pcls[q]
            } else {
                CL_MANY
            };
        }
        return if v as usize < self.icls.len() {
            self.icls[v as usize]
        } else {
            CL_MANY
        };
    }

    fn block_writes(self: &mut Self, pk: &Package, b: &Body, k: u32) {
        if (self.blk_ops[k as usize] & OF_MEM_WRITE) == 0 {
            self.bw.push(0);
            self.bt.push(0);
            self.bpw.push(false);
            self.bimp.push(0);
            return;
        }
        let bk = b.blocks[k as usize];
        let mut w: u64 = 0;
        let mut tg: u16 = 0;
        let mut pw = false;
        let mut imp: u64 = 0;
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            let fl = op_flags(t.op);
            if (fl & OF_MEM_WRITE) == 0 {
                continue;
            }
            let mem = (fl & OF_DEAD_STORE_OP) != 0;
            if mem && self.private(t) {
                pw = true;
                continue;
            }
            let wr = self.writes_inst(pk, b, t);
            if wr {
                w |= self.write_bits(pk, b, i);
                let g = write_tag(pk, b, t);
                if g < TBAA_TAGS {
                    tg |= if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 || t.op == O_CALL {
                        1u16 << g as u16
                    } else {
                        1u16
                    };
                }
            }
            let other = self.sbits & ~self.member(i);
            if mem {
                let c = self.acc(b, i, t.a);
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && c >= CL_NOALIAS && c < CL_MANY {
                    self.bst.push(i);
                    imp |= other;
                } else {
                    imp |= class_bit(c) | other;
                }
            } else if wr && t.op == O_CALL {
                let cfx = self.call_fx(pk, b, t);
                if (cfx & (FX_WRITE | FX_ARG)) == 0 && (cfx & FX_PREEMPT) != 0 {
                    imp |= class_bit(CL_OTHER);
                } else {
                    imp |= class_bit(CL_OTHER) | other | self.owned_args(pk, b, t);
                    let mut precise = false;
                    for q in 0..t.aux as u32 {
                        let c = self.acc(b, i, b.pool[(t.c + q) as usize]);
                        if c >= CL_NOALIAS && c < CL_FROZEN && (class_bit(c) & self.sbits) == 0 {
                            precise = true;
                        } else {
                            imp |= self.under_bits(c);
                        }
                    }
                    if precise {
                        self.bst.push(i);
                    }
                }
            } else if wr {
                imp |= if t.op == O_ASM {
                    class_bit(CL_MANY)
                } else {
                    class_bit(CL_OTHER) | other | self.arg_bits(pk, b, i, t)
                };
            }
        }
        self.bw.push(w);
        self.bt.push(tg);
        self.bpw.push(pw);
        self.bimp.push(imp);
    }

    // Returns touched alias-class bitmask; inline assembly returns `CL_MANY` because it may clobber any referent.
    pub(module) const fn write_bits(self: &Self, pk: &Package, b: &Body, i: u32) u64 {
        let t = b.insts[i as usize];
        if t.op == O_ASM {
            return class_bit(CL_MANY);
        }
        if t.op == O_CALL {
            if call_alloc(pk, b, t) == ALLOC_FREE {
                return 0;
            }
            let cfx = self.call_fx(pk, b, t);
            if (cfx & (FX_WRITE | FX_ARG)) == 0 && (cfx & FX_PREEMPT) != 0 {
                return class_bit(CL_OTHER);
            }
        }
        let c = if t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET {
            self.acc(b, i, t.a)
        } else {
            CL_OTHER
        };
        let sb = if self.sbits != 0 {
            self.sbits & ~self.member(i)
        } else {
            0u64
        };
        return class_bit(c) | sb | self.arg_bits(pk, b, i, t);
    }

    pub(module) const fn read_bits(self: &Self, pk: &Package, b: &Body, i: u32, t: Inst) u64 {
        let mut out = self.write_bits(pk, b, i);
        if self.sbits == 0 || out == 0 {
            return out;
        }
        if t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET {
            out |= self.under_bits(self.acc(b, i, t.a));
        } else if t.op == O_CALL || t.op == O_CALLIND {
            for q in 0..t.aux as u32 {
                out |= self.under_bits(self.acc(b, i, b.pool[(t.c + q) as usize]));
            }
        }
        return out;
    }

    pub(module) const fn under_bits(self: &Self, c: u8) u64 {
        let mut x = c;
        let mut out: u64 = 0;
        for _ in 0..CL_MANY {
            if x >= CL_MANY || (class_bit(x) & self.sbits) == 0 {
                return out | class_bit(x);
            }
            out |= class_bit(x);
            x = self.cbase[x as usize];
        }
        return class_bit(CL_MANY);
    }

    @always_inline
    pub(module) const fn scope_overlap(self: &Self, ac: u8, mem: u64) u64 {
        let out = class_bit(ac);
        let rem = self.sbits & ~mem;
        if likely(rem == 0) {
            return out;
        }
        return self.scope_overlap_slow(ac, out, rem);
    }

    @noinline
    const fn scope_overlap_slow(self: &Self, ac: u8, mut out: u64, mut rem: u64) u64 {
        let ua = self.under_bits(ac);
        while rem != 0 {
            let cb = rem.trailing_zeros() as u8;
            rem &= rem - 1;
            if (self.under_bits(cb) & ua) != 0 {
                out |= class_bit(cb);
            }
        }
        return out;
    }

    const fn arg_bits(self: &Self, pk: &Package, b: &Body, i: u32, t: Inst) u64 {
        let mut out: u64 = 0;
        if t.op == O_CALL || t.op == O_CALLIND {
            for q in 0..t.aux as u32 {
                out |= self.under_bits(self.acc(b, i, b.pool[(t.c + q) as usize]));
            }
            out |= self.owned_args(pk, b, t);
        }
        return out;
    }

    pub(module) const fn owned_args(self: &Self, pk: &Package, b: &Body, t: Inst) u64 {
        if self.obits == 0 || t.op != O_CALL && t.op != O_CALLIND {
            return 0;
        }
        let sy = if t.op == O_CALL {
            pk.syms[b.syms[t.a as usize] as usize].span
        } else {
            NONE
        };
        let mut out: u64 = 0;
        for q in 0..t.aux as u32 {
            let v = b.pool[(t.c + q) as usize];
            let c = self.base_at(self.class(v), 0, self.sbits);
            if c < CL_NOALIAS || c >= CL_FROZEN {
                continue;
            }
            let s = if sy != NONE && q as u64 < pk.spans[sy as usize] {
                pk.spans[(sy + 1 + q) as usize]
            } else {
                SPAN_ANY
            };
            if s == SPAN_NONE {
                continue;
            }
            let k = (c - CL_NOALIAS) as u32;
            let (pa, o) = self.param_at(b, v);
            let known = s != SPAN_ANY && pa == k && o != OFF_ANY;
            let mut m = self.obits;
            while m != 0 {
                let cb = m.trailing_zeros() as u64;
                m &= m - 1;
                let idx = (cb - 1) as usize;
                if self.oparam[idx] != k {
                    continue;
                }
                let f = self.ooff[idx] as i64;
                if !known || span_lo(s) + o < f + pk.ptr_bytes as i64 && f < span_hi(s) + o {
                    out |= 1u64 << cb;
                }
            }
        }
        return out;
    }

    @noinline
    pub(module) const fn fields_apart(self: &Self, pk: &Package, b: &Body, h: u32, t: Inst, cls: u64) bool {
        if (cls & cls - 1) != 0 || (cls & (class_bit(CL_OTHER) | self.sbits)) != 0 || (self.imprecise[h as usize] & cls) != 0 {
            return false;
        }
        let a = self.val(t.a);
        let lo = (t.c as i32) as i64;
        let hi = lo + type_bytes(t.ty, pk.ptr_bytes) as i64;
        let (tbase, toff) = address_of(b, a);
        let r = self.lst_at[h as usize];
        for x in (r >> 32) as u32..r as u32 {
            let si = self.lst[x as usize];
            let st = b.insts[si as usize];
            if st.op == O_CALL {
                if !self.call_apart(pk, b, si, st, t.a, lo, hi) {
                    return false;
                }
                continue;
            }
            if (self.under_bits(self.loop_acc(si, h)) & cls) == 0 {
                continue;
            }
            if st.op != O_STORE {
                return false;
            }
            let sa = self.val(st.a);
            let slo = (st.c as i32) as i64;
            let shi = slo + type_bytes(b.type_of(st.b), pk.ptr_bytes) as i64;
            if sa == a {
                if slo < hi && lo < shi {
                    return false;
                }
            } else {
                let (sbase, soff) = address_of(b, sa);
                if sbase != tbase || soff + slo < toff + hi && toff + lo < soff + shi {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) const fn dominates(self: &Self, a: u32, x: u32) bool {
        return self.dpre[a as usize] <= self.dpre[x as usize] && self.dpost[x as usize] <= self.dpost[a as usize];
    }

    pub(module) fn nest(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        fill(&mut self.inner, nb, NONE);
        fill(&mut self.lparent, nb, NONE);
        fill(&mut self.preh, nb, NONE);
        fill(&mut self.lb_at, nb, 0);
        self.lbs.truncate(0);
        if !self.cfg_cyclic {
            return;
        }
        fill(&mut self.mark, nb, NONE);
        for hi in 0..self.order.len() {
            let h = self.order[hi];
            self.work.truncate(0);
            for p in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                let u = self.preds[p as usize];
                if self.dominates(h, u) && self.mark[u as usize] != h && u != h {
                    self.mark[u as usize] = h;
                    self.work.push(u);
                }
            }
            if self.work.len() == 0 && !self.has_pred(h, h) {
                continue;
            }
            self.lparent[h as usize] = self.inner[h as usize];
            self.inner[h as usize] = h;
            self.mark[h as usize] = h;
            self.lsort.truncate(0);
            self.lsort.push(h);
            while self.work.len() != 0 {
                let x = self.work.pop().unwrap();
                self.inner[x as usize] = h;
                self.lsort.push(x);
                for p in self.pred_at[x as usize]..self.pred_at[x as usize + 1] {
                    let q = self.preds[p as usize];
                    if self.mark[q as usize] != h {
                        self.mark[q as usize] = h;
                        self.work.push(q);
                    }
                }
            }
            self.lsort.sort();
            let s0 = self.lbs.len() as u64;
            self.lbs.extend_copy(&self.lsort);
            self.lb_at[h as usize] = s0 << 32 | self.lbs.len() as u64;
            let mut outside = NONE;
            let mut n: u32 = 0;
            for p in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                let q = self.preds[p as usize];
                if self.mark[q as usize] != h {
                    outside = q;
                    n += 1;
                }
            }
            if n == 1 && term(b, outside).op == O_JMP {
                self.preh[h as usize] = outside;
            }
        }
    }

    pub(module) fn memory(self: &mut Self, pk: &Package, b: &Body) {
        let nb = b.blocks.len();
        self.lst.truncate(0);
        self.privates(pk, b);
        self.classes(pk, b);
        self.slot_escapes(b);
        if (self.body_ops & (OF_LOAD | OF_STORE)) == 0 {
            self.acls.truncate(0);
            self.aobj.truncate(0);
            self.frz.truncate(0);
        } else {
            fill(&mut self.acls, b.insts.len(), CL_MANY);
            fill(&mut self.aobj, b.insts.len(), NONE);
            let has_load = (self.body_ops & OF_LOAD) != 0;
            if has_load {
                frozen(
                    b,
                    &mut self.frz,
                    &mut self.frz_ptr,
                    &mut self.frz_par,
                    &mut self.frz_off,
                    &mut self.frz_pp,
                    &mut self.frz_reach,
                    &mut self.frz_seen,
                    &mut self.frz_qblk,
                );
            } else {
                self.frz.truncate(0);
            }
            // Unescaped entry `noalias` parameters (or their unmodified byte slices within the
            // first 64 bytes) that no instruction in the body writes to are read-only for the
            // entire call (`CL_FROZEN`), even when not annotated `readonly` (e.g. `&mut Vec` or
            // `&mut Cursor` whose header `{p, n}` is read while only `pos` or the heap buffer is written).
            let mut cand_na: u64 = 0;
            let mut dirty_bytes: [u64; 64] = [0; 64];
            let mut dirty_hi: u64 = 0;
            let ep = b.blocks[0];
            if has_load {
                let ep_len = (ep.param_len as usize).min((CL_FROZEN - CL_NOALIAS) as usize);
                for k in 0..b.refs.len().min(ep_len) {
                    if (b.refs[k] & REF_NOALIAS) != 0 {
                        let c = CL_NOALIAS + k as u8;
                        if self.pcls[(ep.param_start + k as u32) as usize] == c && (class_bit(c) & (self.sbits | self.fbits | self.obits)) == 0 {
                            cand_na |= 1u64 << k as u64;
                        }
                    }
                }
                if cand_na != 0 && (self.body_ops & OF_MEM_WRITE) != 0 {
                    let mut live_na = cand_na;
                    for k in 0..nb {
                        if (self.blk_ops[k] & OF_MEM_WRITE) == 0 {
                            continue;
                        }
                        let bk = b.blocks[k];
                        for idx in bk.start..bk.start + bk.len {
                            let t = b.insts[idx as usize];
                            let fl = op_flags(t.op);
                            if (fl & OF_MEM_WRITE) == 0 || (fl & OF_DEAD_STORE_OP) != 0 && self.private(t) {
                                continue;
                            }
                            if !self.writes_inst(pk, b, t) {
                                continue;
                            }
                            let wr = self.read_bits(pk, b, idx, t);
                            let mut hit = live_na & wr >> 1;
                            while hit != 0 {
                                let pk_i = hit.trailing_zeros();
                                hit &= hit - 1;
                                let pbit = 1u64 << pk_i as u64;
                                let ep_v = VPARAM | ep.param_start + pk_i as u32;
                                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                                    let (base, off) = address_of(b, t.a);
                                    let lo = off + (t.c as i32) as i64;
                                    let sz = type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
                                    if base == ep_v && lo >= 0 && lo <= 1i64 << 48 && sz > 0 {
                                        let hi = lo + sz;
                                        if lo < 64 {
                                            let hi64 = hi.min(64);
                                            let cnt = (hi64 - lo) as u64;
                                            let bm = if cnt >= 64 {
                                                ~0u64
                                            } else {
                                                (1u64 << cnt) - 1
                                            };
                                            dirty_bytes[pk_i] |= bm << lo as u64;
                                        }
                                        if hi > 64 {
                                            dirty_hi |= pbit;
                                        }
                                    } else {
                                        dirty_bytes[pk_i] = ~0u64;
                                        dirty_hi |= pbit;
                                    }
                                } else if (t.op == O_MEMCPY || t.op == O_MEMSET) && (t.aux & MEM_VOLATILE) == 0 {
                                    let (base, off) = address_of(b, t.a);
                                    let sz = int_bits(b, t.c);
                                    if base == ep_v && off >= 0 && off <= 1i64 << 48 && sz.is_some() && sz.unwrap() <= 1u64 << 48 {
                                        let hi = off + sz.unwrap() as i64;
                                        if off < 64 && hi > off {
                                            let hi64 = hi.min(64);
                                            let cnt = (hi64 - off) as u64;
                                            let bm = if cnt >= 64 {
                                                ~0u64
                                            } else {
                                                (1u64 << cnt) - 1
                                            };
                                            dirty_bytes[pk_i] |= bm << off as u64;
                                        }
                                        if hi > 64 {
                                            dirty_hi |= pbit;
                                        }
                                    } else {
                                        dirty_bytes[pk_i] = ~0u64;
                                        dirty_hi |= pbit;
                                    }
                                } else if t.op == O_CALL {
                                    let sy = pk.syms[b.syms[t.a as usize] as usize];
                                    let pc = CL_NOALIAS + pk_i as u8;
                                    for q in 0..t.aux as u32 {
                                        let av = b.pool[(t.c + q) as usize];
                                        if (self.under_bits(self.acc(b, idx, av)) & class_bit(pc)) == 0 {
                                            continue;
                                        }
                                        let sp = if sy.span != NONE && q as u64 < pk.spans[sy.span as usize] {
                                            pk.spans[(sy.span + 1 + q) as usize]
                                        } else {
                                            SPAN_ANY
                                        };
                                        if sp == SPAN_NONE {
                                            continue;
                                        }
                                        let (vb, vo) = address_of(b, av);
                                        if sp != SPAN_ANY && vb == ep_v && vo >= -(1i64 << 48) && vo <= 1i64 << 48 {
                                            let slo = span_lo(sp) + vo;
                                            let shi = span_hi(sp) + vo;
                                            if slo >= 0 && shi >= slo {
                                                if slo < 64 && shi > slo {
                                                    let hi64 = shi.min(64);
                                                    let cnt = (hi64 - slo) as u64;
                                                    let bm = if cnt >= 64 {
                                                        ~0u64
                                                    } else {
                                                        (1u64 << cnt) - 1
                                                    };
                                                    dirty_bytes[pk_i] |= bm << slo as u64;
                                                }
                                                if shi > 64 {
                                                    dirty_hi |= pbit;
                                                }
                                                continue;
                                            }
                                        }
                                        dirty_bytes[pk_i] = ~0u64;
                                        dirty_hi |= pbit;
                                        break;
                                    }
                                } else {
                                    dirty_bytes[pk_i] = ~0u64;
                                    dirty_hi |= pbit;
                                }
                                if dirty_bytes[pk_i] == ~0u64 && (dirty_hi & pbit) != 0 {
                                    live_na &= ~pbit;
                                }
                            }
                            if live_na == 0 {
                                break;
                            }
                        }
                        if live_na == 0 {
                            break;
                        }
                    }
                    cand_na = live_na;
                }
            }
            for k in 0..nb {
                if (self.blk_ops[k] & (OF_LOAD | OF_STORE)) == 0 {
                    continue;
                }
                let bk = b.blocks[k];
                for idx in bk.start..bk.start + bk.len {
                    let i = idx as usize;
                    let op = b.insts[i].op;
                    if op == O_LOAD {
                        self.aobj[i] = self.object(pk, b, b.insts[i].a);
                        let ac = self.acc(b, idx, b.insts[i].a);
                        let mut ro_hit = false;
                        if cand_na != 0 && ac >= CL_NOALIAS && ac < CL_FROZEN && (b.insts[i].aux & MEM_VOLATILE) == 0 {
                            let pk_i = (ac - CL_NOALIAS) as usize;
                            let pbit = 1u64 << pk_i as u64;
                            if (cand_na & pbit) != 0 {
                                if dirty_bytes[pk_i] == 0 && (dirty_hi & pbit) == 0 {
                                    ro_hit = true;
                                } else if dirty_bytes[pk_i] != ~0u64 {
                                    let (base, off) = address_of(b, b.insts[i].a);
                                    let lo = off + (b.insts[i].c as i32) as i64;
                                    let hi = lo + type_bytes(b.insts[i].ty, pk.ptr_bytes) as i64;
                                    if base == (VPARAM | ep.param_start + pk_i as u32) && lo >= 0 && hi > lo && hi <= 64 {
                                        let cnt = (hi - lo) as u64;
                                        let bm = if cnt >= 64 {
                                            ~0u64
                                        } else {
                                            (1u64 << cnt) - 1
                                        };
                                        ro_hit = (dirty_bytes[pk_i] & bm << lo as u64) == 0;
                                    }
                                }
                            }
                        }
                        if self.frz[i] || self.rodata(pk, idx) || ro_hit {
                            self.acls[i] = CL_FROZEN;
                        } else {
                            self.acls[i] = ac;
                        }
                    } else if op == O_STORE {
                        self.aobj[i] = self.object(pk, b, b.insts[i].a);
                        self.acls[i] = self.acc(b, idx, b.insts[i].a);
                    }
                }
            }
        }
        if self.lbs.len() == 0 {
            return;
        }
        fill(&mut self.writes, nb, 0);
        fill(&mut self.tags, nb, 0);
        fill(&mut self.pwrite, nb, false);
        fill(&mut self.lst_at, nb, 0);
        fill(&mut self.imprecise, nb, 0);
        fill(&mut self.bst_at, nb + 1, 0);
        self.bst.truncate(0);
        self.bw.truncate(0);
        self.bt.truncate(0);
        self.bpw.truncate(0);
        self.bimp.truncate(0);
        for k in 0..nb {
            self.bst_at[k] = self.bst.len() as u32;
            if self.inner[k] != NONE {
                self.block_writes(pk, b, k as u32);
            } else {
                self.bw.push(0);
                self.bt.push(0);
                self.bpw.push(false);
                self.bimp.push(0);
            }
        }
        self.bst_at[nb] = self.bst.len() as u32;
        for hi in 0..self.order.len() {
            let h = self.order[hi];
            if self.inner[h as usize] != h {
                continue;
            }
            let mut wr: u64 = 0;
            let mut tg: u16 = 0;
            let mut pw = false;
            let mut imp: u64 = 0;
            let s0 = self.lst.len() as u64;
            let r = self.lb_at[h as usize];
            for q in (r >> 32) as u32..r as u32 {
                let x = self.lbs[q as usize] as usize;
                wr |= self.bw[x];
                tg |= self.bt[x];
                pw = pw || self.bpw[x];
                imp |= self.bimp[x];
                for s in self.bst_at[x]..self.bst_at[x + 1] {
                    self.lst.push(self.bst[s as usize]);
                }
            }
            let mut sm = wr & self.sbits;
            while sm != 0 {
                let c = sm.trailing_zeros() as u8;
                sm &= sm - 1;
                if self.croot[c as usize] != NONE && self.in_loop(h, self.croot[c as usize]) {
                    wr |= self.under_bits(c) | self.sbits;
                }
            }
            self.writes[h as usize] = wr;
            self.tags[h as usize] = tg;
            self.pwrite[h as usize] = pw;
            self.lst_at[h as usize] = s0 << 32 | self.lst.len() as u64;
            self.imprecise[h as usize] = imp;
        }
    }

    const fn has_pred(self: &Self, k: u32, p: u32) bool {
        for q in self.pred_at[k as usize]..self.pred_at[k as usize + 1] {
            if self.preds[q as usize] == p {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn in_loop(self: &Self, h: u32, x: u32) bool {
        let mut l = self.inner[x as usize];
        while l != NONE {
            if l == h {
                return true;
            }
            l = self.lparent[l as usize];
        }
        return false;
    }

    pub(module) fn unused_call(self: &mut Self, b: &Body) bool {
        let mut any = false;
        for i in 0..self.nofx.len() {
            any = any || self.nofx[i];
        }
        if !any {
            return false;
        }
        let ni = b.insts.len();
        let mut used = replace(&mut self.dedup.uc_used, Vector::<bool>::new());
        defer {
            self.dedup.uc_used = used;
        }
        fill(&mut used, ni, false);
        for i in 0..ni {
            let t = b.insts[i];
            self.uses.truncate(0);
            lv::uses_into(b, t, &mut self.uses);
            if is_terminator(t.op) {
                b.succ_edges(t, &mut self.edges);
                for e in 0..self.edges.len() {
                    for q in 0..b.edge_nargs(self.edges[e]) {
                        self.uses.push(b.edge_arg(self.edges[e], q));
                    }
                }
            }
            for u in 0..self.uses.len() {
                let v = self.uses[u];
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < ni {
                    used[v as usize] = true;
                }
            }
        }
        for i in 0..self.nofx.len().min(ni) {
            if self.nofx[i] && !used[i] {
                return true;
            }
        }
        return false;
    }

    pub(module) fn fresh(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        assert(self.blk_of.len() == ni && self.pblock.len() == b.params.len(), "opt: the block map is the body's");
        fill(&mut self.repl, ni, VNONE);
        fill(&mut self.prepl, b.params.len(), VNONE);
        fill(&mut self.frepl, ni, VNONE);
        fill(&mut self.moved, ni, false);
        if (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_CALL) == 0 {
            self.nofx.truncate(0);
        } else {
            fill(&mut self.nofx, ni, false);
        }
        self.extra.truncate(0);
        self.hoisted.truncate(0);
        self.pre.truncate(0);
        self.unbiased.clear_keeping(KEEP_SLOTS);
    }

    // Copies small aggregate-by-pointer parameters (`<= PSLOT_MAX` bytes) that are written inside the
    // body (especially in loops) into private local stack slots at entry so downstream SROA/mem2reg
    // can promote their fields into SSA registers.
    pub(module) fn param_slots(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.sig == NONE || !self.pslots || !self.promote {
            return false;
        }
        self.pslots = false;
        let e = b.blocks[0];
        let np = b.pool[b.sig as usize].min(e.param_len).min(64);
        let mut cand: u64 = 0;
        for k in 0..np {
            let pt = b.pool[(b.sig + 3 + k) as usize];
            if (pt & AGG) != 0 && b.pool[(pt & ~AGG) as usize] <= PSLOT_MAX {
                cand |= 1u64 << k as u64;
            }
        }
        if cand == 0 {
            return false;
        }
        let mut fwd = replace(&mut self.dedup.ps_fwd, Vector::<Value>::new());
        defer {
            self.dedup.ps_fwd = fwd;
        }
        fill(&mut fwd, np as usize, VNONE);
        let tm = b.insts[(e.start + e.len - 1) as usize];
        let mut fj = NONE;
        if tm.op == O_JMP {
            let s = b.edge_target(tm.a);
            let mut preds: u32 = 0;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                if bk.len == 0 {
                    continue;
                }
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.edges);
                for x in 0..self.edges.len() {
                    preds += (b.edge_target(self.edges[x]) == s) as u32;
                }
            }
            if preds == 1 && s != 0 {
                fj = e.start + e.len - 1;
                for q in 0..b.edge_nargs(tm.a) {
                    let v = b.edge_arg(tm.a, q);
                    if (v & VPARAM) != 0 && (v & ~VPARAM) >= e.param_start && (v & ~VPARAM) < e.param_start + np && fwd[((v & ~VPARAM) - e.param_start) as usize] == VNONE {
                        fwd.set(((v & ~VPARAM) - e.param_start) as usize, b.param(s, q));
                    } else if (v & VPARAM) != 0 && (v & ~VPARAM) >= e.param_start && (v & ~VPARAM) < e.param_start + np {
                        cand &= ~(1u64 << ((v & ~VPARAM) - e.param_start) as u64);
                    }
                }
            }
        }
        self.tables(pk, b, K_NEST);
        let ni = b.insts.len();
        let mut pder = replace(&mut self.dedup.ps_pder, Vector::<u32>::new());
        let mut poff = replace(&mut self.dedup.ps_poff, Vector::<i64>::new());
        defer {
            self.dedup.ps_pder = pder;
            self.dedup.ps_poff = poff;
        }
        fill(&mut pder, ni, NONE);
        fill(&mut poff, ni, 0i64);
        let mut looped: u64 = 0;
        let mut written: u64 = 0;
        let mut typed: u64 = 0;
        for o in 0..self.order.len() {
            let blk = self.order[o] as usize;
            let in_loop = self.inner[blk] != NONE;
            let bk = b.blocks[blk];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD {
                    let mut k = entry_of(e, &fwd, t.a);
                    let mut base_off: i64 = 0;
                    if k == NONE && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < ni {
                        k = pder[t.a as usize];
                        base_off = poff[t.a as usize];
                    }
                    if k != NONE && (cand >> k as u64 & 1) != 0 {
                        if t.b == VNONE {
                            pder[i as usize] = k;
                            poff[i as usize] = base_off + (t.c as i32) as i64;
                        } else if let Some(ix) = int_bits(b, t.b) {
                            if ix as i64 >= 0 {
                                pder[i as usize] = k;
                                poff[i as usize] = base_off + (t.c as i32) as i64 + ix as i64 * scale_of(t) as i64;
                            } else {
                                cand &= ~(1u64 << k as u64);
                            }
                        } else {
                            cand &= ~(1u64 << k as u64);
                        }
                    }
                    continue;
                }
                if t.op == O_LOAD || t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET {
                    let mut k = entry_of(e, &fwd, t.a);
                    if k == NONE && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < ni {
                        k = pder[t.a as usize];
                    }
                    if k != NONE {
                        if t.op == O_LOAD || t.op == O_STORE {
                            typed |= 1u64 << k as u64;
                        }
                        if t.op != O_LOAD {
                            written |= 1u64 << k as u64;
                            if in_loop {
                                looped |= 1u64 << k as u64;
                            }
                        }
                    }
                }
            }
        }
        cand &= looped | written & typed;
        if cand == 0 {
            return false;
        }
        for kb in 0..b.blocks.len() {
            let bk = b.blocks[kb];
            let reached = self.rpo[kb] != NONE;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                self.fuses.truncate(0);
                lv::uses_into(b, t, &mut self.fuses);
                if is_terminator(t.op) {
                    b.succ_edges(t, &mut self.edges);
                    for x in 0..self.edges.len() {
                        if b.edge_target(self.edges[x]) == 0 {
                            return false;
                        }
                        for q in 0..b.edge_nargs(self.edges[x]) {
                            let v = b.edge_arg(self.edges[x], q);
                            if i != fj || entry_of(e, &fwd, v) == NONE || fwd[entry_of(e, &fwd, v) as usize] != b.param(
                                b.edge_target(self.edges[x]),
                                q,
                            ) {
                                self.fuses.push(v);
                            }
                        }
                    }
                }
                for u in 0..self.fuses.len() {
                    let v = self.fuses[u];
                    let mut k = entry_of(e, &fwd, v);
                    let mut off: i64 = 0;
                    if k == NONE && (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v as usize < ni {
                        k = pder[v as usize];
                        off = poff[v as usize];
                    }
                    if k == NONE || (cand >> k as u64 & 1) == 0 {
                        continue;
                    }
                    if !reached {
                        cand &= ~(1u64 << k as u64);
                        continue;
                    }
                    let agg_sz = b.pool[(b.pool[(b.sig + 3 + k) as usize] & ~AGG) as usize] as i64;
                    let mut ok = false;
                    if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && t.a == v {
                        let aoff = off + (t.c as i32) as i64;
                        ok = aoff >= 0 && aoff + type_bytes(t.ty, pk.ptr_bytes) as i64 <= agg_sz;
                    } else if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && t.a == v && t.b != v {
                        let aoff = off + (t.c as i32) as i64;
                        ok = aoff >= 0 && aoff + type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64 <= agg_sz;
                    } else if t.op == O_PTRADD && t.a == v && t.b != v && pder[i as usize] == k {
                        ok = true;
                    } else if t.op == O_MEMCPY && (t.aux & MEM_VOLATILE) == 0 && t.a == v != (t.b == v) {
                        let other = ast::pick(t.a == v, t.b, t.a);
                        let mut ok_other = entry_of(e, &fwd, other) != k;
                        if ok_other && (other & (VPARAM | VFLAG)) == 0 && other != VNONE && other as usize < ni {
                            ok_other = pder[other as usize] != k;
                        }
                        if ok_other {
                            if let Some(sz) = int_bits(b, t.c) {
                                ok = sz > 0 && sz <= 4096 && off >= 0 && off + sz as i64 <= agg_sz;
                            }
                        }
                    } else if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 && t.a == v && int_bits(b, t.b).is_some() {
                        if let Some(sz) = int_bits(b, t.c) {
                            ok = sz > 0 && sz <= 4096 && off >= 0 && off + sz as i64 <= agg_sz;
                        }
                    }
                    if !ok {
                        cand &= ~(1u64 << k as u64);
                    }
                }
            }
        }
        if cand == 0 {
            return false;
        }
        let mut types = Vector::<u8>::with_capacity(e.param_len as usize);
        for q in 0..e.param_len as u32 {
            types.push(b.params[(e.param_start + q) as usize]);
        }
        let ne = b.add_block(&types);
        if b.counts.len() + 1 == b.blocks.len() {
            b.counts.push(b.counts[0]);
        }
        let mut args = Vector::<Value>::with_capacity(types.len());
        for q in 0..e.param_len as u32 {
            args.push(b.param(ne, q));
        }
        let at = b.locs[e.start as usize];
        let it = ast::pick(pk.ptr_bytes == 8, T_I64, T_I32);
        b.begin(ne);
        let mut made: u32 = 0;
        for k in 0..np {
            if (cand >> k as u64 & 1) == 0 {
                continue;
            }
            let lay = (b.pool[(b.sig + 3 + k) as usize] & ~AGG) as usize;
            let s = b.slots.len() as u32;
            b.slots.push(Slot { size: b.pool[lay], align_log2: b.pool[lay + 1] as u8, owned_mask: 0 });
            let sa = b.emit(Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: s, b: VNONE, c: VNONE }, at);
            let n = b.emit(iconst(it, b.pool[lay]), at);
            let _ = b.emit(Inst { op: O_MEMCPY, ty: T_NONE, aux: 0, a: sa, b: args[k as usize], c: n }, at);
            args[k as usize] = sa;
            made += 3;
        }
        let _ = b.emit(jump(b.edge(ne, &args)), at);
        if b.inl.len() != 0 {
            for _ in 0..made + 1 {
                b.inl.push(0);
            }
        }
        let old = b.blocks[0];
        b.blocks.set(0, b.blocks[ne as usize]);
        b.blocks.set(ne as usize, old);
        self.forget();
        return true;
    }

    pub(module) fn agg_params(self: &mut Self, b: &Body) u64 {
        if b.sig == NONE {
            return 0;
        }
        let np = b.pool[b.sig as usize];
        let ps = b.blocks[0].param_start;
        let lim = self.aggregs.max(16);
        let mut out: u64 = 0;
        for k in 0..np {
            let pt = b.pool[(b.sig + 3 + k) as usize];
            if k < 64 && (pt & AGG) != 0 && b.pool[(pt & ~AGG) as usize] <= lim {
                out |= 1u64 << k as u64;
            }
        }
        self.aggint = 0;
        if out == 0 {
            return 0;
        }
        fill(&mut self.aggal, b.params.len(), NONE);
        for k in 0..np.min(64) {
            if (out >> k as u64 & 1) != 0 {
                self.aggal[(ps + k) as usize] = k;
            }
        }
        for _ in 0..AGG_ROUNDS {
            let mut grew = false;
            for kb in 0..b.blocks.len() {
                let bk = b.blocks[kb];
                if bk.len == 0 {
                    continue;
                }
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.edges);
                for x in 0..self.edges.len() {
                    let e = self.edges[x];
                    let tb = b.blocks[b.edge_target(e) as usize];
                    for q in 0..b.edge_nargs(e) {
                        let v = b.edge_arg(e, q);
                        let from = if (v & VPARAM) != 0 && (v & VFLAG) == 0 && v != VNONE {
                            self.aggal[(v & ~VPARAM) as usize]
                        } else {
                            NONE
                        };
                        let p = (tb.param_start + q) as usize;
                        if p < (ps + np) as usize && p >= ps as usize {
                            continue;
                        }
                        let now = self.aggal[p];
                        let next = if now == NONE && from != NONE && from != MANY {
                            from
                        } else if now != NONE && now != MANY && from != now {
                            MANY
                        } else {
                            now
                        };
                        if next != now {
                            self.aggal[p] = next;
                            grew = true;
                        }
                    }
                }
            }
            if !grew {
                break;
            }
        }
        for kb in 0..b.blocks.len() {
            let bk = b.blocks[kb];
            if bk.len == 0 {
                continue;
            }
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.edges);
            for x in 0..self.edges.len() {
                let e = self.edges[x];
                let tb = b.blocks[b.edge_target(e) as usize];
                for q in 0..b.edge_nargs(e) {
                    let v = b.edge_arg(e, q);
                    if (v & VPARAM) == 0 || (v & VFLAG) != 0 || v == VNONE {
                        continue;
                    }
                    let from = self.aggal[(v & ~VPARAM) as usize];
                    if from != NONE && from != MANY && self.aggal[(tb.param_start + q) as usize] != from {
                        out &= ~(1u64 << from as u64);
                    }
                }
            }
        }
        let mut hot_read: u64 = 0;
        let mut cold_read: u64 = 0;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
                    continue;
                }
                let u0 = self.ops_at[i as usize];
                let nu = self.ops_at[i as usize + 1] - u0;
                for q in 0..nu {
                    let v = self.ops[(u0 + q) as usize];
                    if (v & VPARAM) == 0 || (v & VFLAG) != 0 || v == VNONE {
                        continue;
                    }
                    let kp = self.aggal[(v & ~VPARAM) as usize];
                    if kp == NONE || kp == MANY {
                        continue;
                    }
                    let load = t.op == O_LOAD && t.a == v && (t.aux & MEM_VOLATILE) == 0 && nu == 1;
                    if !load {
                        out &= ~(1u64 << kp as u64);
                    } else if (bk.flags & BLOCK_COLD) != 0 {
                        cold_read |= 1u64 << kp as u64;
                    } else {
                        hot_read |= 1u64 << kp as u64;
                    }
                    if load && kp < 16 && t.c < 32 && is_int(t.ty) && t.ty != T_PTR && t.ty != T_I128 {
                        self.aggint |= 1u64 << (4 * kp + t.c / 8) as u64;
                    }
                }
            }
        }
        out &= ~(cold_read & ~hot_read);
        return out;
    }

    pub(module) fn ret_chunks(self: &mut Self, pk: &Package, b: &mut Body, blk: u32, i: u32) bool {
        let rt = b.pool[b.sig as usize + 2];
        if b.sig == NONE || (rt & AGG) == 0 || b.pool[(rt & ~AGG) as usize] > pk.ret_regs {
            return false;
        }
        let size = b.pool[(rt & ~AGG) as usize];
        let pv = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        let bk = b.blocks[blk as usize];
        let mut run = StaticVector::<u32, RUN_MAX>::new();
        let mut j = i + 1;
        while j > bk.start && run.len() < RUN_MAX {
            j -= 1;
            let s = b.insts[j as usize];
            if s.op != O_STORE && s.op != O_MEMSET && (pure_op(s.op) || s.op == O_LOAD && (self.repl[j as usize] != VNONE || is_op(
                b,
                s.a,
                O_SLOTADDR,
            ))) {
                continue;
            }
            if self.repl[j as usize] != VNONE || ret_part(b, pk.ptr_bytes, j, pv).0 == NONE {
                break;
            }
            run.push(j);
        }
        let mut any = false;
        let mut stores = StaticVector::<Inst, 4>::new();
        for c in 0..(size + 7) / 8 {
            let cs = (size - 8 * c).min(8);
            if (cs & cs - 1) != 0 {
                continue;
            }
            let mut mask: u32 = 0;
            let mut n: u32 = 0;
            let mut int = false;
            let mut ok = true;
            for r in 0..run.len() {
                let (off, sz, x, _) = ret_part(b, pk.ptr_bytes, run[r], pv);
                if off + sz <= 8 * c || off >= 8 * c + cs {
                    continue;
                }
                if off < 8 * c || off + sz > 8 * c + cs {
                    ok = false;
                    continue;
                }
                let m = (1u32 << sz) - 1 << off - 8 * c;
                ok = ok && (mask & m) == 0;
                mask |= m;
                n += 1;
                int = int || x == VNONE || is_int(b.type_of(x));
            }
            let lay = (rt & ~AGG) as usize;
            let mut leaves: u32 = 0;
            for q in 0..b.pool[lay + 2] {
                let lo = b.pool[lay + 3 + 2 * q as usize];
                let lt = b.pool[lay + 4 + 2 * q as usize] as u8;
                let ls = type_bytes(lt, pk.ptr_bytes);
                if lo >= 8 * c && lo + ls <= 8 * c + cs {
                    leaves |= (1u32 << ls) - 1 << lo - 8 * c;
                } else if lt == T_I128 && lo % 8 == 0 && lo < 8 * c + cs && lo + ls > 8 * c {
                    leaves |= (1u32 << cs) - 1;
                } else if lo < 8 * c + cs && lo + ls > 8 * c {
                    ok = false;
                }
            }
            if !ok || n < 2 || !int || (mask & leaves) != leaves {
                continue;
            }
            let ct = int_type(cs);
            let mut v = VNONE;
            let mut al: u16 = 0;
            for r in 0..run.len() {
                let (off, sz, val, fill) = ret_part(b, pk.ptr_bytes, run[r], pv);
                if off < 8 * c || off >= 8 * c + cs {
                    continue;
                }
                let mut x = val;
                if val == VNONE {
                    x = self.constant(b, ct, fill);
                } else {
                    let vt = b.type_of(val);
                    if is_float(vt) {
                        x = self.made(
                            pk,
                            b,
                            blk,
                            i,
                            Inst { op: O_BITCAST, ty: int_type(sz), aux: 0, a: x, b: VNONE, c: VNONE },
                        );
                    }
                    if sz < cs {
                        x = self.made(pk, b, blk, i, Inst { op: O_ZEXT, ty: ct, aux: 0, a: x, b: VNONE, c: VNONE });
                    }
                }
                if off > 8 * c {
                    let sh = self.constant(b, ct, 8 * (off - 8 * c));
                    x = self.made(pk, b, blk, i, Inst { op: O_SHL, ty: ct, aux: 0, a: x, b: sh, c: VNONE });
                }
                v = if v == VNONE {
                    x
                } else {
                    self.made(pk, b, blk, i, Inst { op: O_OR, ty: ct, aux: 0, a: v, b: x, c: VNONE })
                };
                self.repl[run[r] as usize] = DROPPED;
                if off == 8 * c && val != VNONE {
                    al = b.insts[run[r] as usize].aux & 15;
                }
            }
            stores.push(Inst { op: O_STORE, ty: T_NONE, aux: al, a: pv, b: v, c: 8 * c });
            any = true;
        }
        let mut all_stores = true;
        for r in 0..run.len() {
            let j = run[r];
            if self.repl[j as usize] == VNONE && b.insts[j as usize].op != O_STORE {
                all_stores = false;
            }
        }
        let gapped = all_stores && run.len() >= 2 && run[0] - run[run.len() - 1] + 1 != run.len() as u32;
        if (any || gapped) && all_stores {
            let mut q = run.len();
            while q > 0 {
                q -= 1;
                let j = run[q];
                if j != i && self.repl[j as usize] == VNONE {
                    let mut st = b.insts[j as usize];
                    st.b = self.val(st.b);
                    let _ = self.before(b, blk, i, st);
                    self.repl[j as usize] = DROPPED;
                    any = true;
                }
            }
        }
        for q in 0..stores.len() {
            let _ = self.before(b, blk, i, stores[q]);
        }
        return any;
    }

    pub(module) fn agg_chunk(self: &mut Self, pk: &Package, b: &mut Body, blk: u32, i: u32, u: Inst, k: u32) bool {
        let lay = (b.pool[(b.sig + 3 + k) as usize] & ~AGG) as usize;
        let size = b.pool[lay];
        if size > self.aggregs || k >= 16 || u.c >= size || u.c >= 32 {
            return false;
        }
        let c = u.c / 8;
        let cs = (size - 8 * c).min(8);
        let s = type_bytes(u.ty, pk.ptr_bytes);
        let o = u.c - 8 * c;
        if (self.aggint >> (4 * k + c) as u64 & 1) == 0 || (cs & cs - 1) != 0 || o + s > cs || is_vec(u.ty) || u.ty == T_PTR {
            return false;
        }
        let ct = int_type(cs);
        let slot = (4 * k + c) as usize;
        if o == 0 && s == cs && u.ty == ct {
            if self.aggload[slot] == NONE && !self.moved[i as usize] {
                self.aggload[slot] = i;
            }
            return false;
        }
        if s >= cs {
            return false;
        }
        if self.aggload[slot] == NONE {
            let al = (b.pool[lay + 1] as u16 & 15).min(cs.trailing_zeros() as u16);
            self.aggload[slot] = self.placed(
                b,
                0,
                i,
                Inst { op: O_LOAD, ty: ct, aux: al, a: u.a, b: VNONE, c: 8 * c },
                true,
            );
        }
        let st = ast::pick(
            i as usize < self.acls.len() && self.acls[i as usize] == CL_FROZEN,
            KEPT_STATE,
            self.tstate[0],
        );
        if self.recall(u.a, 8 * c, ct, st, 0) == VNONE {
            self.remember(u.a, 8 * c, ct, self.aggload[slot], st, 0, 0);
        }
        return self.extract_chunk(b, blk, i, self.aggload[slot], ct, cs, o, u.ty, s);
    }

    fn extract_chunk(
        self: &mut Self,
        b: &mut Body,
        blk: u32,
        i: u32,
        w: Value,
        ct: u8,
        cs: u32,
        o: u32,
        ty: u8,
        sz: u32,
    ) bool {
        let mut x = w;
        if o != 0 {
            let sh = self.constant(b, ct, 8 * o as u64);
            x = self.before(b, blk, i, Inst { op: O_LSHR, ty: ct, aux: 0, a: x, b: sh, c: VNONE });
        }
        if sz < cs {
            x = self.before(b, blk, i, Inst { op: O_TRUNC, ty: int_type(sz), aux: 0, a: x, b: VNONE, c: VNONE });
        }
        if is_float(ty) {
            x = self.before(b, blk, i, Inst { op: O_BITCAST, ty: ty, aux: 0, a: x, b: VNONE, c: VNONE });
        } else if ty == T_PTR {
            x = self.before(b, blk, i, Inst { op: O_INTTOPTR, ty: T_PTR, aux: 0, a: x, b: VNONE, c: VNONE });
        }
        self.repl[i as usize] = x;
        return true;
    }

    pub(module) fn result_slots(self: &mut Self, pk: &Package, b: &Body) {
        let ns = b.slots.len();
        fill(&mut self.rslot, ns, NONE);
        fill(&mut self.rload, 4 * ns, NONE);
        if ns == 0 {
            return;
        }
        if !self.rcall {
            return;
        }
        let bad = NONE - 1;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let u0 = self.ops_at[i as usize];
                let nu = self.ops_at[i as usize + 1] - u0;
                for q in 0..nu {
                    let v = self.ops[(u0 + q) as usize];
                    if !is_op(b, v, O_SLOTADDR) {
                        continue;
                    }
                    let s = b.insts[v as usize].a as usize;
                    if t.op == O_LOAD && t.a == v && nu == 1 && (t.aux & MEM_VOLATILE) == 0 {
                        continue;
                    }
                    let call = (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & AGG) != 0 && b.pool[(b.pool[t.b as usize + 2] & ~AGG) as usize] <= pk.ret_regs && b.pool[(t.c + b.pool[t.b as usize]) as usize] == v;
                    let mut once = true;
                    for r in 0..nu {
                        once = once && (r == q || self.ops[(u0 + r) as usize] != v);
                    }
                    self.rslot[s] = ast::pick(call && once && self.rslot[s] == NONE, i, bad);
                }
            }
        }
        for s in 0..ns {
            if self.rslot[s] == bad {
                self.rslot[s] = NONE;
            }
        }
    }

    pub(module) fn res_chunk(self: &mut Self, pk: &Package, b: &mut Body, blk: u32, i: u32, u: Inst) bool {
        let s = b.insts[u.a as usize].a;
        let ci = self.rslot[s as usize];
        let cb = self.blk_of[ci as usize];
        if !self.dominates(cb, blk) || cb == blk && ci > i || is_vec(u.ty) || u.ty == T_I128 || u.c >= pk.ret_regs {
            return false;
        }
        let t = b.insts[ci as usize];
        let lay = (b.pool[t.b as usize + 2] & ~AGG) as usize;
        let size = b.pool[lay];
        if u.c >= size {
            return false;
        }
        let c = u.c / 8;
        let cs = (size - 8 * c).min(8);
        let sz = type_bytes(u.ty, pk.ptr_bytes);
        let o = u.c - 8 * c;
        if (cs & cs - 1) != 0 || o + sz > cs {
            return false;
        }
        let mut int = false;
        for q in 0..b.pool[lay + 2] as usize {
            let lo = b.pool[lay + 3 + 2 * q];
            let lt = b.pool[lay + 4 + 2 * q] as u8;
            int = int || lo < 8 * c + cs && lo + type_bytes(lt, pk.ptr_bytes) > 8 * c && is_int(lt);
        }
        if !int {
            return false;
        }
        let ct = int_type(cs);
        let at = (4 * s + c) as usize;
        if o == 0 && sz == cs && u.ty == ct && blk == cb && !self.moved[i as usize] {
            let mut next = true;
            for j in ci + 1..i {
                let w = b.insts[j as usize];
                next = next && w.op == O_LOAD && w.a == u.a;
            }
            if next {
                if self.rload[at] == NONE {
                    self.rload[at] = i;
                }
                return false;
            }
        }
        if self.rload[at] == NONE {
            let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
            let al = (b.pool[lay + 1] as u16 & 15).min(cs.trailing_zeros() as u16);
            let ld = Inst { op: O_LOAD, ty: ct, aux: al, a: rv, b: VNONE, c: 8 * c };
            let cbk = b.blocks[cb as usize];
            self.rload[at] = if ci + 2 == cbk.start + cbk.len {
                self.placed(b, cb, ci, ld, false)
            } else {
                self.before(b, cb, ci + 1, ld)
            };
        }
        return self.extract_chunk(b, blk, i, self.rload[at], ct, cs, o, u.ty, sz);
    }

    // Dominator-tree DFS GVN, CSE, algebraic simplification, load/store forwarding, and range/branch
    // propagation pass. Maintains undo-logged scoped hash tables (`pure`, `mem`, `cond`, `rel`, `ub`,
    // `eqs`) and per-TBAA-tag memory version epochs (`tstate`, `pstate`), unwinding on block exit.
    // Soundness: preserves `O_SECRET`/`O_PUBLIC` barriers and volatile/atomic memory ordering.
}

fn frozen(
    b: &Body,
    out: &mut Vector<bool>,
    fp: &mut Vector<bool>,
    fpar: &mut Vector<u32>,
    foff: &mut Vector<i64>,
    pp: &mut Vector<bool>,
    reach: &mut Vector<bool>,
    seen_blk: &mut Vector<bool>,
    qblk: &mut Vector<u32>,
) {
    let ni = b.insts.len();
    out.truncate(0);
    out.resize_default(ni);
    let e = b.blocks[0];
    let lim = b.refs.len().min(e.param_len as usize);
    let mut any = false;
    for k in 0..lim {
        if (b.refs[k] & REF_READONLY) != 0 {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    frozen_slow(b, out, fp, fpar, foff, pp, reach, seen_blk, qblk);
}

// Computes which `O_LOAD` instructions in `b` read immutable (`REF_READONLY`, non-`REF_INNER`,
// or `b.owned` owned-field) memory via a bounded fixpoint (`<= 8` rounds when non-entry `T_PTR`
// block params exist). Marks `out[i] = true` only when every reaching pointer path into the load
// base is proved frozen; caller `frozen` skips this slow path if no entry param is read-only.
@noinline
fn frozen_slow(
    b: &Body,
    out: &mut Vector<bool>,
    fp: &mut Vector<bool>,
    fpar: &mut Vector<u32>,
    foff: &mut Vector<i64>,
    pp: &mut Vector<bool>,
    reach: &mut Vector<bool>,
    seen_blk: &mut Vector<bool>,
    qblk: &mut Vector<u32>,
) {
    let ni = b.insts.len();
    let e = b.blocks[0];
    let has_owned = b.owned.len() != 0;
    let np = b.params.len();
    let nb = b.blocks.len();
    let mut has_nonentry_ptr = false;
    if np > e.param_len as usize {
        for k in 1..nb {
            let bk = b.blocks[k];
            for q in 0..bk.param_len as u32 {
                if b.params[(bk.param_start + q) as usize] == T_PTR {
                    has_nonentry_ptr = true;
                    break;
                }
            }
            if has_nonentry_ptr {
                break;
            }
        }
    }
    if has_nonentry_ptr {
        fill(pp, np, false);
        fill(reach, nb, false);
        fill(seen_blk, nb, false);
        qblk.truncate(0);
        reach[0] = true;
        qblk.push(0);
        let mut qi: usize = 0;
        while qi < qblk.len() {
            let cur = qblk[qi];
            qi += 1;
            let t = term(b, cur);
            if t.op == O_JMP {
                let d = b.edge_target(t.a);
                seen_blk[d as usize] = true;
                if !reach[d as usize] {
                    reach[d as usize] = true;
                    qblk.push(d);
                }
            } else if t.op == O_BR {
                for ed in [t.b, t.c] {
                    let d = b.edge_target(ed);
                    seen_blk[d as usize] = true;
                    if !reach[d as usize] {
                        reach[d as usize] = true;
                        qblk.push(d);
                    }
                }
            } else if t.op == O_SWITCH {
                for s in 0..t.aux as u32 + 1 {
                    let d = b.edge_target(b.pool[(t.c + s) as usize]);
                    seen_blk[d as usize] = true;
                    if !reach[d as usize] {
                        reach[d as usize] = true;
                        qblk.push(d);
                    }
                }
            }
        }
        for q in 0..e.param_len as u32 {
            let r = if q as usize < b.refs.len() {
                b.refs[q as usize]
            } else {
                0u32
            };
            pp[(e.param_start + q) as usize] = (r & (REF_READONLY | REF_INNER)) == REF_READONLY;
        }
        for k in 1..nb {
            if !seen_blk[k] {
                continue;
            }
            let bk = b.blocks[k];
            for q in 0..bk.param_len as u32 {
                let pi = (bk.param_start + q) as usize;
                pp[pi] = b.params[pi] == T_PTR;
            }
        }
    }
    // Iterate forward pointer propagation and backward block-param intersection until fixpoint.
    let max_iters: u32 = if has_nonentry_ptr {
        8
    } else {
        1
    };
    for _iter in 0..max_iters {
        fill(out, ni, false);
        fill(fp, ni, false);
        if has_owned {
            fill(fpar, ni, NONE);
            fill(foff, ni, OFF_ANY);
        }
        for i in 0..ni {
            let t = b.insts[i];
            if t.op != O_LOAD && t.op != O_PTRADD && t.op != O_SELECT {
                continue;
            }
            let base = ast::pick(t.op == O_LOAD || t.op == O_PTRADD, t.a, VNONE);
            let mut via = false;
            let mut bpar = NONE;
            let mut boff = OFF_ANY;
            if (base & VPARAM) != 0 && (base & VFLAG) == 0 {
                let p = base & ~VPARAM;
                if p >= e.param_start && p < e.param_start + e.param_len as u32 {
                    let q = (p - e.param_start) as usize;
                    let r = if q < b.refs.len() {
                        b.refs[q]
                    } else {
                        0u32
                    };
                    via = (r & REF_READONLY) != 0 && ((r & REF_INNER) == 0 || t.op == O_LOAD && t.c == 0 && t.ty == T_PTR);
                    if (r & REF_INNER) != 0 {
                        fp[i] = via;
                        continue;
                    }
                    if via && has_owned {
                        bpar = q as u32;
                        boff = 0;
                    }
                } else if has_nonentry_ptr && p as usize < pp.len() {
                    via = pp[p as usize];
                }
            } else if base != VNONE && (base & VFLAG) == 0 {
                via = fp[base as usize];
                if has_owned {
                    bpar = fpar[base as usize];
                    boff = foff[base as usize];
                }
            }
            if t.op == O_LOAD {
                out[i] = via;
                if has_owned && via && t.ty == T_PTR && bpar != NONE && boff != OFF_ANY {
                    let at = boff + (t.c as i32) as i64;
                    if at >= 0 && at <= 0xFFFFFFFF && owned_at(b, bpar, at as u32) {
                        fp[i] = true;
                    }
                }
            } else if t.op == O_PTRADD {
                fp[i] = via;
                if has_owned && bpar != NONE {
                    fpar[i] = bpar;
                    let n = if t.b == VNONE {
                        Option::<u64>::Some(0)
                    } else {
                        int_bits(b, t.b)
                    };
                    if boff != OFF_ANY && n.is_some() {
                        foff[i] = boff + n.unwrap() as i64 * scale_of(t) as i64 + (t.c as i32) as i64;
                    }
                }
            } else if t.op == O_SELECT && t.b != VNONE && t.c != VNONE && (t.b & VFLAG) == 0 && (t.c & VFLAG) == 0 {
                let mut bf = false;
                if (t.b & VPARAM) != 0 {
                    let p = t.b & ~VPARAM;
                    let q = entry_param(b, t.b);
                    bf = q != NONE && q as usize < b.refs.len() && (b.refs[q as usize] & (REF_READONLY | REF_INNER)) == REF_READONLY || has_nonentry_ptr && q == NONE && p as usize < pp.len() && pp[p as usize];
                } else {
                    bf = fp[t.b as usize];
                }
                let mut cf = false;
                if (t.c & VPARAM) != 0 {
                    let p = t.c & ~VPARAM;
                    let q = entry_param(b, t.c);
                    cf = q != NONE && q as usize < b.refs.len() && (b.refs[q as usize] & (REF_READONLY | REF_INNER)) == REF_READONLY || has_nonentry_ptr && q == NONE && p as usize < pp.len() && pp[p as usize];
                } else {
                    cf = fp[t.c as usize];
                }
                fp[i] = bf && cf;
            }
        }
        if !has_nonentry_ptr {
            break;
        }
        let mut changed = false;
        for k in 0..nb {
            if !reach[k] {
                continue;
            }
            let t = term(b, k as u32);
            let mut n_ed: u32 = 0;
            let mut eds: [u32; 2] = [0, 0];
            let mut sw_len: u32 = 0;
            if t.op == O_JMP {
                eds[0] = t.a;
                n_ed = 1;
            } else if t.op == O_BR {
                eds[0] = t.b;
                eds[1] = t.c;
                n_ed = 2;
            } else if t.op == O_SWITCH {
                sw_len = t.aux as u32 + 1;
            }
            for eidx in 0..n_ed + sw_len {
                let ed = if eidx < n_ed {
                    eds[eidx as usize]
                } else {
                    b.pool[(t.c + (eidx - n_ed)) as usize]
                };
                let dst = b.edge_target(ed);
                if dst == 0 {
                    continue;
                }
                let db = b.blocks[dst as usize];
                for q in 0..db.param_len as u32 {
                    let pi = (db.param_start + q) as usize;
                    if !pp[pi] {
                        continue;
                    }
                    let a = b.edge_arg(ed, q);
                    let af = a != VNONE && (a & VFLAG) == 0 && if (a & VPARAM) != 0 {
                        let ap = (a & ~VPARAM) as usize;
                        ap < pp.len() && pp[ap]
                    } else {
                        fp[a as usize]
                    };
                    if !af {
                        pp[pi] = false;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
        if _iter + 1 == max_iters {
            for k in 1..nb {
                let bk = b.blocks[k];
                for q in 0..bk.param_len as u32 {
                    pp[(bk.param_start + q) as usize] = false;
                }
            }
            fill(out, ni, false);
            fill(fp, ni, false);
            if has_owned {
                fill(fpar, ni, NONE);
                fill(foff, ni, OFF_ANY);
            }
            for i in 0..ni {
                let t = b.insts[i];
                if t.op != O_LOAD && t.op != O_PTRADD && t.op != O_SELECT {
                    continue;
                }
                let base = ast::pick(t.op == O_LOAD || t.op == O_PTRADD, t.a, VNONE);
                let mut via = false;
                let mut bpar = NONE;
                let mut boff = OFF_ANY;
                if (base & VPARAM) != 0 && (base & VFLAG) == 0 {
                    let p = base & ~VPARAM;
                    if p >= e.param_start && p < e.param_start + e.param_len as u32 {
                        let q = (p - e.param_start) as usize;
                        let r = if q < b.refs.len() {
                            b.refs[q]
                        } else {
                            0u32
                        };
                        via = (r & REF_READONLY) != 0 && ((r & REF_INNER) == 0 || t.op == O_LOAD && t.c == 0 && t.ty == T_PTR);
                        if (r & REF_INNER) != 0 {
                            fp[i] = via;
                            continue;
                        }
                        if via && has_owned {
                            bpar = q as u32;
                            boff = 0;
                        }
                    }
                } else if base != VNONE && (base & VFLAG) == 0 {
                    via = fp[base as usize];
                    if has_owned {
                        bpar = fpar[base as usize];
                        boff = foff[base as usize];
                    }
                }
                if t.op == O_LOAD {
                    out[i] = via;
                    if has_owned && via && t.ty == T_PTR && bpar != NONE && boff != OFF_ANY {
                        let at = boff + (t.c as i32) as i64;
                        if at >= 0 && at <= 0xFFFFFFFF && owned_at(b, bpar, at as u32) {
                            fp[i] = true;
                        }
                    }
                } else if t.op == O_PTRADD {
                    fp[i] = via;
                    if has_owned && bpar != NONE {
                        fpar[i] = bpar;
                        let n = if t.b == VNONE {
                            Option::<u64>::Some(0)
                        } else {
                            int_bits(b, t.b)
                        };
                        if boff != OFF_ANY && n.is_some() {
                            foff[i] = boff + n.unwrap() as i64 * scale_of(t) as i64 + (t.c as i32) as i64;
                        }
                    }
                } else if t.op == O_SELECT && t.b != VNONE && t.c != VNONE && (t.b & VFLAG) == 0 && (t.c & VFLAG) == 0 {
                    let bf = if (t.b & VPARAM) != 0 {
                        let q = entry_param(b, t.b);
                        q != NONE && q as usize < b.refs.len() && (b.refs[q as usize] & (REF_READONLY | REF_INNER)) == REF_READONLY
                    } else {
                        fp[t.b as usize]
                    };
                    let cf = if (t.c & VPARAM) != 0 {
                        let q = entry_param(b, t.c);
                        q != NONE && q as usize < b.refs.len() && (b.refs[q as usize] & (REF_READONLY | REF_INNER)) == REF_READONLY
                    } else {
                        fp[t.c as usize]
                    };
                    fp[i] = bf && cf;
                }
            }
        }
    }
}

const fn owned_at(b: &Body, k: u32, off: u32) bool {
    for x in 0..b.owned.len() {
        if b.owned[x] == (k as u64 << 32 | off as u64) {
            return true;
        }
    }
    return false;
}

pub(module) const fn inner(b: &Body, k: u32) bool {
    return k < b.refs.len() as u32 && (b.refs[k as usize] & REF_INNER) != 0;
}

pub(module) const fn view_word(b: &Body, t: Inst) bool {
    return t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && inner(b, entry_param(b, t.a));
}

pub(module) const fn int_bounds(b: &Body, v: Value, ptr: u32, depth: u32) (u64, u64) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return (0, u64::MAX);
    }
    let t = b.insts[v as usize];
    let bits = type_bits(t.ty, ptr);
    if !is_int(t.ty) || bits == 0 || bits > 64 {
        return (0, u64::MAX);
    }
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    if let Some(c) = int_bits(b, v) {
        let k = c & mask;
        return (k, k);
    }
    if depth == 0 {
        return (0, mask);
    }
    if t.op == O_ZEXT {
        let sb = type_bits(b.type_of(t.a), ptr);
        if sb > 0 && sb < bits {
            return (0, (1u64 << sb as u64) - 1);
        }
        return (0, mask);
    }
    if t.op == O_AND {
        let ma = int_bits(b, t.a);
        let mb = int_bits(b, t.b);
        let mv = if mb.is_some() {
            mb
        } else {
            ma
        };
        if let Some(c) = mv {
            return (0, c & mask);
        }
        return (0, mask);
    }
    if t.op == O_OR {
        let ca = int_bits(b, t.a);
        let cb = int_bits(b, t.b);
        let mut lo: u64 = 0;
        if let Some(c) = ca {
            lo |= c & mask;
        }
        if let Some(c) = cb {
            lo |= c & mask;
        }
        return (lo, mask);
    }
    if t.op == O_LSHR {
        if let Some(c) = int_bits(b, t.b) {
            if c < bits as u64 {
                return (0, mask >> c);
            }
        }
        return (0, mask);
    }
    if t.op == O_ADD {
        let mut x = t.a;
        let mut c = int_bits(b, t.b);
        if c.is_none() {
            x = t.b;
            c = int_bits(b, t.a);
        }
        if let Some(cv) = c {
            let k = cv & mask;
            let (xlo, xhi) = int_bounds(b, x, ptr, depth - 1);
            if xhi <= mask - k {
                return (xlo + k, xhi + k);
            }
            if (t.aux & ARITH_NUW) != 0 && k > 0 {
                return (k, mask);
            }
        }
    }
    return (0, mask);
}

pub(module) const fn nonzero_int(b: &Body, v: Value, ptr: u32) bool {
    return int_bounds(b, v, ptr, 4).0 != 0;
}

const fn nonnull_in(b: &Body, v: Value, ptr: u32, steps: u32) bool {
    let mut x = v;
    for s in 0..steps {
        if ref_param(b, x) {
            return true;
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[x as usize];
        if t.op == O_SLOTADDR || t.op == O_SYMADDR {
            return true;
        }
        if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & (AGG | SIG_NONNULL)) == SIG_NONNULL {
            return true;
        }
        if t.op == O_PTRADD {
            if (t.aux & PTR_NONNULL) != 0 {
                return true;
            }
            if (t.aux & PTR_INBOUNDS) != 0 {
                if t.c as i32 > 0 {
                    if t.b == VNONE {
                        return true;
                    }
                    if ptr >= 8 && (t.b & (VPARAM | VFLAG)) == 0 {
                        let bi = b.insts[t.b as usize];
                        if bi.op == O_ZEXT && type_bits(b.type_of(bi.a), ptr) <= 32 {
                            return true;
                        }
                    }
                }
                x = t.a;
                continue;
            }
            return false;
        }
        if t.op == O_SELECT {
            let rem = steps - s - 1;
            return rem != 0 && nonnull_in(b, t.b, ptr, rem) && nonnull_in(b, t.c, ptr, rem);
        }
        if t.op != O_PTRTOINT && t.op != O_INTTOPTR || type_bits(t.ty, ptr) != ptr * 8 || type_bits(b.type_of(t.a), ptr) != ptr * 8 {
            return false;
        }
        x = t.a;
    }
    return false;
}

pub(module) const fn nonnull(b: &Body, v: Value, ptr: u32) bool {
    return nonnull_in(b, v, ptr, NONNULL_STEPS);
}

const fn ref_param(b: &Body, v: Value) bool {
    if v == VNONE || (v & VPARAM) == 0 || (v & VFLAG) != 0 {
        return false;
    }
    let e = b.blocks[0];
    let p = v & ~VPARAM;
    if p < e.param_start || p >= e.param_start + e.param_len as u32 || p - e.param_start >= b.refs.len() as u32 {
        return false;
    }
    let r = b.refs[(p - e.param_start) as usize];
    return r != 0 && (r & REF_INNER) == 0;
}

const fn any_inner(b: &Body) bool {
    for k in 0..b.refs.len() {
        if (b.refs[k] & REF_INNER) != 0 {
            return true;
        }
    }
    return false;
}

pub(module) const OFF_ANY: i64 = -0x8000000000000000;

const CL_UNSET: u8 = 65;
const SLOT_LOOP_CLASSES: u32 = 16;
const CLASS_ROUNDS: u32 = 8;
pub(module) const CF_EDGES: u32 = 1u32 << 31;

pub(module) const fn class_bit(c: u8) u64 {
    return if c >= CL_MANY {
        ~0u64
    } else {
        1u64 << c as u64
    };
}

pub(module) const fn join(a: u8, b: u8) u8 {
    return if a == CL_UNSET || a == b {
        b
    } else if b == CL_UNSET {
        a
    } else {
        CL_MANY
    };
}

@always_inline
pub(module) const fn pure_op(op: u8) bool {
    return (op_flags(op) & OF_PURE) != 0;
}

pub(module) const fn speculable(pk: &Package, b: &Body, t: Inst) bool {
    let op = t.op;
    if op <= O_SLOTADDR || op >= O_SDIV && op <= O_UREM || op == O_FPTOSI || op == O_FPTOUI {
        return false;
    }
    if op == O_SHL || op == O_LSHR || op == O_ASHR {
        let c = int_bits(b, t.b);
        return c.is_some() && c.unwrap() < type_bits(t.ty, pk.ptr_bytes) as u64;
    }
    if op == O_VOP {
        let code = (t.aux & VOP_CODE) as u32;
        if code == core::OP_DIV || code == core::OP_REM || code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            return false;
        }
        if code >= core::OP_SIMD {
            let sc = code - core::OP_SIMD;
            if sc >= core::SIMD_GATHER as u32 && sc <= core::SIMD_STORE_MASKED_PTR as u32 {
                return false;
            }
        }
    }
    return true;
}

// Whether `t` of `b` is the address of a thread-local symbol (`SK_TLS`).
pub(module) const fn is_tls_sym(pk: &Package, b: &Body, t: Inst) bool {
    return t.op == O_SYMADDR && pk.syms[b.syms[t.a as usize] as usize].kind == SK_TLS;
}

// Whether `t` of `b` is a thread-local address that a call writing memory may change because a
// coroutine may resume on another OS thread. When `pk.no_coro_migrate` is set, TLS addresses stay
// invariant across calls and can be CSE'd and hoisted by GVN/LICM.
pub(module) const fn tls_addr(pk: &Package, b: &Body, t: Inst) bool {
    return !pk.no_coro_migrate && is_tls_sym(pk, b, t);
}

// Whether `b` holds an instruction the native generators may run as a call that returns and writes the
// vector registers (`x64gen` `quiet`), which leaves the values that live past their block
// `Package.vec_homes_call` registers: a call (an intrinsic too: its template takes registers), inline
// assembly, a copy or fill, a 128-bit division or float conversion, a vector remainder or fused
// multiply-add, each but straight before `unreachable`; a system operation, a variadic access, a
// thread-local's address. Not the calls of the body's run-time copies (`il::dispatch_of`), which the
// generators compile apart from the body.
