// Shared codegen instruction-fold detection, bit/shift pattern queries, and opcode tables.
import codegen::live::core as *;
import codegen::live::layout as *;
import codegen::live::assign as *;
import lir::ir as *;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;

extend Live {
    // Identify target-enabled instruction folds (`pfold`, `fold`, `xtrunc`, `sunk`, `view`, `carry`)
    // before liveness and segment planning so folded producers do not reserve registers or extend
    // live ranges. Ordering matters: comparisons/vector idioms run before addressing folds and
    // memory-load folds (`FOLD_RMW`, `FOLD_LDOP`, `FOLD_MOVBE`, `FOLD_VCMEM`) that consult `pfold`.
    pub(module) fn folds(self: &mut Self, b: &Body) {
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
            if (self.fold_ops & FOLD_VSINK) != 0 && (t.op == O_OR || t.op == O_XOR) && is_vec(t.ty) {
                let nb = type_bytes(t.ty, 4);
                if (nb == 4 || nb == 8 || nb == 16) && is_inst(t.a) && is_inst(t.b) && self.count[t.a as usize] == 1 && self.count[t.b as usize] == 1 && !self.pfold[t.a as usize] && !self.pfold[t.b as usize] {
                    let (mask, tv, fv) = vec_bitselect_of(b, t);
                    if mask != VNONE {
                        self.pfold[t.a as usize] = true;
                        self.pfold[t.b as usize] = true;
                        let xa = b.insts[t.a as usize];
                        let xb = b.insts[t.b as usize];
                        for nm in [xa.a, xa.b, xb.a, xb.b] {
                            if nm != mask && nm != tv && nm != fv && is_inst(nm) && self.count[nm as usize] == 1 && !self.pfold[nm as usize] {
                                let nt = b.insts[nm as usize];
                                if nt.op == O_NOT || nt.op == O_XOR || nt.op == O_SPLAT || nt.op == O_WCONST {
                                    self.pfold[nm as usize] = true;
                                    if nt.op == O_XOR {
                                        let ao = ast::pick(nt.a == mask, nt.b, nt.a);
                                        if is_inst(ao) && self.count[ao as usize] == 1 && !self.pfold[ao as usize] {
                                            self.pfold[ao as usize] = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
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
                    let vty = if t.op == O_VCMP && t.a != VNONE {
                        b.type_of(t.a)
                    } else {
                        t.ty
                    };
                    let vnb = if is_vec(vty) {
                        type_bytes(vty, 8)
                    } else {
                        0u32
                    };
                    let ok_op = if t.op == O_VCMP {
                        vnb == 16 || vnb == 32 || vnb == 64
                    } else {
                        (vnb == 16 || vnb == 32 || vnb == 64) && self.vop_mem(t, vty)
                    };
                    if !ok_op || !is_inst(t.b) || t.a == t.b || self.pfold[i as usize] || is_inst(t.a) && self.pfold[t.a as usize] {
                        continue;
                    }
                    if b.insts[t.b as usize].op == O_WCONST && b.insts[t.b as usize].ty == vty {
                        self.cnd[t.b as usize] += 1;
                    }
                }
            }
            self.scan_ops([O_WCONST]);
            for q in 0..self.scan.len() {
                let i = self.scan[q] as usize;
                let wnb = if is_vec(b.insts[i].ty) {
                    type_bytes(b.insts[i].ty, 8)
                } else {
                    0u32
                };
                if b.insts[i].op == O_WCONST && (wnb == 16 || wnb == 32 || wnb == 64) && self.count[i] != 0 && self.cnd[i] == self.count[i] && !self.pfold[i] {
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

    pub(module) const fn zero_above(self: &Self, b: &Body, v: Value, d: u32) bool {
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

pub(module) const fn jb_edges(t: Inst) u32 {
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

pub(module) fn reads_before(lv: &Live, b: &Body, from: u32, stop: u32, v: Value, pos: &Vector<u32>, last: u32) bool {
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

pub(module) const fn find_root(root: &mut Vector<u32>, k0: u32) u32 {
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

pub(module) const fn flagless(b: &Body, k: u32) bool {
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

pub(module) const fn result_load(b: &Body, i: u32, regs: u32) bool {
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

pub(module) const fn agg_param(b: &Body, v: Value) bool {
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

pub(module) const fn narrow_load(b: &Body, v: Value) bool {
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
    if nb == 8 || nb == 16 || nb == 32 {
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

pub(module) const fn is_inst(v: Value) bool {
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

pub(module) const fn int_const(b: &Body, v: Value) u64 {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICONST {
        return u64::MAX;
    }
    let t = b.insts[v as usize];
    return t.a as u64 | t.b as u64 << 32;
}

const fn copysign_masked_fp(b: &Body, v: Value, it: u8, ft: u8, want_mask: u64, full_mask: u64) (bool, Value, u64) {
    let mut kv: u64 = 0;
    if const_of(b, v, &mut kv) {
        let masked = kv & full_mask;
        if (masked & ~want_mask) == 0 {
            return (true, VNONE, masked);
        }
        return (false, VNONE, 0);
    }
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return (false, VNONE, 0);
    }
    let a = b.insts[v as usize];
    if a.op != O_AND || a.ty != it {
        return (false, VNONE, 0);
    }
    let mut src = VNONE;
    let mut mk: u64 = 0;
    if const_of(b, a.b, &mut mk) && (mk & full_mask) == want_mask {
        src = a.a;
    } else if const_of(b, a.a, &mut mk) && (mk & full_mask) == want_mask {
        src = a.b;
    } else {
        return (false, VNONE, 0);
    }
    if src == VNONE || (src & (VPARAM | VFLAG)) != 0 {
        return (false, VNONE, 0);
    }
    let bc = b.insts[src as usize];
    if bc.op != O_BITCAST || bc.ty != it || b.type_of(bc.a) != ft {
        return (false, VNONE, 0);
    }
    return (true, bc.a, 0);
}

/// Match `bitcast.f32/f64(or/xor(and(bitcast(mag), ~sign_bit), and(bitcast(sgn), sign_bit)))`
/// (with commuted operands or constant-folded magnitude/sign bits).
pub(package) const fn match_copysign(b: &Body, t: Inst) (bool, Value, Value, u64, u64) {
    if t.op != O_BITCAST || t.ty != T_F32 && t.ty != T_F64 {
        return (false, VNONE, VNONE, 0, 0);
    }
    let ov = t.a;
    if ov == VNONE || (ov & (VPARAM | VFLAG)) != 0 {
        return (false, VNONE, VNONE, 0, 0);
    }
    let o = b.insts[ov as usize];
    let (it, sign_bit, full_mask) = if t.ty == T_F64 {
        (T_I64, 1u64 << 63, ~0u64)
    } else {
        (T_I32, 1u64 << 31, 0xFFFFFFFFu64)
    };
    if o.op != O_OR && o.op != O_XOR || o.ty != it {
        return (false, VNONE, VNONE, 0, 0);
    }
    let mag_mask = sign_bit - 1;
    let (m0, mv0, mb0) = copysign_masked_fp(b, o.a, it, t.ty, mag_mask, full_mask);
    let (s1, sv1, sb1) = copysign_masked_fp(b, o.b, it, t.ty, sign_bit, full_mask);
    if m0 && s1 && (mv0 != VNONE || sv1 != VNONE) {
        return (true, mv0, sv1, mb0, sb1);
    }
    let (m1, mv1, mb1) = copysign_masked_fp(b, o.b, it, t.ty, mag_mask, full_mask);
    let (s0, sv0, sb0) = copysign_masked_fp(b, o.a, it, t.ty, sign_bit, full_mask);
    if m1 && s0 && (mv1 != VNONE || sv0 != VNONE) {
        return (true, mv1, sv0, mb1, sb0);
    }
    return (false, VNONE, VNONE, 0, 0);
}

const fn is_all_ones_scalar(b: &Body, v: Value) bool {
    if !is_inst(v) {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op != O_ICONST {
        return false;
    }
    let bits = type_bits(t.ty, 8);
    let m = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    return (t.b as u64 << 32 | t.a as u64) == m;
}

const fn is_all_ones_vec(b: &Body, v: Value) bool {
    if !is_inst(v) {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_SPLAT {
        return is_all_ones_scalar(b, t.a);
    }
    if t.op == O_WCONST && t.b > 0 {
        for q in 0..t.b as usize {
            if b.words[t.a as usize + q] != u64::MAX {
                return false;
            }
        }
        return true;
    }
    return false;
}

const fn is_scalar_not_of(b: &Body, v: Value, u: Value) bool {
    if !is_inst(v) {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_NOT && t.a == u {
        return true;
    }
    if t.op == O_XOR {
        return t.a == u && is_all_ones_scalar(b, t.b) || t.b == u && is_all_ones_scalar(b, t.a);
    }
    return false;
}

const fn is_vec_not_of(b: &Body, v: Value, u: Value) bool {
    if !is_inst(v) {
        return false;
    }
    let tv = b.insts[v as usize];
    if tv.op == O_NOT && tv.a == u {
        return true;
    }
    if tv.op == O_XOR {
        return tv.a == u && is_all_ones_vec(b, tv.b) || tv.b == u && is_all_ones_vec(b, tv.a);
    }
    if tv.op == O_SPLAT && is_inst(u) && b.insts[u as usize].op == O_SPLAT {
        let su = b.insts[u as usize].a;
        return is_scalar_not_of(b, tv.a, su);
    }
    if tv.op == O_WCONST && is_inst(u) && b.insts[u as usize].op == O_WCONST {
        let tu = b.insts[u as usize];
        if tv.b == tu.b && tv.b > 0 {
            for q in 0..tv.b as usize {
                if b.words[tv.a as usize + q] != ~b.words[tu.a as usize + q] {
                    return false;
                }
            }
            return true;
        }
    }
    return false;
}

/// Match vector bitwise select `(a & m) | (b & ~m)` (or `^`) including splatted scalar masks
/// (`splat(s)` vs `splat(~s)`). Returns `(mask, true_val, false_val)` or `(VNONE, VNONE, VNONE)`.
pub(package) const fn vec_bitselect_of(b: &Body, t: Inst) (Value, Value, Value) {
    if t.op != O_OR && t.op != O_XOR || !is_vec(t.ty) || !is_inst(t.a) || !is_inst(t.b) {
        return (VNONE, VNONE, VNONE);
    }
    let x = b.insts[t.a as usize];
    let y = b.insts[t.b as usize];
    if x.op != O_AND || y.op != O_AND || x.ty != t.ty || y.ty != t.ty {
        return (VNONE, VNONE, VNONE);
    }
    let xs: [Value; 2] = [x.a, x.b];
    let ys: [Value; 2] = [y.a, y.b];
    for xi in 0..2usize {
        let xm = xs[xi];
        let xv = xs[1 - xi];
        for yi in 0..2usize {
            let ym = ys[yi];
            let yv = ys[1 - yi];
            if is_vec_not_of(b, ym, xm) {
                return (xm, xv, yv);
            }
            if is_vec_not_of(b, xm, ym) {
                return (ym, yv, xv);
            }
        }
    }
    return (VNONE, VNONE, VNONE);
}
