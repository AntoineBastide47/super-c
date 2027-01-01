// LIR loop rotation, unswitching, versioning, check hoisting, and CFG rewriting.
import lir::loops::core as *;
import lir::loops::driver as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_emit as *;
import lir::loops::vec_ops as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::eval as le;
import lir::verify as lv;
import ast::ast as ast;

extend LoopOpt {
    pub(module) fn rotatable(self: &mut Self, b: &Body, h: u32, max: u32, no_call: bool) (u32, bool) {
        let hb = b.blocks[h as usize];
        let t = term(b, h);
        if t.op != O_BR || hb.len - 1 > max {
            return (NONE, false);
        }
        for i in hb.start..hb.start + hb.len - 1 {
            let op = b.insts[i as usize].op;
            if op == O_ASM || op == O_VASTART || op == O_VAEND || op == O_VAARG || no_call && (op == O_CALL || op == O_CALLIND || op == O_SYS) {
                return (NONE, false);
            }
        }
        let x = b.edge_target(t.b);
        let y = b.edge_target(t.c);
        if self.inl[x as usize] == self.inl[y as usize] {
            return (NONE, false);
        }
        let body = ast::pick(self.inl[x as usize], x, y);
        if body == h {
            return (NONE, false);
        }
        let mut n: u32 = 0;
        if body < self.xnb {
            self.close_preds(body, b.blocks.len());
            for q in 0..self.xscan.len() {
                let k = self.xscan[q];
                if q != 0 && self.xscan[q - 1] == k {
                    continue;
                }
                b.succ_edges(term(b, k), &mut self.edges);
                for e in 0..self.edges.len() {
                    n += (b.edge_target(self.edges[e]) == body) as u32;
                }
            }
            return (body, n == 1);
        }
        for k in 0..b.blocks.len() {
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                n += (b.edge_target(self.edges[e]) == body) as u32;
            }
        }
        return (body, n == 1);
    }

    pub(module) fn rotate_loop(self: &mut Self, b: &mut Body, h: u32, body: u32, single: bool) {
        let hb = b.blocks[h as usize];
        self.hvals.truncate(0);
        fill(&mut self.hp, hb.param_len as usize, NONE);
        fill(&mut self.hi, hb.len as usize, NONE);
        fill(&mut self.hf, hb.len as usize, NONE);
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            if k == h {
                continue;
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if self.of_header(b, h, v) && self.hix(b, h, v) == NONE {
                        self.set_hix(b, h, v, self.hvals.len() as u32);
                        self.hvals.push(v);
                    }
                }
            }
        }
        self.ebody = body;
        if self.hvals.len() != 0 {
            let bb = b.blocks[body as usize];
            if single {
                self.bold = bb.param_start;
                self.blen = bb.param_len;
                self.bnew = b.params.len() as u32;
                for q in 0..bb.param_len as u32 {
                    let pt = b.params[(bb.param_start + q) as usize];
                    b.params.push(pt);
                }
                for j in 0..self.hvals.len() {
                    let ty = b.type_of(self.hvals[j]);
                    b.params.push(ty);
                }
                let nbp = self.blen + self.hvals.len() as u32;
                b.blocks.index_mut(body as usize).param_start = self.bnew;
                b.blocks.index_mut(body as usize).param_len = nbp as u16;
                for _ in 0..nbp {
                    self.powner.push(body);
                }
            } else {
                let eb = b.blocks.len() as u32;
                let eps = b.params.len() as u32;
                for q in 0..bb.param_len as u32 {
                    let pt = b.params[(bb.param_start + q) as usize];
                    b.params.push(pt);
                }
                for j in 0..self.hvals.len() {
                    let ty = b.type_of(self.hvals[j]);
                    b.params.push(ty);
                }
                self.args.truncate(0);
                for q in 0..bb.param_len as u32 {
                    self.args.push(VPARAM | eps + q);
                }
                let e = b.edge(body, &self.args);
                let eis = b.insts.len() as u32;
                b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 });
                let l0 = b.locs[bb.start as usize];
                b.locs.push(l0);
                if b.inl.len() != 0 {
                    let s0 = b.inl[bb.start as usize];
                    b.inl.push(s0);
                }
                let nbp = bb.param_len as u32 + self.hvals.len() as u32;
                b.blocks.push(Block { start: eis, len: 1, param_start: eps, param_len: nbp as u16, flags: 0 });
                push_count(b, h);
                self.owner.push(eb);
                for _ in 0..nbp {
                    self.powner.push(eb);
                }
                self.inl.push(false);
                self.proxy.push(self.proxy[h as usize]);
                self.bold = 0;
                self.blen = 0;
                self.bnew = eps + bb.param_len as u32;
                self.ebody = eb;
            }
            for j in 0..self.lblocks.len() {
                let k = self.lblocks[j];
                if k == h {
                    continue;
                }
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = self.renamed(b, b.insts[i as usize], h);
                    b.insts[i as usize] = t;
                }
            }
        }
        let copy = b.blocks.len() as u32;
        self.cps = b.params.len() as u32;
        self.cis = b.insts.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        for i in hb.start..hb.start + hb.len {
            let t0 = b.insts[i as usize];
            let t = self.header_copy(b, t0, h, body, true);
            b.insts.push(t);
            let l = b.locs[i as usize];
            b.locs.push(l);
            if b.inl.len() != 0 {
                let s = b.inl[i as usize];
                b.inl.push(s);
            }
        }
        b.blocks.push(
            Block { start: self.cis, len: hb.len, param_start: self.cps, param_len: hb.param_len, flags: hb.flags },
        );
        push_count(b, h);
        for _ in 0..hb.len {
            self.owner.push(copy);
        }
        for _ in 0..hb.param_len {
            self.powner.push(copy);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[h as usize]);
        let ht = b.insts[(hb.start + hb.len - 1) as usize];
        let nt = self.header_copy(b, ht, h, body, false);
        b.insts[(hb.start + hb.len - 1) as usize] = nt;
        b.blocks.index_mut(body as usize).flags |= hb.flags & (BLOCK_NOVEC | BLOCK_EPI | BLOCK_TILED);
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            if k == h {
                continue;
            }
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    b.pool[self.edges[e] as usize] = copy;
                }
            }
        }
    }

    const fn of_header(self: &Self, b: &Body, h: u32, v: Value) bool {
        let hb = b.blocks[h as usize];
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            let q = v & ~VPARAM;
            return q >= hb.param_start && q < hb.param_start + hb.param_len as u32;
        }
        let i = v & ~VFLAG;
        return i >= hb.start && i < hb.start + hb.len;
    }

    const fn hix(self: &Self, b: &Body, h: u32, v: Value) u32 {
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 {
            return self.hp[((v & ~VPARAM) - hb.param_start) as usize];
        }
        if (v & VFLAG) != 0 {
            return self.hf[((v & ~VFLAG) - hb.start) as usize];
        }
        return self.hi[(v - hb.start) as usize];
    }

    const fn set_hix(self: &mut Self, b: &Body, h: u32, v: Value, x: u32) {
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 {
            self.hp[((v & ~VPARAM) - hb.param_start) as usize] = x;
        } else if (v & VFLAG) != 0 {
            self.hf[((v & ~VFLAG) - hb.start) as usize] = x;
        } else {
            self.hi[(v - hb.start) as usize] = x;
        }
    }

    pub(module) const fn rn(self: &Self, b: &Body, h: u32, v: Value) Value {
        if v == VNONE {
            return v;
        }
        if (v & VPARAM) != 0 {
            let q = v & ~VPARAM;
            if q >= self.bold && q < self.bold + self.blen {
                return VPARAM | self.bnew + q - self.bold;
            }
        }
        if self.of_header(b, h, v) {
            return VPARAM | self.bnew + self.blen + self.hix(b, h, v);
        }
        return v;
    }

    pub(module) const fn hc(self: &Self, b: &Body, h: u32, v: Value) Value {
        if !self.of_header(b, h, v) {
            return v;
        }
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 {
            return VPARAM | self.cps + (v & ~VPARAM) - hb.param_start;
        }
        return self.cis + (v & ~VFLAG) - hb.start | v & VFLAG;
    }

    const fn rw_val(self: &Self, b: &Body, mode: u8, p0: u32, v: Value) Value {
        if mode == 0 {
            return self.rn(b, p0, v);
        }
        if mode == 1 {
            return self.landed(v, p0);
        }
        if mode == 4 {
            return self.hc(b, p0, v);
        }
        return self.cv(v);
    }

    fn rw_list(self: &Self, b: &mut Body, mode: u8, at: u32, n: u32, p0: u32) u32 {
        if mode < 2 {
            let mut any = false;
            for q in 0..n {
                let v = b.pool[(at + q) as usize];
                any = any || self.rw_val(b, mode, p0, v) != v;
            }
            if !any {
                return at;
            }
        }
        let out = b.pool.len() as u32;
        for q in 0..n {
            let v = self.rw_val(b, mode, p0, b.pool[(at + q) as usize]);
            b.pool.push(v);
        }
        return out;
    }

    fn rw_edge(self: &mut Self, b: &mut Body, mode: u8, e: u32, p0: u32, p1: u32) u32 {
        if mode < 2 {
            let mut any = false;
            for q in 0..b.edge_nargs(e) {
                let v = b.edge_arg(e, q);
                any = any || self.rw_val(b, mode, p0, v) != v;
            }
            if !any {
                return e;
            }
            self.args.truncate(0);
            for q in 0..b.edge_nargs(e) {
                let v = self.rw_val(b, mode, p0, b.edge_arg(e, q));
                self.args.push(v);
            }
            return b.edge(b.edge_target(e), &self.args);
        }
        if mode == 3 {
            return self.land_edge(b, e, p0, p1);
        }
        if mode >= 4 {
            return self.header_edge(b, e, p0, p1, mode == 4);
        }
        return self.copy_edge(b, e, p0, p1);
    }

    fn rw_inst(self: &mut Self, b: &mut Body, t0: Inst, mode: u8, p0: u32, p1: u32) Inst {
        let mut t = t0;
        let f = op_form(t.op);
        if mode != 3 && mode != 5 {
            if lv::operand_a(f) {
                t.a = self.rw_val(b, mode, p0, t.a);
            }
            if lv::operand_b(f) {
                t.b = self.rw_val(b, mode, p0, t.b);
            }
            if lv::operand_c(f) {
                t.c = self.rw_val(b, mode, p0, t.c);
            }
            if f == F_CALL || f == F_CALLIND {
                t.c = self.rw_list(b, mode, t.c, t.aux, p0);
            } else if f == F_VOP || f == F_ASM {
                t.a = self.rw_list(b, mode, t.a, t.b, p0);
            }
        }
        if mode >= 4 {
            if f == F_BR {
                t.b = self.rw_edge(b, mode, t.b, p0, p1);
                t.c = self.rw_edge(b, mode, t.c, p0, p1);
            }
            return t;
        }
        if f == F_JMP {
            t.a = self.rw_edge(b, mode, t.a, p0, p1);
        } else if f == F_BR {
            t.b = self.rw_edge(b, mode, t.b, p0, p1);
            t.c = self.rw_edge(b, mode, t.c, p0, p1);
        } else if f == F_SWITCH {
            let at = b.pool.len() as u32;
            for _ in 0..t.aux as u32 + 1 {
                b.pool.push(0);
            }
            for k in 0..t.aux as u32 + 1 {
                let e0 = b.pool[(t.c + k) as usize];
                let e = self.rw_edge(b, mode, e0, p0, p1);
                b.pool[(at + k) as usize] = e;
            }
            t.c = at;
        }
        return t;
    }

    fn renamed(self: &mut Self, b: &mut Body, t0: Inst, h: u32) Inst {
        return self.rw_inst(b, t0, 0, h, 0);
    }

    fn header_copy(self: &mut Self, b: &mut Body, t0: Inst, h: u32, body: u32, copy: bool) Inst {
        return self.rw_inst(b, t0, ast::pick(copy, 4u8, 5u8), h, body);
    }

    fn header_edge(self: &mut Self, b: &mut Body, e: u32, h: u32, body: u32, copy: bool) u32 {
        let tg = b.edge_target(e);
        self.args.truncate(0);
        for q in 0..b.edge_nargs(e) {
            let mut v = b.edge_arg(e, q);
            if copy {
                v = self.hc(b, h, v);
            }
            self.args.push(v);
        }
        if tg == body {
            for j in 0..self.hvals.len() {
                let mut v = self.hvals[j];
                if copy {
                    v = self.hc(b, h, v);
                }
                self.args.push(v);
            }
        }
        return b.edge(ast::pick(tg == body, self.ebody, tg), &self.args);
    }

    pub(module) fn rotate_shape(self: &mut Self, b: &Body, lb_at: []u64, lbs: []u32, dpre: []u32, dpost: []u32, h: u32) u32 {
        self.reset_inl(b.blocks.len());
        if h as usize >= dpre.len() {
            return 0;
        }
        let (hpre, hpost) = (dpre[h as usize], dpost[h as usize]);
        let r = lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let k = lbs[q as usize];
            if k as usize >= dpre.len() || !(hpre <= dpre[k as usize] && dpost[k as usize] <= hpost) {
                return 0;
            }
            self.inl[k as usize] = true;
            self.inl_at.push(k);
            self.lblocks.push(k);
        }
        let mut backs: u32 = 0;
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    if k == h {
                        return 0;
                    }
                    self.latch = k;
                    backs += 1;
                }
            }
        }
        return backs;
    }

    fn reset_inl(self: &mut Self, nb: usize) {
        for q in 0..self.inl_at.len() {
            let k = self.inl_at[q] as usize;
            if k < self.inl.len() {
                self.inl[k] = false;
            }
        }
        for q in 0..self.lblocks.len() {
            let k = self.lblocks[q] as usize;
            if k < self.inl.len() {
                self.inl[k] = false;
            }
        }
        self.inl.truncate(nb);
        while self.inl.len() < nb {
            self.inl.push(false);
        }
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
    }

    pub(module) fn try_jam_vord(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        fmath: u8,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        h: u32,
        p: u32,
        u: u32,
        cl: Classes,
        part_bu: u32,
    ) u8 {
        if !(self.vord.contains(&true) && part_bu != 0 && lparent[h as usize] != NONE) {
            return 0;
        }
        let jk = self.jam_factor(b, inner, lparent, preh, h, u, cl, 2 * part_bu);
        if jk != 0 {
            self.keep_refusal(b, h);
            self.jam(b, jk);
            self.exposed = true;
            return 1;
        }
        let _ = self.shape(b, lb_at, lbs, h);
        return ast::pick(self.vplan(b, ptr, fmath, h, p, u, cl, false), 0u8, 2u8);
    }

    pub(module) fn init_ot_has_inner(self: &mut Self, nb: usize, lparent: []u32) bool {
        let mut any_nested = false;
        for k in 0..nb {
            if lparent[k] != NONE {
                any_nested = true;
                break;
            }
        }
        if !any_nested {
            return false;
        }
        fill(&mut self.ot_has_inner, nb, false);
        for k in 0..nb {
            if lparent[k] != NONE {
                self.ot_has_inner[lparent[k] as usize] = true;
            }
        }
        return true;
    }

    pub(module) fn emit_unroll_trap_br(
        self: &mut Self,
        b: &mut Body,
        h: u32,
        orig_t: Inst,
        orig_loc: u32,
        next_bk: u32,
        cont_is_b: bool,
    ) {
        let none: []Value = [];
        let trap_e = ast::pick(cont_is_b, orig_t.c, orig_t.b);
        let trap_tgt = b.edge_target(trap_e);
        self.args.truncate(0);
        for q in 0..b.edge_nargs(trap_e) {
            self.args.push(self.um(b, h, b.edge_arg(trap_e, q)));
        }
        let new_trap = b.edge(trap_tgt, &self.args);
        let new_next = b.edge(next_bk, none);
        let cond = self.um(b, h, orig_t.a);
        let (eb, ec) = if cont_is_b {
            (new_next, new_trap)
        } else {
            (new_trap, new_next)
        };
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: orig_t.aux, a: cond, b: eb, c: ec }, orig_loc);
    }

    pub(module) fn shape(self: &mut Self, b: &Body, lb_at: []u64, lbs: []u32, h: u32) u32 {
        self.reset_inl(b.blocks.len());
        let mut size: u32 = 0;
        let r = lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let k = lbs[q as usize];
            self.inl[k as usize] = true;
            self.inl_at.push(k);
            self.lblocks.push(k);
            size += b.blocks[k as usize].len;
        }
        let mut backs: u32 = 0;
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    self.latch = k;
                    backs += 1;
                }
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                if b.insts[i as usize].op == O_ASM {
                    return 0;
                }
            }
        }
        return ast::pick(backs == 1, size, 0);
    }

    pub(module) fn close(self: &mut Self, b: &mut Body, h: u32, dpre: []u32, dpost: []u32) bool {
        if !self.close_plan(b, h, dpre, dpost) {
            return false;
        }
        self.close_apply(b);
        return true;
    }

    pub(module) fn close_plan(self: &mut Self, b: &Body, h: u32, dpre: []u32, dpost: []u32) bool {
        let nb = b.blocks.len();
        self.lout.truncate(0);
        for q in 0..self.tblk.len() {
            let k = self.tblk[q] as usize;
            if k < self.tgt_of.len() {
                self.tgt_of[k] = NONE;
            }
        }
        self.tblk.truncate(0);
        self.bmask.truncate(0);
        for q in 0..self.tgts.len() {
            let t = self.tgts[q] as usize;
            if t < self.tused.len() {
                self.tused[t] = false;
            }
        }
        self.tgt_of.truncate(nb);
        self.tused.truncate(nb);
        while self.tgt_of.len() < nb {
            self.tgt_of.push(NONE);
        }
        while self.tused.len() < nb {
            self.tused.push(false);
        }
        let (hpre, hpost) = (dpre[h as usize], dpost[h as usize]);
        if self.close_scan(h, nb, dpre, dpost) {
            for q in 0..self.xscan.len() {
                let k = self.xscan[q];
                if (q == 0 || self.xscan[q - 1] != k) && !self.close_reads(b, k as usize, hpre, hpost, dpre, dpost) {
                    return false;
                }
            }
        } else {
            for k in 0..nb {
                if !self.close_reads(b, k, hpre, hpost, dpre, dpost) {
                    return false;
                }
            }
        }
        if self.lout.len() == 0 {
            return true;
        }
        self.tgts.truncate(0);
        for j in 0..self.lblocks.len() {
            b.succ_edges(term(b, self.lblocks[j]), &mut self.edges);
            for e in 0..self.edges.len() {
                let s = b.edge_target(self.edges[e]);
                if !self.inl[s as usize] && !self.tgts.contains(&s) {
                    self.tgts.push(s);
                }
            }
        }
        fill(&mut self.tmask, self.tgts.len(), 0);
        for j in 0..self.tblk.len() {
            let k = self.tblk[j] as usize;
            let x = self.proxy[k];
            let mut t = NONE;
            let mut tq: usize = 0;
            for q in 0..self.tgts.len() {
                let g = self.tgts[q];
                if x as usize < dpre.len() && g as usize < dpre.len() && dpre[g as usize] <= dpre[x as usize] && dpost[x as usize] <= dpost[g as usize] {
                    t = g;
                    tq = q;
                }
            }
            if t == NONE {
                return false;
            }
            self.tgt_of[k] = t;
            self.tused[t as usize] = true;
            self.tmask[tq] |= self.bmask[j];
        }
        let mut fast = h < self.xnb && h as usize < dpre.len();
        for q in 0..self.tgts.len() {
            fast = fast && (!self.tused[self.tgts[q] as usize] || self.tgts[q] < self.xnb);
        }
        if fast {
            for q in 0..self.tgts.len() {
                let t = self.tgts[q];
                if self.tused[t as usize] && self.close_entered(b, t, nb) {
                    return false;
                }
            }
            return true;
        }
        for k in 0..nb {
            if self.inl[k] {
                continue;
            }
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                if self.tused[b.edge_target(self.edges[e]) as usize] {
                    return false;
                }
            }
        }
        return true;
    }

    fn close_entered(self: &mut Self, b: &Body, t: u32, nb: usize) bool {
        self.close_preds(t, nb);
        for q in 0..self.xscan.len() {
            let k = self.xscan[q];
            if self.inl[k as usize] || q != 0 && self.xscan[q - 1] == k {
                continue;
            }
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == t {
                    return true;
                }
            }
        }
        return false;
    }

    fn close_preds(self: &mut Self, t: u32, nb: usize) {
        self.xscan.truncate(0);
        self.xstamp += 1;
        for q in self.ps_at[t as usize]..self.ps_at[t as usize + 1] {
            let k = self.ps[q as usize];
            self.xscan.push(k);
            let mut e = self.xof[k as usize];
            while e != NONE && self.xseen[e as usize] != self.xstamp {
                self.xseen[e as usize] = self.xstamp;
                self.close_took(e);
                e = self.xchain[e as usize];
            }
        }
        for q in 0..self.xloose.len() {
            self.close_took(self.xloose[q]);
        }
        for k in self.xcur..nb as u32 {
            self.xscan.push(k);
        }
        self.xscan.sort();
    }

    fn close_reads(self: &mut Self, b: &Body, k: usize, hpre: u32, hpost: u32, dpre: []u32, dpost: []u32) bool {
        let x = self.proxy[k] as usize;
        if self.inl[k] || x < dpre.len() && !(hpre <= dpre[x] && dpost[x] <= hpost) && (x == 0 || dpre[x] != 0 || dpost[x] != 0) {
            return true;
        }
        let bk = b.blocks[k];
        let mut mask: u32 = 0;
        for i in bk.start..bk.start + bk.len {
            self.outside_uses(b, b.insts[i as usize]);
            for q in 0..self.uses.len() {
                let v = self.uses[q];
                if self.defined_in(v) {
                    let mut ix = self.lout.len();
                    for j in 0..self.lout.len() {
                        if self.lout[j] == v {
                            ix = j;
                            break;
                        }
                    }
                    if ix == self.lout.len() {
                        if ix == MAX_OUT {
                            return false;
                        }
                        self.lout.push(v);
                    }
                    mask |= 1u32 << ix as u32;
                }
            }
        }
        if mask != 0 {
            self.tgt_of[k] = 0;
            self.tblk.push(k as u32);
            self.bmask.push(mask);
        }
        return true;
    }

    pub(module) fn close_apply(self: &mut Self, b: &mut Body) {
        if self.lout.len() == 0 {
            return;
        }
        self.lbase.truncate(0);
        for q in 0..self.tgts.len() {
            let tg = self.tgts[q];
            let mask = self.tmask[q];
            if !self.tused[tg as usize] {
                self.lbase.push(NONE);
                continue;
            }
            let tb = b.blocks[tg as usize];
            let land = b.blocks.len() as u32;
            let ps = b.params.len() as u32;
            for j in 0..tb.param_len as u32 {
                let pt = b.params[(tb.param_start + j) as usize];
                b.params.push(pt);
            }
            let mut nout: u16 = 0;
            for j in 0..self.lout.len() {
                if (mask & 1u32 << j as u32) != 0 {
                    let ty = b.type_of(self.lout[j]);
                    b.params.push(ty);
                    nout += 1;
                }
            }
            self.args.truncate(0);
            for j in 0..tb.param_len as u32 {
                self.args.push(VPARAM | ps + j);
            }
            let e = b.edge(tg, &self.args);
            let start = b.insts.len() as u32;
            b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 });
            let l0 = b.locs[tb.start as usize];
            b.locs.push(l0);
            if b.inl.len() != 0 {
                b.inl.push(0);
            }
            let npar = tb.param_len + nout;
            b.blocks.push(Block { start: start, len: 1, param_start: ps, param_len: npar, flags: tb.flags });
            push_count(b, tg);
            self.owner.push(land);
            for _ in 0..npar {
                self.powner.push(land);
            }
            self.inl.push(false);
            self.proxy.push(tg);
            self.lbase.push(ps + tb.param_len as u32);
            self.lmask = mask;
            for j in 0..self.lblocks.len() {
                let bk = b.blocks[self.lblocks[j] as usize];
                let i = bk.start + bk.len - 1;
                let t = self.land_edges(b, b.insts[i as usize], tg, land);
                b.insts[i as usize] = t;
            }
        }
        for j in 0..self.tblk.len() {
            let k = self.tblk[j] as usize;
            let mut base = NONE;
            let mut mask: u32 = 0;
            for q in 0..self.tgts.len() {
                if self.tgts[q] == self.tgt_of[k] {
                    base = self.lbase[q];
                    mask = self.tmask[q];
                }
            }
            self.lmask = mask;
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = self.relanded(b, b.insts[i as usize], base);
                b.insts[i as usize] = t;
            }
        }
    }

    // Collects bounds-check and invariant-guard branches inside loop `(h, u)` that can be eliminated
    // by hoisting a preheader range/comparison guard and versioning the loop into fast/slow copies.
    // Supports forward, countdown, rotated, offset-head, scaled-index, and capped-index checks up to `MAX_CHECKS`.
    pub(module) fn checks(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        self.fixes.truncate(0);
        self.fside.truncate(0);
        self.gx.truncate(0);
        self.gy.truncate(0);
        self.gsh.truncate(0);
        self.goff.truncate(0);
        self.gred.truncate(0);
        self.gbase.truncate(0);
        self.ginv.truncate(0);
        self.ginh.truncate(0);
        self.gsub.truncate(0);
        self.gsubv.truncate(0);
        self.gmul.truncate(0);
        self.gchecks = 0;
        self.cap_len.truncate(0);
        self.cap_v.truncate(0);
        self.cap_k.truncate(0);
        self.cap_x.truncate(0);
        if (b.blocks[h as usize].flags & BLOCK_NOVEC) != 0 {
            return false;
        }
        let th = term(b, h);
        let mut t = th;
        let mut ovf_head = VNONE;
        let mut cmp_b = h;
        if th.op == O_BR && th.a != VNONE && (th.a & VFLAG) != 0 {
            let ob = b.edge_target(th.b);
            let nb = b.edge_target(th.c);
            if cold(b, ob) && nb != h && self.inl[nb as usize] && b.edge_nargs(th.c) == 0 {
                let tc = term(b, nb);
                if tc.op == O_BR && tc.a != VNONE && (tc.a & (VPARAM | VFLAG)) == 0 {
                    ovf_head = th.a & ~VFLAG;
                    cmp_b = nb;
                    t = tc;
                }
            }
        }
        if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let ci = b.insts[t.a as usize];
        let in_taken = self.inl[b.edge_target(t.b) as usize];
        if in_taken == self.inl[b.edge_target(t.c) as usize] {
            return false;
        }
        let (rq, rn) = if ovf_head == VNONE && u != h && (cold(b, b.edge_target(t.b)) || cold(b, b.edge_target(t.c))) {
            self.rotated_test(b, h, u)
        } else {
            (VNONE, VNONE)
        };
        let rot = rq != VNONE;
        self.grot = ast::pick(rot, (rq & ~VPARAM) - b.blocks[h as usize].param_start, NONE);
        if rot {
            self.hn.truncate(0);
        }
        let (oq, step) = if rot {
            (VNONE, 0u64)
        } else {
            self.offset_head(b, ptr, h, p, u, t.a, in_taken, ovf_head)
        };
        if ovf_head != VNONE && (oq == VNONE || step == 0) {
            return false;
        }
        if ci.op != O_ICMP && oq == VNONE && !rot {
            return false;
        }
        if ovf_head != VNONE {
            self.fixes.push(h);
            self.fside.push(1u8);
        }
        if step != 0 {
            self.gx.push(ast::pick(self.hn.len() == 1, self.hn[0], VNONE));
            self.gy.push(VNONE);
            self.gsh.push(0);
            self.goff.push(step);
            self.gred.push(0);
            self.gbase.push(VNONE);
            self.gsub.push(0);
            self.gsubv.push(VNONE);
            self.gmul.push(VNONE);
        }
        let ne = !rot && oq == VNONE && (in_taken && ci.aux == C_NE || !in_taken && ci.aux == C_EQ);
        let hb0 = b.blocks[h as usize];
        let pa = (ci.a & VPARAM) != 0 && (ci.a & ~VPARAM) >= hb0.param_start && (ci.a & ~VPARAM) < hb0.param_start + hb0.param_len as u32;
        let pb = (ci.b & VPARAM) != 0 && (ci.b & ~VPARAM) >= hb0.param_start && (ci.b & ~VPARAM) < hb0.param_start + hb0.param_len as u32;
        self.gq = NONE;
        let cmp = ci.op == O_ICMP;
        let za = cmp && is_const(b, ci.a) && raw_const(b, ci.a) == 0;
        let zb = cmp && is_const(b, ci.b) && raw_const(b, ci.b) == 0;
        let qd = if pa && zb && (in_taken && (ci.aux == C_NE || ci.aux == C_UGT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_ULE)) {
            ci.a
        } else if pb && za && (in_taken && (ci.aux == C_NE || ci.aux == C_ULT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_UGE)) {
            ci.b
        } else {
            VNONE
        };
        self.grev = !rot && oq == VNONE && qd != VNONE && self.steps_down(b, h, u, qd, (qd & ~VPARAM) - hb0.param_start);
        if self.grev {
            self.gq = (qd & ~VPARAM) - hb0.param_start;
        }
        let (q, n, cond) = if rot {
            (rq, rn, C_ULT)
        } else if oq != VNONE {
            (oq, self.hn[0], C_ULT)
        } else if self.grev {
            (qd, VNONE, C_ULT)
        } else {
            let r = loop_lt_cmp(ci, in_taken, ne, pa);
            if r.0 == VNONE {
                return false;
            }
            r
        };
        let hb = b.blocks[h as usize];
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        if !self.grev && (self.defined_in(n) || n == VNONE) {
            return false;
        }
        self.gn = n;
        self.gcmp = cond;
        self.gin = in_taken;
        self.gplain = !rot && ovf_head == VNONE;
        if ne && !self.grev {
            let qi = (q & ~VPARAM) - hb.param_start;
            if !self.steps_by_one(b, h, u, q, qi) {
                return false;
            }
            self.gq = qi;
        }
        if cond == C_SLT {
            let qi = (q & ~VPARAM) - hb.param_start;
            let ty = b.params[(q & ~VPARAM) as usize];
            let init = b.edge_arg(term(b, p).a, qi);
            if !is_const(b, init) {
                return false;
            }
            let iv = b.insts[init as usize].a as u64 | b.insts[init as usize].b as u64 << 32;
            if sign_extend(iv, type_bits(ty, ptr)) < 0 || !self.steps_by_one(b, h, u, q, qi) {
                return false;
            }
        }
        // Scan internal blocks for cold-exiting bounds/invariant checks and merge redundant guard descriptors.
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            if (k == h || k == cmp_b) && !rot {
                continue;
            }
            let bt = term(b, k);
            if bt.op != O_BR || (bt.a & (VPARAM | VFLAG)) != 0 || bt.a == VNONE {
                continue;
            }
            let bc = b.insts[bt.a as usize];
            let cold_b = cold(b, b.edge_target(bt.b));
            let cold_c = cold(b, b.edge_target(bt.c));
            if cold_b != cold_c && !self.defined_in(bt.a) && b.type_of(bt.a) == T_I8 && self.ginv.len() < MAX_CHECKS {
                self.fixes.push(k);
                self.fside.push(ast::pick(cold_c, 0u8, 1u8));
                self.ginv.push(bt.a);
                self.ginh.push(cold_c);
                continue;
            }
            let (rsh, roff, rlen) = if self.grev || cold_b == cold_c {
                (0xFFu8, 0u64, VNONE)
            } else if bc.op == O_AND && cold_c {
                self.range_check(b, ptr, bc, q)
            } else if bc.op == O_ICMP {
                self.group_check(b, ptr, bt, cold_b, q)
            } else {
                (0xFFu8, 0u64, VNONE)
            };
            if bc.op != O_ICMP && rsh == 0xFF || cold_b == cold_c {
                continue;
            }
            let (mut sa, mut oa, mut ba) = self.affine(b, ptr, bc.a, q);
            let (mut sb, mut ob, mut bb) = self.affine(b, ptr, bc.b, q);
            let up_from = rsh == 0xFF && !self.grev && cond == C_ULT && self.hn.len() == 0;
            let mut ka = ast::pick(up_from && sa == 0xFF, self.counted_from(b, h, p, u, bc.a, q), 0u64);
            let mut kb = ast::pick(up_from && sb == 0xFF, self.counted_from(b, h, p, u, bc.b, q), 0u64);
            if ka != 0 {
                sa = 0;
            }
            if kb != 0 {
                sb = 0;
            }
            let va = ast::pick(up_from && sa == 0xFF, self.counted_from_value(b, h, u, bc.a, q), VNONE);
            let vb = ast::pick(up_from && sb == 0xFF, self.counted_from_value(b, h, u, bc.b, q), VNONE);
            if va != VNONE {
                sa = 0;
            }
            if vb != VNONE {
                sb = 0;
            }
            if rsh == 0xFF && sa == 0xFF {
                let (s2, k2, b2) = self.base_less(b, ptr, bc.a, q);
                if s2 != 0xFF {
                    sa = s2;
                    ka = k2;
                    ba = b2;
                }
            }
            if rsh == 0xFF && sb == 0xFF {
                let (s2, k2, b2) = self.base_less(b, ptr, bc.b, q);
                if s2 != 0xFF {
                    sb = s2;
                    kb = k2;
                    bb = b2;
                }
            }
            let plain_up = rsh == 0xFF && !self.grev && self.hn.len() == 0;
            let (ma, ca, ka2) = if plain_up && sa == 0xFF {
                self.scaled(b, ptr, bc.a, q)
            } else {
                (VNONE, VNONE, 0u64)
            };
            let (mb, cb, kb2) = if plain_up && sb == 0xFF {
                self.scaled(b, ptr, bc.b, q)
            } else {
                (VNONE, VNONE, 0u64)
            };
            if ma != VNONE {
                sa = 0;
                oa = ka2;
                ba = ca;
            }
            if mb != VNONE {
                sb = 0;
                ob = kb2;
                bb = cb;
            }
            let (fa, fb) = (sa, sb);
            if self.grev {
                sa = ast::pick(self.down_of(b, bc.a, q), 0u8, 0xFFu8);
                sb = ast::pick(self.down_of(b, bc.b, q), 0u8, 0xFFu8);
            } else if cond == C_ULT {
                if sa == 0xFF {
                    if self.mirrored(b, bc.a, q, n) {
                        sa = 0;
                    } else {
                        let (ok_w, bw) = self.bounded_base_add(b, ptr, bc.a, q, n);
                        if ok_w {
                            sa = 0;
                            ba = bw;
                        }
                    }
                }
                if sb == 0xFF {
                    if self.mirrored(b, bc.b, q, n) {
                        sb = 0;
                    } else {
                        let (ok_w, bw) = self.bounded_base_add(b, ptr, bc.b, q, n);
                        if ok_w {
                            sb = 0;
                            bb = bw;
                        }
                    }
                }
            }
            let ok = rsh != 0xFF || sa != 0xFF && (bc.aux == C_ULT && cold_c || bc.aux == C_UGE && cold_b) || sb != 0xFF && (bc.aux == C_UGT && cold_c || bc.aux == C_ULE && cold_b);
            if !ok {
                let xa = bc.aux == C_ULT && cold_c || bc.aux == C_UGE && cold_b;
                let xb = bc.aux == C_UGT && cold_c || bc.aux == C_ULE && cold_b;
                let ea = bc.aux == C_ULE && cold_c || bc.aux == C_UGT && cold_b;
                let eb = bc.aux == C_UGE && cold_c || bc.aux == C_ULT && cold_b;
                if rsh == 0xFF && !self.grev && (xa || xb || ea || eb) {
                    let (x, len) = ast::pick(xa || ea, (bc.a, bc.b), (bc.b, bc.a));
                    let (cv, ck, cx0) = self.capped(b, ptr, x);
                    let cx = cx0 || ea || eb;
                    if (cv != VNONE || ck != u64::MAX) && len != VNONE && !self.defined_in(len) && self.gx.len() + self.cap_len.len() < MAX_CHECKS {
                        self.fixes.push(k);
                        self.fside.push(ast::pick(cold_c, 0u8, 1u8));
                        self.gplain = false;
                        let mut at = self.cap_len.len();
                        for g in 0..self.cap_len.len() {
                            if self.cap_len[g] == len && self.cap_v[g] == cv && self.cap_x[g] == cx {
                                at = g;
                            }
                        }
                        if at == self.cap_len.len() {
                            self.cap_len.push(len);
                            self.cap_v.push(cv);
                            self.cap_k.push(ck);
                            self.cap_x.push(cx);
                        } else if cv == VNONE && ck > self.cap_k[at] {
                            self.cap_k[at] = ck;
                        }
                    }
                }
                continue;
            }
            let on_a = sa != 0xFF && (bc.aux == C_ULT || bc.aux == C_UGE);
            let len = if rsh != 0xFF {
                rlen
            } else if on_a {
                bc.b
            } else {
                bc.a
            };
            let (sh, off, base) = if rsh != 0xFF {
                (rsh, roff, VNONE)
            } else if on_a {
                (sa, oa, ba)
            } else {
                (sb, ob, bb)
            };
            let ksub = ast::pick(rsh != 0xFF, 0u64, ast::pick(on_a, ka, kb));
            let vsub = ast::pick(rsh != 0xFF, VNONE, ast::pick(on_a, va, vb));
            let wmul = ast::pick(rsh != 0xFF, VNONE, ast::pick(on_a, ma, mb));
            let it = if rsh != 0xFF || self.grev {
                b.type_of(ast::pick(self.grev, q, n))
            } else {
                b.type_of(ast::pick(on_a, bc.a, bc.b))
            };
            if len == VNONE || self.defined_in(len) || b.type_of(len) != it {
                continue;
            }
            let mut gn = n;
            let mut goff = off;
            if self.hn.len() != 0 {
                if sh != 0 && self.hoff != 0 || base != VNONE {
                    continue;
                }
                gn = ast::pick(self.hn.len() == 1, n, VNONE);
                for g in 0..self.hn.len() {
                    if self.hn[g] == len {
                        gn = len;
                    }
                }
                goff = if off > self.hoff {
                    off - self.hoff
                } else {
                    0u64
                };
            }
            let mut red: u64 = 0;
            if sh == 0 && base == VNONE && ksub == 0 && vsub == VNONE && wmul == VNONE && goff != 0 && gn != VNONE && !self.grev {
                let qi = (q & ~VPARAM) - b.blocks[h as usize].param_start;
                let k = if step != 0 {
                    step
                } else {
                    self.step_of(b, h, u, q, qi)
                };
                let (nb, hoff) = if self.hn.len() != 0 {
                    (gn, self.hoff)
                } else {
                    offset_bound(b, gn)
                };
                let init = b.edge_arg(term(b, p).a, qi);
                if k > 1 && (k & k - 1) == 0 && mult_of(b, init, k, MULT_DEPTH) && mult_of(b, nb, k, MULT_DEPTH) {
                    red = goff.min((k - (hoff % k + 1) % k) % k);
                }
            }
            let mut at = self.gx.len();
            for g in 0..self.gx.len() {
                if self.gx[g] == gn && self.gy[g] == len && self.gsh[g] == sh && self.gbase[g] == base && ast::pick(
                    base == VNONE,
                    self.gsub[g] != 0 == (ksub != 0),
                    self.gsub[g] == ksub,
                ) && self.gsubv[g] == vsub && self.gmul[g] == wmul {
                    at = g;
                }
            }
            if at == self.gx.len() && at + ast::pick(vsub != VNONE, 1usize, 0) >= MAX_CHECKS {
                continue;
            }
            if rsh != 0xFF || sh != 0 || ast::pick(on_a, fa, fb) == 0xFF || base != VNONE && off != 0 || ksub != 0 || vsub != VNONE || wmul != VNONE {
                self.gplain = false;
            }
            if base != VNONE || off != 0 {
                let init = b.edge_arg(term(b, p).a, (q & ~VPARAM) - b.blocks[h as usize].param_start);
                let top = mask_of(type_bits(it, ptr));
                let s0 = if is_const(b, init) {
                    raw_const(b, init)
                } else {
                    u64::MAX
                };
                let nk = if is_const(b, self.gn) {
                    raw_const(b, self.gn) & top
                } else {
                    0u64
                };
                if s0 != 0 && (base != VNONE || s0 > top - off && (nk == 0 || nk - 1 > top - off)) {
                    self.gplain = false;
                }
            }
            if vsub != VNONE && at == self.gx.len() {
                let qi = (q & ~VPARAM) - b.blocks[h as usize].param_start;
                self.gx.push(vsub);
                self.gy.push(b.edge_arg(term(b, p).a, qi));
                self.gsh.push(0);
                self.goff.push(0);
                self.gred.push(0);
                self.gbase.push(VNONE);
                self.gsub.push(0);
                self.gsubv.push(VNONE);
                self.gmul.push(VNONE);
                at = self.gx.len();
            }
            self.fixes.push(k);
            self.fside.push(ast::pick(cold_c, 0u8, 1u8));
            if at == self.gx.len() {
                self.gx.push(gn);
                self.gy.push(len);
                self.gsh.push(sh);
                self.goff.push(goff);
                self.gred.push(red);
                self.gbase.push(base);
                self.gsub.push(ksub);
                self.gsubv.push(vsub);
                self.gmul.push(wmul);
            } else if goff > self.goff[at] {
                let eff = (self.goff[at] - self.gred[at]).max(goff - red);
                self.goff[at] = goff;
                self.gred[at] = goff - eff;
            } else if ksub != 0 && ksub < self.gsub[at] && base == VNONE {
                self.gsub[at] = ksub;
            }
        }
        // Fold unsigned `addo.u(inv_base, q / wrapped_iv)` overflow branches whose `n <= len - inv_base`
        // guard is already present (since `len <= uN::MAX` implies `inv_base + y < inv_base + n <= len`).
        if cond == C_ULT && !self.grev && self.hn.len() == 0 && self.gx.len() != 0 {
            for j in 0..self.lblocks.len() {
                let k = self.lblocks[j];
                if (k == h || k == cmp_b) && !rot {
                    continue;
                }
                let bt = term(b, k);
                if bt.op != O_BR || (bt.a & VFLAG) == 0 {
                    continue;
                }
                let cold_b = cold(b, b.edge_target(bt.b));
                let cold_c = cold(b, b.edge_target(bt.c));
                if !cold_b || cold_c {
                    continue;
                }
                let ai = bt.a & ~VFLAG;
                let at = b.insts[ai as usize];
                if at.op != O_ADDO || (at.aux & OV_SIGNED) != 0 {
                    continue;
                }
                let (ok_w, bw) = self.bounded_base_add(b, ptr, ai, q, n);
                if !ok_w || bw == VNONE {
                    continue;
                }
                let mut guarded_base = false;
                for g in 0..self.gx.len() {
                    if self.gx[g] == n && self.gbase[g] == bw && self.gsh[g] == 0 && self.gsub[g] == 0 && self.gsubv[g] == VNONE && self.gmul[g] == VNONE && self.gy[g] != VNONE {
                        guarded_base = true;
                        break;
                    }
                }
                if guarded_base {
                    self.fixes.push(k);
                    self.fside.push(1u8);
                    self.gplain = false;
                }
            }
        }
        self.gchecks = self.cap_len.len() as u32;
        for g in 0..self.gx.len() {
            if self.gy[g] == VNONE || self.gx[g] != VNONE && self.gx[g] == self.gy[g] && self.gsh[g] == 0 && self.goff[g] <= self.gred[g] && self.gbase[g] == VNONE && self.gsub[g] == 0 && self.gsubv[g] == VNONE && self.gmul[g] == VNONE {
                continue;
            }
            self.gchecks += ast::pick(least_of_two(b, self.gy[g]), 2u32, 1u32);
        }
        self.gcond = C_ULE;
        return self.fixes.len() != 0 && !self.guarded(b, p);
    }

    fn range_check(self: &Self, b: &Body, ptr: u32, t: Inst, q: Value) (u8, u64, Value) {
        for side in 0..2u32 {
            let (x, y) = if side == 0 {
                (t.a, t.b)
            } else {
                (t.b, t.a)
            };
            if x == VNONE || y == VNONE || (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let le = b.insts[x as usize];
            let ge = b.insts[y as usize];
            if le.op != O_ICMP || ge.op != O_ICMP || le.aux != C_ULE && le.aux != C_UGE || ge.aux != C_ULE && ge.aux != C_UGE {
                continue;
            }
            let (v, len) = if le.aux == C_ULE {
                (le.a, le.b)
            } else {
                (le.b, le.a)
            };
            let (d, wv) = if ge.aux == C_UGE {
                (ge.a, ge.b)
            } else {
                (ge.b, ge.a)
            };
            if d == VNONE || (d & (VPARAM | VFLAG)) != 0 || !is_const(b, wv) {
                continue;
            }
            let s = b.insts[d as usize];
            let w = raw_const(b, wv);
            if s.op != O_SUB || s.a != len || s.b != v || w == 0 || w >= 0x80000000 {
                continue;
            }
            let (sh, off, base) = self.affine(b, ptr, v, q);
            let max_i = mask_of(type_bits(b.type_of(v), ptr));
            if sh == 0xFF || base != VNONE || off >= 0x80000000 || off + w - 1 >= 0x80000000 || off + w - 1 > max_i {
                continue;
            }
            return (sh, off + w - 1, len);
        }
        return (0xFFu8, 0u64, VNONE);
    }

    const fn mirrored(self: &Self, b: &Body, x: Value, q: Value, n: Value) bool {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return false;
        }
        let t = b.insts[x as usize];
        if t.op != O_SUB || t.b != q || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let c = b.insts[t.a as usize];
        return c.op == O_SUB && c.a == n && is_const(b, c.b) && raw_const(b, c.b) == 1;
    }

    const fn wrapped_iv(self: &Self, b: &Body, ptr: u32, x: Value, q: Value, n: Value) bool {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return false;
        }
        let s = b.insts[x as usize];
        if s.op != O_SELECT || s.a == VNONE || (s.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let c = b.insts[s.a as usize];
        if c.op != O_ICMP || c.aux != C_EQ && c.aux != C_NE {
            return false;
        }
        let bits = type_bits(s.ty, ptr);
        if bits != type_bits(b.type_of(q), ptr) || bits != type_bits(b.type_of(n), ptr) {
            return false;
        }
        let mask = mask_of(bits);
        let (tv, fv) = if c.aux == C_EQ {
            (s.b, s.c)
        } else {
            (s.c, s.b)
        };
        let is_k = |v: Value, k: u64| is_const(b, v) && (raw_const(b, v) & mask) == k;
        let is_sub1 = |v: Value, base: Value| {
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let it = b.insts[v as usize];
            return (it.op == O_SUB || it.op == O_SUBO && (it.aux & OV_SIGNED) == 0) && it.ty == s.ty && it.a == base && is_k(
                it.b,
                1,
            );
        };
        let is_add1 = |v: Value, base: Value| {
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let it = b.insts[v as usize];
            return (it.op == O_ADD || it.op == O_ADDO && (it.aux & OV_SIGNED) == 0) && it.ty == s.ty && (it.a == base && is_k(
                it.b,
                1,
            ) || it.b == base && is_k(it.a, 1));
        };
        if (c.a == q && is_k(c.b, 0) || c.b == q && is_k(c.a, 0)) && is_sub1(tv, n) && is_sub1(fv, q) {
            return true;
        }
        if (c.a == n && is_add1(c.b, q) && fv == c.b || c.b == n && is_add1(c.a, q) && fv == c.a) && is_k(tv, 0) {
            return true;
        }
        return false;
    }

    fn bounded_base_add(self: &Self, b: &Body, ptr: u32, x: Value, q: Value, n: Value) (bool, Value) {
        if self.wrapped_iv(b, ptr, x, q, n) {
            return (true, VNONE);
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return (false, VNONE);
        }
        let t = b.insts[x as usize];
        if t.op != O_ADD && (t.op != O_ADDO || (t.aux & OV_SIGNED) != 0) {
            return (false, VNONE);
        }
        if type_bits(t.ty, ptr) != type_bits(b.type_of(q), ptr) {
            return (false, VNONE);
        }
        for side in 0..2u32 {
            let (y, base) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
            if base == VNONE || is_const(b, base) || !self.inv_expr(b, base, INV_DEPTH) {
                continue;
            }
            if y == q || self.wrapped_iv(b, ptr, y, q, n) {
                return (true, base);
            }
        }
        return (false, VNONE);
    }

    fn group_check(self: &Self, b: &Body, ptr: u32, bt: Inst, cold_b: bool, q: Value) (u8, u64, Value) {
        let bc = b.insts[bt.a as usize];
        let (sh0, off0, l0, _) = self.room_test(b, ptr, bc, cold_b, q);
        if sh0 != 0xFF {
            return (sh0, off0, l0);
        }
        let r = if cold_b {
            opposite(bc.aux)
        } else {
            bc.aux
        };
        let (x, len) = if r == C_ULE {
            (bc.a, bc.b)
        } else if r == C_UGE {
            (bc.b, bc.a)
        } else {
            (VNONE, VNONE)
        };
        if x == VNONE {
            return (0xFFu8, 0u64, VNONE);
        }
        let nt = term(b, b.edge_target(ast::pick(cold_b, bt.c, bt.b)));
        if nt.op != O_BR || nt.a == VNONE || (nt.a & (VPARAM | VFLAG)) != 0 || b.insts[nt.a as usize].op != O_ICMP {
            return (0xFFu8, 0u64, VNONE);
        }
        for side in 0..2u32 {
            let (sh, off, l, x2) = self.room_test(b, ptr, b.insts[nt.a as usize], side == 0, q);
            if sh != 0xFF && l == len && x2 == x {
                return (sh, off, len);
            }
        }
        return (0xFFu8, 0u64, VNONE);
    }

    fn room_test(self: &Self, b: &Body, ptr: u32, t: Inst, fails_true: bool, q: Value) (u8, u64, Value, Value) {
        let r = if fails_true {
            opposite(t.aux)
        } else {
            t.aux
        };
        let (d, wv) = if r == C_UGE {
            (t.a, t.b)
        } else if r == C_ULE {
            (t.b, t.a)
        } else {
            (VNONE, VNONE)
        };
        if d == VNONE || (d & (VPARAM | VFLAG)) != 0 || !is_const(b, wv) {
            return (0xFFu8, 0u64, VNONE, VNONE);
        }
        let s = b.insts[d as usize];
        let w = raw_const(b, wv);
        if s.op != O_SUB || w == 0 || w >= 0x80000000 {
            return (0xFFu8, 0u64, VNONE, VNONE);
        }
        let (sh, off, base) = self.affine(b, ptr, s.b, q);
        let max_i = mask_of(type_bits(b.type_of(s.b), ptr));
        if sh == 0xFF || base != VNONE || off >= 0x80000000 || off + w - 1 >= 0x80000000 || off + w - 1 > max_i {
            return (0xFFu8, 0u64, VNONE, VNONE);
        }
        return (sh, off + w - 1, s.a, s.b);
    }

    // Matches header exit tests of the form `(q + k) < n` or `q < n0 && q < n1` (including
    // overflow-checked stepping `ovf_head`), returning the underlying counter parameter and constant
    // offset step so `checks` can derive exact preheader upper-bound guards.
    fn offset_head(
        self: &mut Self,
        b: &Body,
        ptr: u32,
        h: u32,
        p: u32,
        u: u32,
        c: Value,
        in_taken: bool,
        ovf_head: Value,
    ) (Value, u64) {
        self.hn.truncate(0);
        self.hoff = 0;
        if c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
            return (VNONE, 0u64);
        }
        let ct = b.insts[c as usize];
        let two = ct.op == ast::pick(in_taken, O_AND, O_OR) && ct.a != ct.b;
        let mut sum = VNONE;
        let mut strict = false;
        for leaf in 0..1u32 + two as u32 {
            let v = if !two {
                c
            } else if leaf == 0 {
                ct.a
            } else {
                ct.b
            };
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICMP {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            let t = b.insts[v as usize];
            let r = if in_taken {
                t.aux
            } else {
                opposite(t.aux)
            };
            let (x, n) = if r == C_ULT || r == C_ULE {
                (t.a, t.b)
            } else if r == C_UGT || r == C_UGE {
                (t.b, t.a)
            } else {
                (VNONE, VNONE)
            };
            let st = r == C_ULT || r == C_UGT;
            if x == VNONE || n == VNONE || self.defined_in(n) || leaf != 0 && (x != sum || st != strict) {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            sum = x;
            strict = st;
            self.hn.push(n);
        }
        let hb = b.blocks[h as usize];
        let is_hparam = |v: Value| (v & VPARAM) != 0 && v != VNONE && (v & ~VPARAM) >= hb.param_start && (v & ~VPARAM) < hb.param_start + hb.param_len as u32;
        if is_hparam(sum) {
            if ovf_head != VNONE {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            if strict && two {
                return (sum, 0u64);
            }
            let ty = b.type_of(sum);
            if !is_int(ty) || ty == T_I128 {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            for j in 0..self.hn.len() {
                if b.type_of(self.hn[j]) != ty {
                    self.hn.truncate(0);
                    return (VNONE, 0u64);
                }
            }
            let top = mask_of(type_bits(ty, ptr));
            let si = (sum & ~VPARAM) - hb.param_start;
            let inits = b.edge_arg(term(b, p).a, si);
            if inits == VNONE || (inits & (VPARAM | VFLAG)) != 0 || !is_const(b, inits) {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            let s0 = raw_const(b, inits) & top;
            let mut d: u64 = 0;
            b.succ_edges(term(b, u), &mut self.edges);
            for j in 0..self.edges.len() {
                let e = self.edges[j];
                if b.edge_target(e) != h {
                    continue;
                }
                let nv = b.edge_arg(e, si);
                if nv == VNONE || (nv & (VPARAM | VFLAG)) != 0 {
                    d = 0;
                    break;
                }
                let ns = b.insts[nv as usize];
                let dj = if ns.op == O_ADD && ns.ty == ty && ns.a == sum && is_const(b, ns.b) {
                    raw_const(b, ns.b) & top
                } else {
                    0u64
                };
                if dj == 0 || d != 0 && dj != d {
                    d = 0;
                    break;
                }
                d = dj;
            }
            if d == 0 {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            for qi in 0..hb.param_len as u32 {
                if qi == si {
                    continue;
                }
                let q = VPARAM | hb.param_start + qi;
                if b.type_of(q) != ty {
                    continue;
                }
                let initq = b.edge_arg(term(b, p).a, qi);
                if initq == VNONE || (initq & (VPARAM | VFLAG)) != 0 || !is_const(b, initq) {
                    continue;
                }
                let q0 = raw_const(b, initq) & top;
                if s0 <= q0 {
                    continue;
                }
                let k = s0 - q0;
                let mut ok = true;
                for j in 0..self.edges.len() {
                    let e = self.edges[j];
                    if b.edge_target(e) != h {
                        continue;
                    }
                    let nv = b.edge_arg(e, qi);
                    if nv == sum && d == k {
                        continue;
                    }
                    if nv == VNONE || (nv & (VPARAM | VFLAG)) != 0 {
                        ok = false;
                        break;
                    }
                    let nq = b.insts[nv as usize];
                    if !(nq.op == O_ADD && nq.ty == ty && nq.a == q && is_const(b, nq.b) && (raw_const(b, nq.b) & top) == d) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    self.hoff = if strict {
                        k
                    } else {
                        k - 1
                    };
                    return (q, d);
                }
            }
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        if (sum & (VPARAM | VFLAG)) != 0 {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        let ty = b.type_of(sum);
        let top = mask_of(type_bits(ty, ptr));
        let st = b.insts[sum as usize];
        let add_ok = st.op == O_ADD && ovf_head == VNONE || st.op == O_ADDO && (st.aux & OV_SIGNED) == 0 && sum == ovf_head;
        if !add_ok || !is_int(ty) || ty == T_I128 || !is_hparam(st.a) || !is_const(b, st.b) {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        let q = st.a;
        let k = raw_const(b, st.b) & top;
        let qi = (q & ~VPARAM) - hb.param_start;
        let init = b.edge_arg(term(b, p).a, qi);
        if k == 0 || init == VNONE || (init & (VPARAM | VFLAG)) != 0 || !is_const(b, init) || (raw_const(b, init) & top) > top - k {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        let mut d: u64 = 0;
        b.succ_edges(term(b, u), &mut self.edges);
        for j in 0..self.edges.len() {
            let e = self.edges[j];
            if b.edge_target(e) != h {
                continue;
            }
            let nv = b.edge_arg(e, qi);
            if nv == VNONE || (nv & (VPARAM | VFLAG)) != 0 {
                d = 0;
                break;
            }
            let si = b.insts[nv as usize];
            let step_ok = si.op == O_ADD || si.op == O_ADDO && (si.aux & OV_SIGNED) == 0 && nv == sum;
            let dj = if step_ok && si.ty == ty && si.a == q && is_const(b, si.b) {
                raw_const(b, si.b) & top
            } else {
                0u64
            };
            if dj == 0 || d != 0 && dj != d {
                d = 0;
                break;
            }
            d = dj;
        }
        if d == 0 {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        for j in 0..self.hn.len() {
            if b.type_of(self.hn[j]) != ty {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
        }
        self.hoff = if strict {
            k
        } else {
            k - 1
        };
        return (q, d);
    }

    fn affine(self: &Self, b: &Body, ptr: u32, x: Value, q: Value) (u8, u64, Value) {
        if x == q {
            return (0u8, 0u64, VNONE);
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return (0xFFu8, 0u64, VNONE);
        }
        let t = b.insts[x as usize];
        if t.op == O_ZEXT && t.a == q {
            return (0u8, 0u64, VNONE);
        }
        let bits = type_bits(t.ty, ptr);
        let k = if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && t.b < b.insts.len() as u32 && b.insts[t.b as usize].op == O_ICONST {
            b.insts[t.b as usize].a as u64 | b.insts[t.b as usize].b as u64 << 32
        } else {
            u64::MAX
        };
        if t.op == O_ADD && k == u64::MAX && bits == type_bits(b.type_of(q), ptr) {
            for side in 0..2u32 {
                let (y, c) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
                if c == VNONE || !self.inv_expr(b, c, INV_DEPTH) || is_const(b, c) {
                    continue;
                }
                let (s, k0, b0) = self.affine(b, ptr, y, q);
                if s != 0xFF && k0 == 0 && b0 == VNONE {
                    return (s, 0u64, c);
                }
            }
        }
        if k == u64::MAX {
            return (0xFFu8, 0u64, VNONE);
        }
        if t.a == q && t.op == O_SHL && k >= 1 && k < 16 {
            return (k as u8, 0u64, VNONE);
        }
        if t.a == q && t.op == O_MUL && k >= 2 && k <= 0x8000 && (k & k - 1) == 0 {
            return (k.trailing_zeros() as u8, 0u64, VNONE);
        }
        if (t.op == O_ADD || t.op == O_OR) && k < 0x80000000 && bits == type_bits(b.type_of(q), ptr) {
            let (s, c, b0) = self.affine(b, ptr, t.a, q);
            if s != 0xFF && c == 0 && b0 == VNONE && (t.op == O_ADD || k < 1u64 << s as u64) {
                return (s, k, VNONE);
            }
        }
        return (0xFFu8, 0u64, VNONE);
    }

    pub(module) const fn all_guards_assumed(self: &Self, b: &Body, p: u32) bool {
        if self.grev || self.hn.len() != 0 || self.ginv.len() != 0 || self.cap_len.len() != 0 || self.gx.len() == 0 || self.gcond != C_ULE {
            return false;
        }
        for k in 0..self.gx.len() {
            let x = self.gx[k];
            let y = self.gy[k];
            if x == VNONE || y == VNONE || self.gsh[k] != 0 || self.goff[k] != 0 || self.gred[k] != 0 || self.gbase[k] != VNONE || self.gsub[k] != 0 || self.gsubv[k] != VNONE || self.gmul[k] != VNONE {
                return false;
            }
            if b.type_of(x) != b.type_of(y) || !assumed_rel_holds(b, p, x, y, false, false) {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn guarded(self: &Self, b: &Body, p: u32) bool {
        for k in 0..b.blocks.len() {
            let t = term(b, k as u32);
            if t.op == O_BR && b.edge_target(t.c) == p && b.edge_target(t.b) != p && self.is_guard(b, t.a) {
                return true;
            }
        }
        return false;
    }

    fn base_less(self: &Self, b: &Body, ptr: u32, x: Value, q: Value) (u8, u64, Value) {
        let none = (0xFFu8, 0u64, VNONE);
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || b.insts[x as usize].op != O_SUB || !is_const(
            b,
            b.insts[x as usize].b,
        ) {
            return none;
        }
        let k = raw_const(b, b.insts[x as usize].b) & mask_of(type_bits(b.type_of(x), ptr));
        let (s, c, base) = self.affine(b, ptr, b.insts[x as usize].a, q);
        if s == 0xFF || c != 0 || base == VNONE || k == 0 {
            return none;
        }
        return (s, k, base);
    }

    fn capped(self: &Self, b: &Body, ptr: u32, x: Value) (Value, u64, bool) {
        let none = (VNONE, u64::MAX, false);
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || is_vec(b.insts[x as usize].ty) || !is_int(
            b.insts[x as usize].ty,
        ) || b.insts[x as usize].ty == T_I128 {
            return none;
        }
        let t = b.insts[x as usize];
        let k = cap_const(b, ptr, x, 6);
        if k < mask_of(type_bits(t.ty, ptr)) && k < 1u64 << 31 {
            return (VNONE, k, false);
        }
        if t.op == O_AND || t.op == O_UREM {
            for side in 0..2u32 {
                let c = ast::pick(side == 0, t.b, t.a);
                if t.op == O_UREM && side == 1 {
                    break;
                }
                if c != VNONE && (c & VFLAG) == 0 && !self.defined_in(c) && !is_const(b, c) {
                    return (c, 0u64, t.op == O_UREM);
                }
            }
        }
        return none;
    }

    const fn rotated_test(self: &mut Self, b: &Body, h: u32, u: u32) (Value, Value) {
        let none = (VNONE, VNONE);
        let t = term(b, u);
        if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || b.edge_target(t.b) == b.edge_target(t.c) {
            return none;
        }
        let to_b = b.edge_target(t.b) == h;
        if !to_b && b.edge_target(t.c) != h || self.inl[b.edge_target(ast::pick(to_b, t.c, t.b)) as usize] {
            return none;
        }
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP || is_vec(b.type_of(c.a)) {
            return none;
        }
        let (x, n) = if c.aux == C_ULT && to_b || c.aux == C_UGE && !to_b {
            (c.a, c.b)
        } else if c.aux == C_UGT && to_b || c.aux == C_ULE && !to_b {
            (c.b, c.a)
        } else {
            return none;
        };
        if n == VNONE || self.defined_in(n) {
            return none;
        }
        let back = ast::pick(to_b, t.b, t.c);
        let hb = b.blocks[h as usize];
        for qi in 0..hb.param_len as u32 {
            let q = VPARAM | hb.param_start + qi;
            if b.edge_arg(back, qi) == x && self.steps_by_one(b, h, u, q, qi) {
                return (q, n);
            }
        }
        return none;
    }

    fn inv_expr(self: &Self, b: &Body, v: Value, d: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if !self.defined_in(v) {
            return true;
        }
        if d == 0 || (v & VPARAM) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        return (t.op == O_ADD || t.op == O_SUB) && is_int(t.ty) && !is_vec(t.ty) && self.inv_expr(b, t.a, d - 1) && self.inv_expr(
            b,
            t.b,
            d - 1,
        );
    }

    fn inv_copy(self: &Self, b: &mut Body, v: Value, l: u32) Value {
        if v == VNONE || !self.defined_in(v) {
            return v;
        }
        let t = b.insts[v as usize];
        let x = self.inv_copy(b, t.a, l);
        let y = self.inv_copy(b, t.b, l);
        return vpush(b, bin(t.op, t.ty, x, y), l);
    }

    pub(module) fn scaled(self: &Self, b: &Body, ptr: u32, x: Value, q: Value) (Value, Value, u64) {
        let none = (VNONE, VNONE, 0u64);
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return none;
        }
        let t = b.insts[x as usize];
        let is_mul = |v: Value| (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_MUL;
        let (m, c) = if t.op == O_MUL {
            (x, VNONE)
        } else if t.op == O_ADD && is_mul(t.a) {
            (t.a, t.b)
        } else if t.op == O_ADD && is_mul(t.b) {
            (t.b, t.a)
        } else {
            return none;
        };
        if c != VNONE && ((c & VFLAG) != 0 || self.defined_in(c)) || !is_mul(m) {
            return none;
        }
        let mt = b.insts[m as usize];
        let w = if mt.a == q {
            mt.b
        } else if mt.b == q {
            mt.a
        } else {
            return none;
        };
        if w == VNONE || (w & VFLAG) != 0 || self.defined_in(w) {
            return none;
        }
        if c != VNONE && is_const(b, c) {
            return (w, VNONE, raw_const(b, c) & mask_of(type_bits(t.ty, ptr)));
        }
        return (w, c, 0u64);
    }

    fn scaled_guard(self: &mut Self, b: &mut Body, k: usize, l0: u32) Value {
        let n = self.gx[k];
        let ty = b.type_of(n);
        let one = vpush(b, iconst_of(ty, 1), l0);
        let nm = vpush(b, bin(O_SUB, ty, n, one), l0);
        let pr = vpush(b, Inst { op: O_MULO, ty: ty, aux: 0, a: nm, b: self.gmul[k], c: VNONE }, l0);
        let mut bad = VFLAG | pr;
        let mut sum = pr;
        let c = if self.gbase[k] != VNONE {
            self.gbase[k]
        } else if self.goff[k] != 0 {
            vpush(b, iconst_of(ty, self.goff[k]), l0)
        } else {
            VNONE
        };
        if c != VNONE {
            sum = vpush(b, Inst { op: O_ADDO, ty: ty, aux: 0, a: pr, b: c, c: VNONE }, l0);
            bad = vpush(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: bad, b: VFLAG | sum, c: 0 }, l0);
        }
        let top = vpush(b, iconst_of(ty, mask_of(type_bits(ty, 8))), l0);
        let last = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: bad, b: top, c: sum }, l0);
        return vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: last, b: self.gy[k], c: 0 }, l0);
    }

    const fn counted_from_value(self: &mut Self, b: &Body, h: u32, u: u32, x: Value, q: Value) Value {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || b.insts[x as usize].op != O_SUB || b.insts[x as usize].a != q {
            return VNONE;
        }
        let c = b.insts[x as usize].b;
        let qi = (q & ~VPARAM) - b.blocks[h as usize].param_start;
        if c == VNONE || (c & VFLAG) != 0 || self.defined_in(c) || is_const(b, c) || !self.steps_by_one(b, h, u, q, qi) {
            return VNONE;
        }
        return c;
    }

    const fn counted_from(self: &mut Self, b: &Body, h: u32, p: u32, u: u32, x: Value, q: Value) u64 {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || b.insts[x as usize].op != O_SUB || b.insts[x as usize].a != q || !is_const(
            b,
            b.insts[x as usize].b,
        ) {
            return 0;
        }
        let k = raw_const(b, b.insts[x as usize].b) & mask_of(type_bits(b.type_of(q), 8));
        let hb = b.blocks[h as usize];
        let qi = (q & ~VPARAM) - hb.param_start;
        let init = b.edge_arg(term(b, p).a, qi);
        if k == 0 || k >= 1u64 << 31 || !is_const(b, init) || (raw_const(b, init) & mask_of(type_bits(b.type_of(q), 8))) < k || !self.steps_by_one(
            b,
            h,
            u,
            q,
            qi,
        ) {
            return 0;
        }
        return k;
    }

    const fn is_guard(self: &Self, b: &Body, v: Value) bool {
        let mut c = v;
        let mut k = self.gx.len();
        while k > 0 {
            k -= 1;
            if (c & (VPARAM | VFLAG)) != 0 || c == VNONE {
                return false;
            }
            let mut t = b.insts[c as usize];
            if k != 0 {
                if t.op != O_AND || (t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE {
                    return false;
                }
                c = t.a;
                t = b.insts[t.b as usize];
            }
            if t.op != O_ICMP || t.aux != self.gcond || t.a != self.gx[k] || t.b != self.gy[k] {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn step_of(self: &Self, b: &Body, h: u32, u: u32, q: Value, qi: u32) u64 {
        let e = back_edge(b, h, u);
        if e == NONE {
            return 0;
        }
        let nv = b.edge_arg(e, qi);
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
            return 0;
        }
        let si = b.insts[nv as usize];
        if si.op != O_ADD && si.op != O_ADDO || si.a != q || !is_const(b, si.b) {
            return 0;
        }
        return raw_const(b, si.b) & mask_of(type_bits(b.type_of(q), 8));
    }

    pub(module) const fn steps_by_one(self: &Self, b: &Body, h: u32, u: u32, q: Value, qi: u32) bool {
        return self.step_of(b, h, u, q, qi) == 1;
    }

    pub(module) const fn narrow_head(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        let hb = b.blocks[h as usize];
        if hb.len != 3 || (hb.flags & BLOCK_NOVEC) != 0 || u == h {
            return false;
        }
        let x = b.insts[hb.start as usize];
        let c = b.insts[(hb.start + 1) as usize];
        let t = b.insts[(hb.start + 2) as usize];
        if x.op != O_ZEXT || c.op != O_ICMP || t.op != O_BR || t.a != hb.start + 1 || !self.inl[b.edge_target(t.b) as usize] || self.inl[b.edge_target(
            t.c,
        ) as usize] || b.edge_nargs(t.b) != 0 {
            return false;
        }
        let n = if c.aux == C_ULT && c.a == hb.start {
            c.b
        } else if c.aux == C_UGT && c.b == hb.start {
            c.a
        } else {
            VNONE
        };
        let q = x.a;
        if n == VNONE || self.defined_in(n) || (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        let qt = b.type_of(q);
        let bits = type_bits(qt, 8);
        if !is_int(qt) || bits >= type_bits(b.type_of(n), 8) || bits >= 64 || b.type_of(n) != x.ty {
            return false;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        if !self.steps_by_one(b, h, u, q, qi) {
            return false;
        }
        self.wq = qi;
        self.wty = qt;
        self.wtop = (1u64 << bits as u64) - 1;
        self.wn = n;
        return true;
    }

    const fn steps_down(self: &Self, b: &Body, h: u32, u: u32, q: Value, qi: u32) bool {
        let e = back_edge(b, h, u);
        if e == NONE {
            return false;
        }
        let nv = b.edge_arg(e, qi);
        return (nv & (VPARAM | VFLAG)) == 0 && nv != VNONE && down_by_one(b, b.insts[nv as usize], q);
    }

    const fn down_of(self: &Self, b: &Body, x: Value, q: Value) bool {
        return x != VNONE && (x & (VPARAM | VFLAG)) == 0 && self.defined_in(x) && down_by_one(b, b.insts[x as usize], q);
    }

    pub(module) fn invariant_branch(self: &mut Self, b: &Body) Value {
        self.fixes.truncate(0);
        self.fside.truncate(0);
        self.gx.truncate(0);
        self.gy.truncate(0);
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            let t = term(b, k);
            if t.op != O_BR || t.a == VNONE || self.defined_in(t.a) || is_const(b, t.a) {
                continue;
            }
            self.fixes.push(k);
            self.fside.push(0);
            return t.a;
        }
        return VNONE;
    }

    // Score a loop-invariant branch for duplicating unswitching: always accept loop-exiting
    // (trivial) branches, and require non-trivial cloning to eliminate either heavy work
    // (memory, call, panic, div, atomic, SIMD), multi-block control flow, a two-sided body,
    // or > 6 scalar instructions. Rejects tiny short-circuit boolean steps better left to cmov.
    pub(module) fn unswitch_branch(self: &mut Self, b: &Body, h: u32, dpre: []u32, dpost: []u32) Value {
        self.fixes.truncate(0);
        self.fside.truncate(0);
        self.gx.truncate(0);
        self.gy.truncate(0);
        let nl = self.lblocks.len();
        for j in 0..nl {
            let k = self.lblocks[j];
            let t = term(b, k);
            if t.op != O_BR || t.a == VNONE || self.defined_in(t.a) || is_const(b, t.a) {
                continue;
            }
            let bt = b.edge_target(t.b);
            let bf = b.edge_target(t.c);
            let trivial = !self.inl[bt as usize] || !self.inl[bf as usize];
            if !trivial {
                let mut bt_excl = bt != h && bt != k && bt as usize < dpre.len();
                let mut bf_excl = bf != h && bf != k && bf as usize < dpre.len();
                if bt_excl || bf_excl {
                    for p in 0..nl {
                        let pb = self.lblocks[p];
                        if pb == k {
                            continue;
                        }
                        let pt = term(b, pb);
                        let nec = edge_count(pt);
                        for e in 0..nec {
                            let tgt = b.edge_target(edge_of(b, pt, e));
                            if tgt == bt {
                                bt_excl = false;
                            }
                            if tgt == bf {
                                bf_excl = false;
                            }
                        }
                    }
                }
                let mut bt_blks: u32 = 0;
                let mut bt_insts: u32 = 0;
                let mut bt_heavy = false;
                let mut bf_blks: u32 = 0;
                let mut bf_insts: u32 = 0;
                let mut bf_heavy = false;
                for p in 0..nl {
                    let u = self.lblocks[p];
                    if u as usize >= dpre.len() {
                        continue;
                    }
                    let in_t = bt_excl && dpre[bt as usize] <= dpre[u as usize] && dpost[u as usize] <= dpost[bt as usize];
                    let in_f = bf_excl && dpre[bf as usize] <= dpre[u as usize] && dpost[u as usize] <= dpost[bf as usize];
                    if !in_t && !in_f {
                        continue;
                    }
                    let ub = b.blocks[u as usize];
                    let n_op = if ub.len > 0 {
                        ub.len - 1
                    } else {
                        0
                    };
                    let mut hvy = false;
                    for ii in ub.start..ub.start + ub.len {
                        let op = b.insts[ii as usize].op;
                        if op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op == O_CALL || op == O_CALLIND || op == O_PANIC || op == O_ASM || op == O_SYS || op >= O_SDIV && op <= O_UREM || op == O_FDIV || op == O_FSQRT || op >= O_ALOAD && op <= O_FENCE || op == O_VOP {
                            hvy = true;
                            break;
                        }
                    }
                    if in_t {
                        bt_blks += 1;
                        bt_insts += n_op;
                        bt_heavy = bt_heavy || hvy;
                    }
                    if in_f {
                        bf_blks += 1;
                        bf_insts += n_op;
                        bf_heavy = bf_heavy || hvy;
                    }
                }
                let worth = bt_heavy || bf_heavy || bt_blks >= 2 || bf_blks >= 2 || bt_insts + bf_insts > 6 || bt_excl && bf_excl && bt_insts >= 2 && bf_insts >= 2;
                if !worth {
                    continue;
                }
            }
            self.fixes.push(k);
            self.fside.push(0);
            return t.a;
        }
        return VNONE;
    }

    pub(module) const fn clip_ok(self: &Self, b: &Body, h: u32, u: u32, dpre: []u32, dpost: []u32) bool {
        if b.blocks[h as usize].param_len < 2 || !self.gplain || self.gcmp != C_ULT || self.grev || self.hn.len() != 0 || self.gq != NONE || self.gn == VNONE {
            return false;
        }
        for k in 0..self.gy.len() {
            if self.gy[k] == VNONE || b.type_of(self.gy[k]) != b.type_of(self.gn) {
                return false;
            }
        }
        for j in 0..self.fixes.len() {
            let k = self.fixes[j] as usize;
            if k >= dpre.len() || u as usize >= dpre.len() || !(dpre[k] <= dpre[u as usize] && dpost[u as usize] <= dpost[k]) {
                return false;
            }
        }
        return true;
    }

    fn clip(self: &mut Self, b: &mut Body, h: u32, p: u32, hc: u32) {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let n = self.gn;
        let ty = b.type_of(n);
        let gb = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start = b.insts.len() as u32;
        let mut m = n;
        for k in 0..self.gy.len() {
            let mut y = self.gy[k];
            if self.goff[k] != 0 || self.gbase[k] != VNONE {
                self.gbase[k] = self.inv_copy(b, self.gbase[k], l0);
                let c0 = if self.gbase[k] != VNONE {
                    self.gbase[k]
                } else {
                    vpush(b, iconst_of(ty, self.goff[k]), l0)
                };
                let zero = vpush(b, iconst_of(ty, 0), l0);
                let gt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: y, b: c0, c: 0 }, l0);
                let s1 = vpush(b, bin(O_SUB, ty, y, c0), l0);
                y = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: gt, b: s1, c: zero }, l0);
            }
            let lt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: y, b: m, c: 0 }, l0);
            m = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: y, c: m }, l0);
        }
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | ps + q);
        }
        let ein = b.edge(gb + 1, &self.args);
        let _ = vpush(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: ein, b: 0, c: 0 }, l0);
        self.close_block(b, gb, start, ps, hb.param_len, hb.flags, p);
        self.jump_block(b, hc, h, p);
        self.jump_block(b, h, h, p);
        let pe = term(b, p).a;
        b.pool[pe as usize] = gb;
        b.blocks.index_mut(gb as usize + 2).flags |= BLOCK_UNLIKELY;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        let cb = b.blocks[hc as usize];
        let ti = (cb.start + cb.len - 1) as usize;
        let mut tc = b.insts[ti];
        let ci = b.insts[tc.a as usize];
        b.insts.index_mut(tc.a as usize).a = ast::pick(ci.a == n, m, ci.a);
        b.insts.index_mut(tc.a as usize).b = ast::pick(ci.b == n, m, ci.b);
        let eo = ast::pick(self.gin, tc.c, tc.b);
        let et = b.edge_target(eo);
        let na = b.edge_nargs(eo);
        let tb = b.blocks.len() as u32;
        let tps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let eb = b.blocks[et as usize];
        for q in 0..na {
            let pt = b.params[(eb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start2 = b.insts.len() as u32;
        let lt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: m, b: n, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | tps + q);
        }
        let e1 = b.edge(gb + 2, &self.args);
        self.args.truncate(0);
        for q in 0..na {
            self.args.push(VPARAM | tps + hb.param_len as u32 + q);
        }
        let e2 = b.edge(et, &self.args);
        let _ = vpush(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: lt, b: e1, c: e2 }, l0);
        self.close_block(b, tb, start2, tps, hb.param_len + na as u16, cb.flags, p);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | cb.param_start + q);
        }
        for q in 0..na {
            self.args.push(b.edge_arg(eo, q));
        }
        let ne = b.edge(tb, &self.args);
        if self.gin {
            tc.c = ne;
        } else {
            tc.b = ne;
        }
        b.insts[ti] = tc;
        let ub = b.blocks.len() as u32;
        let start3 = b.insts.len() as u32;
        let _ = vpush(b, Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE }, l0);
        self.close_block(b, ub, start3, b.params.len() as u32, 0, hb.flags | BLOCK_UNLIKELY, p);
        let u = self.gu;
        let ub2 = b.blocks[u as usize];
        let ui = (ub2.start + ub2.len - 1) as usize;
        let mut tu = b.insts[ui];
        let none: [Value; 0] = [];
        let to_u = b.edge(ub, none[0..0]);
        if tu.op == O_JMP && b.edge_target(tu.a) == h {
            tu.a = to_u;
        } else if tu.op == O_BR {
            if b.edge_target(tu.b) == h {
                tu.b = to_u;
            }
            if b.edge_target(tu.c) == h {
                tu.c = to_u;
            }
        }
        b.insts[ui] = tu;
    }

    fn close_block(self: &mut Self, b: &mut Body, k: u32, start: u32, ps: u32, n: u16, fl: u16, p: u32) {
        let len = b.insts.len() as u32 - start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + len as usize);
        }
        b.blocks.push(Block { start: start, len: len, param_start: ps, param_len: n, flags: fl });
        if b.counts.len() + 1 == b.blocks.len() {
            let cc = if (fl & (BLOCK_RARE | BLOCK_UNLIKELY)) != 0 {
                0u64
            } else if p as usize < b.counts.len() {
                b.counts[p as usize]
            } else {
                0u64
            };
            b.counts.push(cc);
        }
        for _ in 0..len {
            self.owner.push(k);
        }
        for _ in 0..n {
            self.powner.push(k);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
    }

    const fn same_val(self: &Self, b: &Body, x: Value, y: Value, sa: u32, sb: u32, n: u32) bool {
        let xi = x & ~VFLAG;
        let yi = y & ~VFLAG;
        let ina = x != VNONE && (x & VPARAM) == 0 && xi >= sa && xi < sa + n;
        let inb = y != VNONE && (y & VPARAM) == 0 && yi >= sb && yi < sb + n;
        if ina || inb {
            return ina && inb && (x & VFLAG) == (y & VFLAG) && xi - sa == yi - sb;
        }
        if x == y {
            return true;
        }
        if (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 || x == VNONE || y == VNONE || self.owner[x as usize] != self.owner[y as usize] {
            return false;
        }
        let tx = b.insts[x as usize];
        let ty = b.insts[y as usize];
        if tx.op != O_LOAD || ty.op != tx.op || ty.ty != tx.ty || ty.aux != tx.aux || ty.a != tx.a || ty.c != tx.c {
            return false;
        }
        let (lo, hi) = if x < y {
            (x, y)
        } else {
            (y, x)
        };
        for j in lo + 1..hi {
            let f = op_form(b.insts[j as usize].op);
            if f != F_IMM && f != F_UN && f != F_BIN && f != F_CMP && f != F_TRI && f != F_PTRADD && f != F_LOAD {
                return false;
            }
        }
        return true;
    }

    pub(module) fn merge_sides(self: &mut Self, b: &mut Body, h: u32, p: u32, g: Value) bool {
        let k = self.fixes[0];
        let t = term(b, k);
        let sa = b.edge_target(t.b);
        let sb = b.edge_target(t.c);
        if t.op != O_BR || sa == sb || sa == h || sb == h || !self.inl[sa as usize] || !self.inl[sb as usize] || b.edge_nargs(
            t.b,
        ) != 0 || b.edge_nargs(t.c) != 0 {
            return false;
        }
        let mut na = 0u32;
        let mut nb = 0u32;
        for j in 0..self.lblocks.len() {
            b.succ_edges(term(b, self.lblocks[j]), &mut self.edges);
            for e in 0..self.edges.len() {
                let x = b.edge_target(self.edges[e]);
                na += ast::pick(x == sa, 1u32, 0u32);
                nb += ast::pick(x == sb, 1u32, 0u32);
            }
        }
        let ba = b.blocks[sa as usize];
        let bb = b.blocks[sb as usize];
        if na != 1 || nb != 1 || ba.len != bb.len || ba.param_len != 0 || bb.param_len != 0 {
            return false;
        }
        let n = ba.len;
        let ta = b.insts[(ba.start + n - 1) as usize];
        let tb = b.insts[(bb.start + n - 1) as usize];
        if ta.op != O_JMP || tb.op != O_JMP || b.edge_target(ta.a) != b.edge_target(tb.a) || b.edge_nargs(ta.a) != b.edge_nargs(
            tb.a,
        ) {
            return false;
        }
        for q in 0..b.edge_nargs(ta.a) {
            if !self.same_val(b, b.edge_arg(ta.a, q), b.edge_arg(tb.a, q), ba.start, bb.start, n) {
                return false;
            }
        }
        let mut at = NONE;
        let mut slot = 0u32;
        let mut ka = 0u64;
        let mut kb = 0u64;
        let mut kty = T_NONE;
        let mut flip = false;
        for m in 0..n - 1 {
            let x = b.insts[(ba.start + m) as usize];
            let y = b.insts[(bb.start + m) as usize];
            let f = op_form(x.op);
            if f != F_IMM && f != F_UN && f != F_BIN && f != F_CMP && f != F_TRI && f != F_PTRADD && f != F_LOAD && f != F_STORE || op_form(
                y.op,
            ) != f {
                return false;
            }
            let vals = f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE;
            let two = f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_STORE;
            let sa0 = !vals || self.same_val(b, x.a, y.a, ba.start, bb.start, n);
            let sb0 = !two || self.same_val(b, x.b, y.b, ba.start, bb.start, n);
            let sc0 = if f == F_TRI {
                self.same_val(b, x.c, y.c, ba.start, bb.start, n)
            } else {
                x.c == y.c
            };
            let raw = f != F_IMM || x.a == y.a && x.b == y.b;
            if x.op == y.op && x.ty == y.ty && x.aux == y.aux && sa0 && sb0 && sc0 && raw {
                continue;
            }
            if at != NONE {
                return false;
            }
            at = m;
            let addsub = x.op == O_ADD && y.op == O_SUB || x.op == O_SUB && y.op == O_ADD;
            if addsub && x.ty == y.ty && is_int(x.ty) && !is_vec(x.ty) && x.aux == y.aux && sa0 && is_const(b, x.b) && is_const(
                b,
                y.b,
            ) {
                flip = true;
                slot = 1;
                kty = x.ty;
                ka = ast::pick(x.op == O_ADD, raw_const(b, x.b), 0u64.wrapping_sub(raw_const(b, x.b)));
                kb = ast::pick(y.op == O_ADD, raw_const(b, y.b), 0u64.wrapping_sub(raw_const(b, y.b)));
                continue;
            }
            if x.op != y.op || x.ty != y.ty || x.aux != y.aux || f != F_BIN && f != F_CMP && f != F_TRI && f != F_STORE || f != F_TRI && x.c != y.c {
                return false;
            }
            let (ox, oy, s) = if !sa0 && sb0 && sc0 {
                (x.a, y.a, 0u32)
            } else if sa0 && !sb0 && sc0 {
                (x.b, y.b, 1u32)
            } else if sa0 && sb0 && !sc0 && f == F_TRI {
                (x.c, y.c, 2u32)
            } else {
                return false;
            };
            if !is_const(b, ox) || !is_const(b, oy) || b.insts[ox as usize].ty != b.insts[oy as usize].ty {
                return false;
            }
            slot = s;
            kty = b.insts[ox as usize].ty;
            ka = raw_const(b, ox);
            kb = raw_const(b, oy);
        }
        if at == NONE {
            return false;
        }
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let sk = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start = b.insts.len() as u32;
        let ca = vpush(b, iconst_of(kty, ka), l0);
        let cb = vpush(b, iconst_of(kty, kb), l0);
        let sel = vpush(b, Inst { op: O_SELECT, ty: kty, aux: 0, a: g, b: ca, c: cb }, l0);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | ps + q);
        }
        let e = b.edge(h, &self.args);
        let _ = vpush(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }, l0);
        let pf = b.blocks[p as usize].flags;
        self.close_block(b, sk, start, ps, hb.param_len, pf, p);
        let pe = term(b, p).a;
        b.pool[pe as usize] = sk;
        let ai = (ba.start + at) as usize;
        let mut x = b.insts[ai];
        if flip {
            x.op = O_ADD;
            x.aux &= ~(ARITH_NUW | ARITH_NSW);
        }
        if slot == 0 {
            x.a = sel;
        } else if slot == 1 {
            x.b = sel;
        } else {
            x.c = sel;
        }
        b.insts[ai] = x;
        fix_branch(b, k, 0);
        return true;
    }

    // Duplicates loop `h` into a guard-dispatched fast copy (with `self.fixes` branches folded) and
    // a slow fallback copy (original loop). Handles invariant unswitching (`g != VNONE`), range clipping
    // (`self.gclip`), alias-disjointness guards (`self.asink`), counter-narrowing (`self.wq`), and
    // hoisted bounds-check conjunctions (`self.gx`/`self.gy`).
    pub(module) fn version(self: &mut Self, b: &mut Body, h: u32, p: u32, g: Value) {
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        fill(&mut self.bmap, b.blocks.len(), NONE);
        for x in 0..nl {
            self.bmap[self.lblocks[x as usize] as usize] = first + x;
        }
        let hc = first + self.lpos(h);
        self.copy(b, h, hc);
        for j in 0..self.fixes.len() {
            let k = self.fixes[j];
            let side = self.fside[j];
            let tk = term(b, k);
            fix_branch(b, self.bmap[k as usize], side);
            if g != VNONE {
                fix_branch(b, k, 1 - side);
            } else if side == 1 && tk.op == O_BR && (tk.a & VFLAG) != 0 {
                let ai = tk.a & ~VFLAG;
                if self.inl[self.owner[ai as usize] as usize] {
                    let cai = self.imap[ai as usize];
                    if cai != VNONE && b.insts[cai as usize].op == O_ADDO && (b.insts[cai as usize].aux & OV_SIGNED) == 0 {
                        let fv = VFLAG | cai;
                        let mut flag_used = false;
                        for bi in first..first + nl {
                            let bb = b.blocks[bi as usize];
                            for ii in bb.start..bb.start + bb.len {
                                self.outside_uses(b, b.insts[ii as usize]);
                                for q in 0..self.uses.len() {
                                    if self.uses[q] == fv {
                                        flag_used = true;
                                        break;
                                    }
                                }
                                if flag_used {
                                    break;
                                }
                            }
                            if flag_used {
                                break;
                            }
                        }
                        if !flag_used {
                            let tc = b.insts[cai as usize];
                            b.insts[cai as usize] = Inst {
                                op: O_ADD,
                                ty: tc.ty,
                                aux: ARITH_NUW,
                                a: tc.a,
                                b: tc.b,
                                c: 0,
                            };
                        }
                    }
                }
            }
        }
        if g == VNONE && self.gclip {
            self.clip(b, h, p, hc);
            return;
        }
        let hb = b.blocks[h as usize];
        let gb = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start = b.insts.len() as u32;
        let l0 = b.locs[hb.start as usize];
        let mut gv = g;
        let mut hmin = VNONE;
        if self.asink {
            gv = self.apart_guard(b, hb, ps, l0);
        } else if self.wq != NONE {
            let top = vpush(b, iconst_of(b.type_of(self.wn), self.wtop), l0);
            gv = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: self.wn, b: top, c: 0 }, l0);
            let tn = vpush(b, Inst { op: O_TRUNC, ty: self.wty, aux: 0, a: self.wn, b: VNONE, c: VNONE }, l0);
            let cb = b.blocks[hc as usize];
            b.insts[(cb.start + 1) as usize] = Inst {
                op: O_ICMP,
                ty: T_I8,
                aux: C_ULT,
                a: VPARAM | cb.param_start + self.wq,
                b: tn,
                c: 0,
            };
        } else if g == VNONE {
            for k in 0..self.gx.len() {
                self.gbase[k] = self.inv_copy(b, self.gbase[k], l0);
                if self.gmul[k] != VNONE {
                    let c = self.scaled_guard(b, k, l0);
                    gv = if gv != VNONE {
                        vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0)
                    } else {
                        c
                    };
                    continue;
                }
                if self.gx[k] == VNONE && hmin == VNONE && !self.grev {
                    let lt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: self.hn[0], b: self.hn[1], c: 0 }, l0);
                    let ty = b.type_of(self.hn[0]);
                    hmin = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: self.hn[0], c: self.hn[1] }, l0);
                }
                let mut y = self.gy[k];
                if y == VNONE {
                    y = vpush(b, iconst_of(b.type_of(self.hn[0]), ~self.goff[k]), l0);
                } else if self.gsub[k] != 0 && self.gbase[k] == VNONE || self.gsubv[k] != VNONE {
                    let ty = b.type_of(y);
                    let top = mask_of(type_bits(ty, 8));
                    let all = vpush(b, iconst_of(ty, top), l0);
                    let (kv, lim) = if self.gsubv[k] != VNONE {
                        (self.gsubv[k], vpush(b, bin(O_SUB, ty, all, self.gsubv[k]), l0))
                    } else {
                        (vpush(b, iconst_of(ty, self.gsub[k]), l0), vpush(b, iconst_of(ty, top - self.gsub[k]), l0))
                    };
                    let ov = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: y, b: lim, c: 0 }, l0);
                    let s1 = vpush(b, bin(O_ADD, ty, y, kv), l0);
                    y = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: ov, b: all, c: s1 }, l0);
                } else if self.gsh[k] != 0 || self.goff[k] != self.gred[k] || self.gbase[k] != VNONE {
                    let ty = b.type_of(y);
                    let c0 = if self.gbase[k] != VNONE && self.gsub[k] != 0 {
                        let kv = vpush(b, iconst_of(ty, self.gsub[k]), l0);
                        vpush(b, bin(O_SUB, ty, self.gbase[k], kv), l0)
                    } else if self.gbase[k] != VNONE {
                        self.gbase[k]
                    } else {
                        vpush(b, iconst_of(ty, self.goff[k] - self.gred[k]), l0)
                    };
                    let zero = vpush(b, iconst_of(ty, 0), l0);
                    let gt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: y, b: c0, c: 0 }, l0);
                    let mut s1 = vpush(b, bin(O_SUB, ty, y, c0), l0);
                    if self.gsh[k] != 0 {
                        let one = vpush(b, iconst_of(ty, 1), l0);
                        let cs = vpush(b, iconst_of(ty, self.gsh[k]), l0);
                        let d = vpush(b, bin(O_SUB, ty, s1, one), l0);
                        let s = vpush(b, bin(O_LSHR, ty, d, cs), l0);
                        s1 = vpush(b, bin(O_ADD, ty, s, one), l0);
                    }
                    y = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: gt, b: s1, c: zero }, l0);
                }
                let mut x = if self.grev {
                    VPARAM | ps + self.gq
                } else if self.gx[k] == VNONE {
                    hmin
                } else {
                    self.gx[k]
                };
                if b.type_of(x) != b.type_of(y) {
                    x = vpush(b, Inst { op: O_ZEXT, ty: b.type_of(y), aux: 0, a: x, b: VNONE, c: VNONE }, l0);
                }
                let c = b.insts.len() as u32;
                b.insts.push(Inst { op: O_ICMP, ty: T_I8, aux: self.gcond, a: x, b: y, c: 0 });
                b.locs.push(l0);
                if gv != VNONE {
                    let a2 = b.insts.len() as u32;
                    b.insts.push(Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 });
                    b.locs.push(l0);
                    gv = a2;
                } else {
                    gv = c;
                }
            }
            for k in 0..self.ginv.len() {
                let c = if self.ginh[k] {
                    self.ginv[k]
                } else {
                    let one = vpush(b, iconst_of(T_I8, 1), l0);
                    vpush(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: self.ginv[k], b: one, c: 0 }, l0)
                };
                gv = if gv == VNONE {
                    c
                } else {
                    vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0)
                };
            }
            for k in 0..self.cap_len.len() {
                let len = self.cap_len[k];
                let cv = if self.cap_v[k] != VNONE {
                    self.cap_v[k]
                } else {
                    vpush(b, iconst_of(b.type_of(len), self.cap_k[k]), l0)
                };
                let c = vpush(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.cap_x[k], C_ULE, C_ULT), a: cv, b: len, c: 0 },
                    l0,
                );
                gv = if gv != VNONE {
                    vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0)
                } else {
                    c
                };
            }
            if self.grot != NONE && gv != VNONE {
                let c = vpush(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: VPARAM | ps + self.grot, b: self.gn, c: 0 },
                    l0,
                );
                gv = vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0);
            }
            if self.gq != NONE && !self.grev && gv != VNONE {
                let c = vpush(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: VPARAM | ps + self.gq, b: self.gn, c: 0 },
                    l0,
                );
                gv = vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0);
            }
        }
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | ps + q);
        }
        let ein = b.edge(gb + 1, &self.args);
        let eout = b.edge(gb + 2, &self.args);
        b.insts.push(Inst { op: O_BR, ty: T_NONE, aux: 0, a: gv, b: ein, c: eout });
        b.locs.push(l0);
        let n = b.insts.len() as u32 - start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + n as usize);
        }
        b.blocks.push(Block { start: start, len: n, param_start: ps, param_len: hb.param_len, flags: hb.flags });
        push_count(b, p);
        for _ in 0..n {
            self.owner.push(gb);
        }
        for _ in 0..hb.param_len {
            self.powner.push(gb);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        self.jump_block(b, hc, h, p);
        self.jump_block(b, h, h, p);
        let pe = term(b, p).a;
        b.pool[pe as usize] = gb;
        if g == VNONE {
            b.blocks.index_mut(gb as usize + 2).flags |= BLOCK_UNLIKELY | BLOCK_COLD;
            b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
            for x in 0..nl {
                b.blocks.index_mut(self.lblocks[x as usize] as usize).flags |= BLOCK_COLD;
            }
            if b.counts.len() == b.blocks.len() {
                b.counts[gb as usize + 2] = 0;
            }
        }
    }

    pub(module) fn jump_block(self: &mut Self, b: &mut Body, to: u32, h: u32, p: u32) {
        let hb = b.blocks[h as usize];
        let k = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
            self.args.push(VPARAM | ps + q);
        }
        let e = b.edge(to, &self.args);
        let start = b.insts.len() as u32;
        b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 });
        let l0 = b.locs[hb.start as usize];
        b.locs.push(l0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        b.blocks.push(Block { start: start, len: 1, param_start: ps, param_len: hb.param_len, flags: hb.flags });
        push_count(b, p);
        self.owner.push(k);
        for _ in 0..hb.param_len {
            self.powner.push(k);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
    }

    pub(module) fn outside_uses(self: &mut Self, b: &Body, t: Inst) {
        lv::uses_edges(b, t, &mut self.uses);
    }

    fn land_edges(self: &mut Self, b: &mut Body, t0: Inst, tg: u32, land: u32) Inst {
        return self.rw_inst(b, t0, 3, tg, land);
    }

    fn land_edge(self: &mut Self, b: &mut Body, e: u32, tg: u32, land: u32) u32 {
        if b.edge_target(e) != tg {
            return e;
        }
        self.args.truncate(0);
        for q in 0..b.edge_nargs(e) {
            self.args.push(b.edge_arg(e, q));
        }
        for q in 0..self.lout.len() {
            if (self.lmask & 1u32 << q as u32) != 0 {
                self.args.push(self.lout[q]);
            }
        }
        return b.edge(land, &self.args);
    }

    fn relanded(self: &mut Self, b: &mut Body, t0: Inst, base: u32) Inst {
        return self.rw_inst(b, t0, 1, base, 0);
    }

    const fn landed(self: &Self, v: Value, base: u32) Value {
        let mut slot: u32 = 0;
        for q in 0..self.lout.len() {
            if (self.lmask & 1u32 << q as u32) == 0 {
                continue;
            }
            if self.lout[q] == v {
                return VPARAM | base + slot;
            }
            slot += 1;
        }
        return v;
    }

    pub(module) const fn defined_in(self: &Self, v: Value) bool {
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            return self.inl[self.powner[(v & ~VPARAM) as usize] as usize];
        }
        return self.inl[self.owner[(v & ~VFLAG) as usize] as usize];
    }

    pub(module) fn trip(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, u: u32, e: u32) u32 {
        let t = term(b, e);
        if t.op != O_BR || (t.a & VPARAM) != 0 || t.a == VNONE {
            return 0;
        }
        let out_taken = !self.inl[b.edge_target(t.b) as usize];
        let out_other = !self.inl[b.edge_target(t.c) as usize];
        if out_taken == out_other {
            return 0;
        }
        let is_flag = (t.a & VFLAG) != 0;
        let ci = b.insts[(t.a & ~VFLAG) as usize];
        if is_flag {
            if ci.op != O_SUBO || (ci.aux & OV_SIGNED) != 0 || !is_const(b, ci.b) {
                return 0;
            }
        } else if ci.op != O_ICMP {
            return 0;
        }
        let (x, kv, swap) = if is_flag || is_const(b, ci.b) {
            (ci.a, ci.b, false)
        } else if is_const(b, ci.a) {
            (ci.b, ci.a, true)
        } else {
            return 0;
        };
        let k = b.insts[kv as usize].a as u64 | b.insts[kv as usize].b as u64 << 32;
        let mut q = x;
        let mut xop: u8 = 0;
        let mut xs: u64 = 0;
        if (x & VPARAM) == 0 {
            if (x & VFLAG) != 0 || x == VNONE {
                return 0;
            }
            let xi = b.insts[x as usize];
            if !step_op(xi.op) || !is_const(b, xi.b) {
                return 0;
            }
            q = xi.a;
            xop = xi.op;
            xs = b.insts[xi.b as usize].a as u64 | b.insts[xi.b as usize].b as u64 << 32;
        }
        let hb = b.blocks[h as usize];
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return 0;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        let ty = b.params[(q & ~VPARAM) as usize];
        if !is_int(ty) || ty == T_I128 {
            return 0;
        }
        let pe = term(b, p).a;
        let init = b.edge_arg(pe, qi);
        if !is_const(b, init) {
            return 0;
        }
        b.succ_edges(term(b, u), &mut self.edges);
        let mut be = NONE;
        for j in 0..self.edges.len() {
            if b.edge_target(self.edges[j]) == h {
                be = self.edges[j];
            }
        }
        let nv = b.edge_arg(be, qi);
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
            return 0;
        }
        let si = b.insts[nv as usize];
        if !step_op(si.op) || si.a != q || !is_const(b, si.b) {
            return 0;
        }
        let step = b.insts[si.b as usize].a as u64 | b.insts[si.b as usize].b as u64 << 32;
        let mut v = b.insts[init as usize].a as u64 | b.insts[init as usize].b as u64 << 32;
        for n in 1..MAX_PEEL + 1 {
            let mut xv = v;
            if xop != 0 && le::int_fold(base_op(xop), ty, ptr, v, xs, &mut xv) != le::FOLD_OK {
                return 0;
            }
            let holds = if is_flag {
                le::icmp(C_ULT, ty, ptr, xv, k)
            } else if swap {
                le::icmp(ci.aux, ty, ptr, k, xv)
            } else {
                le::icmp(ci.aux, ty, ptr, xv, k)
            };
            if holds == out_taken {
                self.ctr = q;
                return n;
            }
            let mut nx: u64 = 0;
            if le::int_fold(base_op(si.op), ty, ptr, v, step, &mut nx) != le::FOLD_OK {
                return 0;
            }
            v = nx;
        }
        return 0;
    }

    pub(module) fn residual(self: &mut Self, b: &Body) u32 {
        for q in 0..self.fixed_at.len() {
            self.fixed[self.fixed_at[q] as usize] = false;
        }
        self.fixed_at.truncate(0);
        while self.fixed.len() < b.insts.len() {
            self.fixed.push(false);
        }
        for _ in 0..RESIDUAL_PASSES {
            for j in 0..self.lblocks.len() {
                let bk = b.blocks[self.lblocks[j] as usize];
                for i in bk.start..bk.start + bk.len - 1 {
                    let t = b.insts[i as usize];
                    let f = op_form(t.op);
                    if !self.fixed[i as usize] && t.op >= O_ICONST && t.op <= O_INTTOPTR && !is_vec(t.ty) && (!lv::operand_a(
                        f,
                    ) || self.decided(b, t.a)) && (!lv::operand_b(f) || self.decided(b, t.b)) && (!lv::operand_c(f) || self.decided(
                        b,
                        t.c,
                    )) {
                        self.fixed[i as usize] = true;
                        self.fixed_at.push(i);
                    }
                    if !self.fixed[i as usize] && t.op == O_PTRADD && (self.decided(b, t.a) || !self.defined_in(t.a)) && (t.b == VNONE || self.decided(
                        b,
                        t.b,
                    )) {
                        self.fixed[i as usize] = true;
                        self.fixed_at.push(i);
                    }
                }
            }
        }
        let mut n: u32 = 0;
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if !self.fixed[i as usize] {
                    let op = b.insts[i as usize].op;
                    n += if op == O_CALL || op == O_CALLIND || op == O_ASM {
                        16u32
                    } else {
                        1u32
                    };
                }
            }
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            if t.op != O_JMP && (t.op != O_BR || !self.decided(b, t.a)) {
                n += 1;
            }
        }
        return n.max(1);
    }

    pub(module) const fn decided(self: &Self, b: &Body, v: Value) bool {
        if v == self.ctr {
            return true;
        }
        if (v & VPARAM) != 0 || v == VNONE {
            return false;
        }
        let x = v & ~VFLAG;
        return self.fixed[x as usize] || b.insts[x as usize].op == O_ICONST;
    }

    const fn is_phi_branch_cond(self: &Self, b: &Body, cond: Value, pv: Value, depth: u32) bool {
        if cond == pv {
            return true;
        }
        if depth == 0 || cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ct = b.insts[cond as usize];
        if ct.op == O_ICMP && (ct.a == pv && is_const(b, ct.b) || ct.b == pv && is_const(b, ct.a)) {
            return true;
        }
        if ct.op == O_XOR && (ct.a == pv && is_const(b, ct.b) && (raw_const(b, ct.b) & 0xFF) == 1 || ct.b == pv && is_const(
            b,
            ct.a,
        ) && (raw_const(b, ct.a) & 0xFF) == 1) {
            return true;
        }
        if ct.op == O_AND || ct.op == O_OR || ct.op == O_XOR {
            return self.is_phi_branch_cond(b, ct.a, pv, depth - 1) || self.is_phi_branch_cond(b, ct.b, pv, depth - 1);
        }
        return false;
    }

    const fn phi_feeds_loop_br(self: &Self, b: &Body, pv: Value) bool {
        for j in 0..self.lblocks.len() {
            let tk = term(b, self.lblocks[j]);
            if tk.op != O_BR || tk.a == VNONE || (tk.a & VFLAG) != 0 {
                continue;
            }
            if self.is_phi_branch_cond(b, tk.a, pv, 2) {
                return true;
            }
        }
        return false;
    }

    // Peels 1 iteration when a header phi takes an arbitrary preheader entry value and the same
    // constant on every backedge (`phi(entry_val, C)`), directly feeding a branch inside the loop.
    pub(module) fn peel_oneshot_phi(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        size: u32,
        peel_bu: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        if p == NONE || peel_bu == 0 || size == 0 || size > peel_bu.min(64) || self.asink {
            return false;
        }
        let hb = b.blocks[h as usize];
        if (hb.flags & BLOCK_EPI) != 0 || hb.param_len == 0 {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let mut n_back: u32 = 0;
        for k in 0..b.blocks.len() as u32 {
            let tk = term(b, k);
            let nec = edge_count(tk);
            for ei in 0..nec {
                let ed = edge_of(b, tk, ei);
                if b.edge_target(ed) == h {
                    if self.inl[k as usize] {
                        n_back += 1;
                    } else if k != p {
                        return false;
                    }
                }
            }
        }
        if n_back == 0 {
            return false;
        }
        for q in 0..hb.param_len as u32 {
            let ty = b.params[(hb.param_start + q) as usize];
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let bits = type_bits(ty, ptr);
            let m = mask_of(bits);
            let mut has_c = false;
            let mut c_val: u64 = 0;
            let mut ok_back = true;
            for j in 0..self.lblocks.len() {
                let tk = term(b, self.lblocks[j]);
                let nec = edge_count(tk);
                for ei in 0..nec {
                    let ed = edge_of(b, tk, ei);
                    if b.edge_target(ed) != h {
                        continue;
                    }
                    let arg = b.edge_arg(ed, q);
                    if !is_const(b, arg) {
                        ok_back = false;
                        break;
                    }
                    let v = raw_const(b, arg) & m;
                    if !has_c {
                        has_c = true;
                        c_val = v;
                    } else if v != c_val {
                        ok_back = false;
                        break;
                    }
                }
                if !ok_back {
                    break;
                }
            }
            if !ok_back || !has_c {
                continue;
            }
            let entry_v = b.edge_arg(tp.a, q);
            if is_const(b, entry_v) && (raw_const(b, entry_v) & m) == c_val {
                continue;
            }
            let pv = VPARAM | hb.param_start + q;
            if !self.phi_feeds_loop_br(b, pv) {
                continue;
            }
            if !self.close(b, h, dpre, dpost) {
                return false;
            }
            self.peel(b, h, p, 1);
            return true;
        }
        return self.split_monotone_phase(b, ptr, h, p, size, peel_bu, dpre, dpost);
    }

    fn subst_block_val(self: &Self, b: &mut Body, blk: u32, from_v: Value, to_v: Value) {
        if from_v == to_v {
            return;
        }
        let bk = b.blocks[blk as usize];
        for i in bk.start..bk.start + bk.len {
            let mut t = b.insts[i as usize];
            let f = op_form(t.op);
            if lv::operand_a(f) && t.a == from_v {
                t.a = to_v;
            }
            if lv::operand_b(f) && t.b == from_v {
                t.b = to_v;
            }
            if lv::operand_c(f) && t.c == from_v {
                t.c = to_v;
            }
            if f == F_CALL || f == F_CALLIND {
                let s = t.c;
                let n = t.aux as u32;
                let mut any = false;
                for q in 0..n {
                    if b.pool[(s + q) as usize] == from_v {
                        any = true;
                        break;
                    }
                }
                if any {
                    let out = b.pool.len() as u32;
                    for q in 0..n {
                        let v = b.pool[(s + q) as usize];
                        b.pool.push(ast::pick(v == from_v, to_v, v));
                    }
                    t.c = out;
                }
            } else if f == F_VOP || f == F_ASM {
                let s = t.a;
                let n = t.b;
                let mut any = false;
                for q in 0..n {
                    if b.pool[(s + q) as usize] == from_v {
                        any = true;
                        break;
                    }
                }
                if any {
                    let out = b.pool.len() as u32;
                    for q in 0..n {
                        let v = b.pool[(s + q) as usize];
                        b.pool.push(ast::pick(v == from_v, to_v, v));
                    }
                    t.a = out;
                }
            }
            b.insts[i as usize] = t;
            if i + 1 == bk.start + bk.len {
                let nec = edge_count(t);
                for ei in 0..nec {
                    let ed = edge_of(b, t, ei);
                    for ai in 0..b.edge_nargs(ed) {
                        if b.edge_arg(ed, ai) == from_v {
                            b.pool[(ed + 2 + ai) as usize] = to_v;
                        }
                    }
                }
            }
        }
    }

    // Splits a loop carrying a monotone header phase phi (`c0 -> c1`, never `c1 -> c0`) that
    // directly controls a loop branch into a `phase == c0` loop and a cloned `phase == c1` tail loop.
    pub(module) fn split_monotone_phase(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        size: u32,
        bu: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        if p == NONE || bu == 0 || size == 0 || size > bu.min(64) || self.asink || self.lblocks.len() > 32 {
            return false;
        }
        let hb = b.blocks[h as usize];
        if (hb.flags & BLOCK_EPI) != 0 || hb.param_len == 0 || hb.param_len > 32 {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let mut n_back: u32 = 0;
        for k in 0..b.blocks.len() as u32 {
            let tk = term(b, k);
            let nec = edge_count(tk);
            for ei in 0..nec {
                let ed = edge_of(b, tk, ei);
                if b.edge_target(ed) == h {
                    if self.inl[k as usize] {
                        n_back += 1;
                    } else if k != p {
                        return false;
                    }
                }
            }
        }
        if n_back < 2 {
            return false;
        }
        for q in 0..hb.param_len as u32 {
            let ty = b.params[(hb.param_start + q) as usize];
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let entry_v = b.edge_arg(tp.a, q);
            if !is_const(b, entry_v) {
                continue;
            }
            let m = mask_of(type_bits(ty, ptr));
            let c0 = raw_const(b, entry_v) & m;
            let pv = VPARAM | hb.param_start + q;
            let mut has_c1 = false;
            let mut c1: u64 = 0;
            let mut ext_c1 = VNONE;
            let mut n_stay: u32 = 0;
            let mut n_trans: u32 = 0;
            let mut ok = true;
            for j in 0..self.lblocks.len() {
                let tk = term(b, self.lblocks[j]);
                let nec = edge_count(tk);
                for ei in 0..nec {
                    let ed = edge_of(b, tk, ei);
                    if b.edge_target(ed) != h {
                        continue;
                    }
                    let arg = b.edge_arg(ed, q);
                    if arg == pv {
                        n_stay += 1;
                    } else if is_const(b, arg) {
                        let v = raw_const(b, arg) & m;
                        if v == c0 {
                            ok = false;
                            break;
                        }
                        if !has_c1 {
                            has_c1 = true;
                            c1 = v;
                        } else if v != c1 {
                            ok = false;
                            break;
                        }
                        if !self.defined_in(arg) {
                            ext_c1 = arg;
                        }
                        n_trans += 1;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok || !has_c1 || n_stay == 0 || n_trans == 0 || !self.phi_feeds_loop_br(b, pv) {
                continue;
            }
            if !self.close(b, h, dpre, dpost) {
                return false;
            }
            if ext_c1 == VNONE {
                let l0 = b.locs[hb.start as usize];
                let nb = b.blocks.len() as u32;
                let c1_i = b.insts.len() as u32;
                b.insts.push(iconst_of(ty, c1));
                b.locs.push(l0);
                self.args.truncate(0);
                let pe0 = term(b, p).a;
                for ai in 0..b.edge_nargs(pe0) {
                    self.args.push(b.edge_arg(pe0, ai));
                }
                let eh = b.edge(h, &self.args);
                b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: eh, b: 0, c: 0 });
                b.locs.push(l0);
                if b.inl.len() != 0 {
                    b.inl.push(0);
                    b.inl.push(0);
                }
                b.blocks.push(Block { start: c1_i, len: 2, param_start: b.params.len() as u32, param_len: 0, flags: 0 });
                push_count(b, p);
                self.owner.push(nb);
                self.owner.push(nb);
                self.inl.push(false);
                self.proxy.push(self.proxy[p as usize]);
                let none: []Value = [];
                let pb = b.blocks[p as usize];
                b.insts[(pb.start + pb.len - 1) as usize].a = b.edge(nb, none);
                ext_c1 = c1_i;
            }
            let first = b.blocks.len() as u32;
            let nl = self.lblocks.len() as u32;
            fill(&mut self.bmap, b.blocks.len(), NONE);
            for x in 0..nl {
                self.bmap[self.lblocks[x as usize] as usize] = first + x;
            }
            let hc = first + self.lpos(h);
            self.copy(b, h, hc);
            let pv_clone = VPARAM | self.pmap[(pv & ~VPARAM) as usize];
            for j in 0..nl as usize {
                let k = self.lblocks[j];
                let tk = term(b, k);
                let nec = edge_count(tk);
                for ei in 0..nec {
                    let ed = edge_of(b, tk, ei);
                    if b.edge_target(ed) == h && b.edge_arg(ed, q) != pv {
                        b.pool[ed as usize] = hc;
                    }
                }
            }
            for j in 0..nl as usize {
                self.subst_block_val(b, self.lblocks[j], pv, entry_v);
            }
            for k in first..first + nl {
                self.subst_block_val(b, k, pv_clone, ext_c1);
            }
            return true;
        }
        return false;
    }

    pub(module) fn peel(self: &mut Self, b: &mut Body, h: u32, p: u32, n: u32) {
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        fill(&mut self.bmap, b.blocks.len(), NONE);
        for j in 1..n + 1 {
            let base = first + (j - 1) * nl;
            for x in 0..nl {
                self.bmap[self.lblocks[x as usize] as usize] = base + x;
            }
            let next_h = if j == n {
                h
            } else {
                base + nl + self.lpos(h)
            };
            self.copy(b, h, next_h);
        }
        let pe = term(b, p).a;
        b.pool[pe as usize] = first + self.lpos(h);
    }

    pub(module) fn lpos(self: &Self, k: u32) u32 {
        for x in 0..self.lblocks.len() {
            if self.lblocks[x] == k {
                return x as u32;
            }
        }
        assert(false, "loops: a block outside the loop");
        return 0;
    }

    pub(module) fn copy(self: &mut Self, b: &mut Body, h: u32, next_h: u32) {
        while self.imap.len() < b.insts.len() {
            self.imap.push(NONE);
        }
        while self.pmap.len() < b.params.len() {
            self.pmap.push(NONE);
        }
        let mut ni = b.insts.len() as u32;
        let mut np = b.params.len() as u32;
        for x in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[x] as usize];
            for k in 0..bk.len {
                let i = self.copy_at(b, bk, k);
                self.imap[i as usize] = ni;
                ni += 1;
            }
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                self.pmap[q as usize] = np;
                np += 1;
            }
        }
        for x in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[x] as usize];
            let start = b.insts.len() as u32;
            let ps = b.params.len() as u32;
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                let pt = b.params[q as usize];
                b.params.push(pt);
            }
            for k in 0..bk.len {
                let i = self.copy_at(b, bk, k);
                let t0 = b.insts[i as usize];
                let t = self.copy_inst(b, t0, h, next_h);
                b.insts.push(t);
                let l = b.locs[i as usize];
                b.locs.push(l);
                if b.inl.len() != 0 {
                    let s = b.inl[i as usize];
                    b.inl.push(s);
                }
            }
            b.blocks.push(
                Block {
                    start: start,
                    len: b.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: bk.param_len,
                    flags: bk.flags,
                },
            );
            push_count(b, self.lblocks[x]);
            let k = b.blocks.len() as u32 - 1;
            self.proxy.push(self.proxy[self.lblocks[x] as usize]);
            for _ in 0..bk.len {
                self.owner.push(k);
            }
            for _ in 0..bk.param_len {
                self.powner.push(k);
            }
            self.inl.push(false);
        }
    }

    const fn copy_at(self: &Self, b: &Body, bk: Block, k: u32) u32 {
        if !self.asink || k == bk.len - 1 {
            return bk.start + k;
        }
        let mut n: u32 = 0;
        for pass in 0..2u32 {
            for i in bk.start..bk.start + bk.len - 1 {
                if b.insts[i as usize].op == O_STORE == (pass == 1) {
                    if n == k {
                        return i;
                    }
                    n += 1;
                }
            }
        }
        return bk.start + k;
    }

    pub(module) const fn apart_plan(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        if !self.counted(b, h, u) || self.vne || self.vrev || self.vexit || !self.steps_by_one(
            b,
            h,
            u,
            self.viv,
            (self.viv & ~VPARAM) - b.blocks[h as usize].param_start,
        ) {
            return false;
        }
        self.abase = [VNONE, VNONE];
        let mut stored = false;
        let mut late = false;
        let mut n: [u32; 2] = [0, 0];
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op != O_LOAD && t.op != O_STORE {
                if writes_memory(t) || t.op == O_ALOAD {
                    return false;
                }
                continue;
            }
            if (t.aux & MEM_VOLATILE) != 0 {
                return false;
            }
            let k: usize = ast::pick(t.op == O_STORE, 1usize, 0usize);
            let (r, off) = address(b, t);
            if (r & (VPARAM | VFLAG)) != 0 || r == VNONE || !self.defined_in(r) {
                return false;
            }
            let a = b.insts[r as usize];
            let sz = if t.op == O_LOAD {
                type_bytes(t.ty, 8)
            } else {
                type_bytes(b.type_of(t.b), 8)
            };
            if a.op != O_PTRADD || a.b != self.viv || self.defined_in(a.a) || scale_of(a) == 0 {
                return false;
            }
            let lo = off + (a.c as i32) as i64;
            if self.abase[k] == VNONE {
                self.abase[k] = a.a;
                self.ascale[k] = scale_of(a);
                self.alo[k] = lo;
                self.ahi[k] = lo + sz as i64;
            } else if self.abase[k] != a.a || self.ascale[k] != scale_of(a) {
                return false;
            } else {
                self.alo[k] = self.alo[k].min(lo);
                self.ahi[k] = self.ahi[k].max(lo + sz as i64);
            }
            n[k] += 1;
            stored = stored || t.op == O_STORE;
            late = late || t.op == O_LOAD && stored;
        }
        return late && n[0] >= 2 && n[1] >= 2 && self.abase[0] != self.abase[1];
    }

    fn apart_guard(self: &mut Self, b: &mut Body, hb: Block, ps: u32, l0: u32) Value {
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let q0 = VPARAM | ps + (self.viv & ~VPARAM) - hb.param_start;
        let one = vpush(b, iconst_of(qt, 1), l0);
        let last = vpush(b, bin(O_SUB, qt, self.vn, one), l0);
        let mut lo: [Value; 2] = [VNONE, VNONE];
        let mut hi: [Value; 2] = [VNONE, VNONE];
        for k in 0usize..2 {
            let sc = self.ascale[k] as u16;
            let base = self.abase[k];
            lo[k] = vpush(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: sc, a: base, b: q0, c: (self.alo[k] as i32) as u32 },
                l0,
            );
            hi[k] = vpush(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: sc, a: base, b: last, c: (self.ahi[k] as i32) as u32 },
                l0,
            );
        }
        let c1 = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: hi[0], b: lo[1], c: 0 }, l0);
        let c2 = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: hi[1], b: lo[0], c: 0 }, l0);
        return vpush(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: c1, b: c2, c: 0 }, l0);
    }

    pub(module) const fn cv(self: &Self, v: Value) Value {
        if !self.defined_in(v) {
            return v;
        }
        if (v & VPARAM) != 0 {
            return VPARAM | self.pmap[(v & ~VPARAM) as usize];
        }
        return self.imap[(v & ~VFLAG) as usize] | v & VFLAG;
    }

    pub(module) fn copy_inst(self: &mut Self, b: &mut Body, t0: Inst, h: u32, next_h: u32) Inst {
        return self.rw_inst(b, t0, 2, h, next_h);
    }

    fn copy_edge(self: &mut Self, b: &mut Body, e: u32, h: u32, next_h: u32) u32 {
        let tg = b.edge_target(e);
        let nt = if tg == h {
            next_h
        } else if self.inl[tg as usize] {
            self.bmap[tg as usize]
        } else {
            tg
        };
        self.args.truncate(0);
        for q in 0..b.edge_nargs(e) {
            self.args.push(self.cv(b.edge_arg(e, q)));
        }
        return b.edge(nt, &self.args);
    }

    pub(module) fn mark_loop_assumes(self: &mut Self, b: &Body, u: u32) {
        let ub = b.blocks[u as usize];
        if ub.len <= 1 {
            return;
        }
        let mut any = false;
        for i in ub.start..ub.start + ub.len - 1 {
            if b.insts[i as usize].op == O_ASSUME {
                self.vk[(i - ub.start) as usize] = VK_ASSUME;
                any = true;
            }
        }
        if !any {
            return;
        }
        let mut x = ub.len - 1;
        while x > 0 {
            x -= 1;
            if self.vk[x as usize] != 0 {
                continue;
            }
            let i = ub.start + x;
            let t = b.insts[i as usize];
            if !cf_pure(b, t) {
                continue;
            }
            let mut used_assume = false;
            let mut only_assume = true;
            for j in i + 1..ub.start + ub.len {
                self.outside_uses(b, b.insts[j as usize]);
                if self.uses.contains(&i) {
                    if j == ub.start + ub.len - 1 || self.vk[(j - ub.start) as usize] != VK_ASSUME {
                        only_assume = false;
                        break;
                    }
                    used_assume = true;
                }
            }
            if !used_assume || !only_assume {
                continue;
            }
            for k in 0..b.blocks.len() {
                if k as u32 == u {
                    continue;
                }
                let bk = b.blocks[k];
                for j in bk.start..bk.start + bk.len {
                    self.outside_uses(b, b.insts[j as usize]);
                    if self.uses.contains(&i) {
                        only_assume = false;
                        break;
                    }
                }
                if !only_assume {
                    break;
                }
            }
            if only_assume {
                self.vk[x as usize] = VK_ASSUME;
            }
        }
    }

    pub(module) fn clean_exit_edge(self: &mut Self, b: &Body, h: u32) u32 {
        if h == self.latch {
            return NONE;
        }
        let ht = term(b, h);
        if ht.op != O_BR {
            return NONE;
        }
        let tb = b.edge_target(ht.b);
        let tc = b.edge_target(ht.c);
        let out_e = if self.inl[tb as usize] && !self.inl[tc as usize] {
            ht.c
        } else if self.inl[tc as usize] && !self.inl[tb as usize] {
            ht.b
        } else {
            return NONE;
        };
        let hb = b.blocks[h as usize];
        for q in 0..b.edge_nargs(out_e) {
            let a = b.edge_arg(out_e, q);
            if a == VNONE {
                continue;
            }
            if (a & VPARAM) != 0 {
                let p = a & ~VPARAM;
                let is_hp = p >= hb.param_start && p < hb.param_start + hb.param_len as u32;
                if self.defined_in(a) && !is_hp {
                    return NONE;
                }
            } else if self.defined_in(a) {
                return NONE;
            }
        }
        for k in 0..b.blocks.len() {
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for u in 0..self.uses.len() {
                    if self.defined_in(self.uses[u]) {
                        return NONE;
                    }
                }
            }
        }
        return out_e;
    }

    pub(module) fn mapped_exit_edge(self: &Self, b: &mut Body, h: u32, out_e: u32, gps: u32, from_g: bool) u32 {
        let hb = b.blocks[h as usize];
        let ex = b.edge_target(out_e);
        let na = b.edge_nargs(out_e);
        let mut margs = Vector::<Value>::with_capacity(na as usize);
        for q in 0..na {
            let a = b.edge_arg(out_e, q);
            if a != VNONE && (a & VPARAM) != 0 {
                let p = a & ~VPARAM;
                if p >= hb.param_start && p < hb.param_start + hb.param_len as u32 {
                    let idx = (p - hb.param_start) as usize;
                    margs.push(
                        if from_g {
                            VPARAM | gps + idx as u32
                        } else {
                            self.args[idx]
                        },
                    );
                    continue;
                }
            }
            margs.push(a);
        }
        return b.edge(ex, &margs);
    }

    pub(module) const fn cf_addr(self: &Self, b: &Body, a0: Value, iv: Value, disp0: i64) (Value, i64, i64) {
        let mut a = a0;
        let mut disp = disp0;
        for _ in 0..4u32 {
            if a == VNONE || (a & (VPARAM | VFLAG)) != 0 {
                return (VNONE, 0, 0);
            }
            let t = b.insts[a as usize];
            if t.op != O_PTRADD {
                return (VNONE, 0, 0);
            }
            disp += t.c as i32;
            if t.b == VNONE {
                a = t.a;
                continue;
            }
            let sc = scale_of(t) as i64;
            if sc <= 0 {
                return (VNONE, 0, 0);
            }
            let mut base = t.a;
            let mut bdisp = disp;
            for _ in 0..4u32 {
                if base == VNONE || (base & (VPARAM | VFLAG)) != 0 || b.insts[base as usize].op != O_PTRADD || b.insts[base as usize].b != VNONE {
                    break;
                }
                bdisp += b.insts[base as usize].c as i32;
                base = b.insts[base as usize].a;
            }
            if base == VNONE || self.defined_in(base) {
                return (VNONE, 0, 0);
            }
            if t.b == iv {
                return (base, sc, bdisp);
            }
            if (t.b & (VPARAM | VFLAG)) == 0 {
                let ix = b.insts[t.b as usize];
                if ix.op == O_SUB && ix.a == iv && is_const(b, ix.b) {
                    let k = raw_const(b, ix.b) as i64;
                    if k >= -8 && k <= 8 {
                        return (base, sc, bdisp - k * sc);
                    }
                } else if ix.op == O_ADD && ix.a == iv && is_const(b, ix.b) {
                    let k = raw_const(b, ix.b) as i64;
                    if k >= -8 && k <= 8 {
                        return (base, sc, bdisp + k * sc);
                    }
                } else if ix.op == O_ADD && ix.b == iv && is_const(b, ix.a) {
                    let k = raw_const(b, ix.a) as i64;
                    if k >= -8 && k <= 8 {
                        return (base, sc, bdisp + k * sc);
                    }
                }
            }
            return (VNONE, 0, 0);
        }
        return (VNONE, 0, 0);
    }

    fn cf_fresh_disjoint(
        self: &Self,
        b: &Body,
        blk: u32,
        inner: []u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
        pa: Value,
        pb: Value,
    ) bool {
        let ni = b.insts.len();
        for side in 0..2u32 {
            let f = ast::pick(side == 0, pa, pb);
            let other = ast::pick(side == 0, pb, pa);
            if f == VNONE || (f & (VPARAM | VFLAG)) != 0 || f as usize >= ni || b.insts[f as usize].op != O_CALL {
                continue;
            }
            let want = OBJ_FRESH | f;
            let mut is_fresh = false;
            for x in 0..cl.obj.len() {
                if cl.obj[x] == want {
                    is_fresh = true;
                    break;
                }
            }
            if !is_fresh {
                continue;
            }
            let mut der = Vector::<bool>::new();
            der.resize_default(ni);
            der[f as usize] = true;
            for _ in 0..3u32 {
                let mut ch = false;
                for i in 0..ni {
                    if der[i] {
                        continue;
                    }
                    let t = b.insts[i];
                    let hits = if t.op == O_PTRADD || t.op == O_PTRTOINT || t.op == O_INTTOPTR {
                        t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && der[t.a as usize]
                    } else if t.op == O_SELECT {
                        t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < ni && der[t.b as usize] || t.c != VNONE && (t.c & (VPARAM | VFLAG)) == 0 && t.c as usize < ni && der[t.c as usize]
                    } else {
                        false
                    };
                    if hits {
                        der[i] = true;
                        ch = true;
                    }
                }
                if !ch {
                    break;
                }
            }
            if other != VNONE && (other & (VPARAM | VFLAG)) == 0 && other as usize < ni && der[other as usize] {
                continue;
            }
            let mut ok = true;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                let after_blk = k < dpre.len() && blk as usize < dpre.len() && dpre[blk as usize] < dpre[k] && dpost[k] < dpost[blk as usize] && k < inner.len() && inner[k] == NONE;
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_STORE {
                        if t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < ni && der[t.b as usize] {
                            ok = false;
                            break;
                        }
                    } else if t.op == O_CALL || t.op == O_CALLIND {
                        if !after_blk {
                            for q in 0..t.aux as u32 {
                                let a = b.pool[(t.c + q) as usize];
                                if a != VNONE && (a & (VPARAM | VFLAG)) == 0 && a as usize < ni && der[a as usize] {
                                    ok = false;
                                    break;
                                }
                            }
                            if !ok {
                                break;
                            }
                        }
                    } else if t.op == O_ASM {
                        for q in 0..t.b {
                            let a = b.pool[(t.a + q) as usize];
                            if a != VNONE && (a & (VPARAM | VFLAG)) == 0 && a as usize < ni && der[a as usize] {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                }
                if !ok {
                    break;
                }
            }
            if ok {
                return true;
            }
        }
        return false;
    }

    pub(module) fn cf_disjoint(
        self: &Self,
        b: &Body,
        inner: []u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
        inst_a: u32,
        inst_b: u32,
        base_a: Value,
        base_b: Value,
        off_a: i64,
        off_b: i64,
        eb_a: i64,
        eb_b: i64,
    ) bool {
        if base_a == base_b && eb_a > 0 && eb_b > 0 {
            return off_a + eb_a <= off_b || off_b + eb_b <= off_a;
        }
        if self.apart(cl, inst_a, inst_b) {
            return true;
        }
        let unwrap_p = |v0: Value| {
            let mut v = v0;
            for _ in 0..4u32 {
                if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                    break;
                }
                let t = b.insts[v as usize];
                if t.op == O_INTTOPTR || t.op == O_PTRADD && t.b == VNONE {
                    v = t.a;
                } else {
                    break;
                }
            }
            return v;
        };
        let ra = unwrap_p(base_a);
        let rb = unwrap_p(base_b);
        if ra == rb || (ra & VPARAM) == 0 || (rb & VPARAM) == 0 || (ra & VFLAG) != 0 || (rb & VFLAG) != 0 {
            return false;
        }
        let pa = (ra & ~VPARAM) as usize;
        let pb = (rb & ~VPARAM) as usize;
        if pa >= self.powner.len() || pb >= self.powner.len() {
            return false;
        }
        let blk = self.powner[pa];
        if blk == 0 || blk != self.powner[pb] || self.inl[blk as usize] {
            return false;
        }
        let bb = b.blocks[blk as usize];
        let qa = (ra & ~VPARAM) - bb.param_start;
        let qb = (rb & ~VPARAM) - bb.param_start;
        let mut n_ext: u32 = 0;
        let mut edges = Vector::<u32>::new();
        for k in 0..b.blocks.len() {
            let tk = term(b, k as u32);
            if !is_terminator(tk.op) {
                continue;
            }
            edges.truncate(0);
            b.succ_edges(tk, &mut edges);
            for ei in 0..edges.len() {
                let ed = edges[ei];
                if b.edge_target(ed) != blk {
                    continue;
                }
                let ea = b.edge_arg(ed, qa);
                let eb = b.edge_arg(ed, qb);
                if ea == ra && eb == rb || ea == rb && eb == ra {
                    continue;
                }
                let ua = if ea != VNONE && (ea & (VPARAM | VFLAG)) == 0 && b.insts[ea as usize].op == O_PTRTOINT {
                    b.insts[ea as usize].a
                } else {
                    ea
                };
                let ub = if eb != VNONE && (eb & (VPARAM | VFLAG)) == 0 && b.insts[eb as usize].op == O_PTRTOINT {
                    b.insts[eb as usize].a
                } else {
                    eb
                };
                if ua == ub || !self.cf_fresh_disjoint(b, blk, inner, dpre, dpost, cl, ua, ub) {
                    return false;
                }
                n_ext += 1;
            }
        }
        return n_ext != 0;
    }
}
