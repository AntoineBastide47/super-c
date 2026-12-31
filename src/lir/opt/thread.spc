// LIR jump threading, block-parameter forwarding, branch decisions, and select simplification.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::promote as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::joins_order as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::heap_alloc as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::ir as ir;
import lir::eval as le;
import lir::verify as lv;
import ast::ast as ast;

extend Opt {
    pub(module) fn forward_params(self: &mut Self, b: &Body, k: u32) bool {
        let bk = b.blocks[k as usize];
        if bk.param_len == 0 {
            return false;
        }
        b.succ_edges(term(b, self.idom[k as usize]), &mut self.edges);
        for e in 0..self.edges.len() {
            if b.edge_target(self.edges[e]) == k {
                for q in 0..bk.param_len as u32 {
                    let v = self.val(b.edge_arg(self.edges[e], q));
                    if self.der_slot(b, v) != NONE {
                        self.refold = true;
                    }
                    self.prepl[(bk.param_start + q) as usize] = v;
                }
                return true;
            }
        }
        return false;
    }

    pub(module) const fn def_blk(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.pblock[(v & ~VPARAM) as usize];
        }
        let x = (v & ~VFLAG) as usize;
        return if x < self.blk_of.len() {
            self.blk_of[x]
        } else {
            NONE
        };
    }

    pub(module) fn param_cycles(self: &mut Self, b: &Body) bool {
        let np = b.params.len();
        if np == b.blocks[0].param_len as usize {
            return false;
        }
        self.pc_uf.truncate(0);
        for q in 0..np {
            self.pc_uf.push(q as u32);
        }
        fill(&mut self.pc_ext, np, VNONE);
        fill(&mut self.pc_bad, np, false);
        for pass in 0..2u32 {
            for k in 1..b.blocks.len() {
                let kb = b.blocks[k];
                if self.rpo[k] == NONE || kb.param_len == 0 {
                    continue;
                }
                let mut pe = PredEdges::new(self, k as u32);
                while pe.next(self, b, k as u32) {
                    if self.rpo[pe.pb as usize] == NONE {
                        continue;
                    }
                    let ed = pe.ed;
                    for q in 0..kb.param_len as u32 {
                        let pq = kb.param_start + q;
                        let a = b.edge_arg(ed, q);
                        let ap = a & ~VPARAM;
                        let member = (a & VPARAM) != 0 && a != VNONE && ap as usize < np;
                        if pass == 0 {
                            if member {
                                let (ra, rq) = (set_of(&mut self.pc_uf, ap), set_of(&mut self.pc_uf, pq));
                                self.pc_uf[ra as usize] = rq;
                            }
                            continue;
                        }
                        let r = set_of(&mut self.pc_uf, pq) as usize;
                        if member && set_of(&mut self.pc_uf, ap) as usize == r {
                            continue;
                        }
                        if self.pc_ext[r] == VNONE {
                            self.pc_ext[r] = a;
                        } else if self.pc_ext[r] != a && !same_iconst(b, self.pc_ext[r], a) {
                            self.pc_bad[r] = true;
                        }
                    }
                }
            }
        }
        let e0 = b.blocks[0];
        for q in e0.param_start..e0.param_start + e0.param_len as u32 {
            let r = set_of(&mut self.pc_uf, q) as usize;
            self.pc_bad[r] = true;
        }
        let mut any = false;
        for q in 0..np as u32 {
            let r = set_of(&mut self.pc_uf, q) as usize;
            let v = self.pc_ext[r];
            if self.pc_bad[r] || v == VNONE || (v & VFLAG) != 0 || self.rpo[self.pblock[q as usize] as usize] == NONE {
                continue;
            }
            let d = self.def_blk(v);
            if d != NONE && self.dominates(d, self.pblock[q as usize]) && d != self.pblock[q as usize] {
                self.prepl[q as usize] = v;
                any = true;
            }
        }
        return any;
    }

    pub(module) fn same_args(self: &mut Self, b: &mut Body, k: u32) bool {
        if self.jdirty.len() != 0 && k as usize < self.jat.len() && self.jat[k as usize] == JOIN_BAD {
            return false;
        }
        let bk = b.blocks[k as usize];
        let mut any = false;
        for q in 0..bk.param_len as u32 {
            let p = VPARAM | bk.param_start + q;
            let mut v = VNONE;
            let mut one = true;
            let mut has_c = false;
            let mut cval: u64 = 0;
            let mut same_c = true;
            let mut pe = PredEdges::new(self, k);
            while pe.next(self, b, k) {
                let a = self.val(b.edge_arg(pe.ed, q));
                if a == p {
                    continue;
                }
                if a != v {
                    one = one && v == VNONE;
                    v = a;
                }
                if same_c {
                    if let Some(kc) = int_bits(b, a) {
                        if !has_c {
                            has_c = true;
                            cval = kc;
                        } else if kc != cval {
                            same_c = false;
                        }
                    } else {
                        same_c = false;
                    }
                }
            }
            let d = if one && v != VNONE {
                self.def_blk(v)
            } else {
                NONE
            };
            if d != NONE && self.dominates(d, k) {
                self.prepl[(bk.param_start + q) as usize] = v;
                any = true;
            } else if same_c && has_c {
                let pty = b.params[(bk.param_start + q) as usize];
                if is_int(pty) && pty != T_I128 || pty == T_PTR && cval == 0 {
                    let cv = self.constant(b, pty, cval);
                    self.prepl[(bk.param_start + q) as usize] = cv;
                    any = true;
                }
            }
        }
        return any;
    }

    // Performs jump threading, branch settlement, and parameter pushing across reachable blocks.
    // Rebuilds dominators and per-parameter reader summaries, settles branches decided on all paths,
    // pushes branch-exclusive block parameters into successors, and stages edge rewrites before
    // mutating terminators so CFG predecessor tables stay consistent during analysis.
    pub(module) fn thread(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if self.cl_thread == self.ep {
            return false;
        }
        let nb = b.blocks.len();
        if nb <= 1 {
            if nb == 0 {
                self.cl_thread = self.ep;
                return false;
            }
            let t0 = term(b, 0);
            if t0.op != O_JMP && t0.op != O_BR && t0.op != O_SWITCH {
                self.cl_thread = self.ep;
                return false;
            }
        }
        self.tables(pk, b, K_DOM);
        self.tdirty.truncate(0);
        if nb <= 1 && (nb == 0 || self.pred_at[1] == self.pred_at[0]) {
            self.cl_thread = self.ep;
            return false;
        }
        fill(&mut self.hdr, nb, false);
        self.dfirst.clear_keeping(KEEP_SLOTS);
        self.dcopy.clear_keeping(KEEP_SLOTS);
        fill(&mut self.dhash, nb, 0);
        fill(&mut self.dedge, nb, NONE);
        self.dslots_ok = false;
        if self.cfg_cyclic {
            for k in 0..nb {
                if self.rpo[k] == NONE {
                    continue;
                }
                for x in self.pred_at[k]..self.pred_at[k + 1] {
                    if self.dominates(k as u32, self.preds[x as usize]) {
                        self.hdr[k] = true;
                        break;
                    }
                }
            }
        }
        let count = !self.counted;
        let count_or = count && (self.body_ops & OF_OR) != 0;
        if count {
            self.counted = true;
            fill(&mut self.icount, b.insts.len(), 0);
            if count_or {
                fill(&mut self.in_or, b.insts.len(), false);
            } else {
                self.in_or.truncate(0);
            }
        }
        fill(&mut self.pcount, b.params.len(), 0);
        fill(&mut self.puser, b.params.len(), NONE);
        fill(&mut self.preader, b.params.len(), NONE);
        fill(&mut self.ireader, b.insts.len(), NONE);
        for k in 0..nb {
            let bk = b.blocks[k];
            let k32 = k as u32;
            let k_reach = self.rpo[k] != NONE;
            for i in bk.start..bk.start + bk.len {
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                for u in u0..u1 {
                    let v = self.ops[u as usize];
                    if unlikely(v == VNONE) {
                        continue;
                    }
                    if (v & VPARAM) != 0 {
                        let q = (v & ~VPARAM) as usize;
                        let pc = self.pcount[q];
                        self.pcount[q] = pc + (pc < 2) as u8;
                        self.puser[q] = i;
                        if self.pblock[q] != k32 {
                            let old = self.preader[q];
                            if old != k32 && old != MULTI {
                                self.preader[q] = if !k_reach {
                                    MULTI
                                } else if old == NONE {
                                    k32
                                } else {
                                    self.reader(old, k32)
                                };
                            }
                        }
                    } else {
                        let x = (v & ~VFLAG) as usize;
                        if count {
                            let ic = self.icount[x];
                            self.icount[x] = ic + (ic < 2) as u8;
                        }
                        if self.blk_of[x] != k32 {
                            let old = self.ireader[x];
                            if old != k32 && old != MULTI {
                                self.ireader[x] = if !k_reach {
                                    MULTI
                                } else if old == NONE {
                                    k32
                                } else {
                                    self.reader(old, k32)
                                };
                            }
                        }
                    }
                }
            }
        }
        if count_or {
            for k in 0..nb {
                if (self.blk_ops[k] & OF_OR) == 0 {
                    continue;
                }
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    if b.insts[i as usize].op != O_OR {
                        continue;
                    }
                    for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                        let v = self.ops[u as usize];
                        if (v & VPARAM) == 0 {
                            self.in_or[(v & ~VFLAG) as usize] = true;
                        }
                    }
                }
            }
        }
        let mut any = false;
        for q in 0..b.params.len() {
            if self.pcount[q] == 1 && self.param_cmp(pk, b, q as u32) {
                any = true;
            }
        }
        self.settle.truncate(0);
        if (self.body_ops & (OF_BR | OF_SWITCH)) != 0 {
            for k in 0..nb {
                if self.rpo[k] == NONE || (self.blk_ops[k] & (OF_BR | OF_SWITCH)) == 0 {
                    continue;
                }
                let t = term(b, k as u32);
                if t.op == O_BR || t.op == O_SWITCH {
                    let s = self.settled(pk, b, k as u32);
                    if s != NONE {
                        self.settle.push(k as u32);
                        self.settle.push(s);
                    }
                }
            }
            for x in 0..self.settle.len() / 2 {
                let k = self.settle[2 * x];
                let bk = b.blocks[k as usize];
                b.insts[(bk.start + bk.len - 1) as usize] = jump(self.settle[2 * x + 1]);
                any = true;
            }
        }
        if !any {
            for j in 1..nb {
                if self.rpo[j] != NONE && (self.push_thread_params(b, j as u32) || self.push_through_params(
                    pk,
                    b,
                    j as u32,
                )) {
                    any = true;
                }
            }
        }
        // Stage rewrites across `0..nb` so `follow`/`entry_fact` never observe an edge missing from `self.preds`.
        self.tterm_i.truncate(0);
        self.tterm_v.truncate(0);
        self.settle.truncate(0);
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let i = b.blocks[k].start + b.blocks[k].len - 1;
            let mut t = b.insts[i as usize];
            switch t.op {
                ir::O_JMP => {
                    t.a = self.follow(pk, b, k as u32, t.a, VNONE, 0);
                    t.a = self.dead_rep(b, k as u32, t.a);
                    let j = b.edge_target(t.a);
                    let r = self.ret_folded(pk, b, k as u32, t.a);
                    if r.is_some() {
                        let mut rt = term(b, j);
                        rt.a = r.unwrap();
                        self.tterm_i.push(i);
                        self.tterm_v.push(rt);
                        any = true;
                        self.rethru = true;
                        continue;
                    }
                    let (q, tty, inv) = self.threadable(b, k as u32, j);
                    if q != NONE && !self.diamond_side(pk, b, k as u32, t.a, j) {
                        let jt = term(b, j);
                        let mut a = b.edge_arg(t.a, q);
                        let ok = if tty == T_NONE {
                            true
                        } else if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_ZEXT && b.type_of(
                            b.insts[a as usize].a,
                        ) == tty {
                            a = b.insts[a as usize].a;
                            true
                        } else {
                            false
                        };
                        if ok {
                            let eb = self.thread_edge(b, t.a, j, jt.b);
                            let ec = self.thread_edge(b, t.a, j, jt.c);
                            let aux = if inv && jt.aux != 0 {
                                (BR_ODDS + 2 - jt.aux as u32) as u16
                            } else {
                                jt.aux
                            };
                            t = Inst {
                                op: O_BR,
                                ty: T_NONE,
                                aux: aux,
                                a: a,
                                b: ast::pick(inv, ec, eb),
                                c: ast::pick(inv, eb, ec),
                            };
                        }
                    }
                },
                ir::O_BR => {
                    t.b = self.follow(pk, b, k as u32, t.b, ast::pick(zero_one(b, t.a, ZO_DEPTH), t.a, VNONE), 1);
                    t.c = self.follow(pk, b, k as u32, t.c, t.a, 0);
                    t.b = self.dead_rep(b, k as u32, t.b);
                    t.c = self.dead_rep(b, k as u32, t.c);
                    if same_edge(b, t.b, t.c) || b.edge_nargs(t.b) == 0 && b.edge_nargs(t.c) == 0 && twins(
                        b,
                        b.edge_target(t.b),
                        b.edge_target(t.c),
                    ) {
                        t = jump(t.b);
                    }
                },
                ir::O_SWITCH => {
                    for q in 0..t.aux as u32 + 1 {
                        let at = (t.c + q) as usize;
                        let e = b.pool[at];
                        let ne0 = self.follow(pk, b, k as u32, e, VNONE, 0);
                        let ne = self.dead_rep(b, k as u32, ne0);
                        if ne != e {
                            self.settle.push(at as u32);
                            self.settle.push(ne);
                            any = true;
                        }
                    }
                },
                _ => {},
            }
            if !same(t, b.insts[i as usize]) {
                self.tterm_i.push(i);
                self.tterm_v.push(t);
                any = true;
            }
        }
        for x in 0..self.settle.len() / 2 {
            b.pool[self.settle[2 * x] as usize] = self.settle[2 * x + 1];
        }
        for x in 0..self.tterm_i.len() {
            b.insts[self.tterm_i[x] as usize] = self.tterm_v[x];
        }
        if any {
            self.cfg(b);
            self.pred_lists(nb);
            for _ in self.blk_of.len()..b.insts.len() {
                self.blk_of.push(NONE);
            }
            self.lsort.truncate(0);
            for k in 0..nb {
                let bk = b.blocks[k];
                self.lsort.push(bk.start + bk.len - 1);
            }
            self.lsort.extend_copy(&self.tdirty);
            self.lsort.sort();
            self.splice_ops(b);
            self.kept = K_GRAPH;
            self.bump_ep();
        } else {
            self.cl_thread = self.ep;
        }
        return any;
    }

    fn param_cmp(self: &mut Self, pk: &Package, b: &mut Body, p: u32) bool {
        let j = self.pblock[p as usize];
        let u = self.puser[p as usize];
        if j == 0 || j == NONE || self.rpo[j as usize] == NONE {
            return false;
        }
        let jb = b.blocks[j as usize];
        let t = b.insts[u as usize];
        let ty = b.params[p as usize];
        if u < jb.start || u >= jb.start + jb.len || t.op != O_ICMP || t.a != (VPARAM | p) || !is_int(ty) || ty == T_I128 {
            return false;
        }
        let k = int_bits(b, t.b);
        if k.is_none() {
            return false;
        }
        let q = p - jb.param_start;
        let mut done = Vector::<u32>::new();
        for pass in 0..2u32 {
            let mut pe = PredEdges::new(self, j);
            while pe.next(self, b, j) {
                let ed = pe.ed;
                if pass == 1 && done.contains(&ed) {
                    continue;
                }
                if pass == 1 {
                    done.push(ed);
                }
                let a = b.edge_arg(ed, q);
                let c = int_bits(b, a);
                let sel = c.is_none() && (a & (VPARAM | VFLAG)) == 0 && b.insts[a as usize].op == O_SELECT && self.icount[a as usize] == 1 && int_bits(
                    b,
                    b.insts[a as usize].b,
                ).is_some() && int_bits(b, b.insts[a as usize].c).is_some();
                if c.is_none() && !sel {
                    return false;
                }
                if pass == 1 && sel {
                    let st = b.insts[a as usize];
                    let r0 = le::icmp(t.aux, ty, pk.ptr_bytes, int_bits(b, st.b).unwrap(), k.unwrap()) as u64;
                    let r1 = le::icmp(t.aux, ty, pk.ptr_bytes, int_bits(b, st.c).unwrap(), k.unwrap()) as u64;
                    let x0 = self.tconst(b, t.ty, r0);
                    let x1 = self.tconst(b, t.ty, r1);
                    b.insts[a as usize] = Inst { op: O_SELECT, ty: t.ty, aux: 0, a: st.a, b: x0, c: x1 };
                    self.tdirty.push(a);
                } else if pass == 1 {
                    let r = le::icmp(t.aux, ty, pk.ptr_bytes, c.unwrap(), k.unwrap()) as u64;
                    b.pool[(ed + 2 + q) as usize] = self.tconst(b, t.ty, r);
                }
            }
        }
        b.params[p as usize] = t.ty;
        let z = self.tconst(b, t.ty, 0);
        b.insts[u as usize] = Inst { op: O_ICMP, ty: t.ty, aux: C_NE, a: VPARAM | p, b: z, c: VNONE };
        self.tdirty.push(u);
        self.trepl.push(u as u64 << 32 | (VPARAM | p) as u64);
        return true;
    }

    fn tconst(self: &mut Self, b: &mut Body, ty: u8, v: u64) Value {
        let t = iconst(ty, v);
        for x in 0..self.textra.len() {
            if same(b.insts[self.textra[x] as usize], t) {
                return self.textra[x];
            }
        }
        let i = b.insts.len() as u32;
        b.insts.push(t);
        b.locs.push(0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        self.textra.push(i);
        return i;
    }

    fn dead_rep(self: &mut Self, b: &mut Body, k: u32, e: u32) u32 {
        let x = b.edge_target(e);
        if b.edge_nargs(e) != 0 || !self.dead_end(b, x) {
            return e;
        }
        if self.dhash[x as usize] == 0 {
            self.dhash[x as usize] = self.dead_hash(b, x);
        }
        let h = self.dhash[x as usize];
        let a = switch self.dfirst.get(&h) {
            Some(q) => *q,
            None => NONE,
        };
        if a == NONE {
            self.dfirst.insert(h, x);
            return e;
        }
        if a == x || !self.dead_twins(b, a, x) {
            return e;
        }
        if !self.dead_reaches(b, a, k) {
            self.dead_hoist(b, a);
            if !self.dead_reaches(b, a, k) {
                return e;
            }
        }
        if self.dedge[a as usize] == NONE {
            let none: []Value = [];
            self.dedge[a as usize] = b.edge(a, none);
        }
        return self.dedge[a as usize];
    }

    const fn dead_end(self: &Self, b: &Body, x: u32) bool {
        let bx = b.blocks[x as usize];
        if bx.param_len != 0 || bx.len > TWIN_MAX || self.rpo[x as usize] == NONE {
            return false;
        }
        let op = b.insts[(bx.start + bx.len - 1) as usize].op;
        return op == O_UNREACHABLE || op == O_PANIC;
    }

    fn dead_hash(self: &mut Self, b: &Body, x: u32) u64 {
        let bx = b.blocks[x as usize];
        let mut h: u64 = 0x51;
        for j in 0..bx.len {
            let t = b.insts[(bx.start + j) as usize];
            if const_like(t.op) {
                continue;
            }
            h = mix(h, t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16);
            let f = op_form(t.op);
            if f == F_CALL || f == F_PANIC {
                h = mix(h, t.a);
            }
            lv::uses(b, t, &mut self.duse);
            for q in 0..self.duse.len() {
                let v = self.duse[q];
                if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let c = b.insts[v as usize];
                if c.op == O_ICONST || c.op == O_FCONST || c.op == O_SYMADDR {
                    h = mix(mix(h, c.op as u64 | c.ty as u64 << 8), c.a as u64 | c.b as u64 << 32);
                }
            }
        }
        return h | 1;
    }

    pub(module) fn dead_twins(self: &mut Self, b: &Body, x: u32, y: u32) bool {
        let bx = b.blocks[x as usize];
        let by = b.blocks[y as usize];
        self.dpair.truncate(0);
        self.dxs.truncate(0);
        self.dys.truncate(0);
        for j in 0..bx.len {
            if !const_like(b.insts[(bx.start + j) as usize].op) {
                self.dxs.push(bx.start + j);
            }
        }
        for j in 0..by.len {
            if !const_like(b.insts[(by.start + j) as usize].op) {
                self.dys.push(by.start + j);
            }
        }
        if self.dxs.len() != self.dys.len() {
            return false;
        }
        for j in 0..self.dxs.len() {
            let s = b.insts[self.dxs[j] as usize];
            let u = b.insts[self.dys[j] as usize];
            if s.op != u.op || s.ty != u.ty || s.aux != u.aux {
                return false;
            }
            let f = op_form(s.op);
            if f == F_CALL {
                if s.a != u.a || !same_call_sig(b, s.b, u.b) {
                    return false;
                }
                for q in 0..s.aux as u32 {
                    if !self.dead_val(b, x, y, b.pool[(s.c + q) as usize], b.pool[(u.c + q) as usize]) {
                        return false;
                    }
                }
                continue;
            }
            if f > F_STORE && f != F_PANIC && s.op != O_UNREACHABLE {
                return false;
            }
            let a = !lv::operand_a(f) && s.a == u.a || lv::operand_a(f) && self.dead_val(b, x, y, s.a, u.a);
            let bb = !lv::operand_b(f) && s.b == u.b || lv::operand_b(f) && self.dead_val(b, x, y, s.b, u.b);
            let c = !lv::operand_c(f) && s.c == u.c || lv::operand_c(f) && self.dead_val(b, x, y, s.c, u.c);
            if !a || !bb || !c {
                return false;
            }
        }
        return true;
    }

    fn dead_val(self: &mut Self, b: &Body, x: u32, y: u32, v: Value, w: Value) bool {
        if v == VNONE || w == VNONE || ((v | w) & VPARAM) != 0 {
            return v == w;
        }
        if (v & VFLAG) != (w & VFLAG) {
            return false;
        }
        let i = v & ~VFLAG;
        let j = w & ~VFLAG;
        let s = b.insts[i as usize];
        let u = b.insts[j as usize];
        if const_like(s.op) {
            if s.op != u.op || s.ty != u.ty || s.aux != u.aux {
                return false;
            }
            return if s.op == O_SLOTADDR {
                s.a == u.a || self.dead_slot_pair(b, x, y, s.a, u.a)
            } else {
                s.a == u.a && s.b == u.b
            };
        }
        let bx = b.blocks[x as usize];
        let by = b.blocks[y as usize];
        let inx = i >= bx.start && i < bx.start + bx.len;
        let iny = j >= by.start && j < by.start + by.len;
        if !inx || !iny {
            return v == w && !inx && !iny;
        }
        for q in 0..self.dxs.len() {
            if self.dxs[q] == i {
                return self.dys[q] == j;
            }
        }
        return false;
    }

    fn dead_slot_pair(self: &mut Self, b: &Body, x: u32, y: u32, sx: u32, sy: u32) bool {
        if !self.dslots_ok {
            self.dead_slots(b);
        }
        let a = b.slots[sx as usize];
        let c = b.slots[sy as usize];
        if self.dslot[sx as usize] != x || self.dslot[sy as usize] != y || a.size != c.size || a.align_log2 != c.align_log2 {
            return false;
        }
        let pair = sx as u64 << 32 | sy as u64;
        for q in 0..self.dpair.len() {
            let e = self.dpair[q];
            if (e >> 32) as u32 == sx || e as u32 == sy {
                return e == pair;
            }
        }
        self.dpair.push(pair);
        return true;
    }

    fn dead_slots(self: &mut Self, b: &Body) {
        fill(&mut self.dslot, b.slots.len(), NONE);
        for k in 0..b.blocks.len() {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.duse);
                for q in 0..self.duse.len() {
                    let v = self.duse[q];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SLOTADDR && b.insts[v as usize].op != O_PTRADD {
                        continue;
                    }
                    let s = slot_of(b, v);
                    if s != NONE {
                        let was = self.dslot[s as usize];
                        self.dslot[s as usize] = if was == NONE || was == k as u32 {
                            k as u32
                        } else {
                            MULTI
                        };
                    }
                }
            }
        }
        self.dslots_ok = true;
    }

    fn dead_hoist(self: &mut Self, b: &mut Body, a: u32) {
        let ba = b.blocks[a as usize];
        for j in 0..ba.len {
            let i = ba.start + j;
            let mut t = b.insts[i as usize];
            let f = op_form(t.op);
            let mut any = false;
            if f == F_CALL {
                for q in 0..t.aux as u32 {
                    let at = (t.c + q) as usize;
                    let v = self.dead_entry(b, b.pool[at]);
                    any = any || v != b.pool[at];
                    b.pool[at] = v;
                }
            } else {
                if lv::operand_a(f) {
                    let v = self.dead_entry(b, t.a);
                    any = any || v != t.a;
                    t.a = v;
                }
                if lv::operand_b(f) {
                    let v = self.dead_entry(b, t.b);
                    any = any || v != t.b;
                    t.b = v;
                }
                if lv::operand_c(f) {
                    let v = self.dead_entry(b, t.c);
                    any = any || v != t.c;
                    t.c = v;
                }
            }
            if any {
                b.insts[i as usize] = t;
                self.tdirty.push(i);
            }
        }
    }

    fn dead_entry(self: &mut Self, b: &mut Body, v: Value) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return v;
        }
        let t = b.insts[v as usize];
        let d = self.def_blk(v);
        if d == 0 || d == NONE || !const_like(t.op) {
            return v;
        }
        let have = switch self.dcopy.get(&v) {
            Some(q) => *q,
            None => NONE,
        };
        if have != NONE {
            return have;
        }
        let i = b.insts.len() as u32;
        b.insts.push(t);
        b.locs.push(0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        self.textra.push(i);
        self.dcopy.insert(v, i);
        return i;
    }

    fn dead_reaches(self: &mut Self, b: &Body, a: u32, k: u32) bool {
        let ba = b.blocks[a as usize];
        for j in 0..ba.len {
            lv::uses(b, b.insts[(ba.start + j) as usize], &mut self.duse);
            for q in 0..self.duse.len() {
                let v = self.duse[q];
                if v == VNONE || (v & VPARAM) == 0 && (v & ~VFLAG) >= ba.start && (v & ~VFLAG) < ba.start + ba.len {
                    continue;
                }
                let d = self.def_blk(v);
                if d != NONE && !self.dominates(d, k) {
                    return false;
                }
            }
        }
        return true;
    }

    fn follow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, e0: u32, cond: Value, holds: u64) u32 {
        let mut e = e0;
        for _ in 0..b.blocks.len() {
            let j = b.edge_target(e);
            let jb = b.blocks[j as usize];
            let jt = term(b, j);
            if j != k && j != 0 && jb.len == 1 && jt.op == O_JMP && (jb.flags & ~b.blocks[k as usize].flags & BLOCK_RARE) == 0 && !self.hdr[j as usize] && !self.hdr[b.edge_target(
                jt.a,
            ) as usize] && self.read_here(jb) {
                e = if jb.param_len == 0 {
                    jt.a
                } else {
                    self.thread_edge(b, e, j, jt.a)
                };
                continue;
            }
            let s = self.through(pk, b, k, e, cond, holds);
            if s == NONE {
                return e;
            }
            e = self.thread_edge(b, e, j, s);
        }
        return e;
    }

    const fn read_here(self: &Self, jb: Block) bool {
        for q in jb.param_start..jb.param_start + jb.param_len as u32 {
            if self.preader[q as usize] != NONE {
                return false;
            }
        }
        return true;
    }

    fn through(self: &Self, pk: &Package, b: &Body, k: u32, e: u32, cond: Value, holds: u64) u32 {
        let j = b.edge_target(e);
        let jb = b.blocks[j as usize];
        let jt = term(b, j);
        if j == k || j == 0 || self.hdr[j as usize] || jt.op != O_BR && jt.op != O_SWITCH || jb.len > THREAD_BLOCK_MAX {
            return NONE;
        }
        for i in jb.start..jb.start + jb.len - 1 {
            let si = b.insts[i as usize];
            if !pure_op(si.op) && !(si.op == O_LOAD && (si.aux & MEM_VOLATILE) == 0) {
                return NONE;
            }
        }
        if self.diamond_side(pk, b, k, e, j) {
            return NONE;
        }
        let c = self.decide(pk, b, k, j, e, jt.a, cond, holds, THREAD_DEPTH);
        if c.is_none() {
            return NONE;
        }
        let s = decided(b, jt, c.unwrap());
        if self.hdr[b.edge_target(s) as usize] {
            return NONE;
        }
        for i in jb.start..jb.start + jb.len - 1 {
            if !self.apart(b, j, s, self.ireader[i as usize]) {
                return NONE;
            }
        }
        for q in 0..b.edge_nargs(s) {
            let a = b.edge_arg(s, q);
            if (a & VPARAM) == 0 && a != VNONE && self.made_in(a & ~VFLAG, j) {
                return NONE;
            }
        }
        for q in jb.param_start..jb.param_start + jb.param_len as u32 {
            if !self.apart(b, j, s, self.preader[q as usize]) {
                return NONE;
            }
        }
        return s;
    }

    fn ret_folded(self: &Self, pk: &Package, b: &mut Body, k: u32, e: u32) Option<Value> {
        let j = b.edge_target(e);
        let jb = b.blocks[j as usize];
        let jt = term(b, j);
        if j == k || j == 0 || self.hdr[j as usize] || jt.op != O_RET || jb.len - 1 > THREAD_BLOCK_MAX {
            return None;
        }
        let base = b.insts.len() as u32;
        let mut sub: [Value; THREAD_BLOCK_MAX as usize] = [VNONE; THREAD_BLOCK_MAX as usize];
        let mut ok = true;
        for i in jb.start..jb.start + jb.len - 1 {
            let mut s = b.insts[i as usize];
            let op = s.op;
            if op != O_ICONST && !(op >= O_ADD && op <= O_INTTOPTR && (op < O_ADDO || op > O_MULO)) && op != O_SELECT {
                ok = false;
                break;
            }
            let mut known = true;
            if op != O_ICONST {
                let (va, ka) = thru_val(b, jb, e, &sub, s.a);
                let (vb, kb) = thru_val(b, jb, e, &sub, s.b);
                s.a = va;
                s.b = vb;
                known = ka && kb;
                if op == O_SELECT {
                    let (vc, kc) = thru_val(b, jb, e, &sub, s.c);
                    s.c = vc;
                    known = known && kc;
                }
            }
            if !known {
                continue;
            }
            let x = b.insts.len() as u32;
            b.insts.push(s);
            let r = if op == O_ICONST {
                VNONE
            } else {
                simplify(pk, b, x)
            };
            if b.insts.len() as u32 != x + 1 {
                ok = false;
                break;
            }
            sub[(i - jb.start) as usize] = if r != VNONE {
                r
            } else if b.insts[x as usize].op == O_ICONST {
                x
            } else {
                VNONE
            };
        }
        let (mut w, kw) = thru_val(b, jb, e, &sub, jt.a);
        ok = ok && kw;
        if ok && w != VNONE && (w & (VPARAM | VFLAG)) == 0 && w >= base {
            let c = b.insts[w as usize];
            w = VNONE;
            for d in [k, 0u32] {
                let db = b.blocks[d as usize];
                for x in db.start..db.start + db.len {
                    if w == VNONE && same(b.insts[x as usize], c) {
                        w = x;
                    }
                }
                if w != VNONE {
                    break;
                }
            }
            ok = w != VNONE;
        }
        b.insts.truncate(base as usize);
        return if ok {
            Some(w)
        } else {
            None
        };
    }

    const fn diamond_side(self: &Self, pk: &Package, b: &Body, k: u32, e: u32, j: u32) bool {
        let kt = term(b, k);
        let (p, other) = if kt.op == O_BR && (kt.b == e || kt.c == e) {
            (k, other_edge(kt, e))
        } else if kt.op == O_JMP && self.pred_at[k as usize + 1] - self.pred_at[k as usize] == 1 {
            let p = self.preds[self.pred_at[k as usize] as usize];
            let pt = term(b, p);
            if pt.op != O_BR || b.edge_target(pt.b) != k && b.edge_target(pt.c) != k {
                return false;
            }
            (p, ast::pick(b.edge_target(pt.b) == k, pt.b, pt.c))
        } else {
            return false;
        };
        let pt = term(b, p);
        let direct = other_edge(pt, other);
        let (oe, os) = self.arm(b, p, other, SPEC_MAX);
        if os == p || b.edge_target(oe) != j || b.edge_target(direct) != j {
            return false;
        }
        let ob = b.blocks[os as usize];
        let mut n: u32 = 0;
        for i in ob.start..ob.start + ob.len - 1 {
            let x = b.insts[i as usize];
            if !pure_op(x.op) || !speculable(pk, b, x) {
                return false;
            }
            if x.op != O_ICONST && x.op != O_FCONST {
                n += 1;
            }
        }
        return n <= SPEC_MAX && self.selectable(b, direct, oe, false, false);
    }

    fn settled(self: &Self, pk: &Package, b: &Body, j: u32) u32 {
        let jt = term(b, j);
        let n = self.pred_at[j as usize + 1] - self.pred_at[j as usize];
        if j == 0 || self.hdr[j as usize] || n == 0 || n > IMPLY_FAN {
            return NONE;
        }
        let mut r = Option::<u64>::None;
        let mut pe = PredEdges::new(self, j);
        while pe.next(self, b, j) {
            let c = self.decide(pk, b, pe.pb, j, pe.ed, jt.a, VNONE, 0, THREAD_DEPTH);
            if c.is_none() || r.is_some() && r.unwrap() != c.unwrap() {
                return NONE;
            }
            r = c;
        }
        if r.is_none() {
            return NONE;
        }
        return decided(b, jt, r.unwrap());
    }

    pub(module) fn reader(self: &Self, r: u32, k: u32) u32 {
        if r == MULTI || self.rpo[k as usize] == NONE {
            return MULTI;
        }
        if r == NONE || r == k {
            return k;
        }
        if self.dominates(r, k) {
            return r;
        }
        if self.dominates(k, r) {
            return k;
        }
        let mut x = r;
        let mut y = k;
        for _ in 0..2 * self.rpo.len() {
            if x == y {
                return x;
            }
            if self.rpo[x as usize] > self.rpo[y as usize] {
                x = self.idom[x as usize];
            } else {
                y = self.idom[y as usize];
            }
        }
        assert(false, "opt: a dominator walk that does not meet");
        return MULTI;
    }

    pub(module) const fn apart(self: &Self, b: &Body, j: u32, s: u32, x: u32) bool {
        if x == NONE {
            return true;
        }
        if x == MULTI {
            return false;
        }
        let mut y = x;
        for _ in 0..b.blocks.len() {
            if y == j || y == 0 || self.idom[y as usize] == j {
                break;
            }
            y = self.idom[y as usize];
        }
        return y != j && self.idom[y as usize] == j && !self.dominates(y, b.edge_target(s)) && self.pred_at[y as usize + 1] - self.pred_at[y as usize] == 1;
    }

    const fn along(self: &Self, b: &Body, j: u32, e: u32, v: Value, ptr: u32) Value {
        let mut x = v;
        for _ in 0..4 {
            if (x & VPARAM) != 0 {
                let jb = b.blocks[j as usize];
                let p = x & ~VPARAM;
                if p >= jb.param_start && p < jb.param_start + jb.param_len as u32 {
                    return b.edge_arg(e, p - jb.param_start);
                }
                return x;
            }
            if (x & VFLAG) != 0 || !self.made_in(x, j) {
                return x;
            }
            let t = b.insts[x as usize];
            if (t.op == O_PTRTOINT || t.op == O_INTTOPTR) && type_bits(t.ty, ptr) == ptr * 8 && type_bits(
                b.type_of(t.a),
                ptr,
            ) == ptr * 8 {
                x = t.a;
                continue;
            }
            return VNONE;
        }
        return VNONE;
    }

    const fn made_in(self: &Self, i: u32, j: u32) bool {
        return i as usize < self.blk_of.len() && self.blk_of[i as usize] == j;
    }

    const fn along_ext(self: &Self, b: &Body, j: u32, e: u32, v: Value, ptr: u32) (Value, u8, u8) {
        let a = self.along(b, j, e, v, ptr);
        if a != VNONE {
            return (a, 0u8, T_NONE);
        }
        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.made_in(v, j) {
            let vi = b.insts[v as usize];
            if vi.op == O_ZEXT || vi.op == O_SEXT {
                let inner = self.along(b, j, e, vi.a, ptr);
                if inner != VNONE {
                    return (inner, vi.op, vi.ty);
                }
            }
        }
        return (VNONE, 0u8, T_NONE);
    }

    const fn match_ext(b: &Body, u: Value, val: Value, ext_op: u8, ext_ty: u8) bool {
        if ext_op == 0 {
            return u == val;
        }
        return (u & (VPARAM | VFLAG)) == 0 && u != VNONE && b.insts[u as usize].op == ext_op && b.insts[u as usize].ty == ext_ty && b.insts[u as usize].a == val;
    }

    const fn implied_icmp(self: &Self, b: &Body, k0: u32, j: u32, e0: u32, t: Inst, ptr: u32, depth: u32) u8 {
        if t.aux > C_UGE {
            return 2;
        }
        let (la, lext, lty) = self.along_ext(b, j, e0, t.a, ptr);
        let (ra, rext, rty) = self.along_ext(b, j, e0, t.b, ptr);
        if la == VNONE || ra == VNONE {
            return 2;
        }
        let mut cur_k = k0;
        let mut cur_e = e0;
        for _ in 0..depth + 1 {
            if cur_e != NONE {
                let pt = term(b, cur_k);
                if pt.op == O_BR && (cur_e == pt.b || cur_e == pt.c) && !same_edge(b, pt.b, pt.c) && (pt.a & (VPARAM | VFLAG)) == 0 && pt.a != VNONE {
                    let pv = cmp_view(b, pt.a);
                    if pv.op == O_ICMP && pv.aux <= C_UGE {
                        let mut qc: u16 = 0xFFFF;
                        if Opt::match_ext(b, pv.a, la, lext, lty) && Opt::match_ext(b, pv.b, ra, rext, rty) {
                            qc = t.aux;
                        } else if Opt::match_ext(b, pv.a, ra, rext, rty) && Opt::match_ext(b, pv.b, la, lext, lty) {
                            qc = mirror(t.aux);
                        }
                        if qc != 0xFFFF {
                            let pc = if cur_e == pt.b {
                                pv.aux
                            } else {
                                opposite(pv.aux)
                            };
                            if !(pc >= C_SLT && qc >= C_SLT && pc >= C_ULT != qc >= C_ULT) {
                                let ps = outcomes(pc);
                                let qs = outcomes(qc);
                                if (ps & ~qs) == 0 {
                                    return 1;
                                }
                                if (ps & qs) == 0 {
                                    return 0;
                                }
                            }
                        }
                    }
                }
            }
            if cur_k == 0 || self.rpo[cur_k as usize] == NONE {
                break;
            }
            let d = self.idom[cur_k as usize];
            if d == NONE || d == cur_k {
                break;
            }
            let st = term(b, d);
            let mut next_e = NONE;
            if st.op == O_BR && st.b != st.c {
                let tb = b.edge_target(st.b);
                let fb = b.edge_target(st.c);
                if tb != fb {
                    if self.pred_at[tb as usize + 1] - self.pred_at[tb as usize] == 1 && self.dominates(tb, cur_k) {
                        next_e = st.b;
                    } else if self.pred_at[fb as usize + 1] - self.pred_at[fb as usize] == 1 && self.dominates(
                        fb,
                        cur_k,
                    ) {
                        next_e = st.c;
                    }
                }
            }
            cur_k = d;
            cur_e = next_e;
        }
        return 2;
    }

    pub(module) fn implied(self: &Self, pk: &Package, b: &Body, k: u32, e: u32, a: Value, c: u64, depth: u32) Option<
        bool
    > {
        let m = width_mask(b.type_of(a), pk.ptr_bytes);
        let ka = int_bits(b, a);
        if ka.is_some() {
            return Some((ka.unwrap() & m) == (c & m));
        }
        let t = term(b, k);
        if t.op == O_BR && (e == t.b || e == t.c) && !same_edge(b, t.b, t.c) {
            let r = cond_fact(b, t.a, e == t.b, a, c, m, CCMP_DEPTH);
            if r.is_some() {
                return r;
            }
        }
        return self.entry_fact(pk, b, k, a, c, depth);
    }

    pub(module) fn null_test(self: &Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.aux != C_EQ && t.aux != C_NE || int_bits(b, t.b) != Some(0u64) {
            return false;
        }
        let s = slice_of(b, t.a);
        if s == VNONE || !self.len_set_at(pk, b, k, s, THREAD_DEPTH) {
            return false;
        }
        b.insts[i as usize] = iconst(t.ty, (t.aux == C_NE) as u64);
        return true;
    }

    pub(module) fn select_step(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        for side in 0..2u32 {
            let (x, a) = if side == 0 {
                (t.b, t.c)
            } else {
                (t.c, t.b)
            };
            if (a & VPARAM) == 0 || a == VNONE || self.inner[self.pblock[(a & ~VPARAM) as usize] as usize] != self.pblock[(a & ~VPARAM) as usize] || (x & (VPARAM | VFLAG)) != 0 || x == VNONE {
                continue;
            }
            let o = b.insts[x as usize];
            if o.op != O_ADD && o.op != O_OR && o.op != O_XOR && o.op != O_SUB || o.ty != t.ty {
                continue;
            }
            let d = if o.a == a {
                o.b
            } else if o.b == a && o.op != O_SUB {
                o.a
            } else {
                VNONE
            };
            if d == VNONE {
                continue;
            }
            if (d & (VPARAM | VFLAG)) == 0 && b.insts[d as usize].op == O_ZEXT && (d as usize >= self.icount.len() || self.icount[d as usize] <= 1) {
                let inner = b.insts[d as usize].a;
                let it = b.type_of(inner);
                let is_flag = (inner & VFLAG) != 0 || (inner & VPARAM) == 0 && inner != VNONE && (b.insts[inner as usize].op == O_ICMP || b.insts[inner as usize].op == O_FCMP);
                if !is_flag && is_int(it) && it != T_PTR && type_bits(it, 8) >= 8 && type_bits(it, 8) < type_bits(
                    t.ty,
                    8,
                ) {
                    let nz = self.constant(b, it, 0);
                    let nsel = self.before(
                        b,
                        k,
                        i,
                        Inst {
                            op: O_SELECT,
                            ty: it,
                            aux: 0,
                            a: t.a,
                            b: ast::pick(side == 0, inner, nz),
                            c: ast::pick(side == 0, nz, inner),
                        },
                    );
                    let z = self.before(b, k, i, Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: nsel, b: VNONE, c: VNONE });
                    b.insts[i as usize] = Inst { op: o.op, ty: t.ty, aux: 0, a: a, b: z, c: VNONE };
                    return true;
                }
            }
            let z = self.constant(b, t.ty, 0);
            let s = self.before(
                b,
                k,
                i,
                Inst {
                    op: O_SELECT,
                    ty: t.ty,
                    aux: 0,
                    a: t.a,
                    b: ast::pick(side == 0, d, z),
                    c: ast::pick(side == 0, z, d),
                },
            );
            b.insts[i as usize] = Inst { op: o.op, ty: t.ty, aux: 0, a: a, b: s, c: VNONE };
            return true;
        }
        return false;
    }

    pub(module) fn select_loads(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if !is_op(b, t.b, O_LOAD) || !is_op(b, t.c, O_LOAD) || t.b == t.c || !self.made_in(t.b, k) || !self.made_in(
            t.c,
            k,
        ) {
            return false;
        }
        let x = b.insts[t.b as usize];
        let y = b.insts[t.c as usize];
        if x.ty != t.ty || y.ty != t.ty || x.aux != y.aux || x.c != y.c || (x.aux & (MEM_VOLATILE | MEM_RANGE)) != 0 || !is_int(
            t.ty,
        ) && t.ty != T_PTR && t.ty != T_F32 && t.ty != T_F64 {
            return false;
        }
        if slot_of(b, x.a) != NONE || slot_of(b, y.a) != NONE {
            return false;
        }
        let first = t.b.min(t.c);
        for j in first + 1..i {
            if self.writes_inst(pk, b, b.insts[j as usize]) {
                return false;
            }
        }
        self.readers(b);
        let n0 = self.ops_at.len() as u32 - 1;
        for v in [t.b, t.c] {
            if if v < n0 {
                self.icount[v as usize] != 1
            } else {
                !only_use(b, v, i)
            } {
                return false;
            }
        }
        let s = self.before(b, k, i, Inst { op: O_SELECT, ty: b.type_of(x.a), aux: 0, a: t.a, b: x.a, c: y.a });
        b.insts[i as usize] = Inst { op: O_LOAD, ty: t.ty, aux: x.aux, a: s, b: VNONE, c: x.c };
        return true;
    }

    @always_inline
    pub(module) fn load_select_slot(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        if !is_op(b, b.insts[i as usize].a, O_SELECT) {
            return false;
        }
        return self.load_select_slot_slow(pk, b, k, i);
    }

    @noinline
    fn load_select_slot_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if (t.aux & (MEM_VOLATILE | MEM_BLOCK)) != 0 || !(is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR || t.ty == T_F32 || t.ty == T_F64) {
            return false;
        }
        let sel_i = t.a;
        let sel = b.insts[sel_i as usize];
        let mut off1: i64 = 0;
        let mut off2: i64 = 0;
        let s1 = slot_place_const(b, sel.b, pk.ptr_bytes, &mut off1);
        let s2 = slot_place_const(b, sel.c, pk.ptr_bytes, &mut off2);
        if s1 == NONE || s2 == NONE {
            return false;
        }
        let d = (t.c as i32) as i64;
        let sz = type_bytes(t.ty, pk.ptr_bytes) as i64;
        let o1 = off1 + d;
        let o2 = off2 + d;
        if o1 < 0 || o1 + sz > b.slots[s1 as usize].size as i64 || o2 < 0 || o2 + sz > b.slots[s2 as usize].size as i64 {
            return false;
        }
        if !self.select_slot_loads_only(pk, b, sel_i, s1, off1, s2, off2) {
            return false;
        }
        let al_req = t.aux & 15;
        let mut al1 = al_req.min(b.slots[s1 as usize].align_log2);
        if o1 != 0 {
            let tz1 = (o1 as u64).trailing_zeros().min(15) as u16;
            if tz1 < al1 {
                al1 = tz1;
            }
        }
        let mut al2 = al_req.min(b.slots[s2 as usize].align_log2);
        if o2 != 0 {
            let tz2 = (o2 as u64).trailing_zeros().min(15) as u16;
            if tz2 < al2 {
                al2 = tz2;
            }
        }
        let base_aux = t.aux & ~(MEM_RANGE | MEM_BOOL | MEM_BLOCK | 15);
        let l1 = self.before(b, k, i, Inst { op: O_LOAD, ty: t.ty, aux: base_aux | al1, a: sel.b, b: VNONE, c: t.c });
        let l2 = self.before(b, k, i, Inst { op: O_LOAD, ty: t.ty, aux: base_aux | al2, a: sel.c, b: VNONE, c: t.c });
        b.insts[i as usize] = Inst { op: O_SELECT, ty: t.ty, aux: 0, a: sel.a, b: l1, c: l2 };
        return true;
    }

    fn select_slot_loads_only(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        sel_i: u32,
        s1: u32,
        off1: i64,
        s2: u32,
        off2: i64,
    ) bool {
        let tracked = s1 < 64 && s2 < 64;
        if tracked {
            let mask = 1u64 << s1 as u64 | 1u64 << s2 as u64;
            for e in 0..self.sl_ev_i.len() {
                if (self.sl_ev_m[e] & mask) != 0 {
                    let op = b.insts[self.sl_ev_i[e] as usize].op;
                    if op != O_SELECT && op != O_JMP && op != O_BR {
                        return false;
                    }
                }
            }
            if self.pre.len() == 0 && !self.selected {
                self.readers(b);
                let n0 = self.ops_at.len() as u32 - 1;
                if sel_i < n0 && self.icount[sel_i as usize] == 1 {
                    return true;
                }
            }
        }
        let ni = b.insts.len();
        if ni > 8192 {
            return false;
        }
        let mut nloads: u32 = 0;
        for x in 0..ni {
            if x < self.repl.len() && self.repl[x] != VNONE {
                continue;
            }
            let u = b.insts[x];
            lv::uses(b, u, &mut self.duse);
            for q in 0..self.duse.len() {
                let v0 = self.duse[q];
                let v = self.val(v0);
                if v == sel_i {
                    if u.op != O_LOAD || q != 0 || self.val(u.a) != sel_i || (u.aux & (MEM_VOLATILE | MEM_BLOCK)) != 0 || !(is_int(
                        u.ty,
                    ) && u.ty != T_I128 || u.ty == T_PTR || u.ty == T_F32 || u.ty == T_F64) {
                        return false;
                    }
                    let ud = (u.c as i32) as i64;
                    let usz = type_bytes(u.ty, pk.ptr_bytes) as i64;
                    let uo1 = off1 + ud;
                    let uo2 = off2 + ud;
                    if uo1 < 0 || uo1 + usz > b.slots[s1 as usize].size as i64 || uo2 < 0 || uo2 + usz > b.slots[s2 as usize].size as i64 {
                        return false;
                    }
                    nloads += 1;
                    if nloads > 12 {
                        return false;
                    }
                }
                if !tracked && (v & (VPARAM | VFLAG)) == 0 && v != VNONE {
                    let sv = slot_of(b, v);
                    if sv == s1 || sv == s2 {
                        let addr = u.op == O_LOAD && q == 0 && self.val(u.a) == v || u.op == O_STORE && q == 0 && self.val(
                            u.a,
                        ) == v && self.val(u.b) != v || u.op == O_PTRADD && q == 0 && self.val(u.a) == v || u.op == O_MEMCPY && q < 2 || u.op == O_MEMSET && q == 0 || u.op == O_SELECT;
                        if !addr || (u.op == O_LOAD || u.op == O_STORE) && (u.aux & MEM_VOLATILE) != 0 {
                            return false;
                        }
                    }
                }
            }
            if u.op == O_JMP || u.op == O_BR || u.op == O_SWITCH {
                b.succ_edges(u, &mut self.edges);
                for ei in 0..self.edges.len() {
                    let e = self.edges[ei];
                    let tb = b.blocks[b.edge_target(e) as usize];
                    for m in 0..b.edge_nargs(e) {
                        if (tb.param_start + m) as usize < self.prepl.len() && self.prepl[(tb.param_start + m) as usize] != VNONE {
                            continue;
                        }
                        let v = self.val(b.edge_arg(e, m));
                        if v == sel_i {
                            return false;
                        }
                    }
                }
            }
        }
        return nloads != 0;
    }

    pub(module) fn wide_trunc(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let sel = t.op == O_SELECT;
        let alu = t.op == O_ADD || t.op == O_SUB || t.op == O_OR || t.op == O_XOR;
        if !sel && !alu || self.inner[k as usize] != NONE || !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 || sel && type_bits(
            t.ty,
            8,
        ) < 32 {
            return false;
        }
        let (x, y) = if sel {
            (t.b, t.c)
        } else {
            (t.a, t.b)
        };
        let xy = [x, y];
        let mut wt: u8 = 0;
        for q in 0..2u32 {
            let v = xy[q as usize];
            if is_op(b, v, O_TRUNC) {
                let w = b.type_of(b.insts[v as usize].a);
                if wt != 0 && w != wt || !is_int(w) || w == T_PTR || w == T_I128 {
                    return false;
                }
                wt = w;
            } else if int_bits(b, v).is_none() {
                return false;
            }
        }
        if wt == 0 {
            return false;
        }
        let bits = type_bits(t.ty, 8);
        let mut wide = [VNONE, VNONE];
        for q in 0..2u32 {
            let v = xy[q as usize];
            wide[q as usize] = if is_op(b, v, O_TRUNC) {
                b.insts[v as usize].a
            } else {
                let c = int_bits(b, v).unwrap();
                let s = if bits < 64 && (c >> (bits - 1) as u64 & 1) != 0 {
                    c | u64::MAX << bits as u64
                } else {
                    c
                };
                self.constant(b, wt, s)
            };
        }
        let u = if sel {
            Inst { op: O_SELECT, ty: wt, aux: 0, a: t.a, b: wide[0], c: wide[1] }
        } else {
            Inst { op: t.op, ty: wt, aux: 0, a: wide[0], b: wide[1], c: VNONE }
        };
        let w = self.before(b, k, i, u);
        b.insts[i as usize] = Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: w, b: VNONE, c: VNONE };
        return true;
    }

    pub(module) const fn same_params(self: &mut Self, b: &Body, k: u32) bool {
        let kb = b.blocks[k as usize];
        let np = kb.param_len as u32;
        if np < 2 || np > SAME_MAX || self.rpo[k as usize] == NONE {
            return false;
        }
        let mut any = false;
        for q in 1..np {
            let vq = VPARAM | kb.param_start + q;
            if self.prepl[(kb.param_start + q) as usize] != VNONE {
                continue;
            }
            for p0 in 0..q {
                let vp = VPARAM | kb.param_start + p0;
                if b.params[(kb.param_start + p0) as usize] != b.params[(kb.param_start + q) as usize] || self.prepl[(kb.param_start + p0) as usize] != VNONE || !self.args_agree(
                    b,
                    k,
                    p0,
                    q,
                    vp,
                    vq,
                ) {
                    continue;
                }
                self.prepl[(kb.param_start + q) as usize] = vp;
                any = true;
                break;
            }
        }
        return any;
    }

    pub(module) fn offset_params(self: &mut Self, b: &mut Body, k: u32) bool {
        let kb = b.blocks[k as usize];
        let np = kb.param_len as u32;
        if np < 2 || np > SAME_MAX || self.rpo[k as usize] == NONE || kb.len == 0 {
            return false;
        }
        let mut any = false;
        for q in 1..np {
            let vq = VPARAM | kb.param_start + q;
            let ty = b.params[(kb.param_start + q) as usize];
            if self.prepl[(kb.param_start + q) as usize] != VNONE || !is_int(ty) || ty == T_I128 {
                continue;
            }
            for p0 in 0..q {
                let vp = VPARAM | kb.param_start + p0;
                if b.params[(kb.param_start + p0) as usize] != ty || self.prepl[(kb.param_start + p0) as usize] != VNONE {
                    continue;
                }
                let d = self.args_apart(b, k, p0, q, vp, vq, ty);
                if d == 0 {
                    continue;
                }
                let dc = self.at_start(b, k, iconst(ty, d));
                let v = self.at_start(b, k, Inst { op: O_ADD, ty: ty, aux: 0, a: vp, b: dc, c: 0 });
                self.prepl[(kb.param_start + q) as usize] = v;
                any = true;
                break;
            }
        }
        return any;
    }

    pub(module) fn address_params(self: &mut Self, pk: &Package, b: &mut Body, k: u32) bool {
        let kb = b.blocks[k as usize];
        let np = kb.param_len as u32;
        if np < 2 || np > SAME_MAX || self.rpo[k as usize] == NONE || kb.len == 0 {
            return false;
        }
        let mut any = false;
        for q in 0..np {
            if b.params[(kb.param_start + q) as usize] != T_PTR || self.prepl[(kb.param_start + q) as usize] != VNONE {
                continue;
            }
            for p0 in 0..np {
                let ty = b.params[(kb.param_start + p0) as usize];
                if !is_int(ty) || type_bits(ty, pk.ptr_bytes) != pk.ptr_bytes * 8 || self.prepl[(kb.param_start + p0) as usize] != VNONE {
                    continue;
                }
                let (base, scale, off) = self.args_address(b, k, p0, q);
                if base == VNONE {
                    continue;
                }
                let vp = VPARAM | kb.param_start + p0;
                let v = self.at_start(
                    b,
                    k,
                    Inst { op: O_PTRADD, ty: T_PTR, aux: scale as u16, a: base, b: vp, c: off as u32 },
                );
                self.prepl[(kb.param_start + q) as usize] = v;
                any = true;
                break;
            }
        }
        return any;
    }

    const fn args_address(self: &mut Self, b: &Body, k: u32, p: u32, q: u32) (Value, u32, i32) {
        let none = (VNONE, 0u32, 0i32);
        let mut base = VNONE;
        let mut scale: u32 = 0;
        let mut off: i128 = 0;
        for round in 0..2u32 {
            let mut pe = PredEdges::new(self, k);
            while pe.next(self, b, k) {
                let a = self.one_arg(b, self.val(b.edge_arg(pe.ed, p)));
                let c = self.one_arg(b, self.val(b.edge_arg(pe.ed, q)));
                if a == VNONE || c == VNONE || (a & VFLAG) != 0 || (c & VFLAG) != 0 {
                    return none;
                }
                let mut cb = c;
                let mut cx = VNONE;
                let mut cs: u32 = 0;
                let mut co: i128 = 0;
                if (c & VPARAM) == 0 && b.insts[c as usize].op == O_PTRADD {
                    let t = b.insts[c as usize];
                    cb = self.val(t.a);
                    co = t.c as i32;
                    if t.b != VNONE {
                        cx = self.val(t.b);
                        cs = scale_of(t);
                        if type_bits(b.type_of(cx), 8) != type_bits(b.type_of(a), 8) {
                            return none;
                        }
                        if let Some(kx) = int_bits(b, cx) {
                            co += sign_extend(kx, type_bits(b.type_of(cx), 8)) as i128 * cs;
                            cx = VNONE;
                        }
                    }
                }
                let mut d: i128 = 0;
                let mut ax = a;
                if cx != VNONE && a != cx && (a & VPARAM) == 0 {
                    let t = b.insts[a as usize];
                    if (t.op == O_ADD || t.op == O_SUB) && self.val(t.a) == cx {
                        if let Some(kc) = int_bits(b, t.b) {
                            let kv = sign_extend(kc, type_bits(t.ty, 8)) as i128;
                            d = ast::pick(t.op == O_ADD, kv, 0i128 - kv);
                            ax = cx;
                        }
                    }
                }
                if round == 0 {
                    if base == VNONE && cx != VNONE && ax == cx {
                        base = cb;
                        scale = cs;
                        off = co - d * cs;
                    }
                    continue;
                }
                if cb != base {
                    return none;
                }
                if cx == VNONE {
                    let ka = int_bits(b, a);
                    if ka.is_none() || off + sign_extend(ka.unwrap(), type_bits(b.type_of(a), 8)) as i128 * scale != co {
                        return none;
                    }
                } else if ax != cx || cs != scale || co - d * cs != off {
                    return none;
                }
            }
            if base == VNONE || off < -0x80000000 || off > 0x7FFFFFFF {
                return none;
            }
        }
        return (base, scale, off as i32);
    }

    const fn args_apart(self: &mut Self, b: &Body, k: u32, p: u32, q: u32, vp: Value, vq: Value, ty: u8) u64 {
        let m = mask_of(type_bits(ty, 8));
        let mut d: u64 = 0;
        let mut seen = false;
        let mut non_const = false;
        let mut used_steps = false;
        let mut pe = PredEdges::new(self, k);
        while pe.next(self, b, k) {
            let a = self.one_arg(b, self.val(b.edge_arg(pe.ed, p)));
            let c = self.one_arg(b, self.val(b.edge_arg(pe.ed, q)));
            let (ka, kc) = (int_bits(b, a), int_bits(b, c));
            if ka.is_some() && kc.is_some() {
                let dd = kc.unwrap().wrapping_sub(ka.unwrap()) & m;
                if seen && dd != d {
                    return 0;
                }
                d = dd;
                seen = true;
                continue;
            }
            let mut direct_d = Option::<u64>::None;
            if (c & (VPARAM | VFLAG)) == 0 && c != VNONE {
                let tc = b.insts[c as usize];
                if (tc.op == O_ADD || tc.op == O_ADDO) && tc.ty == ty {
                    if self.val(tc.a) == a {
                        direct_d = int_bits(b, tc.b);
                    } else if self.val(tc.b) == a {
                        direct_d = int_bits(b, tc.a);
                    }
                } else if tc.op == O_SUB && tc.ty == ty && self.val(tc.a) == a {
                    if let Some(sub_k) = int_bits(b, tc.b) {
                        direct_d = Some(0u64.wrapping_sub(sub_k));
                    }
                }
            }
            if direct_d.is_none() && (a & (VPARAM | VFLAG)) == 0 && a != VNONE {
                let ta = b.insts[a as usize];
                if (ta.op == O_ADD || ta.op == O_ADDO) && ta.ty == ty {
                    if self.val(ta.a) == c {
                        if let Some(sub_k) = int_bits(b, ta.b) {
                            direct_d = Some(0u64.wrapping_sub(sub_k));
                        }
                    } else if self.val(ta.b) == c {
                        if let Some(sub_k) = int_bits(b, ta.a) {
                            direct_d = Some(0u64.wrapping_sub(sub_k));
                        }
                    }
                } else if ta.op == O_SUB && ta.ty == ty && self.val(ta.a) == c {
                    direct_d = int_bits(b, ta.b);
                }
            }
            if let Some(raw_dd) = direct_d {
                let dd = raw_dd & m;
                if seen && dd != d {
                    return 0;
                }
                if a != vq && c != vp {
                    non_const = true;
                }
                d = dd;
                seen = true;
                continue;
            }
            if non_const || (a & (VPARAM | VFLAG)) != 0 || (c & (VPARAM | VFLAG)) != 0 || a == VNONE || c == VNONE {
                return 0;
            }
            let ta = b.insts[a as usize];
            let tc = b.insts[c as usize];
            let same_op = ta.op == tc.op && ta.ty == tc.ty && ta.aux == tc.aux && (ta.op == O_ADD || ta.op == O_SUB);
            let steps = same_op && (self.val(ta.a) == vp && self.val(tc.a) == vq && self.val(ta.b) == self.val(tc.b) || ta.op == O_ADD && self.val(
                ta.b,
            ) == vp && self.val(tc.b) == vq && self.val(ta.a) == self.val(tc.a));
            if !steps {
                return 0;
            }
            used_steps = true;
        }
        return ast::pick(seen && !(non_const && used_steps), d, 0u64);
    }

    const fn one_arg(self: &Self, b: &Body, v: Value) Value {
        if v == VNONE || (v & VPARAM) == 0 || (v & VFLAG) != 0 {
            return v;
        }
        let j = self.pblock[(v & ~VPARAM) as usize];
        let jb = b.blocks[j as usize];
        let q = (v & ~VPARAM) - jb.param_start;
        let mut w = VNONE;
        for x in self.pred_at[j as usize]..self.pred_at[j as usize + 1] {
            let t = term(b, self.preds[x as usize]);
            let es: [u32; 2] = if t.op == O_JMP {
                [t.a, t.a]
            } else if t.op == O_BR {
                [t.b, t.c]
            } else {
                return v;
            };
            for ed in es {
                if b.edge_target(ed) != j {
                    continue;
                }
                let a = self.val(b.edge_arg(ed, q));
                if a == VNONE || a == v || w != VNONE && a != w {
                    return v;
                }
                w = a;
            }
        }
        return ast::pick(w == VNONE, v, w);
    }

    const fn args_agree(self: &Self, b: &Body, k: u32, p: u32, q: u32, vp: Value, vq: Value) bool {
        let mut pe = PredEdges::new(self, k);
        while pe.next(self, b, k) {
            let a = self.val(b.edge_arg(pe.ed, p));
            let c = self.val(b.edge_arg(pe.ed, q));
            if a == c || a == vp && c == vq {
                continue;
            }
            if (a & (VPARAM | VFLAG)) != 0 || (c & (VPARAM | VFLAG)) != 0 || a == VNONE || c == VNONE {
                return false;
            }
            let ta = b.insts[a as usize];
            let tc = b.insts[c as usize];
            let same_op = ta.op == tc.op && ta.ty == tc.ty && ta.aux == tc.aux && ta.c == tc.c && (ta.op >= O_ADD && ta.op <= O_ASHR || ta.op == O_PTRADD);
            let steps = same_op && (self.val(ta.a) == vp && self.val(tc.a) == vq && self.val(ta.b) == self.val(tc.b) || self.val(
                ta.b,
            ) == vp && self.val(tc.b) == vq && self.val(ta.a) == self.val(tc.a));
            if !steps {
                return false;
            }
        }
        return true;
    }

    pub(module) fn edge_selects(self: &mut Self, b: &mut Body, i: u32) bool {
        let t = b.insts[i as usize];
        if b.edge_nargs(t.b) == 0 && b.edge_nargs(t.c) == 0 {
            return false;
        }
        let test = is_op(b, t.a, O_ICMP) && !same_edge(b, t.b, t.c);
        let mut any = false;
        for q in 0..2u32 {
            let mut e = ast::pick(q == 0, t.b, t.c);
            let holds = q == 0;
            let mut own = false;
            for k in 0..b.edge_nargs(e) {
                let v = b.edge_arg(e, k);
                let mut w = VNONE;
                if test && v == t.a {
                    w = self.constant(b, b.type_of(v), ast::pick(holds, 1u64, 0u64));
                } else if is_op(b, v, O_SELECT) {
                    let s = b.insts[v as usize];
                    let same = s.a == t.a;
                    let mut opp = false;
                    if !same && is_op(b, s.a, O_ICMP) && is_op(b, t.a, O_ICMP) {
                        let x = b.insts[s.a as usize];
                        let y = b.insts[t.a as usize];
                        opp = x.a == y.a && x.b == y.b && x.aux == opposite(y.aux);
                    }
                    if same || opp {
                        w = ast::pick(same == holds, s.b, s.c);
                    }
                }
                if w == VNONE {
                    continue;
                }
                if !own {
                    e = own_edge(b, i, q);
                    own = true;
                }
                b.pool[(e + 2 + k) as usize] = w;
                any = true;
            }
        }
        return any;
    }

    pub(module) fn cond_at(self: &Self, b: &Body, k: u32, c: Value, depth: u32) u8 {
        if depth == 0 || self.rpo[k as usize] == NONE || self.pred_at[k as usize + 1] - self.pred_at[k as usize] != 1 {
            return 0;
        }
        let src = self.preds[self.pred_at[k as usize] as usize];
        if src == k {
            return 0;
        }
        let st = term(b, src);
        if st.op == O_BR && !same_edge(b, st.b, st.c) && b.edge_target(st.b) == k != (b.edge_target(st.c) == k) {
            let r = same_test(b, st.a, c);
            if r != 0 {
                return ast::pick(r == 1 == (b.edge_target(st.b) == k), 1, 2);
            }
        }
        return self.cond_at(b, src, c, depth - 1);
    }

    fn len_set_at(self: &Self, pk: &Package, b: &Body, k: u32, s: Value, depth: u32) bool {
        if depth == 0 || self.rpo[k as usize] == NONE {
            return false;
        }
        let np = self.pred_at[k as usize + 1] - self.pred_at[k as usize];
        if np == 0 || np > IMPLY_FAN {
            return false;
        }
        for x in self.pred_at[k as usize]..self.pred_at[k as usize + 1] {
            let src = self.preds[x as usize];
            if x > self.pred_at[k as usize] && self.preds[x as usize - 1] == src {
                continue;
            }
            let st = term(b, src);
            let mut here = true;
            for n in 0..edge_count(st) {
                let ed = edge_of(b, st, n);
                if b.edge_target(ed) != k {
                    continue;
                }
                here = here && st.op == O_BR && !same_edge(b, st.b, st.c) && len_set(
                    b,
                    pk.ptr_bytes,
                    s,
                    st.a,
                    ed == st.b,
                );
            }
            if !here && !self.len_set_at(pk, b, src, s, depth - 1) {
                return false;
            }
        }
        return true;
    }

    @always_inline
    pub(module) fn select_arm(self: &Self, pk: &Package, b: &Body, k: u32, v: Value) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= self.blk_of.len() || self.blk_of[v as usize] == k || b.insts[v as usize].op != O_SELECT {
            return v;
        }
        return self.select_arm_slow(pk, b, k, v);
    }

    @cold
    fn select_arm_slow(self: &Self, pk: &Package, b: &Body, k: u32, v: Value) Value {
        let s = b.insts[v as usize];
        let mut c = switch self.cond.get(&(s.a as u64)) {
            Some(x) => Option::<u64>::Some(*x),
            None => self.order_decided(pk, b, s.a),
        };
        if c.is_none() && is_op(b, s.a, O_ICMP) {
            let e = b.insts[s.a as usize];
            let kb = int_bits(b, e.b);
            if (e.aux == C_EQ || e.aux == C_NE) && kb.is_some() && int_bits(b, e.a).is_none() {
                let r = self.entry_fact(pk, b, k, e.a, kb.unwrap(), THREAD_DEPTH);
                if r.is_some() {
                    c = Some((r.unwrap() == (e.aux == C_EQ)) as u64);
                }
            }
        }
        return if c.is_none() {
            v
        } else if c.unwrap() != 0 {
            s.b
        } else {
            s.c
        };
    }

    pub(module) fn entry_fact(self: &Self, pk: &Package, b: &Body, k: u32, a: Value, c: u64, depth: u32) Option<bool> {
        if depth == 0 || self.rpo[k as usize] == NONE {
            return None;
        }
        let np = self.pred_at[k as usize + 1] - self.pred_at[k as usize];
        let kb = b.blocks[k as usize];
        let p = a & ~VPARAM;
        if (a & VPARAM) != 0 && p >= kb.param_start && p < kb.param_start + kb.param_len as u32 {
            if np == 0 || np > IMPLY_FAN {
                return None;
            }
            let mut r = Option::<bool>::None;
            let mut pe = PredEdges::new(self, k);
            while pe.next(self, b, k) {
                let ri = self.implied(pk, b, pe.pb, pe.ed, b.edge_arg(pe.ed, p - kb.param_start), c, depth - 1);
                if ri.is_none() || r.is_some() && r.unwrap() != ri.unwrap() {
                    return None;
                }
                r = ri;
            }
            return r;
        }
        if np != 1 {
            return None;
        }
        let src = self.preds[self.pred_at[k as usize] as usize];
        let st = term(b, src);
        let mut only = NONE;
        for n in 0..edge_count(st) {
            let ed = edge_of(b, st, n);
            if b.edge_target(ed) == k {
                if only != NONE {
                    return None;
                }
                only = ed;
            }
        }
        if only == NONE {
            return None;
        }
        return self.implied(pk, b, src, only, a, c, depth - 1);
    }

    fn decide(
        self: &Self,
        pk: &Package,
        b: &Body,
        k: u32,
        j: u32,
        e: u32,
        v: Value,
        cond: Value,
        holds: u64,
        depth: u32,
    ) Option<u64> {
        let cx = DecideCtx { k: k, j: j, e: e, cond: cond, holds: holds };
        return self.decide_step(pk, b, &cx, v, depth);
    }

    @always_inline
    fn decide_step(self: &Self, pk: &Package, b: &Body, cx: &DecideCtx, v: Value, depth: u32) Option<u64> {
        if v == cx.cond && cx.cond != VNONE {
            return Some(cx.holds);
        }
        if (v & VPARAM) != 0 {
            let jb = b.blocks[cx.j as usize];
            let p = v & ~VPARAM;
            if p < jb.param_start || p >= jb.param_start + jb.param_len as u32 {
                return None;
            }
            let a = b.edge_arg(cx.e, p - jb.param_start);
            if a == cx.cond && cx.cond != VNONE {
                return Some(cx.holds);
            }
            return int_bits(b, a);
        }
        if (v & VFLAG) != 0 || self.blk_of[v as usize] != cx.j || depth == 0 {
            return int_bits(b, v);
        }
        return self.decide_inst(pk, b, cx, v, depth);
    }

    @noinline
    const fn decide_trunc_const(self: &Self, b: &Body, j: u32, e: u32, v: Value, ptr: u32) Option<u64> {
        let t = b.insts[v as usize];
        let a = self.along(b, j, e, t.a, ptr);
        if (a & (VPARAM | VFLAG)) != 0 || a == VNONE {
            return None;
        }
        let bits = type_bits(t.ty, ptr);
        let mask = mask_of(bits);
        let ai = b.insts[a as usize];
        if ai.op == O_SHL {
            if let Some(sh) = int_bits(b, ai.b) {
                if sh >= bits as u64 {
                    return Some(0);
                }
            }
        }
        if ai.op == O_AND {
            if let Some(kv) = int_bits(b, ai.b) {
                if (kv & mask) == 0 {
                    return Some(0);
                }
            }
        }
        if ai.op == O_OR {
            if let Some(cv) = int_bits(b, ai.b) {
                if (ai.a & (VPARAM | VFLAG)) == 0 && ai.a != VNONE {
                    let lo = b.insts[ai.a as usize];
                    let low_zero = if lo.op == O_AND {
                        if let Some(kv) = int_bits(b, lo.b) {
                            (kv & mask) == 0
                        } else {
                            false
                        }
                    } else if lo.op == O_SHL {
                        if let Some(sh) = int_bits(b, lo.b) {
                            sh >= bits as u64
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    if low_zero {
                        return Some(cv & mask);
                    }
                }
            }
        }
        return None;
    }

    @noinline
    fn decide_icmp_unk_lhs(self: &Self, pk: &Package, b: &Body, cx: &DecideCtx, v: Value, depth: u32) Option<u64> {
        let t = b.insts[v as usize];
        let ptr = pk.ptr_bytes;
        let k = cx.k;
        let j = cx.j;
        let e = cx.e;
        let a0 = self.along(b, j, e, t.a, ptr);
        let rhs = self.along(b, j, e, t.b, ptr);
        if a0 != VNONE && a0 == rhs {
            return Some((t.aux == C_EQ || t.aux == C_SLE || t.aux == C_SGE || t.aux == C_ULE || t.aux == C_UGE) as u64);
        }
        let ri = self.implied_icmp(b, k, j, e, t, ptr, THREAD_DEPTH);
        if ri != 2 {
            return Some(ri);
        }
        if t.aux == C_EQ || t.aux == C_NE {
            let y = self.decide_step(pk, b, cx, t.b, depth - 1);
            let mut a = a0;
            if y.is_some() && a != VNONE {
                if y.unwrap() == 0 {
                    for _ in 0..4 {
                        if is_op(b, a, O_PTRTOINT) && type_bits(b.type_of(a), ptr) == ptr * 8 && b.type_of(
                            b.insts[a as usize].a,
                        ) == T_PTR {
                            a = b.insts[a as usize].a;
                            continue;
                        }
                        if is_op(b, a, O_PTRADD) && (b.insts[a as usize].aux & PTR_INBOUNDS) != 0 && (b.insts[a as usize].aux & PTR_NONNULL) == 0 {
                            a = b.insts[a as usize].a;
                            continue;
                        }
                        break;
                    }
                }
                let r = self.implied(pk, b, k, e, a, y.unwrap(), THREAD_DEPTH);
                if r.is_some() {
                    return Some((r.unwrap() == (t.aux == C_EQ)) as u64);
                }
                if y.unwrap() == 0 && (nonnull(b, a, ptr) || nonzero_int(b, a, ptr)) {
                    return Some((t.aux == C_NE) as u64);
                }
            }
        }
        return None;
    }

    @noinline
    fn decide_inst(self: &Self, pk: &Package, b: &Body, cx: &DecideCtx, v: Value, depth: u32) Option<u64> {
        if unlikely(self.trepl.len() != 0) {
            for x in 0..self.trepl.len() {
                if (self.trepl[x] >> 32) as u32 == v {
                    return self.decide_step(pk, b, cx, self.trepl[x] as u32, depth - 1);
                }
            }
        }
        let t = b.insts[v as usize];
        let ptr = pk.ptr_bytes;
        if is_vec(t.ty) || t.ty == T_I128 {
            return None;
        }
        if t.op == O_ICONST {
            return int_bits(b, v);
        }
        if t.op == O_SELECT {
            let c = self.decide_step(pk, b, cx, t.a, depth - 1);
            if c.is_none() {
                return c;
            }
            return self.decide_step(pk, b, cx, ast::pick(c.unwrap() != 0, t.b, t.c), depth - 1);
        }
        if (t.op == O_PTRTOINT || t.op == O_INTTOPTR) && type_bits(t.ty, ptr) == ptr * 8 && type_bits(
            b.type_of(t.a),
            ptr,
        ) == ptr * 8 {
            return self.decide_step(pk, b, cx, t.a, depth - 1);
        }
        if t.op != O_ICMP && t.op != O_ZEXT && t.op != O_SEXT && t.op != O_TRUNC && (t.op < O_ADD || t.op > O_XOR || t.op == O_MUL || t.op >= O_SDIV && t.op <= O_UREM) {
            return None;
        }
        if t.op == O_TRUNC && is_int(t.ty) {
            let tr = self.decide_trunc_const(b, cx.j, cx.e, v, ptr);
            if tr.is_some() {
                return tr;
            }
        }
        let x = self.decide_step(pk, b, cx, t.a, depth - 1);
        if x.is_none() {
            if t.op == O_ICMP {
                return self.decide_icmp_unk_lhs(pk, b, cx, v, depth);
            }
            return x;
        }
        let mut r: u64 = 0;
        if t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC {
            if !le::scalar_convert(t.op, t.aux, b.type_of(t.a), t.ty, ptr, x.unwrap(), &mut r) {
                return None;
            }
            return Some(r);
        }
        let y = self.decide_step(pk, b, cx, t.b, depth - 1);
        if y.is_none() {
            if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE || x.unwrap() == 0 && (t.aux == C_ULT || t.aux == C_UGE)) {
                let a = self.along(b, cx.j, cx.e, t.b, ptr);
                if a != VNONE {
                    let r = self.implied(pk, b, cx.k, cx.e, a, x.unwrap(), THREAD_DEPTH);
                    if r.is_some() {
                        if t.aux == C_EQ || t.aux == C_NE {
                            return Some((r.unwrap() == (t.aux == C_EQ)) as u64);
                        }
                        return Some((r.unwrap() == (t.aux == C_UGE)) as u64);
                    }
                    if x.unwrap() == 0 && (nonnull(b, a, ptr) || nonzero_int(b, a, ptr)) {
                        return Some((t.aux == C_NE || t.aux == C_ULT) as u64);
                    }
                }
            }
            return y;
        }
        if t.op == O_ICMP {
            return Some(le::icmp(t.aux, b.type_of(t.a), ptr, x.unwrap(), y.unwrap()) as u64);
        }
        if le::int_fold(t.op, t.ty, ptr, x.unwrap(), y.unwrap(), &mut r) != le::FOLD_OK {
            return None;
        }
        return Some(r);
    }

    const fn branch_param(self: &Self, b: &Body, j: u32) (u32, u8, bool) {
        let jb = b.blocks[j as usize];
        let jt = term(b, j);
        if jt.op != O_BR || self.hdr[j as usize] {
            return (NONE, T_NONE, false);
        }
        let mut pv = VNONE;
        let mut tty = T_NONE;
        let mut inv = false;
        let mut excl0 = NONE;
        let mut excl1 = NONE;
        if jb.len == 1 && (jt.a & VPARAM) != 0 {
            pv = jt.a;
        } else if jb.len == 2 && jt.a == jb.start {
            let x = b.insts[jb.start as usize];
            if x.op == O_TRUNC && (x.a & VPARAM) != 0 && self.ireader[jb.start as usize] == NONE {
                pv = x.a;
                tty = x.ty;
                excl0 = jb.start;
            } else if x.op == O_ICMP && (x.aux == C_EQ || x.aux == C_NE) && (x.a & VPARAM) != 0 && int_bits(b, x.b) == Some(
                0u64,
            ) && b.type_of(x.a) == T_I8 && self.ireader[jb.start as usize] == NONE {
                pv = x.a;
                inv = x.aux == C_EQ;
                excl0 = jb.start;
            }
        } else if jb.len == 3 && jt.a == jb.start + 1 {
            let x = b.insts[jb.start as usize];
            let c = b.insts[(jb.start + 1) as usize];
            if x.op == O_TRUNC && x.ty == T_I8 && (x.a & VPARAM) != 0 && c.op == O_ICMP && (c.aux == C_EQ || c.aux == C_NE) && c.a == jb.start && int_bits(
                b,
                c.b,
            ) == Some(0u64) && self.ireader[jb.start as usize] == NONE && self.ireader[(jb.start + 1) as usize] == NONE {
                pv = x.a;
                tty = x.ty;
                inv = c.aux == C_EQ;
                excl0 = jb.start;
                excl1 = jb.start + 1;
            }
        }
        if pv == VNONE {
            return (NONE, T_NONE, false);
        }
        if excl0 != NONE {
            for q in 0..b.edge_nargs(jt.b) {
                let a = b.edge_arg(jt.b, q);
                if a == excl0 || a == excl1 {
                    return (NONE, T_NONE, false);
                }
            }
            for q in 0..b.edge_nargs(jt.c) {
                let a = b.edge_arg(jt.c, q);
                if a == excl0 || a == excl1 {
                    return (NONE, T_NONE, false);
                }
            }
        }
        let p = pv & ~VPARAM;
        if p < jb.param_start || p >= jb.param_start + jb.param_len as u32 {
            return (NONE, T_NONE, false);
        }
        return (p - jb.param_start, tty, inv);
    }

    // Pushes up to 8 block parameters of join block `j` into its unique-predecessor branch targets
    // `b0`/`b1` when each parameter's single reader is dominated by one arm and the branch condition
    // itself is a block parameter not read outside `j`. Clears the pushed parameters from `j` so
    // jump threading can redirect incoming `O_JMP` edges directly past `j`.
    fn push_thread_params(self: &mut Self, b: &mut Body, j: u32) bool {
        let (bp, tty, _) = self.branch_param(b, j);
        if bp == NONE {
            return false;
        }
        let jb = b.blocks[j as usize];
        let jt = term(b, j);
        let b0 = b.edge_target(jt.b);
        let b1 = b.edge_target(jt.c);
        if b0 == j || b1 == j || b0 == b1 || self.hdr[b0 as usize] || self.hdr[b1 as usize] {
            return false;
        }
        if self.preader[(jb.param_start + bp) as usize] != NONE {
            return false;
        }
        let mut has_jmp = false;
        for px in self.pred_at[j as usize]..self.pred_at[j as usize + 1] {
            let pr = self.preds[px as usize];
            let pt = term(b, pr);
            if pr != j && pt.op == O_JMP && b.edge_target(pt.a) == j {
                if tty == T_NONE {
                    has_jmp = true;
                    break;
                }
                let a = b.edge_arg(pt.a, bp);
                if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_ZEXT && b.type_of(
                    b.insts[a as usize].a,
                ) == tty {
                    has_jmp = true;
                    break;
                }
            }
        }
        if !has_jmp {
            return false;
        }
        let b0_only = self.pred_at[b0 as usize + 1] - self.pred_at[b0 as usize] == 1 && self.preds[self.pred_at[b0 as usize] as usize] == j && b.blocks[b0 as usize].param_len == 0;
        let b1_only = self.pred_at[b1 as usize + 1] - self.pred_at[b1 as usize] == 1 && self.preds[self.pred_at[b1 as usize] as usize] == j && b.blocks[b1 as usize].param_len == 0;
        let mut p0 = StaticVector::<u32, 8>::new();
        let mut p1 = StaticVector::<u32, 8>::new();
        for q in jb.param_start..jb.param_start + jb.param_len as u32 {
            let rd = self.preader[q as usize];
            if rd == NONE {
                continue;
            }
            if rd == MULTI {
                return false;
            }
            if b0_only && (rd == b0 || self.dominates(b0, rd)) && p0.len() < 8 {
                p0.push(q);
            } else if b1_only && (rd == b1 || self.dominates(b1, rd)) && p1.len() < 8 {
                p1.push(q);
            } else {
                return false;
            }
        }
        if p0.len() == 0 && p1.len() == 0 {
            return false;
        }
        let mut new_t = jt;
        let sides: [(u32, bool); 2] = [(b0, true), (b1, false)];
        for si in 0..2 {
            let dst = sides[si].0;
            let is_b = sides[si].1;
            let n = if is_b {
                p0.len()
            } else {
                p1.len()
            };
            if n == 0 {
                continue;
            }
            let ps = b.params.len() as u32;
            self.uses.truncate(0);
            for k in 0..n {
                let q = if is_b {
                    p0[k]
                } else {
                    p1[k]
                };
                b.params.push(b.params[q as usize]);
                self.pblock.push(dst);
                self.pcount.push(2);
                self.puser.push(NONE);
                self.preader.push(NONE);
                self.preader[q as usize] = NONE;
                self.uses.push(VPARAM | q);
            }
            b.blocks.index_mut(dst as usize).param_start = ps;
            b.blocks.index_mut(dst as usize).param_len = n as u16;
            let ne = b.edge(dst, &self.uses);
            if is_b {
                new_t.b = ne;
            } else {
                new_t.c = ne;
            }
            for k in 0..b.blocks.len() {
                if self.rpo[k] == NONE || k as u32 != dst && !self.dominates(dst, k as u32) {
                    continue;
                }
                let bk = b.blocks[k];
                let mut used_k: u8 = 0;
                for ix in bk.start..bk.start + bk.len {
                    let mut u = b.insts[ix as usize];
                    let fm = op_form(u.op);
                    let mut ch = false;
                    if lv::operand_a(fm) && (u.a & VPARAM) != 0 {
                        let q = u.a & ~VPARAM;
                        for r in 0..n {
                            let pq = if is_b {
                                p0[r]
                            } else {
                                p1[r]
                            };
                            if q == pq {
                                u.a = VPARAM | ps + r as u32;
                                used_k |= 1u8 << r as u8;
                                ch = true;
                                break;
                            }
                        }
                    }
                    if lv::operand_b(fm) && (u.b & VPARAM) != 0 {
                        let q = u.b & ~VPARAM;
                        for r in 0..n {
                            let pq = if is_b {
                                p0[r]
                            } else {
                                p1[r]
                            };
                            if q == pq {
                                u.b = VPARAM | ps + r as u32;
                                used_k |= 1u8 << r as u8;
                                ch = true;
                                break;
                            }
                        }
                    }
                    if lv::operand_c(fm) && (u.c & VPARAM) != 0 {
                        let q = u.c & ~VPARAM;
                        for r in 0..n {
                            let pq = if is_b {
                                p0[r]
                            } else {
                                p1[r]
                            };
                            if q == pq {
                                u.c = VPARAM | ps + r as u32;
                                used_k |= 1u8 << r as u8;
                                ch = true;
                                break;
                            }
                        }
                    }
                    if fm == F_CALL || fm == F_CALLIND {
                        for m in 0..u.aux as u32 {
                            let v = b.pool[(u.c + m) as usize];
                            if (v & VPARAM) != 0 {
                                let q = v & ~VPARAM;
                                for r in 0..n {
                                    let pq = if is_b {
                                        p0[r]
                                    } else {
                                        p1[r]
                                    };
                                    if q == pq {
                                        b.pool[(u.c + m) as usize] = VPARAM | ps + r as u32;
                                        used_k |= 1u8 << r as u8;
                                        ch = true;
                                        break;
                                    }
                                }
                            }
                        }
                    } else if fm == F_VOP || fm == F_ASM {
                        for m in 0..u.b {
                            let v = b.pool[(u.a + m) as usize];
                            if (v & VPARAM) != 0 {
                                let q = v & ~VPARAM;
                                for r in 0..n {
                                    let pq = if is_b {
                                        p0[r]
                                    } else {
                                        p1[r]
                                    };
                                    if q == pq {
                                        b.pool[(u.a + m) as usize] = VPARAM | ps + r as u32;
                                        used_k |= 1u8 << r as u8;
                                        ch = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if u.op == O_JMP || u.op == O_BR || u.op == O_SWITCH {
                        b.succ_edges(u, &mut self.edges);
                        for ei in 0..self.edges.len() {
                            let e = self.edges[ei];
                            let na = b.edge_nargs(e);
                            let mut ech = false;
                            for m in 0..na {
                                let v = b.edge_arg(e, m);
                                if (v & VPARAM) != 0 {
                                    let q = v & ~VPARAM;
                                    for r in 0..n {
                                        let pq = if is_b {
                                            p0[r]
                                        } else {
                                            p1[r]
                                        };
                                        if q == pq {
                                            ech = true;
                                            break;
                                        }
                                    }
                                    if ech {
                                        break;
                                    }
                                }
                            }
                            if ech {
                                self.uses.truncate(0);
                                for m in 0..na {
                                    let mut v = b.edge_arg(e, m);
                                    if (v & VPARAM) != 0 {
                                        let q = v & ~VPARAM;
                                        for r in 0..n {
                                            let pq = if is_b {
                                                p0[r]
                                            } else {
                                                p1[r]
                                            };
                                            if q == pq {
                                                v = VPARAM | ps + r as u32;
                                                used_k |= 1u8 << r as u8;
                                                break;
                                            }
                                        }
                                    }
                                    self.uses.push(v);
                                }
                                let ne = b.edge(b.edge_target(e), &self.uses);
                                if u.op == O_JMP {
                                    u.a = ne;
                                } else if u.op == O_BR {
                                    if ei == 0 {
                                        u.b = ne;
                                    } else {
                                        u.c = ne;
                                    }
                                } else {
                                    b.pool[(u.c + ei as u32) as usize] = ne;
                                }
                                ch = true;
                            }
                        }
                    }
                    if ch {
                        b.insts[ix as usize] = u;
                        self.tdirty.push(ix);
                    }
                }
                if used_k != 0 && k as u32 != dst {
                    for r in 0..n {
                        if (used_k >> r as u8 & 1) != 0 {
                            let idx = (ps + r as u32) as usize;
                            self.preader[idx] = self.reader(self.preader[idx], k as u32);
                        }
                    }
                }
            }
        }
        b.insts[(jb.start + jb.len - 1) as usize] = new_t;
        return true;
    }

    fn push_through_params(self: &mut Self, pk: &Package, b: &mut Body, j: u32) bool {
        let jb = b.blocks[j as usize];
        let jt = term(b, j);
        if j == 0 || self.hdr[j as usize] || jb.param_len == 0 || jb.len > THREAD_BLOCK_MAX || jt.op != O_BR && jt.op != O_SWITCH {
            return false;
        }
        if self.pred_at[j as usize + 1] - self.pred_at[j as usize] > 32 {
            return false;
        }
        let mut any_live = false;
        for q in jb.param_start..jb.param_start + jb.param_len as u32 {
            if self.preader[q as usize] != NONE {
                any_live = true;
                break;
            }
        }
        if !any_live {
            return false;
        }
        for i in jb.start..jb.start + jb.len - 1 {
            if !pure_op(b.insts[i as usize].op) {
                return false;
            }
        }
        let mut pe = PredEdges::new(self, j);
        while pe.next(self, b, j) {
            let pr = pe.pb;
            let ed = pe.ed;
            if pr == j || self.diamond_side(pk, b, pr, ed, j) {
                continue;
            }
            let pt = term(b, pr);
            let (cond, holds) = if pt.op == O_BR && pt.b != pt.c {
                if ed == pt.b {
                    (ast::pick(zero_one(b, pt.a, ZO_DEPTH), pt.a, VNONE), 1u64)
                } else {
                    (pt.a, 0u64)
                }
            } else {
                (VNONE, 0u64)
            };
            let c = self.decide(pk, b, pr, j, ed, jt.a, cond, holds, THREAD_DEPTH);
            if c.is_none() {
                continue;
            }
            let s = decided(b, jt, c.unwrap());
            let dst = b.edge_target(s);
            if dst == j || dst == 0 || self.hdr[dst as usize] || !self.dominates(j, dst) {
                continue;
            }
            let dst_b = b.blocks[dst as usize];
            if dst_b.param_len != 0 && dst_b.param_start + dst_b.param_len as u32 != b.params.len() as u32 {
                continue;
            }
            let mut insts_ok = true;
            for i in jb.start..jb.start + jb.len - 1 {
                if !self.apart(b, j, s, self.ireader[i as usize]) {
                    insts_ok = false;
                    break;
                }
            }
            if !insts_ok {
                continue;
            }
            let mut args_ok = true;
            for q in 0..b.edge_nargs(s) {
                let a = b.edge_arg(s, q);
                if (a & VPARAM) == 0 && a != VNONE && self.made_in(a & ~VFLAG, j) {
                    args_ok = false;
                    break;
                }
            }
            if !args_ok {
                continue;
            }
            let dp0 = self.pred_at[dst as usize];
            let dp1 = self.pred_at[dst as usize + 1];
            if dp1 - dp0 == 0 || dp1 - dp0 > 8 {
                continue;
            }
            let mut extra_rd = NONE;
            for px in dp0..dp1 {
                let p = self.preds[px as usize];
                if p != j {
                    extra_rd = self.reader(extra_rd, p);
                }
            }
            if !self.apart(b, j, s, extra_rd) {
                continue;
            }
            let other_side = if jt.op == O_BR && b.edge_target(jt.b) != b.edge_target(jt.c) && self.kid_at[j as usize + 1] - self.kid_at[j as usize] == 2 {
                let o = b.edge_target(other_edge(jt, s));
                if self.idom[dst as usize] == j && self.idom[o as usize] == j && self.pred_at[o as usize + 1] - self.pred_at[o as usize] == 1 && self.preds[self.pred_at[o as usize] as usize] == j {
                    o
                } else {
                    NONE
                }
            } else {
                NONE
            };
            let mut push_q = StaticVector::<u32, 8>::new();
            let mut rem_rd = StaticVector::<u32, 8>::new();
            let mut ok = true;
            for q in jb.param_start..jb.param_start + jb.param_len as u32 {
                let rd = self.preader[q as usize];
                if self.apart(b, j, s, rd) {
                    continue;
                }
                if rd == MULTI {
                    ok = false;
                    break;
                }
                let base_rem = if rd == dst || self.dominates(dst, rd) {
                    NONE
                } else if rd == j && other_side != NONE {
                    other_side
                } else {
                    MULTI
                };
                if base_rem == MULTI {
                    ok = false;
                    break;
                }
                let nr = if extra_rd == NONE {
                    base_rem
                } else if base_rem == NONE {
                    extra_rd
                } else {
                    self.reader(base_rem, extra_rd)
                };
                if !self.apart(b, j, s, nr) || push_q.len() >= 8 || dst_b.param_len as u32 + push_q.len() as u32 + 1 > lv::MAX_ARGS {
                    ok = false;
                    break;
                }
                push_q.push(q);
                rem_rd.push(nr);
            }
            if !ok || push_q.len() == 0 {
                continue;
            }
            self.push_params_to_block(b, dst, &push_q, &rem_rd);
            return true;
        }
        return false;
    }

    // Appends parameters `push_q` to `dst`, threads them onto every incoming edge to `dst`, and
    // rewrites all uses inside `dst`'s dominator subtree from the old parameter IDs to the new ones.
    // Updates `pblock`/`pcount`/`preader` incrementally so subsequent threading steps remain sound.
    fn push_params_to_block(
        self: &mut Self,
        b: &mut Body,
        dst: u32,
        push_q: &StaticVector<u32, 8>,
        rem_rd: &StaticVector<u32, 8>,
    ) {
        let n = push_q.len();
        let old_len = b.blocks[dst as usize].param_len as u32;
        let ps = b.params.len() as u32;
        for r in 0..n {
            let q = push_q[r];
            b.params.push(b.params[q as usize]);
            self.pblock.push(dst);
            self.pcount.push(2);
            self.puser.push(NONE);
            self.preader.push(NONE);
            self.preader[q as usize] = rem_rd[r];
        }
        if old_len == 0 {
            b.blocks.index_mut(dst as usize).param_start = ps;
        }
        b.blocks.index_mut(dst as usize).param_len = (old_len + n as u32) as u16;
        let dp0 = self.pred_at[dst as usize];
        let dp1 = self.pred_at[dst as usize + 1];
        for px in dp0..dp1 {
            let p = self.preds[px as usize];
            if px > dp0 && self.preds[px as usize - 1] == p {
                continue;
            }
            let pi = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
            let mut u = b.insts[pi as usize];
            b.succ_edges(u, &mut self.edges);
            let mut changed = false;
            for ei in 0..self.edges.len() {
                let e = self.edges[ei];
                if b.edge_target(e) != dst || b.edge_nargs(e) != old_len {
                    continue;
                }
                self.uses.truncate(0);
                for m in 0..old_len {
                    self.uses.push(b.edge_arg(e, m));
                }
                for r in 0..n {
                    self.uses.push(VPARAM | push_q[r]);
                }
                let ne = b.edge(dst, &self.uses);
                if u.op == O_JMP {
                    u.a = ne;
                } else if u.op == O_BR {
                    if ei == 0 {
                        u.b = ne;
                    } else {
                        u.c = ne;
                    }
                } else {
                    b.pool[(u.c + ei as u32) as usize] = ne;
                }
                changed = true;
            }
            if changed {
                b.insts[pi as usize] = u;
            }
        }
        self.stack.truncate(0);
        self.stack.push(dst);
        for _ in 0..b.blocks.len() {
            if self.stack.len() == 0 {
                break;
            }
            let k = self.stack.pop().unwrap() as u32;
            for ci in self.kid_at[k as usize]..self.kid_at[k as usize + 1] {
                self.stack.push(self.kids[ci as usize]);
            }
            let bk = b.blocks[k as usize];
            let mut used_k: u8 = 0;
            for ix in bk.start..bk.start + bk.len {
                let mut u = b.insts[ix as usize];
                let fm = op_form(u.op);
                let mut ch = false;
                if lv::operand_a(fm) && (u.a & VPARAM) != 0 {
                    let q = u.a & ~VPARAM;
                    for r in 0..n {
                        if q == push_q[r] {
                            u.a = VPARAM | ps + r as u32;
                            used_k |= 1u8 << r as u8;
                            ch = true;
                            break;
                        }
                    }
                }
                if lv::operand_b(fm) && (u.b & VPARAM) != 0 {
                    let q = u.b & ~VPARAM;
                    for r in 0..n {
                        if q == push_q[r] {
                            u.b = VPARAM | ps + r as u32;
                            used_k |= 1u8 << r as u8;
                            ch = true;
                            break;
                        }
                    }
                }
                if lv::operand_c(fm) && (u.c & VPARAM) != 0 {
                    let q = u.c & ~VPARAM;
                    for r in 0..n {
                        if q == push_q[r] {
                            u.c = VPARAM | ps + r as u32;
                            used_k |= 1u8 << r as u8;
                            ch = true;
                            break;
                        }
                    }
                }
                if fm == F_CALL || fm == F_CALLIND {
                    for m in 0..u.aux as u32 {
                        let v = b.pool[(u.c + m) as usize];
                        if (v & VPARAM) != 0 {
                            let q = v & ~VPARAM;
                            for r in 0..n {
                                if q == push_q[r] {
                                    b.pool[(u.c + m) as usize] = VPARAM | ps + r as u32;
                                    used_k |= 1u8 << r as u8;
                                    ch = true;
                                    break;
                                }
                            }
                        }
                    }
                } else if fm == F_VOP || fm == F_ASM {
                    for m in 0..u.b {
                        let v = b.pool[(u.a + m) as usize];
                        if (v & VPARAM) != 0 {
                            let q = v & ~VPARAM;
                            for r in 0..n {
                                if q == push_q[r] {
                                    b.pool[(u.a + m) as usize] = VPARAM | ps + r as u32;
                                    used_k |= 1u8 << r as u8;
                                    ch = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                if u.op == O_JMP || u.op == O_BR || u.op == O_SWITCH {
                    b.succ_edges(u, &mut self.edges);
                    for ei in 0..self.edges.len() {
                        let e = self.edges[ei];
                        let na = b.edge_nargs(e);
                        let mut ech = false;
                        for m in 0..na {
                            let v = b.edge_arg(e, m);
                            if (v & VPARAM) != 0 {
                                let q = v & ~VPARAM;
                                for r in 0..n {
                                    if q == push_q[r] {
                                        ech = true;
                                        break;
                                    }
                                }
                                if ech {
                                    break;
                                }
                            }
                        }
                        if ech {
                            self.uses.truncate(0);
                            for m in 0..na {
                                let mut v = b.edge_arg(e, m);
                                if (v & VPARAM) != 0 {
                                    let q = v & ~VPARAM;
                                    for r in 0..n {
                                        if q == push_q[r] {
                                            v = VPARAM | ps + r as u32;
                                            used_k |= 1u8 << r as u8;
                                            break;
                                        }
                                    }
                                }
                                self.uses.push(v);
                            }
                            let ne = b.edge(b.edge_target(e), &self.uses);
                            if u.op == O_JMP {
                                u.a = ne;
                            } else if u.op == O_BR {
                                if ei == 0 {
                                    u.b = ne;
                                } else {
                                    u.c = ne;
                                }
                            } else {
                                b.pool[(u.c + ei as u32) as usize] = ne;
                            }
                            ch = true;
                        }
                    }
                }
                if ch {
                    b.insts[ix as usize] = u;
                    self.tdirty.push(ix);
                }
            }
            if used_k != 0 && k != dst {
                for r in 0..n {
                    if (used_k >> r as u8 & 1) != 0 {
                        let idx = (ps + r as u32) as usize;
                        self.preader[idx] = self.reader(self.preader[idx], k);
                    }
                }
            }
        }
    }

    const fn threadable(self: &Self, b: &Body, k: u32, j: u32) (u32, u8, bool) {
        if j == k || j == 0 {
            return (NONE, T_NONE, false);
        }
        let (bp, tty, inv) = self.branch_param(b, j);
        if bp == NONE {
            return (NONE, T_NONE, false);
        }
        let jb = b.blocks[j as usize];
        let t = term(b, j);
        if self.hdr[b.edge_target(t.b) as usize] || self.hdr[b.edge_target(t.c) as usize] {
            return (NONE, T_NONE, false);
        }
        for q in jb.param_start..jb.param_start + jb.param_len as u32 {
            if self.preader[q as usize] != NONE {
                return (NONE, T_NONE, false);
            }
        }
        return (bp, tty, inv);
    }

    fn thread_edge(self: &mut Self, b: &mut Body, e: u32, j: u32, s: u32) u32 {
        let jb = b.blocks[j as usize];
        self.uses.truncate(0);
        for q in 0..b.edge_nargs(s) {
            let x = b.edge_arg(s, q);
            let p = x & ~VPARAM;
            self.uses.push(
                if (x & VPARAM) != 0 && p >= jb.param_start && p < jb.param_start + jb.param_len as u32 {
                    b.edge_arg(e, p - jb.param_start)
                } else {
                    x
                },
            );
        }
        return b.edge(b.edge_target(s), &self.uses);
    }
}

pub(module) const fn ret_through(b: &Body, e: u32) (bool, Value) {
    let jb = b.blocks[b.edge_target(e) as usize];
    let r = b.insts[jb.start as usize];
    if jb.len != 1 || r.op != O_RET {
        return (false, VNONE);
    }
    if r.a != VNONE && (r.a & VPARAM) != 0 {
        let p = r.a & ~VPARAM;
        if p >= jb.param_start && p < jb.param_start + jb.param_len {
            return (true, b.edge_arg(e, p - jb.param_start));
        }
    }
    return (true, r.a);
}

pub(module) const fn counter_step(b: &Body, v: Value, q: Value) u32 {
    if !is_op(b, v, O_ADD) && !is_op(b, v, O_SUB) || b.insts[v as usize].a != q {
        return 0;
    }
    let t = b.insts[v as usize];
    let c = int_bits(b, t.b);
    if c.is_none() {
        return 0;
    }
    let m = width_mask(t.ty, 8);
    let k = c.unwrap() & m;
    return if t.op == O_ADD && k == 1 || t.op == O_SUB && k == m {
        1
    } else if t.op == O_SUB && k == 1 || t.op == O_ADD && k == m {
        2
    } else {
        0
    };
}

pub(module) const fn ptr_step(b: &Body, v: Value, q: Value) u32 {
    if !is_op(b, v, O_PTRADD) || b.insts[v as usize].a != q {
        return 0;
    }
    let t = b.insts[v as usize];
    let mut s = (t.c as i32) as i64;
    if t.b != VNONE {
        let k = int_bits(b, t.b);
        if k.is_none() || k.unwrap() > 0xFFFF {
            return 0;
        }
        s += k.unwrap() as i64 * scale_of(t) as i64;
    }
    return if s > 0 && s <= PTR_SCALE as i64 {
        s as u32
    } else {
        0
    };
}

const fn set_of(uf: &mut Vector<u32>, q: u32) u32 {
    let mut x = q;
    while uf[x as usize] != x {
        let up = uf[uf[x as usize] as usize];
        uf[x as usize] = up;
        x = up;
    }
    return x;
}

const fn same_iconst(b: &Body, x: Value, y: Value) bool {
    if (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 || x == VNONE || y == VNONE {
        return false;
    }
    let (s, u) = (b.insts[x as usize], b.insts[y as usize]);
    return s.op == O_ICONST && u.op == O_ICONST && s.ty == u.ty && s.a == u.a && s.b == u.b;
}

pub(module) const fn outside(b: &Body, v: Value, k: u32) bool {
    if v == VNONE || (v & VFLAG) != 0 {
        return false;
    }
    let bk = b.blocks[k as usize];
    if (v & VPARAM) != 0 {
        let q = v & ~VPARAM;
        return q < bk.param_start || q >= bk.param_start + bk.param_len as u32;
    }
    return !in_block(b, v, k);
}

const fn cmp_const_rhs(b: &Body, t: Inst, a: Value) Option<u64> {
    if t.a == a {
        return int_bits(b, t.b);
    }
    if t.b == a {
        return int_bits(b, t.a);
    }
    return None;
}

fn cond_fact(b: &Body, v: Value, want: bool, a: Value, c: u64, m: u64, depth: u32) Option<bool> {
    if depth == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) {
        let k2 = cmp_const_rhs(b, t, a);
        if k2.is_none() {
            return None;
        }
        let same = (k2.unwrap() & m) == (c & m);
        if t.aux == C_EQ == want {
            return Some(same);
        }
        return if same {
            Some(false)
        } else {
            None
        };
    }
    if t.ty == T_I8 && (t.op == O_AND && want || t.op == O_OR && !want) {
        let r = cond_fact(b, t.a, want, a, c, m, depth - 1);
        return if r.is_some() {
            r
        } else {
            cond_fact(b, t.b, want, a, c, m, depth - 1)
        };
    }
    return None;
}

pub(module) fn eq_const(b: &Body, v: Value, want: bool, n: Value, depth: u32) Option<u64> {
    if depth == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICMP && t.aux == C_EQ == want && (t.aux == C_EQ || t.aux == C_NE) {
        return cmp_const_rhs(b, t, n);
    }
    if t.ty == T_I8 && (t.op == O_AND && want || t.op == O_OR && !want) {
        let r = eq_const(b, t.a, want, n, depth - 1);
        return if r.is_some() {
            r
        } else {
            eq_const(b, t.b, want, n, depth - 1)
        };
    }
    return None;
}
