// LIR loop if-conversion and CFG linearization for vectorization.
import lir::loops::core as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_emit as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::ir as *;
import lir::verify as lv;
import ast::ast as ast;

extend LoopOpt {
    // If-converts a multi-block loop body (diamond, single-nested branch, switch, early exit, or
    // bounded acyclic CFG via `linearize_dag`) into a single speculative/predicated body block so
    // `vplan_with` can vectorize it. Records conditional loads/stores for masked lowering and saves
    // original edges so `unlinearize` can roll back cleanly if vectorization is rejected.
    pub(module) fn linearize(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32) u32 {
        self.lkeep = false;
        self.lsplit = NONE;
        let th = term(b, h);
        if th.op != O_BR || u == h {
            let _ = self.no("its branches are not one test in its body", 0);
            return NONE;
        }
        let tu = term(b, u);
        let u_jmp = tu.op == O_JMP && b.edge_target(tu.a) == h;
        let u_ex = tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE && (b.edge_target(tu.b) == h && !self.inl[b.edge_target(
            tu.c,
        ) as usize] || b.edge_target(tu.c) == h && !self.inl[b.edge_target(tu.b) as usize]);
        if !u_jmp && !u_ex {
            let _ = self.no("its branches are not one test in its body", 0);
            return NONE;
        }
        let ein = ast::pick(self.inl[b.edge_target(th.b) as usize], th.b, th.c);
        let e = b.edge_target(ein);
        let te = term(b, e);
        if u_ex {
            if e != u && e != h && b.edge_nargs(ein) == 0 {
                return self.linearize_dag(b, h, p, u, ein, e);
            }
            let _ = self.no("its branches are not one test in its body", 0);
            return NONE;
        }
        let one = e == u && b.edge_nargs(ein) == 0 && self.lblocks.len() == 2;
        if e != u && e != h && b.edge_nargs(ein) == 0 && te.op == O_SWITCH {
            let sw = self.linearize_switch(b, h, p, u, ein, e, te);
            if sw != NONE {
                return sw;
            }
            self.lkeep = false;
            self.lsplit = NONE;
            return self.linearize_dag(b, h, p, u, ein, e);
        }
        if !one && (e == u || e == h || b.edge_nargs(ein) != 0 || te.op != O_BR) {
            if e != u && e != h && b.edge_nargs(ein) == 0 {
                return self.linearize_dag(b, h, p, u, ein, e);
            }
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        if !one && (!self.inl[b.edge_target(te.b) as usize] || !self.inl[b.edge_target(te.c) as usize]) {
            let ex0 = self.linearize_exit(b, h, u, ein, e, te);
            if ex0 != NONE {
                return ex0;
            }
            self.lkeep = false;
            self.lsplit = NONE;
            return self.linearize_dag(b, h, p, u, ein, e);
        }
        let (mut ex, mut ax) = if one {
            (NONE, NONE)
        } else {
            self.lin_side(b, te.b, e, u)
        };
        let (mut ey, mut ay) = if one {
            (NONE, NONE)
        } else {
            self.lin_side(b, te.c, e, u)
        };
        let mut nw = NONE;
        let mut nc = VNONE;
        let mut npol = false;
        let mut ntrue = false;
        if !one && ex == NONE != (ey == NONE) && b.blocks[u as usize].param_len == 0 {
            let s = ast::pick(ex == NONE, te.b, te.c);
            let (a, w, c, pol) = self.lin_nest(b, s, e, u);
            if a != NONE {
                ntrue = ex == NONE;
                if ntrue {
                    ex = s;
                    ax = a;
                } else {
                    ey = s;
                    ay = a;
                }
                nw = w;
                nc = c;
                npol = pol;
            }
        }
        if !one && (ex == NONE || ey == NONE || ax != NONE && ax == ay) {
            let dag = self.linearize_dag(b, h, p, u, ein, e);
            if dag != NONE {
                return dag;
            }
            let _ = self.no("its branch's sides do not meet again at once", 0);
            return NONE;
        }
        let nl = ast::pick(one, 2, 3 + (ax != NONE) as usize + (ay != NONE) as usize + (nw != NONE) as usize);
        if self.lblocks.len() != nl {
            let dag = self.linearize_dag(b, h, p, u, ein, e);
            if dag != NONE {
                return dag;
            }
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        let (order, kinds) = if nw != NONE && ntrue {
            ([e, ax, nw, ay, u], [0u8, 1, 4, 2, 3])
        } else if nw != NONE {
            ([e, ax, ay, nw, u], [0u8, 1, 2, 4, 3])
        } else if one {
            ([NONE, NONE, NONE, u, NONE], [0u8, 1, 2, 3, 3])
        } else {
            ([e, ax, ay, u, NONE], [0u8, 1, 2, 3, 3])
        };
        // Check speculation/masking legality of every instruction on conditional sides before mutating IR.
        for k in 0..5usize {
            let blk = order[k];
            if blk == NONE {
                continue;
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE) {
                    let _ = self.no("an instruction it does not widen", t.op);
                    return NONE;
                }
                let kind = kinds[k];
                let side = kind == 1 || kind == 2 || kind == 4;
                let store = t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0;
                if side && store && self.split_addr(b, t.a) != VNONE {
                    let _ = self.no("a conditional side stores through a select of two pointers", t.op);
                    return NONE;
                }
                if side && !store && !(t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && (self.every_iteration(
                    b,
                    e,
                    u,
                    t,
                ) || self.side_counted(b, h, p, t) || kind != 4 && self.lcl_masked(type_bytes(t.ty, 8))) || t.op != O_LOAD && (cf_pure(
                    b,
                    t,
                ) || (t.op == O_ADDO || t.op == O_SUBO) && !self.flag_used(b, blk, i))) {
                    let _ = self.no("a conditional side does what it may not do in every iteration", t.op);
                    return NONE;
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        self.lin_open(b, h, e, u, ein);
        let ub = b.blocks[u as usize];
        let mut tw_x: [u32; 8] = [NONE; 8];
        let mut tw_y: [u32; 8] = [NONE; 8];
        let mut ntwin: usize = 0;
        if ax != NONE && ay != NONE && nw == NONE {
            ntwin = match_twin_stores(b, ax, ay, &mut tw_x, &mut tw_y);
        }
        let start = b.insts.len() as u32;
        // Emit linearized instructions and select merges in topological side order.
        for k in 0..5usize {
            let blk = order[k];
            if blk == NONE {
                continue;
            }
            let kind = kinds[k];
            if kind == 3 && !one {
                let c = self.um(b, h, te.a);
                for q in 0..ub.param_len as u32 {
                    let x = self.um(b, h, b.edge_arg(ex, q));
                    let y = self.um(b, h, b.edge_arg(ey, q));
                    let mut v = x;
                    if x != y {
                        let ty = b.params[(ub.param_start + q) as usize];
                        let l = b.locs[(ub.start + ub.len - 1) as usize];
                        v = self.cond_step(b, h, start, c, x, y, ty, l);
                        if v == VNONE {
                            v = self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y }, l);
                            self.lorig.push(NONE);
                        }
                    }
                    self.pmap[(ub.param_start + q) as usize] = v;
                }
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t0 = b.insts[i as usize];
                if t0.op == O_ASSUME && (kind == 1 || kind == 2 || kind == 4) {
                    continue;
                }
                let sp = if t0.op == O_LOAD && (t0.a & (VPARAM | VFLAG)) == 0 && b.insts[t0.a as usize].op == O_PTRADD {
                    self.split_base(b, b.insts[t0.a as usize].a)
                } else {
                    VNONE
                };
                let skip = if t0.op == O_SELECT {
                    self.split_base(b, i)
                } else if t0.op == O_PTRADD {
                    self.split_base(b, t0.a)
                } else {
                    VNONE
                };
                if skip != VNONE && self.split_all(b, h, p, skip, false) {
                    continue;
                }
                if sp != VNONE && self.split_all(b, h, p, sp, false) {
                    let st = b.insts[sp as usize];
                    let c = self.um(b, h, st.a);
                    let mut lv2: [Value; 2] = [VNONE, VNONE];
                    for z in 0usize..2 {
                        let mut ad = b.insts[t0.a as usize];
                        ad.a = ast::pick(z == 0, st.b, st.c);
                        ad.b = self.um(b, h, ad.b);
                        let pa = b.push_at(ad, i);
                        self.lorig.push(NONE);
                        let mut ld = t0;
                        ld.a = pa;
                        lv2[z] = b.push_at(ld, i);
                        self.lorig.push(self.base_access(b, ad.a, i));
                    }
                    let v = b.push_at(Inst { op: O_SELECT, ty: t0.ty, aux: 0, a: c, b: lv2[0], c: lv2[1] }, i);
                    self.imap[i as usize] = v;
                    self.lorig.push(NONE);
                    if !self.side_counted(b, h, p, t0) {
                        for z in 0usize..2 {
                            self.lcl.push(lv2[z]);
                            self.lclc.push(c);
                            self.lclw.push(z == 0);
                        }
                        self.lkeep = true;
                    }
                    continue;
                }
                let mut skip_tw = false;
                for tw_k in 0..ntwin {
                    if i == tw_x[tw_k] {
                        skip_tw = true;
                        break;
                    }
                }
                if skip_tw {
                    continue;
                }
                let ss = if t0.op == O_STORE {
                    self.split_addr(b, t0.a)
                } else {
                    VNONE
                };
                if ss != VNONE && self.split_all(b, h, p, ss, false) {
                    let st = b.insts[ss as usize];
                    let c = self.um(b, h, st.a);
                    for z in 0usize..2 {
                        let mut ad = b.insts[t0.a as usize];
                        ad.a = ast::pick(z == 0, st.b, st.c);
                        ad.b = self.um(b, h, ad.b);
                        let pa = b.push_at(ad, i);
                        self.lorig.push(NONE);
                        let mut sv = t0;
                        sv.a = pa;
                        sv.b = self.um(b, h, t0.b);
                        let v = b.push_at(sv, i);
                        self.imap[i as usize] = v;
                        self.lorig.push(self.base_access(b, ad.a, i));
                        self.lcs.push(v);
                        self.lcc.push(c);
                        self.lcw.push(z == 0);
                        self.lcc2.push(VNONE);
                        self.lcw2.push(false);
                    }
                    continue;
                }
                let mut pair_x = NONE;
                for tw_k in 0..ntwin {
                    if i == tw_y[tw_k] {
                        pair_x = tw_x[tw_k];
                        break;
                    }
                }
                if pair_x != NONE {
                    let ty = b.type_of(t0.b);
                    let c = self.um(b, h, te.a);
                    let x = self.um(b, h, b.insts[pair_x as usize].b);
                    let y = self.um(b, h, t0.b);
                    let sel = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y }, i);
                    self.lorig.push(NONE);
                    let mut t = self.unrolled(b, t0, h);
                    t.b = sel;
                    self.imap[i as usize] = b.push_at(t, i);
                    self.lorig.push(i);
                    continue;
                }
                let t = self.unrolled(b, t0, h);
                let v = b.push_at(t, i);
                self.imap[i as usize] = v;
                self.lorig.push(i);
                if (kind == 1 || kind == 2 || kind == 4) && t.op == O_STORE {
                    self.lcs.push(v);
                    self.lcc.push(self.um(b, h, te.a));
                    self.lcw.push(kind == 1 || kind == 4 && ntrue);
                    self.lcc2.push(ast::pick(kind == 4, self.um(b, h, nc), VNONE));
                    self.lcw2.push(npol);
                } else if (kind == 1 || kind == 2) && t.op == O_LOAD && !self.every_iteration(b, e, u, t0) && !self.side_counted(
                    b,
                    h,
                    p,
                    t0,
                ) {
                    self.lcl.push(v);
                    self.lclc.push(self.um(b, h, te.a));
                    self.lclw.push(kind == 1);
                    self.lkeep = true;
                }
            }
        }
        return self.lin_jump_back(b, h, u, start, e, ein);
    }

    fn linearize_exit(self: &mut Self, b: &mut Body, h: u32, u: u32, ein: u32, e: u32, te: Inst) u32 {
        let out_b = !self.inl[b.edge_target(te.b) as usize];
        if out_b == !self.inl[b.edge_target(te.c) as usize] {
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        let (es, xs) = if out_b {
            (te.b, te.c)
        } else {
            (te.c, te.b)
        };
        let (ex, ax) = self.lin_side(b, xs, e, u);
        if ex == NONE || self.lblocks.len() != 3 + (ax != NONE) as usize {
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        let order: [u32; 3] = [e, ax, u];
        for k in 0..3usize {
            let blk = order[k];
            if blk == NONE {
                continue;
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                let st = k != 0 && f == F_STORE && (t.aux & MEM_VOLATILE) == 0;
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || st) {
                    let _ = self.no("an instruction it does not widen", t.op);
                    return NONE;
                }
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) != 0 {
                    let _ = self.no("a conditional side does what it may not do in every iteration", t.op);
                    return NONE;
                }
                if k != 0 && !(t.op == O_LOAD && self.every_iteration(b, e, e, t) || t.op != O_LOAD && !st && cf_pure(
                    b,
                    t,
                )) {
                    self.lkeep = true;
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        self.lin_open(b, h, e, u, ein);
        self.lsplit = b.blocks[e as usize].len - 1;
        let ub = b.blocks[u as usize];
        let start = b.insts.len() as u32;
        for k in 0..3usize {
            let blk = order[k];
            if blk == NONE {
                continue;
            }
            if k == 2 {
                for q in 0..ub.param_len as u32 {
                    self.pmap[(ub.param_start + q) as usize] = self.um(b, h, b.edge_arg(ex, q));
                }
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = self.unrolled(b, b.insts[i as usize], h);
                let v = b.push_at(t, i);
                self.imap[i as usize] = v;
                self.lorig.push(i);
            }
        }
        self.args.truncate(0);
        for q in 0..b.edge_nargs(es) {
            self.args.push(self.um(b, h, b.edge_arg(es, q)));
        }
        let leave = b.edge(b.edge_target(es), &self.args);
        self.args.truncate(0);
        let tu = term(b, u).a;
        for q in 0..b.edge_nargs(tu) {
            self.args.push(self.um(b, h, b.edge_arg(tu, q)));
        }
        let back = b.edge(h, &self.args);
        let c = self.um(b, h, te.a);
        let l = b.locs[(ub.start + ub.len - 1) as usize];
        let _ = if out_b {
            self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c, b: leave, c: back }, l)
        } else {
            self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c, b: back, c: leave }, l)
        };
        self.lorig.push(NONE);
        return self.lin_close(b, h, start, ub.flags, e, ein);
    }

    const fn dag_is_mask(b: &Body, start: u32, v: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v < start {
            return false;
        }
        let op = b.insts[v as usize].op;
        return op == O_ICMP || op == O_FCMP || op == O_AND || op == O_OR || op == O_XOR;
    }

    fn dag_phi_select(self: &mut Self, b: &mut Body, start: u32, c: Value, x: Value, y: Value, ty: u8, l: u32) Value {
        if x == y {
            return x;
        }
        if ty == T_I8 && Self::dag_is_mask(b, start, c) {
            let x0 = is_const(b, x) && (raw_const(b, x) & 0xFF) == 0;
            let x1 = is_const(b, x) && (raw_const(b, x) & 0xFF) == 1;
            let y0 = is_const(b, y) && (raw_const(b, y) & 0xFF) == 0;
            let y1 = is_const(b, y) && (raw_const(b, y) & 0xFF) == 1;
            if x1 && y0 {
                return c;
            }
            if x0 && y1 {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                return nc;
            }
            let xm = Self::dag_is_mask(b, start, x);
            let ym = Self::dag_is_mask(b, start, y);
            if y0 && xm {
                let r = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: c, b: x, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if x1 && ym {
                let r = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: c, b: y, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if x0 && ym {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                let r = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: nc, b: y, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if y1 && xm {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                let r = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: nc, b: x, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if xm && ym {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                let a1 = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: c, b: x, c: 0 }, l);
                self.lorig.push(NONE);
                let a2 = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: nc, b: y, c: 0 }, l);
                self.lorig.push(NONE);
                let r = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: a1, b: a2, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
        }
        let v = self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y }, l);
        self.lorig.push(NONE);
        return v;
    }

    // General DAG if-converter for acyclic loop bodies up to `DAG_MAX` blocks and `DAG_EDGES` edges.
    // Topologically sorts body blocks, propagates per-edge/per-block path predicates, coalesces
    // identical stores across sibling paths, lowers block parameters to `O_SELECT` chains, and tags
    // remaining conditional memory ops for masked vector emission.
    fn linearize_dag(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ein: u32, e: u32) u32 {
        let nb = self.lblocks.len() - 1;
        if nb < 2 || nb > DAG_MAX || e == u || e == h || b.edge_nargs(ein) != 0 {
            return NONE;
        }
        let mut blks: [u32; DAG_MAX] = [NONE; DAG_MAX];
        let mut e_idx: usize = DAG_MAX;
        let mut u_idx: usize = DAG_MAX;
        let mut bi: usize = 0;
        for k in 0..self.lblocks.len() {
            let blk = self.lblocks[k];
            if blk == h {
                continue;
            }
            if bi >= DAG_MAX {
                return NONE;
            }
            blks[bi] = blk;
            if blk == e {
                e_idx = bi;
            }
            if blk == u {
                u_idx = bi;
            }
            bi += 1;
        }
        if bi != nb || e_idx >= nb || u_idx >= nb {
            return NONE;
        }
        let tu = term(b, u);
        let u_ex = tu.op == O_BR;
        let mut u_back = NONE;
        let mut u_xedge = NONE;
        let mut u_xpol = false;
        if tu.op == O_JMP && b.edge_target(tu.a) == h {
            u_back = tu.a;
        } else if tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE {
            let tb = b.edge_target(tu.b);
            let tc = b.edge_target(tu.c);
            if tb == h && !self.inl[tc as usize] {
                u_back = tu.b;
                u_xedge = tu.c;
                u_xpol = false;
            } else if tc == h && !self.inl[tb as usize] {
                u_back = tu.c;
                u_xedge = tu.b;
                u_xpol = true;
            } else {
                return NONE;
            }
        } else {
            return NONE;
        }
        let mut indeg: [u32; DAG_MAX] = [0; DAG_MAX];
        let mut succ_bits: [u32; DAG_MAX] = [0; DAG_MAX];
        let mut direct_exit: [bool; DAG_MAX] = [false; DAG_MAX];
        let mut first_exit_tgt = NONE;
        let mut total_edges: usize = 0;
        if u_ex {
            direct_exit[u_idx] = true;
            first_exit_tgt = b.edge_target(u_xedge);
            total_edges += 1;
        }
        for k in 0..nb {
            if k == u_idx {
                continue;
            }
            let tk = term(b, blks[k]);
            let mut n_out: usize = 0;
            let mut outs: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
            if tk.op == O_JMP {
                outs[0] = tk.a;
                n_out = 1;
            } else if tk.op == O_BR {
                if tk.a == VNONE || (tk.a & VFLAG) != 0 {
                    return NONE;
                }
                outs[0] = tk.b;
                outs[1] = tk.c;
                n_out = 2;
            } else if tk.op == O_SWITCH {
                let ns = tk.aux as usize + 1;
                if ns > SWITCH_SIDES || tk.a == VNONE || (tk.a & VFLAG) != 0 {
                    return NONE;
                }
                let st = b.type_of(tk.a);
                if !is_int(st) || st == T_I128 {
                    return NONE;
                }
                for j in 0..ns {
                    outs[j] = b.switch_edge(tk, j as u32);
                }
                n_out = ns;
            } else {
                return NONE;
            }
            total_edges += n_out;
            if total_edges > DAG_EDGES {
                return NONE;
            }
            for j in 0..n_out {
                let tgt = b.edge_target(outs[j]);
                if tgt == h {
                    return NONE;
                }
                if !self.inl[tgt as usize] {
                    direct_exit[k] = true;
                    if first_exit_tgt == NONE {
                        first_exit_tgt = tgt;
                    }
                    continue;
                }
                let mut di: usize = DAG_MAX;
                for m in 0..nb {
                    if blks[m] == tgt {
                        di = m;
                    }
                }
                if di >= nb || di == k || di == e_idx {
                    return NONE;
                }
                if (succ_bits[k] & 1u32 << di as u32) == 0 {
                    succ_bits[k] |= 1u32 << di as u32;
                    indeg[di] += 1;
                }
            }
        }
        if indeg[e_idx] != 0 {
            return NONE;
        }
        // Compute topological order over internal DAG blocks (`e_idx` first, `u_idx` last) and exit reachability.
        let mut topo: [usize; DAG_MAX] = [0; DAG_MAX];
        let mut placed: [bool; DAG_MAX] = [false; DAG_MAX];
        let mut rem = indeg;
        let mut tlen: usize = 0;
        for _ in 0..DAG_MAX {
            if tlen == nb {
                break;
            }
            let mut pick: usize = DAG_MAX;
            for k in 0..nb {
                if !placed[k] && rem[k] == 0 {
                    pick = k;
                    break;
                }
            }
            if pick >= nb {
                return NONE;
            }
            placed[pick] = true;
            topo[tlen] = pick;
            tlen += 1;
            for d in 0..nb {
                if (succ_bits[pick] & 1u32 << d as u32) != 0 {
                    rem[d] -= 1;
                }
            }
        }
        if tlen != nb || topo[0] != e_idx || topo[nb - 1] != u_idx {
            return NONE;
        }
        let mut can_exit: [bool; DAG_MAX] = direct_exit;
        let mut ri = nb;
        while ri > 0 {
            ri -= 1;
            let k = topo[ri];
            if !can_exit[k] {
                for d in 0..nb {
                    if (succ_bits[k] & 1u32 << d as u32) != 0 && can_exit[d] {
                        can_exit[k] = true;
                    }
                }
            }
        }
        let has_exit = can_exit[e_idx];
        let mut uncond: [bool; DAG_MAX] = [false; DAG_MAX];
        for k in 0..nb {
            if k == e_idx || k == u_idx {
                uncond[k] = true;
                continue;
            }
            let mut reach: u32 = 1u32 << e_idx as u32;
            for ti in 0..nb {
                let s = topo[ti];
                if s != k && (reach & 1u32 << s as u32) != 0 {
                    reach |= succ_bits[s] & ~(1u32 << k as u32);
                }
            }
            uncond[k] = (reach & 1u32 << u_idx as u32) == 0;
        }
        let ev_u = ast::pick(has_exit, e, u);
        for k in 0..nb {
            let blk = blks[k];
            let bk = b.blocks[blk as usize];
            let is_side = !uncond[k];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE) {
                    return NONE;
                }
                if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) != 0 {
                    return NONE;
                }
                if can_exit[k] && t.op == O_STORE {
                    return NONE;
                }
                if is_side {
                    if t.op == O_STORE {
                        if self.split_addr(b, t.a) != VNONE {
                            return NONE;
                        }
                    } else if t.op == O_LOAD {
                        if !(self.every_iteration(b, e, ev_u, t) || self.side_counted(b, h, p, t)) {
                            if has_exit || self.split_addr(b, t.a) != VNONE {
                                return NONE;
                            }
                        }
                    } else if !(cf_pure(b, t) || (t.op == O_ADDO || t.op == O_SUBO) && !self.flag_used(b, blk, i)) {
                        return NONE;
                    }
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        let mut coal_st: [u32; DAG_MAX] = [NONE; DAG_MAX];
        let mut coal_ok = !has_exit;
        let mut coal_ref = NONE;
        let mut coal_n: usize = 0;
        if coal_ok {
            for k in 0..nb {
                if k == u_idx || (succ_bits[k] & 1u32 << u_idx as u32) == 0 {
                    continue;
                }
                let tk = term(b, blks[k]);
                let st = last_store(b, blks[k]);
                if uncond[k] || tk.op != O_JMP || st == NONE || (b.insts[st as usize].aux & MEM_VOLATILE) != 0 {
                    coal_ok = false;
                    break;
                }
                if coal_ref == NONE {
                    coal_ref = st;
                } else {
                    let s0 = b.insts[coal_ref as usize];
                    let s1 = b.insts[st as usize];
                    if !same_address(b, s0.a, s1.a) || s0.c != s1.c || b.type_of(s0.b) != b.type_of(s1.b) {
                        coal_ok = false;
                        break;
                    }
                }
                coal_st[k] = st;
                coal_n += 1;
            }
            if coal_n < 2 {
                coal_ok = false;
            }
        }
        let mut emit_ord: [usize; DAG_MAX] = [0; DAG_MAX];
        let mut n_pre: usize = 0;
        if has_exit {
            for ti in 0..nb {
                if can_exit[topo[ti]] {
                    emit_ord[n_pre] = topo[ti];
                    n_pre += 1;
                }
            }
        }
        let mut n_ord = n_pre;
        for ti in 0..nb {
            if !has_exit || !can_exit[topo[ti]] {
                emit_ord[n_ord] = topo[ti];
                n_ord += 1;
            }
        }
        self.lin_open(b, h, e, u, ein);
        let start = b.insts.len() as u32;
        let mut bmask: [Value; DAG_MAX] = [VNONE; DAG_MAX];
        let mut ed_src: [usize; DAG_EDGES] = [0; DAG_EDGES];
        let mut ed_dst: [usize; DAG_EDGES] = [DAG_MAX; DAG_EDGES];
        let mut ed_edge: [u32; DAG_EDGES] = [NONE; DAG_EDGES];
        let mut ed_mask: [Value; DAG_EDGES] = [VNONE; DAG_EDGES];
        let mut n_ed: usize = 0;
        let mut exit_mask = VNONE;
        for oi in 0..n_ord {
            if has_exit && oi == n_pre && n_pre != n_ord {
                let l_ex = b.locs[(b.blocks[e as usize].start + b.blocks[e as usize].len - 1) as usize];
                for ej in 0..n_ed {
                    if ed_dst[ej] == DAG_MAX {
                        let em = ed_mask[ej];
                        if exit_mask == VNONE {
                            exit_mask = em;
                        } else if em != VNONE {
                            exit_mask = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: exit_mask, b: em, c: 0 }, l_ex);
                            self.lorig.push(NONE);
                        }
                    }
                }
                self.lsplit = b.insts.len() as u32 - start;
                self.lkeep = true;
            }
            // Synthesize block entry predicate, lower merge phis via `O_SELECT`, and emit predicated body ops.
            let k = emit_ord[oi];
            let blk = blks[k];
            let bk = b.blocks[blk as usize];
            let l_blk = b.locs[(bk.start + bk.len - 1) as usize];
            if k != e_idx {
                let mut inc: [usize; DAG_EDGES] = [0; DAG_EDGES];
                let mut n_inc: usize = 0;
                for ej in 0..n_ed {
                    if ed_dst[ej] == k {
                        inc[n_inc] = ej;
                        n_inc += 1;
                    }
                }
                if uncond[k] {
                    bmask[k] = VNONE;
                } else {
                    let mut bm = VNONE;
                    for j in 0..n_inc {
                        let em = ed_mask[inc[j]];
                        if em == VNONE {
                            bm = VNONE;
                            break;
                        }
                        if bm == VNONE {
                            bm = em;
                        } else {
                            bm = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: bm, b: em, c: 0 }, l_blk);
                            self.lorig.push(NONE);
                        }
                    }
                    bmask[k] = bm;
                }
                for q in 0..bk.param_len as u32 {
                    let ty = b.params[(bk.param_start + q) as usize];
                    let mut acc = self.um(b, h, b.edge_arg(ed_edge[inc[n_inc - 1]], q));
                    let mut j = n_inc - 1;
                    while j > 0 {
                        j -= 1;
                        let vj = self.um(b, h, b.edge_arg(ed_edge[inc[j]], q));
                        let mj = ed_mask[inc[j]];
                        if vj != acc && mj != VNONE {
                            let mut v = VNONE;
                            if n_inc == 2 && k == u_idx {
                                v = self.cond_step(b, h, start, mj, vj, acc, ty, l_blk);
                            }
                            if v == VNONE {
                                v = self.dag_phi_select(b, start, mj, vj, acc, ty, l_blk);
                            }
                            acc = v;
                        }
                    }
                    self.pmap[(bk.param_start + q) as usize] = acc;
                }
                if k == u_idx && coal_ok {
                    let ref_t = b.insts[coal_ref as usize];
                    let vty = b.type_of(ref_t.b);
                    let mut sv = self.um(b, h, b.insts[coal_st[ed_src[inc[n_inc - 1]]] as usize].b);
                    let mut j = n_inc - 1;
                    while j > 0 {
                        j -= 1;
                        let vj = self.um(b, h, b.insts[coal_st[ed_src[inc[j]]] as usize].b);
                        let mj = ed_mask[inc[j]];
                        if vj != sv && mj != VNONE {
                            sv = self.dag_phi_select(b, start, mj, vj, sv, vty, l_blk);
                        }
                    }
                    let mut st_inst = self.unrolled(b, ref_t, h);
                    st_inst.b = sv;
                    let _ = b.push_at(st_inst, coal_ref);
                    self.lorig.push(coal_ref);
                }
            }
            for i in bk.start..bk.start + bk.len - 1 {
                if coal_ok && coal_st[k] == i {
                    continue;
                }
                let t0 = b.insts[i as usize];
                let t = self.unrolled(b, t0, h);
                let v = b.push_at(t, i);
                self.imap[i as usize] = v;
                self.lorig.push(i);
                if !uncond[k] && t.op == O_STORE {
                    self.lcs.push(v);
                    self.lcc.push(bmask[k]);
                    self.lcw.push(true);
                    self.lcc2.push(VNONE);
                    self.lcw2.push(false);
                } else if !uncond[k] && t.op == O_LOAD && !(self.every_iteration(b, e, ev_u, t0) || self.side_counted(
                    b,
                    h,
                    p,
                    t0,
                )) {
                    self.lcl.push(v);
                    self.lclc.push(bmask[k]);
                    self.lclw.push(true);
                    self.lkeep = true;
                }
            }
            if k == u_idx {
                if u_ex {
                    let cm = self.um(b, h, tu.a);
                    let em = if u_xpol {
                        cm
                    } else {
                        let one = self.vconst(b, T_I8, 1u64, l_blk);
                        self.lorig.push(NONE);
                        let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: cm, b: one, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                        nc
                    };
                    ed_src[n_ed] = k;
                    ed_dst[n_ed] = DAG_MAX;
                    ed_edge[n_ed] = u_xedge;
                    ed_mask[n_ed] = em;
                    n_ed += 1;
                }
                continue;
            }
            let tk = term(b, blk);
            if tk.op == O_JMP {
                let tgt = b.edge_target(tk.a);
                let mut di: usize = DAG_MAX;
                if self.inl[tgt as usize] {
                    for m in 0..nb {
                        if blks[m] == tgt {
                            di = m;
                        }
                    }
                }
                ed_src[n_ed] = k;
                ed_dst[n_ed] = di;
                ed_edge[n_ed] = tk.a;
                ed_mask[n_ed] = bmask[k];
                n_ed += 1;
            } else if tk.op == O_BR {
                let cm = self.um(b, h, tk.a);
                let et = if bmask[k] == VNONE {
                    cm
                } else {
                    let m = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: bmask[k], b: cm, c: 0 }, l_blk);
                    self.lorig.push(NONE);
                    m
                };
                let one = self.vconst(b, T_I8, 1u64, l_blk);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: cm, b: one, c: 0 }, l_blk);
                self.lorig.push(NONE);
                let ef = if bmask[k] == VNONE {
                    nc
                } else {
                    let m = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: bmask[k], b: nc, c: 0 }, l_blk);
                    self.lorig.push(NONE);
                    m
                };
                let pair_e: [u32; 2] = [tk.b, tk.c];
                let pair_m: [Value; 2] = [et, ef];
                for z in 0..2usize {
                    let tgt = b.edge_target(pair_e[z]);
                    let mut di: usize = DAG_MAX;
                    if self.inl[tgt as usize] {
                        for m in 0..nb {
                            if blks[m] == tgt {
                                di = m;
                            }
                        }
                    }
                    ed_src[n_ed] = k;
                    ed_dst[n_ed] = di;
                    ed_edge[n_ed] = pair_e[z];
                    ed_mask[n_ed] = pair_m[z];
                    n_ed += 1;
                }
            } else if tk.op == O_SWITCH {
                let vm = self.um(b, h, tk.a);
                let vt = b.type_of(tk.a);
                let ns = tk.aux as usize + 1;
                let mut any_c = VNONE;
                for z in 0..ns {
                    let ez = b.switch_edge(tk, z as u32);
                    let mut cz = VNONE;
                    if z + 1 < ns {
                        let kc = self.vi(b, iconst_of(vt, b.words[(tk.b + z as u32) as usize]), l_blk);
                        self.lorig.push(NONE);
                        cz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: vm, b: kc, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                        if any_c == VNONE {
                            any_c = cz;
                        } else {
                            any_c = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: any_c, b: cz, c: 0 }, l_blk);
                            self.lorig.push(NONE);
                        }
                    } else if any_c != VNONE {
                        let one = self.vconst(b, T_I8, 1u64, l_blk);
                        self.lorig.push(NONE);
                        cz = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: any_c, b: one, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                    }
                    let em = if cz == VNONE {
                        bmask[k]
                    } else if bmask[k] == VNONE {
                        cz
                    } else {
                        let m = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: bmask[k], b: cz, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                        m
                    };
                    let tgt = b.edge_target(ez);
                    let mut di: usize = DAG_MAX;
                    if self.inl[tgt as usize] {
                        for m in 0..nb {
                            if blks[m] == tgt {
                                di = m;
                            }
                        }
                    }
                    ed_src[n_ed] = k;
                    ed_dst[n_ed] = di;
                    ed_edge[n_ed] = ez;
                    ed_mask[n_ed] = em;
                    n_ed += 1;
                }
            }
        }
        if !has_exit {
            return self.lin_jump_back(b, h, u, start, e, ein);
        }
        let ub = b.blocks[u as usize];
        let l_u = b.locs[(ub.start + ub.len - 1) as usize];
        if n_pre == n_ord {
            for ej in 0..n_ed {
                if ed_dst[ej] == DAG_MAX {
                    let em = ed_mask[ej];
                    if exit_mask == VNONE {
                        exit_mask = em;
                    } else if em != VNONE {
                        exit_mask = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: exit_mask, b: em, c: 0 }, l_u);
                        self.lorig.push(NONE);
                    }
                }
            }
            self.lsplit = b.insts.len() as u32 - start;
            self.lkeep = true;
        }
        if exit_mask == VNONE || first_exit_tgt == NONE {
            self.unlinearize(b);
            return NONE;
        }
        let empty: []Value = [];
        let leave = b.edge(first_exit_tgt, empty);
        self.args.truncate(0);
        for q in 0..b.edge_nargs(u_back) {
            self.args.push(self.um(b, h, b.edge_arg(u_back, q)));
        }
        let back = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: exit_mask, b: leave, c: back }, l_u);
        self.lorig.push(NONE);
        return self.lin_close(b, h, start, ub.flags, e, ein);
    }

    fn lin_open(self: &mut Self, b: &Body, h: u32, e: u32, u: u32, ein: u32) {
        self.lsave = [b.insts.len() as u32, b.params.len() as u32, b.pool.len() as u32, b.blocks.len() as u32, e, u];
        self.lcs.truncate(0);
        self.lcc.truncate(0);
        self.lcw.truncate(0);
        self.lcc2.truncate(0);
        self.lcw2.truncate(0);
        self.lcl.truncate(0);
        self.lclc.truncate(0);
        self.lclw.truncate(0);
        self.ledge = ein;
        self.lold.truncate(0);
        for k in 0..self.lblocks.len() {
            self.lold.push(self.lblocks[k]);
        }
        let hb = b.blocks[h as usize];
        self.vmap.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.vmap.push(VPARAM | hb.param_start + q);
        }
        fill(&mut self.imap, b.insts.len(), NONE);
        fill(&mut self.pmap, b.params.len(), NONE);
        self.lorig.truncate(0);
    }

    fn lin_close(self: &mut Self, b: &mut Body, h: u32, start: u32, fl: u16, e: u32, ein: u32) u32 {
        let nb = b.blocks.len() as u32;
        self.vblock(b, nb, start, b.params.len() as u32, 0, fl, e);
        b.pool[ein as usize] = nb;
        for k in 0..self.lold.len() {
            self.inl[self.lold[k] as usize] = false;
        }
        self.inl[h as usize] = true;
        self.inl[nb as usize] = true;
        self.lblocks.truncate(0);
        self.lblocks.push(h);
        self.lblocks.push(nb);
        self.latch = nb;
        return nb;
    }

    fn linearize_switch(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ein: u32, e: u32, te: Inst) u32 {
        let n = te.aux as usize + 1;
        if n > SWITCH_SIDES || self.lblocks.len() != 3 + n {
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        let mut ex: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
        let mut ax: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
        let mut sx: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
        for k in 0..n {
            let (x, a) = self.lin_side(b, b.switch_edge(te, k as u32), e, u);
            let mut seen = false;
            for j in 0..k {
                seen = seen || ax[j] == a;
            }
            if x == NONE || a == NONE || seen {
                let _ = self.no("its branch's sides do not meet again at once", 0);
                return NONE;
            }
            let st = last_store(b, a);
            let s0 = ast::pick(k == 0, st, sx[0]);
            if st == NONE || (b.insts[st as usize].aux & MEM_VOLATILE) != 0 || !same_address(
                b,
                b.insts[s0 as usize].a,
                b.insts[st as usize].a,
            ) || b.insts[s0 as usize].c != b.insts[st as usize].c || b.type_of(b.insts[s0 as usize].b) != b.type_of(
                b.insts[st as usize].b,
            ) {
                let _ = self.no("a switch's cases do not store one place", O_SWITCH);
                return NONE;
            }
            ex[k] = x;
            ax[k] = a;
            sx[k] = st;
        }
        for k in 0..n + 2 {
            let blk = if k == 0 {
                e
            } else if k == n + 1 {
                u
            } else {
                ax[k - 1]
            };
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE) {
                    let _ = self.no("an instruction it does not widen", t.op);
                    return NONE;
                }
                if k == 0 || k == n + 1 || i == sx[k - 1] {
                    continue;
                }
                if !(t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && (self.every_iteration(b, e, u, t) || self.side_counted(
                    b,
                    h,
                    p,
                    t,
                )) || t.op != O_LOAD && t.op != O_STORE && cf_pure(b, t)) {
                    let _ = self.no("a conditional side does what it may not do in every iteration", t.op);
                    return NONE;
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        self.lin_open(b, h, e, u, ein);
        let ub = b.blocks[u as usize];
        let start = b.insts.len() as u32;
        let l = b.locs[(b.blocks[e as usize].start + b.blocks[e as usize].len - 1) as usize];
        for k in 0..n + 1 {
            let blk = if k == 0 {
                e
            } else {
                ax[k - 1]
            };
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if k != 0 && i == sx[k - 1] {
                    continue;
                }
                let t = self.unrolled(b, b.insts[i as usize], h);
                self.imap[i as usize] = b.push_at(t, i);
                self.lorig.push(i);
            }
        }
        let v = self.um(b, h, te.a);
        let vt = b.type_of(te.a);
        let mut eq: [Value; SWITCH_SIDES] = [VNONE; SWITCH_SIDES];
        for k in 0..n - 1 {
            let c = self.vi(b, iconst_of(vt, b.words[(te.b + k as u32) as usize]), l);
            self.lorig.push(NONE);
            eq[k] = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: v, b: c, c: 0 }, l);
            self.lorig.push(NONE);
        }
        for q in 0..ub.param_len as u32 + 1 {
            let ty = if q == 0 {
                b.type_of(b.insts[sx[0] as usize].b)
            } else {
                b.params[(ub.param_start + q - 1) as usize]
            };
            let mut x = VNONE;
            for z in 0..n {
                let k = n - 1 - z;
                let y = if q == 0 {
                    self.um(b, h, b.insts[sx[k] as usize].b)
                } else {
                    self.um(b, h, b.edge_arg(ex[k], q - 1))
                };
                x = if x == VNONE || x == y {
                    y
                } else {
                    let w = self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: eq[k], b: y, c: x }, l);
                    self.lorig.push(NONE);
                    w
                };
            }
            if q == 0 {
                let i = sx[0];
                let mut t = self.unrolled(b, b.insts[i as usize], h);
                t.b = x;
                self.imap[i as usize] = b.push_at(t, i);
                self.lorig.push(i);
            } else {
                self.pmap[(ub.param_start + q - 1) as usize] = x;
            }
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let t = self.unrolled(b, b.insts[i as usize], h);
            self.imap[i as usize] = b.push_at(t, i);
            self.lorig.push(i);
        }
        return self.lin_jump_back(b, h, u, start, e, ein);
    }

    fn lin_jump_back(self: &mut Self, b: &mut Body, h: u32, u: u32, start: u32, e: u32, ein: u32) u32 {
        let ub = b.blocks[u as usize];
        self.args.truncate(0);
        let tu = term(b, u).a;
        for q in 0..b.edge_nargs(tu) {
            self.args.push(self.um(b, h, b.edge_arg(tu, q)));
        }
        let back = b.edge(h, &self.args);
        let _ = self.vi(
            b,
            Inst { op: O_JMP, ty: T_NONE, aux: 0, a: back, b: 0, c: 0 },
            b.locs[(ub.start + ub.len - 1) as usize],
        );
        self.lorig.push(NONE);
        return self.lin_close(b, h, start, ub.flags, e, ein);
    }

    const fn lin_nest(self: &Self, b: &Body, s: u32, e: u32, u: u32) (u32, u32, Value, bool) {
        let a = b.edge_target(s);
        let none = (NONE, NONE, VNONE, false);
        if a == u || a == e || !self.inl[a as usize] || b.blocks[a as usize].param_len != 0 || b.edge_nargs(s) != 0 {
            return none;
        }
        let t = term(b, a);
        if t.op != O_BR {
            return none;
        }
        for z in 0..2u32 {
            let (we, se) = if z == 0 {
                (t.b, t.c)
            } else {
                (t.c, t.b)
            };
            let w = b.edge_target(we);
            if b.edge_target(se) != u || b.edge_nargs(se) != 0 || b.edge_nargs(we) != 0 || w == a || w == e || w == u || !self.inl[w as usize] || b.blocks[w as usize].param_len != 0 {
                continue;
            }
            let tw = term(b, w);
            if tw.op == O_JMP && b.edge_target(tw.a) == u && b.edge_nargs(tw.a) == 0 {
                return (a, w, t.a, z == 0);
            }
        }
        return none;
    }

    const fn lin_side(self: &Self, b: &Body, s: u32, e: u32, u: u32) (u32, u32) {
        let a = b.edge_target(s);
        if a == u {
            return (s, NONE);
        }
        let t = term(b, a);
        if a == e || !self.inl[a as usize] || b.blocks[a as usize].param_len != 0 || b.edge_nargs(s) != 0 || t.op != O_JMP || b.edge_target(
            t.a,
        ) != u {
            return (NONE, NONE);
        }
        return (t.a, a);
    }

    pub(module) const fn mask_not_const(self: &Self, b: &Body, u: u32, idx: u32) bool {
        let _ = self;
        let ub = b.blocks[u as usize];
        let mut used = false;
        for i in ub.start..ub.start + ub.len {
            let t = b.insts[i as usize];
            let f = op_form(t.op);
            let hit = lv::operand_a(f) && t.a == idx || lv::operand_b(f) && t.b == idx || lv::operand_c(f) && t.c == idx;
            if hit {
                if t.op != O_XOR || t.ty != T_I8 || i == ub.start + ub.len - 1 {
                    return false;
                }
                used = true;
            }
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    if b.pool[(t.c + q) as usize] == idx {
                        return false;
                    }
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    if b.pool[(t.a + q) as usize] == idx {
                        return false;
                    }
                }
            } else if f == F_JMP || f == F_BR || f == F_SWITCH {
                let mut edges: [u32; 2] = [NONE, NONE];
                let ne = if f == F_JMP {
                    edges[0] = t.a;
                    1usize
                } else if f == F_BR {
                    edges[0] = t.b;
                    edges[1] = t.c;
                    2usize
                } else {
                    0usize
                };
                for z in 0..ne {
                    let e = edges[z];
                    for q in 0..b.edge_nargs(e) {
                        if b.edge_arg(e, q) == idx {
                            return false;
                        }
                    }
                }
                if f == F_SWITCH {
                    for z in 0..t.aux as u32 + 1 {
                        let e = b.switch_edge(t, z);
                        for q in 0..b.edge_nargs(e) {
                            if b.edge_arg(e, q) == idx {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        return used;
    }

    pub(module) const fn flag_used(self: &Self, b: &Body, u: u32, idx: u32) bool {
        let fv = idx | VFLAG;
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len {
            let t = b.insts[i as usize];
            let f = op_form(t.op);
            if lv::operand_a(f) && t.a == fv || lv::operand_b(f) && t.b == fv || lv::operand_c(f) && t.c == fv {
                return true;
            }
            if f == F_JMP || f == F_BR || f == F_SWITCH {
                for j in 0..edge_count(t) {
                    let e = edge_of(b, t, j);
                    for q in 0..b.edge_nargs(e) {
                        if b.edge_arg(e, q) == fv {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    fn side_counted(self: &mut Self, b: &Body, h: u32, p: u32, t: Inst) bool {
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let c = b.insts[th.a as usize];
        let taken = self.inl[b.edge_target(th.b) as usize];
        if c.op != O_ICMP || taken == self.inl[b.edge_target(th.c) as usize] {
            return false;
        }
        let hb = b.blocks[h as usize];
        let pa = (c.a & VPARAM) != 0 && (c.a & ~VPARAM) >= hb.param_start && (c.a & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let ne = taken && c.aux == C_NE || !taken && c.aux == C_EQ;
        let (q, n, signed) = if ne {
            (ast::pick(pa, c.a, c.b), ast::pick(pa, c.b, c.a), false)
        } else if taken && (c.aux == C_ULT || c.aux == C_SLT) || !taken && (c.aux == C_UGE || c.aux == C_SGE) {
            (c.a, c.b, c.aux == C_SLT || c.aux == C_SGE)
        } else if taken && (c.aux == C_UGT || c.aux == C_SGT) || !taken && (c.aux == C_ULE || c.aux == C_SLE) {
            (c.b, c.a, c.aux == C_SGT || c.aux == C_SLE)
        } else {
            (VNONE, VNONE, false)
        };
        if q == VNONE || (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 || self.defined_in(
            n,
        ) {
            return false;
        }
        let qt = b.params[(q & ~VPARAM) as usize];
        let qbits = type_bits(qt, self.vptr);
        let init = b.edge_arg(term(b, p).a, (q & ~VPARAM) - hb.param_start);
        if signed && top_of(b, init, qbits, 4) > type_max(qbits, true) {
            return false;
        }
        if ne && (!is_const(b, init) || raw_const(b, init) != 0) {
            return false;
        }
        let a = b.insts[t.a as usize];
        if a.op != O_PTRADD {
            return false;
        }
        let idx_ok = a.b == q || (a.b & (VPARAM | VFLAG)) == 0 && a.b != VNONE && (b.insts[a.b as usize].op == O_ZEXT || signed && b.insts[a.b as usize].op == O_SEXT) && b.insts[a.b as usize].a == q;
        if !idx_ok {
            return false;
        }
        if (a.a & (VPARAM | VFLAG)) == 0 && a.a != VNONE && b.insts[a.a as usize].op == O_SLOTADDR {
            let slot_sz = b.slots[b.insts[a.a as usize].a as usize].size as i64;
            let off = (a.c as i32) as i64 + (t.c as i32) as i64;
            let sc = scale_of(a) as i64;
            let eb = type_bytes(t.ty, self.vptr) as i64;
            let n_top = top_of(b, n, qbits, 4);
            if off >= 0 && sc > 0 && n_top > 0 && n_top <= 0x100000 && (n_top as i64 - 1) * sc + off + eb <= slot_sz {
                return true;
            }
        }
        self.vn = n;
        self.vpre = p;
        if !self.defined_in(a.a) {
            return self.counted_slice(b, t, self.vptr);
        }
        let sel = self.split_base(b, a.a);
        if sel == VNONE {
            return false;
        }
        let st = b.insts[sel as usize];
        let mut ax = a;
        ax.a = st.b;
        let mut ay = a;
        ay.a = st.c;
        return self.counted_at(b, ax, t, self.vptr) && self.counted_at(b, ay, t, self.vptr);
    }

    const fn split_addr(self: &Self, b: &Body, a: Value) Value {
        if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].op != O_PTRADD {
            return VNONE;
        }
        return self.split_base(b, b.insts[a as usize].a);
    }

    pub(module) fn split_store(self: &mut Self, b: &Body, h: u32, p: u32, u: u32) bool {
        if self.lblocks.len() != 2 || u == h {
            return false;
        }
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len {
            let t = b.insts[i as usize];
            if t.op != O_STORE && t.op != O_LOAD {
                continue;
            }
            let v = self.split_addr(b, t.a);
            if v != VNONE && self.split_all(b, h, p, v, false) {
                return true;
            }
        }
        return false;
    }

    const fn split_base(self: &Self, b: &Body, v: Value) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) {
            return VNONE;
        }
        let s = b.insts[v as usize];
        return ast::pick(s.op == O_SELECT && s.ty == T_PTR && !self.defined_in(s.b) && !self.defined_in(s.c), v, VNONE);
    }

    fn split_all(self: &mut Self, b: &Body, h: u32, p: u32, v: Value, addr: bool) bool {
        for k in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[k] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                self.outside_uses(b, t);
                if !self.uses.contains(&v) {
                    continue;
                }
                let ok = if addr {
                    t.op == O_LOAD && t.a == v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0
                } else {
                    t.op == O_PTRADD && t.a == v && t.b != v && self.split_all(b, h, p, i, true)
                };
                if !ok {
                    return false;
                }
            }
        }
        return true;
    }

    const fn every_iteration(self: &Self, b: &Body, e: u32, u: u32, t: Inst) bool {
        let n = type_bytes(t.ty, 8);
        let blks: [u32; 2] = [e, u];
        for blk in blks {
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let s = b.insts[i as usize];
                let sz = if s.op == O_LOAD {
                    type_bytes(s.ty, 8)
                } else if s.op == O_STORE {
                    type_bytes(b.type_of(s.b), 8)
                } else {
                    0u32
                };
                let s_off = (s.c as i32) as i64;
                let t_off = (t.c as i32) as i64;
                if sz != 0 && s_off <= t_off && t_off + n as i64 <= s_off + sz as i64 && same_address(b, s.a, t.a) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn commit_linear(self: &mut Self, b: &mut Body, u: u32) {
        let ub = b.blocks[u as usize];
        b.insts[(ub.start + ub.len - 1) as usize] = Inst {
            op: O_UNREACHABLE,
            ty: T_NONE,
            aux: 0,
            a: VNONE,
            b: VNONE,
            c: VNONE,
        };
        let nb = self.lsave[3];
        for k in 0..nb {
            if self.lold.contains(&k) {
                continue;
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let mut t = b.insts[i as usize];
                let f = op_form(t.op);
                if lv::operand_a(f) {
                    t.a = self.lin_map(t.a);
                }
                if lv::operand_b(f) {
                    t.b = self.lin_map(t.b);
                }
                if lv::operand_c(f) {
                    t.c = self.lin_map(t.c);
                }
                b.insts[i as usize] = t;
                if f == F_CALL || f == F_CALLIND {
                    for q in 0..t.aux as u32 {
                        b.pool[(t.c + q) as usize] = self.lin_map(b.pool[(t.c + q) as usize]);
                    }
                } else if f == F_VOP || f == F_ASM {
                    for q in 0..t.b {
                        b.pool[(t.a + q) as usize] = self.lin_map(b.pool[(t.a + q) as usize]);
                    }
                } else if f == F_JMP || f == F_BR || f == F_SWITCH {
                    b.succ_edges(t, &mut self.edges);
                    for x in 0..self.edges.len() {
                        let e = self.edges[x];
                        for q in 0..b.edge_nargs(e) {
                            b.pool[(e + 2 + q) as usize] = self.lin_map(b.edge_arg(e, q));
                        }
                    }
                }
            }
        }
        self.lsave = [0, 0, 0, 0, 0, 0];
    }

    pub(module) const fn lin_map(self: &Self, v: Value) Value {
        if v == VNONE {
            return v;
        }
        if (v & VPARAM) != 0 {
            let x = v & ~VPARAM;
            return if x as usize < self.pmap.len() && self.pmap[x as usize] != NONE {
                self.pmap[x as usize]
            } else {
                v
            };
        }
        let x = v & ~VFLAG;
        if x as usize >= self.imap.len() || self.imap[x as usize] == NONE {
            return v;
        }
        return self.imap[x as usize] | v & VFLAG;
    }

    pub(module) fn unlinearize(self: &mut Self, b: &mut Body) {
        let nb = self.lsave[3];
        b.pool[self.ledge as usize] = self.lsave[4];
        self.latch = self.lsave[5];
        b.insts.truncate(self.lsave[0] as usize);
        b.locs.truncate(self.lsave[0] as usize);
        if b.inl.len() != 0 {
            b.inl.truncate(self.lsave[0] as usize);
        }
        b.params.truncate(self.lsave[1] as usize);
        b.pool.truncate(self.lsave[2] as usize);
        b.blocks.truncate(nb as usize);
        if b.counts.len() > nb as usize {
            b.counts.truncate(nb as usize);
        }
        self.owner.truncate(self.lsave[0] as usize);
        self.powner.truncate(self.lsave[1] as usize);
        self.inl.truncate(nb as usize);
        self.proxy.truncate(nb as usize);
        self.lblocks.truncate(0);
        for k in 0..self.lold.len() {
            self.inl[self.lold[k] as usize] = true;
            self.lblocks.push(self.lold[k]);
        }
        self.lorig.truncate(0);
        self.lcs.truncate(0);
        self.lcl.truncate(0);
        self.lkeep = false;
        self.lsplit = NONE;
        self.lsave = [0, 0, 0, 0, 0, 0];
    }
}

const fn last_store(b: &Body, k: u32) u32 {
    let bk = b.blocks[k as usize];
    let mut i = bk.start + bk.len - 1;
    while i > bk.start {
        i -= 1;
        let t = b.insts[i as usize];
        if t.op == O_STORE {
            return i;
        }
        if !cf_pure(b, t) {
            return NONE;
        }
    }
    return NONE;
}

const fn tail_stores(b: &Body, k: u32, out: &mut [u32; 8]) usize {
    let bk = b.blocks[k as usize];
    let mut n: usize = 0;
    let mut i = bk.start + bk.len - 1;
    while i > bk.start {
        i -= 1;
        let t = b.insts[i as usize];
        if t.op == O_STORE {
            if (t.aux & MEM_VOLATILE) != 0 || n >= 8 {
                return 0;
            }
            out[n] = i;
            n += 1;
        } else if !cf_pure(b, t) {
            break;
        }
    }
    return n;
}

const fn stores_disjoint(b: &Body, list: &[u32; 8], n: usize) bool {
    for p in 0..n {
        let tp = b.insts[list[p] as usize];
        let op = (tp.c as i32) as i64;
        let sp = type_bytes(b.type_of(tp.b), 8) as i64;
        for q in p + 1..n {
            let tq = b.insts[list[q] as usize];
            if !same_address(b, tp.a, tq.a) {
                return false;
            }
            let oq = (tq.c as i32) as i64;
            let sq = type_bytes(b.type_of(tq.b), 8) as i64;
            if op < oq + sq && oq < op + sp {
                return false;
            }
        }
    }
    return true;
}

const fn match_twin_stores(b: &Body, ax: u32, ay: u32, out_x: &mut [u32; 8], out_y: &mut [u32; 8]) usize {
    let mut sx: [u32; 8] = [NONE; 8];
    let mut sy: [u32; 8] = [NONE; 8];
    let nx = tail_stores(b, ax, &mut sx);
    let ny = tail_stores(b, ay, &mut sy);
    if nx > 1 && nx == ny && stores_disjoint(b, &sx, nx) && stores_disjoint(b, &sy, ny) {
        let mut used: [bool; 8] = [false; 8];
        let mut matched: usize = 0;
        for p in 0..nx {
            let tx = b.insts[sx[p] as usize];
            let mut hit = NONE;
            for q in 0..ny {
                if used[q] {
                    continue;
                }
                let ty = b.insts[sy[q] as usize];
                if same_address(b, tx.a, ty.a) && tx.c == ty.c && b.type_of(tx.b) == b.type_of(ty.b) {
                    hit = q as u32;
                    break;
                }
            }
            if hit == NONE {
                matched = 0;
                break;
            }
            used[hit as usize] = true;
            out_x[matched] = sx[p];
            out_y[matched] = sy[hit as usize];
            matched += 1;
        }
        if matched == nx {
            return matched;
        }
    }
    let lx = last_store(b, ax);
    let ly = last_store(b, ay);
    if lx != NONE && ly != NONE && same_address(b, b.insts[lx as usize].a, b.insts[ly as usize].a) && b.insts[lx as usize].c == b.insts[ly as usize].c && b.type_of(
        b.insts[lx as usize].b,
    ) == b.type_of(b.insts[ly as usize].b) && ((b.insts[lx as usize].aux | b.insts[ly as usize].aux) & MEM_VOLATILE) == 0 {
        out_x[0] = lx;
        out_y[0] = ly;
        return 1;
    }
    return 0;
}
