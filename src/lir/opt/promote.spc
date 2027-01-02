// LIR loop-invariant place promotion and chain reassociation.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::thread as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::verify as lv;
import lir::loops as lu;
import ast::ast as ast;

extend Opt {
    /// Promote loop-invariant exclusive-pointer and `static mut` places in innermost loops into SSA registers.
    ///
    /// Note: `static mut` store-back is guarded on value change so a loop that never writes does not introduce a data race.
    pub(package) fn promote_places(self: &mut Self, pk: &Package, b: &mut Body, allow_cold: bool) bool {
        if b.naked || self.cl_places == self.ep {
            return false;
        }
        if self.known_acyclic() {
            self.cl_places = self.ep;
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            self.cl_places = self.ep;
            return false;
        }
        if !self.placeable(pk, b, allow_cold) {
            if allow_cold {
                self.cl_places = self.ep;
            }
            return false;
        }
        self.tables(pk, b, K_MEM);
        self.fresh(b);
        let nb = b.blocks.len();
        fill(&mut self.touched, nb, false);
        let none: []u8 = [];
        let noargs: []Value = [];
        let mut any = false;
        let nloop = if allow_cold {
            self.order.len()
        } else {
            nb
        };
        for hi in 0..nloop {
            let h = if allow_cold {
                self.order[hi]
            } else {
                hi as u32
            };
            let mut places = StaticVector::<PromPlace, MAX_PROM_PLACES>::new();
            let mut has_cold = false;
            let pre = self.collect_places(pk, b, h, allow_cold, &mut places, &mut has_cold);
            if pre == NONE || places.len() == 0 {
                continue;
            }
            let np = places.len();
            let mut any_written = false;
            for p in 0..np {
                let st = b.insts[places[p].inst as usize];
                let ty = if st.op == O_LOAD {
                    st.ty
                } else {
                    b.type_of(st.b)
                };
                let al = type_align(ty, pk.ptr_bytes).trailing_zeros() as u16;
                let slot = b.slot(type_bytes(ty, pk.ptr_bytes), al as u8);
                places.index_mut(p).addr = st.a;
                places.index_mut(p).off = st.c;
                places.index_mut(p).aux = st.aux;
                places.index_mut(p).al = al;
                places.index_mut(p).ty = ty;
                places.index_mut(p).slot = slot;
                if places[p].written {
                    any_written = true;
                }
            }
            // Emit preheader staging slots, rewrite in-loop loads/stores to slots, and sink guarded write-backs on exits.
            let pi = b.blocks[pre as usize].start + b.blocks[pre as usize].len - 1;
            let mut pt = b.insts[pi as usize];
            let loc = b.locs[pi as usize];
            let pre_c = if b.counts.len() == b.blocks.len() {
                if pt.op == O_BR {
                    b.counts[pre as usize].min(b.counts[h as usize])
                } else {
                    b.counts[pre as usize]
                }
            } else {
                0u64
            };
            let mut into = NONE;
            if self.gcmp != NONE && pt.op == O_JMP && b.edge_target(pt.a) == h {
                into = self.guard_blocks(b, h, pt, loc, pi, pre_c);
            }
            let nk = b.add_block(none);
            if b.counts.len() + 1 == b.blocks.len() {
                b.counts.push(pre_c);
            }
            if into != NONE {
                b.pool[into as usize] = nk;
            }
            b.begin(nk);
            let n0_nk = b.insts.len();
            for p in 0..np {
                let pp = places[p];
                let sa = b.emit(Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: pp.slot, b: 0, c: 0 }, loc);
                let v = b.emit(Inst { op: O_LOAD, ty: pp.ty, aux: pp.aux, a: pp.addr, b: VNONE, c: pp.off }, loc);
                let _ = b.emit(Inst { op: O_STORE, ty: T_NONE, aux: pp.al, a: sa, b: v, c: 0 }, loc);
                places.index_mut(p).sa = sa;
                places.index_mut(p).init_v = v;
            }
            if pt.op == O_JMP {
                let _ = b.emit(pt, loc);
                if into == NONE {
                    b.insts[pi as usize] = jump(b.edge(nk, noargs));
                }
            } else {
                let e_in = ast::pick(b.edge_target(pt.b) == h, pt.b, pt.c);
                let _ = b.emit(jump(e_in), loc);
                let ne = b.edge(nk, noargs);
                if b.edge_target(pt.b) == h {
                    pt.b = ne;
                } else {
                    pt.c = ne;
                }
                b.insts[pi as usize] = pt;
            }
            if b.inl.len() != 0 {
                for _ in n0_nk..b.insts.len() {
                    b.inl.push(b.inl[pi as usize]);
                }
            }
            self.touched[pre as usize] = true;
            let r = self.lb_at[h as usize];
            for q in (r >> 32) as u32..r as u32 {
                let x = self.lbs[q as usize] as usize;
                self.touched[x] = true;
                let bk = b.blocks[x];
                let x_cold = has_cold && self.is_cold_sync(pk, b, h, x as u32);
                if !x_cold {
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        if t.op != O_LOAD && t.op != O_STORE {
                            continue;
                        }
                        for p in 0..np {
                            let pp = places[p];
                            if t.a == pp.addr && t.c == pp.off {
                                b.insts[i as usize] = Inst { op: t.op, ty: t.ty, aux: pp.al, a: pp.sa, b: t.b, c: 0 };
                                break;
                            }
                        }
                    }
                }
                let ti = bk.start + bk.len - 1;
                let mut t = b.insts[ti as usize];
                b.succ_edges(t, &mut self.edges);
                for eq in 0..self.edges.len() {
                    let e = self.edges[eq];
                    let to = b.edge_target(e);
                    let in_h = self.in_loop(h, to);
                    let to_cold = in_h && has_cold && self.is_cold_sync(pk, b, h, to);
                    let do_wb = (!in_h || to_cold) && !x_cold && any_written;
                    let do_rl = in_h && x_cold && !to_cold;
                    if !do_wb && !do_rl {
                        continue;
                    }
                    let ek = b.add_block(none);
                    let eflags = if !in_h {
                        b.blocks[to as usize].flags & BLOCK_RARE
                    } else {
                        BLOCK_RARE
                    };
                    b.blocks.index_mut(ek as usize).flags = eflags;
                    if b.counts.len() + 1 == b.blocks.len() {
                        let ec = if (eflags & BLOCK_RARE) != 0 {
                            0u64
                        } else {
                            b.counts[x].min(b.counts[to as usize])
                        };
                        b.counts.push(ec);
                    }
                    b.begin(ek);
                    let l = b.locs[ti as usize];
                    let n0 = b.insts.len();
                    if do_wb {
                        if np == 1 && places[0].stat {
                            let pp = places[0];
                            let w = b.emit(Inst { op: O_LOAD, ty: pp.ty, aux: pp.al, a: pp.sa, b: VNONE, c: 0 }, l);
                            let (bx, by) = if pp.ty == T_F32 || pp.ty == T_F64 {
                                let it = ast::pick(pp.ty == T_F32, T_I32, T_I64);
                                (
                                    b.emit(Inst { op: O_BITCAST, ty: it, aux: 0, a: w, b: VNONE, c: VNONE }, l),
                                    b.emit(Inst { op: O_BITCAST, ty: it, aux: 0, a: pp.init_v, b: VNONE, c: VNONE }, l)
                                )
                            } else {
                                (w, pp.init_v)
                            };
                            let ne = b.emit(Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: bx, b: by, c: VNONE }, l);
                            self.uargs.truncate(0);
                            for a in 0..b.edge_nargs(e) {
                                self.uargs.push(b.edge_arg(e, a));
                            }
                            let skip = b.edge(to, &self.uargs);
                            let sk = b.add_block(none);
                            b.blocks.index_mut(sk as usize).flags = b.blocks[ek as usize].flags;
                            if b.counts.len() + 1 == b.blocks.len() {
                                b.counts.push(b.counts[ek as usize]);
                            }
                            let into_sk = b.edge(sk, noargs);
                            let _ = b.emit(Inst { op: O_BR, ty: T_NONE, aux: 0, a: ne, b: into_sk, c: skip }, l);
                            b.begin(sk);
                            let _ = b.emit(
                                Inst { op: O_STORE, ty: T_NONE, aux: pp.aux, a: pp.addr, b: w, c: pp.off },
                                l,
                            );
                        } else {
                            for p in 0..np {
                                let pp = places[p];
                                if !pp.written {
                                    continue;
                                }
                                let w = b.emit(Inst { op: O_LOAD, ty: pp.ty, aux: pp.al, a: pp.sa, b: VNONE, c: 0 }, l);
                                let _ = b.emit(
                                    Inst { op: O_STORE, ty: T_NONE, aux: pp.aux, a: pp.addr, b: w, c: pp.off },
                                    l,
                                );
                            }
                        }
                    } else {
                        for p in 0..np {
                            let pp = places[p];
                            let rv = b.emit(
                                Inst { op: O_LOAD, ty: pp.ty, aux: pp.aux, a: pp.addr, b: VNONE, c: pp.off },
                                l,
                            );
                            let _ = b.emit(Inst { op: O_STORE, ty: T_NONE, aux: pp.al, a: pp.sa, b: rv, c: 0 }, l);
                        }
                    }
                    let _ = b.emit(jump(e), l);
                    if b.inl.len() != 0 {
                        for _ in n0..b.insts.len() {
                            b.inl.push(b.inl[ti as usize]);
                        }
                    }
                    let ne = b.edge(ek, noargs);
                    if t.op == O_JMP {
                        t.a = ne;
                    } else if t.op == O_SWITCH {
                        b.pool[(t.c + eq as u32) as usize] = ne;
                    } else if eq == 0 {
                        t.b = ne;
                    } else {
                        t.c = ne;
                    }
                }
                b.insts[ti as usize] = t;
            }
            any = true;
        }
        if any {
            self.forget();
        } else if allow_cold {
            self.cl_places = self.ep;
        }
        return any;
    }

    fn guard_blocks(self: &mut Self, b: &mut Body, h: u32, pt: Inst, loc: u32, pi: u32, pre_c: u64) u32 {
        let none: []u8 = [];
        let noargs: []Value = [];
        let have_counts = b.counts.len() == b.blocks.len();
        let mut args = Vector::<Value>::with_capacity(b.edge_nargs(pt.a) as usize);
        for k in 0..b.edge_nargs(pt.a) {
            args.push(b.edge_arg(pt.a, k));
        }
        let c = b.insts[self.gcmp as usize];
        let g = b.add_block(none);
        if have_counts {
            b.counts.push(pre_c);
        }
        b.insts[pi as usize] = jump(b.edge(g, noargs));
        b.begin(g);
        let n0 = b.insts.len();
        let ca = Opt::entry_of(b, h, args[0..args.len()], c.a);
        let cb = Opt::entry_of(b, h, args[0..args.len()], c.b);
        let cv = b.emit(Inst { op: O_ICMP, ty: c.ty, aux: c.aux, a: ca, b: cb, c: VNONE }, loc);
        self.uargs.truncate(0);
        for k in 0..b.edge_nargs(self.gout) {
            self.uargs.push(Opt::entry_of(b, h, args[0..args.len()], b.edge_arg(self.gout, k)));
        }
        let xe = b.edge(b.edge_target(self.gout), &self.uargs);
        let mut on = b.edge(h, noargs);
        let _ = b.emit(
            Inst {
                op: O_BR,
                ty: T_NONE,
                aux: 0,
                a: cv,
                b: ast::pick(self.gstay, on, xe),
                c: ast::pick(self.gstay, xe, on),
            },
            loc,
        );
        let mut q: usize = 0;
        while q < self.gchain.len() {
            let k = b.add_block(none);
            if have_counts {
                b.counts.push(pre_c);
            }
            b.pool[on as usize] = k;
            b.begin(k);
            on = b.edge(h, noargs);
            let side = b.edge(self.gchain[q + 1], noargs);
            let stay = (self.gchain[q + 2] & 1) != 0;
            let mut cq = self.gchain[q];
            if (self.gchain[q + 2] & 2) != 0 {
                let t = b.insts[cq as usize];
                let qa = self.entry_again(b, h, args[0..args.len()], t.a, loc);
                let qb = self.entry_again(b, h, args[0..args.len()], t.b, loc);
                cq = b.emit(Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: qa, b: qb, c: VNONE }, loc);
            }
            let _ = b.emit(
                Inst { op: O_BR, ty: T_NONE, aux: 0, a: cq, b: ast::pick(stay, on, side), c: ast::pick(stay, side, on) },
                loc,
            );
            q += 3;
        }
        if b.inl.len() != 0 {
            for _ in n0..b.insts.len() {
                b.inl.push(b.inl[pi as usize]);
            }
        }
        return on;
    }

    /// Reassociate intra-block associative integer/bitwise/min/max chains to shorten critical-path
    /// dependence height (breaking loop-carried accumulator chains into balanced trees and grouping
    /// constants/invariants). Preserves exact wrapping and trap semantics.
    pub(package) fn reassociate(self: &mut Self, pk: &Package, b: &mut Body) {
        if (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_REASSOC) == 0 {
            return;
        }
        let mut any_chain = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = bk.start + bk.len;
            for i in bk.start..end {
                let t = b.insts[i as usize];
                if reassoc_op(t.op, t.ty) {
                    let a = t.a;
                    let bv = t.b;
                    if a != VNONE && (a & (VPARAM | VFLAG)) == 0 && a >= bk.start && a < i && b.insts[a as usize].op == t.op && b.insts[a as usize].ty == t.ty || bv != VNONE && (bv & (VPARAM | VFLAG)) == 0 && bv >= bk.start && bv < i && b.insts[bv as usize].op == t.op && b.insts[bv as usize].ty == t.ty {
                        any_chain = true;
                        break;
                    }
                } else if t.op == O_SELECT && is_int(t.ty) && t.ty != T_I128 && !is_vec(t.ty) {
                    let bv = t.b;
                    let cv = t.c;
                    if bv != VNONE && (bv & (VPARAM | VFLAG)) == 0 && bv >= bk.start && bv < i && b.insts[bv as usize].op == O_SELECT && b.insts[bv as usize].ty == t.ty || cv != VNONE && (cv & (VPARAM | VFLAG)) == 0 && cv >= bk.start && cv < i && b.insts[cv as usize].op == O_SELECT && b.insts[cv as usize].ty == t.ty {
                        any_chain = true;
                        break;
                    }
                }
            }
            if any_chain {
                break;
            }
        }
        if !any_chain {
            return;
        }
        let ni = b.insts.len();
        if ni < 4 {
            return;
        }
        fill(&mut self.rcount, ni, 0);
        fill(&mut self.ruser, ni, NONE);
        self.tables(pk, b, K_GRAPH);
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                for q in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[q as usize];
                    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
                        self.rcount[v as usize] += 1;
                        self.ruser[v as usize] = ast::pick(t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH, NONE, i);
                    }
                }
            }
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let (kind, la, lb) = self.assoc_node(b, bk, i);
                if kind >= 6 {
                    for v in [la, lb] {
                        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.rcount[v as usize] > 1 {
                            self.rcount[v as usize] -= 1;
                            if self.rcount[v as usize] == 1 {
                                self.ruser[v as usize] = i;
                            }
                        }
                    }
                }
            }
        }
        let mut changed = false;
        let mut dep = replace(&mut self.ra_dep, Vector::<u64>::new());
        let mut idepth = replace(&mut self.ra_idepth, Vector::<u32>::new());
        let mut ldepth = replace(&mut self.ra_ldepth, Vector::<u32>::new());
        let mut cand_pv: [Value; 64] = [VNONE; 64];
        let mut cand_arg: [Value; 64] = [VNONE; 64];
        let nb = b.blocks.len();
        for k in 0..nb {
            let bk = b.blocks[k];
            if bk.len < 4 {
                continue;
            }
            let blen = bk.len as usize;
            let mut has_assoc = false;
            for i in bk.start..bk.start + bk.len {
                let (kind, _, _) = self.assoc_node(b, bk, i);
                if kind != 0 {
                    has_assoc = true;
                    break;
                }
            }
            if !has_assoc {
                continue;
            }
            let mut ncand: usize = 0;
            let term_t = b.insts[(bk.start + bk.len - 1) as usize];
            let nec = edge_count(term_t);
            for ei in 0..nec {
                let mut e = edge_of(b, term_t, ei);
                let mut tgt = b.edge_target(e);
                if !(self.rpo[tgt as usize] != NONE && self.rpo[k] != NONE && self.rpo[tgt as usize] <= self.rpo[k]) {
                    let dt = term(b, tgt);
                    if dt.op == O_JMP {
                        e = dt.a;
                        tgt = b.edge_target(e);
                    }
                }
                if self.rpo[tgt as usize] != NONE && self.rpo[k] != NONE && self.rpo[tgt as usize] <= self.rpo[k] {
                    let tb = b.blocks[tgt as usize];
                    let np = tb.param_len as u32;
                    for q in 0..np {
                        if ncand >= 64 {
                            break;
                        }
                        let arg = b.edge_arg(e, q);
                        if arg != VNONE && (arg & (VPARAM | VFLAG)) == 0 && arg >= bk.start && arg < bk.start + bk.len {
                            let pv = VPARAM | tb.param_start + q;
                            let mut dup = false;
                            for c in 0..ncand {
                                if cand_pv[c] == pv && cand_arg[c] == arg {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                cand_pv[ncand] = pv;
                                cand_arg[ncand] = arg;
                                ncand += 1;
                            }
                        }
                    }
                }
            }
            // Detect loop-carried recurrences via intra-block dependency bitmasks so accumulators stay outermost.
            let mut rec_mask: u64 = 0;
            if ncand != 0 {
                dep.truncate(0);
                dep.resize_default(blen);
                for i in bk.start..bk.start + bk.len {
                    let mut m: u64 = 0;
                    for q in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                        let v = self.ops[q as usize];
                        if v == VNONE {
                            continue;
                        }
                        if (v & VPARAM) != 0 {
                            for c in 0..ncand {
                                if cand_pv[c] == v {
                                    m |= 1u64 << c as u64;
                                }
                            }
                        } else if (v & VFLAG) == 0 && v >= bk.start && v < bk.start + bk.len {
                            m |= dep[(v - bk.start) as usize];
                        }
                    }
                    dep[(i - bk.start) as usize] = m;
                }
                for c in 0..ncand {
                    let arg = cand_arg[c];
                    if (dep[(arg - bk.start) as usize] >> c as u64 & 1) != 0 {
                        let pv = cand_pv[c];
                        let at_i = b.insts[arg as usize];
                        let a_out = (at_i.a & (VPARAM | VFLAG)) != 0 || at_i.a < bk.start || at_i.a >= bk.start + bk.len;
                        let b_out = (at_i.b & (VPARAM | VFLAG)) != 0 || at_i.b < bk.start || at_i.b >= bk.start + bk.len;
                        let is_iv = at_i.op == O_PTRADD && at_i.a == pv && (at_i.b == VNONE || b_out) || (at_i.op == O_ADD || at_i.op == O_SUB) && (at_i.a == pv && b_out || at_i.b == pv && a_out);
                        if !is_iv {
                            rec_mask |= 1u64 << c as u64;
                        }
                    }
                }
            }
            idepth.truncate(0);
            idepth.resize_default(blen);
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_ICONST {
                    idepth[(i - bk.start) as usize] = 0;
                    continue;
                }
                let mut md: u32 = 0;
                for q in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[q as usize];
                    if v == VNONE {
                        continue;
                    }
                    let mut vd: u32 = 0;
                    if (v & VPARAM) != 0 && rec_mask != 0 {
                        for c in 0..ncand {
                            if (rec_mask >> c as u64 & 1) != 0 && cand_pv[c] == v {
                                vd = 1024;
                                break;
                            }
                        }
                    } else if (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < bk.start + bk.len {
                        vd = idepth[(v - bk.start) as usize];
                    }
                    if vd > md {
                        md = vd;
                    }
                }
                let step: u32 = if t.op == O_LOAD || t.op == O_CALL || t.op == O_CALLIND {
                    4
                } else if t.op == O_SDIV || t.op == O_UDIV || t.op == O_SREM || t.op == O_UREM {
                    8
                } else if t.op == O_MUL || t.op == O_MULHU || t.op == O_MULHS || t.op == O_MULO {
                    3
                } else if self.rcount[i as usize] == 1 && (t.op == O_NOT || t.op >= O_SHL && t.op <= O_ASHR && (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_ICONST) {
                    0
                } else {
                    1
                };
                idepth[(i - bk.start) as usize] = md + step;
            }
            for r in bk.start..bk.start + bk.len {
                let (kind, _, _) = self.assoc_node(b, bk, r);
                if kind == 0 || self.chained_kind(b, bk, r, kind) {
                    continue;
                }
                let root_ty = b.insts[r as usize].ty;
                let bits = type_bits(root_ty, 8);
                let mask = if bits == 64 {
                    u64::MAX
                } else {
                    (1u64 << bits as u64) - 1
                };
                self.rnodes.truncate(0);
                self.rleaves.truncate(0);
                self.rnodes.push(r);
                let mut at: usize = 0;
                while at < self.rnodes.len() {
                    let cur = self.rnodes[at];
                    let (_, la, lb) = self.assoc_node(b, bk, cur);
                    for v in [la, lb] {
                        if (v & (VPARAM | VFLAG)) == 0 && self.chained_kind(b, bk, v, kind) && self.ruser[v as usize] == cur {
                            self.rnodes.push(v);
                        } else {
                            self.rleaves.push(v);
                        }
                    }
                    at += 1;
                }
                let nl = self.rleaves.len();
                if nl < 3 || nl > 64 {
                    continue;
                }
                let mut n_const: usize = 0;
                let mut kc: u64 = if kind == 2 {
                    1
                } else if kind == 3 {
                    mask
                } else {
                    0
                };
                if kind <= 5 {
                    for y in 0..nl {
                        let v = self.rleaves[y];
                        if (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST {
                            let iv = (b.insts[v as usize].a as u64 | b.insts[v as usize].b as u64 << 32) & mask;
                            if kind == 1 {
                                kc = kc.wrapping_add(iv) & mask;
                            } else if kind == 2 {
                                kc = kc.wrapping_mul(iv) & mask;
                            } else if kind == 3 {
                                kc &= iv;
                            } else if kind == 4 {
                                kc |= iv;
                            } else {
                                kc ^= iv;
                            }
                            n_const += 1;
                        }
                    }
                    let n_nonconst = nl - n_const;
                    let absorbing = n_const != 0 && ((kind == 2 || kind == 3) && kc == 0 || kind == 4 && kc == mask);
                    if absorbing || n_nonconst == 0 {
                        if !changed {
                            self.fresh(b);
                            changed = true;
                        }
                        b.insts[r as usize] = Inst {
                            op: O_ICONST,
                            ty: root_ty,
                            aux: 0,
                            a: kc as u32,
                            b: (kc >> 32) as u32,
                            c: VNONE,
                        };
                        continue;
                    }
                    let is_id = kind == 2 && kc == 1 || kind == 3 && kc == mask || (kind == 1 || kind == 4 || kind == 5) && kc == 0;
                    if n_nonconst == 1 {
                        if n_const >= 2 && !is_id {
                            let mut nv = VNONE;
                            for y in 0..nl {
                                let v = self.rleaves[y];
                                if !((v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST) {
                                    nv = v;
                                    break;
                                }
                            }
                            if !changed {
                                self.fresh(b);
                                changed = true;
                            }
                            let c_val = self.before(
                                b,
                                k as u32,
                                r,
                                Inst { op: O_ICONST, ty: root_ty, aux: 0, a: kc as u32, b: (kc >> 32) as u32, c: VNONE },
                            );
                            b.insts[r as usize] = Inst {
                                op: b.insts[r as usize].op,
                                ty: root_ty,
                                aux: 0,
                                a: nv,
                                b: c_val,
                                c: VNONE,
                            };
                        }
                        continue;
                    }
                }
                ldepth.truncate(0);
                for y in 0..nl {
                    let v = self.rleaves[y];
                    let mut vd: u32 = 0;
                    if (v & VPARAM) != 0 && rec_mask != 0 {
                        for c in 0..ncand {
                            if (rec_mask >> c as u64 & 1) != 0 && cand_pv[c] == v {
                                vd = 1024;
                                break;
                            }
                        }
                    } else if (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < bk.start + bk.len {
                        vd = idepth[(v - bk.start) as usize];
                    }
                    ldepth.push(vd);
                }
                self.rsums.truncate(0);
                self.rnodes.sort();
                let mut orig_extra: u32 = 0;
                for x in 0..self.rnodes.len() {
                    let cur = self.rnodes[x];
                    let (_, la, lb) = self.assoc_node(b, bk, cur);
                    let mut d0: u32 = 0;
                    let mut fk0: u8 = 0;
                    let mut d1: u32 = 0;
                    let mut fk1: u8 = 0;
                    for side in 0..2usize {
                        let v = ast::pick(side == 0, la, lb);
                        let mut found = false;
                        let mut dv: u32 = 0;
                        let mut fkv: u8 = 0;
                        for y in 0..x {
                            if self.rnodes[y] == v {
                                dv = (self.rsums[y] >> 34) as u32;
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            for y in 0..nl {
                                if self.rleaves[y] == v {
                                    dv = ldepth[y];
                                    fkv = self.reassoc_fold(b, kind, bits, v);
                                    break;
                                }
                            }
                        }
                        if side == 0 {
                            d0 = dv;
                            fk0 = fkv;
                        } else {
                            d1 = dv;
                            fk1 = fkv;
                        }
                    }
                    orig_extra += reassoc_extra(fk0, fk1);
                    let d = d0.max(d1) + 1;
                    self.rsums.push(d as u64 << 34 | cur as u64);
                }
                let orig_d = (self.rsums[self.rsums.len() - 1] >> 34) as u32;
                let is_id = kind == 2 && kc == 1 || kind == 3 && kc == mask || (kind == 1 || kind == 4 || kind == 5) && kc == 0;
                let folded_consts = kind <= 5 && (n_const >= 2 || n_const == 1 && is_id);
                let use_const_slot = kind <= 5 && n_const >= 2 && !is_id;
                if folded_consts {
                    let mut w: usize = 0;
                    for y in 0..nl {
                        let v = self.rleaves[y];
                        if !((v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST) {
                            self.rleaves[w] = v;
                            ldepth[w] = ldepth[y];
                            w += 1;
                        }
                    }
                    if use_const_slot {
                        self.rleaves[w] = VNONE;
                        ldepth[w] = 0;
                        w += 1;
                    }
                    self.rleaves.truncate(w);
                    ldepth.truncate(w);
                }
                let (new_d, new_extra) = self.regroup_chain(b, k as u32, r, kind, bits, &ldepth, false);
                let rec_win = orig_d >= 1024 && new_d < orig_d;
                let better = rec_win || folded_consts && new_extra <= orig_extra || new_extra < orig_extra && new_d <= orig_d || new_extra == orig_extra && new_d < orig_d;
                if !better {
                    continue;
                }
                if !changed {
                    self.fresh(b);
                    changed = true;
                }
                if use_const_slot {
                    let cv = self.before(
                        b,
                        k as u32,
                        r,
                        Inst { op: O_ICONST, ty: root_ty, aux: 0, a: kc as u32, b: (kc >> 32) as u32, c: VNONE },
                    );
                    let last = self.rleaves.len() - 1;
                    self.rleaves[last] = cv;
                }
                let _ = self.regroup_chain(b, k as u32, r, kind, bits, &ldepth, true);
            }
        }
        self.ra_dep = dep;
        self.ra_idepth = idepth;
        self.ra_ldepth = ldepth;
        if changed {
            self.rebuild(pk, b);
        }
    }

    fn regroup_chain(
        self: &mut Self,
        b: &mut Body,
        k: u32,
        r: u32,
        kind: u8,
        bits: u32,
        ldepth: &Vector<u32>,
        write: bool,
    ) (u32, u32) {
        self.rsums.truncate(0);
        let nl = self.rleaves.len();
        for y in 0..nl {
            let v = self.rleaves[y];
            let fk = self.reassoc_fold(b, kind, bits, v);
            self.rsums.push(ldepth[y] as u64 << 34 | fk as u64 << 32 | v as u64);
        }
        let ty = b.insts[r as usize].ty;
        let mut last_d: u32 = 0;
        let mut extra: u32 = 0;
        for step in 0..nl - 1 {
            let nr = self.rsums.len();
            let mut bi: usize = 0;
            let mut bj: usize = 1;
            let mut best_rec: u32 = u32::MAX;
            let mut best_pe: u32 = u32::MAX;
            let mut best_hi: u32 = u32::MAX;
            let mut best_lo: u32 = u32::MAX;
            for i in 0..nr {
                let si = self.rsums[i];
                let di = (si >> 34) as u32;
                let fki = (si >> 32 & 3) as u8;
                for j in i + 1..nr {
                    let sj = self.rsums[j];
                    let dj = (sj >> 34) as u32;
                    let fkj = (sj >> 32 & 3) as u8;
                    let hi = di.max(dj);
                    let lo = di.min(dj);
                    let rec = ast::pick(hi >= 1024, 1u32, 0u32);
                    let pe = reassoc_extra(fki, fkj);
                    if rec < best_rec || rec == best_rec && (pe < best_pe || pe == best_pe && (hi < best_hi || hi == best_hi && lo < best_lo)) {
                        best_rec = rec;
                        best_pe = pe;
                        best_hi = hi;
                        best_lo = lo;
                        bi = i;
                        bj = j;
                    }
                }
            }
            let (s0, s1) = (self.rsums[bi], self.rsums[bj]);
            let fk0 = (s0 >> 32 & 3) as u8;
            let fk1 = (s1 >> 32 & 3) as u8;
            extra += best_pe;
            let d = best_hi + 1;
            let mut nv: Value = VNONE;
            if write {
                let is_last = step + 1 == nl - 1;
                if kind <= 5 {
                    let (a, bv) = if fk0 == 1 && fk1 != 1 {
                        (s1 as u32, s0 as u32)
                    } else {
                        (s0 as u32, s1 as u32)
                    };
                    let op = if kind == 1 {
                        O_ADD
                    } else if kind == 2 {
                        O_MUL
                    } else if kind == 3 {
                        O_AND
                    } else if kind == 4 {
                        O_OR
                    } else {
                        O_XOR
                    };
                    let inst = Inst { op: op, ty: ty, aux: 0, a: a, b: bv, c: VNONE };
                    if is_last {
                        b.insts[r as usize] = inst;
                        nv = r;
                    } else {
                        nv = self.before(b, k, r, inst);
                    }
                } else {
                    let a = s0 as u32;
                    let bv = s1 as u32;
                    let cond = if kind == 6 {
                        C_ULT
                    } else if kind == 7 {
                        C_UGT
                    } else if kind == 8 {
                        C_SLT
                    } else {
                        C_SGT
                    };
                    let cv = self.before(b, k, r, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: a, b: bv, c: VNONE });
                    let inst = Inst { op: O_SELECT, ty: ty, aux: 0, a: cv, b: a, c: bv };
                    if is_last {
                        b.insts[r as usize] = inst;
                        nv = r;
                    } else {
                        nv = self.before(b, k, r, inst);
                    }
                }
            }
            let _ = self.rsums.remove(bj);
            let _ = self.rsums.remove(bi);
            self.rsums.push(d as u64 << 34 | nv as u64);
            last_d = d;
        }
        return (last_d, extra);
    }

    const fn reassoc_fold(self: &Self, b: &Body, kind: u8, bits: u32, v: Value) u8 {
        if kind == 2 || kind >= 6 {
            return 0;
        }
        if v == VNONE {
            return 1;
        }
        if (v & (VPARAM | VFLAG)) != 0 {
            return 0;
        }
        let t = b.insts[v as usize];
        if t.op == O_ICONST {
            return 1;
        }
        if v as usize >= self.rcount.len() || self.rcount[v as usize] != 1 {
            return 0;
        }
        if (bits == 32 || bits == 64) && t.op >= O_SHL && t.op <= O_ASHR && type_bits(t.ty, 8) == bits && (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_ICONST && (b.insts[t.b as usize].a as u64 | b.insts[t.b as usize].b as u64 << 32) < bits as u64 {
            return 2;
        }
        if kind == 1 && t.op == O_MUL {
            return 2;
        }
        if kind >= 3 && (t.op == O_NOT || t.op == O_XOR && is_all_ones_const(b, t.b, bits)) {
            return 2;
        }
        return 0;
    }

    const fn assoc_node(self: &Self, b: &Body, bk: Block, i: u32) (u8, Value, Value) {
        if i < bk.start || i >= bk.start + bk.len {
            return 0, VNONE, VNONE;
        }
        let t = b.insts[i as usize];
        if !is_int(t.ty) || t.ty == T_I128 || is_vec(t.ty) {
            return 0, VNONE, VNONE;
        }
        if t.op == O_ADD || t.op == O_OR || t.op == O_XOR {
            if type_bits(t.ty, 8) >= 32 && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && t.a as usize < self.rcount.len() && t.b as usize < self.rcount.len() && self.rcount[t.a as usize] == 1 && self.rcount[t.b as usize] == 1 {
                let ia = b.insts[t.a as usize];
                let ib = b.insts[t.b as usize];
                if (ia.op == O_SHL && ib.op == O_LSHR || ia.op == O_LSHR && ib.op == O_SHL) && ia.a == ib.a {
                    return 0, VNONE, VNONE;
                }
                if t.op == O_OR && ((ia.op == O_AND || ia.op == O_ZEXT) && ib.op == O_SHL || (ib.op == O_AND || ib.op == O_ZEXT) && ia.op == O_SHL) {
                    return 0, VNONE, VNONE;
                }
            }
        }
        if t.op == O_ADD {
            return 1, t.a, t.b;
        }
        if t.op == O_MUL {
            return 2, t.a, t.b;
        }
        if t.op == O_AND && t.ty != T_I8 {
            return 3, t.a, t.b;
        }
        if t.op == O_OR && t.ty != T_I8 {
            return 4, t.a, t.b;
        }
        if t.op == O_XOR {
            return 5, t.a, t.b;
        }
        if t.op == O_SELECT && t.b != t.c {
            let c = t.a;
            if c != VNONE && (c & (VPARAM | VFLAG)) == 0 && c >= bk.start && c < bk.start + bk.len && self.rcount[c as usize] == 1 {
                let ct = b.insts[c as usize];
                if ct.op == O_ICMP {
                    let cc = ct.aux;
                    if t.b == ct.a && t.c == ct.b {
                        if cc == C_ULT || cc == C_ULE {
                            return 6, t.b, t.c;
                        }
                        if cc == C_UGT || cc == C_UGE {
                            return 7, t.b, t.c;
                        }
                        if cc == C_SLT || cc == C_SLE {
                            return 8, t.b, t.c;
                        }
                        if cc == C_SGT || cc == C_SGE {
                            return 9, t.b, t.c;
                        }
                    } else if t.b == ct.b && t.c == ct.a {
                        if cc == C_ULT || cc == C_ULE {
                            return 7, t.b, t.c;
                        }
                        if cc == C_UGT || cc == C_UGE {
                            return 6, t.b, t.c;
                        }
                        if cc == C_SLT || cc == C_SLE {
                            return 9, t.b, t.c;
                        }
                        if cc == C_SGT || cc == C_SGE {
                            return 8, t.b, t.c;
                        }
                    }
                }
            }
        }
        return 0, VNONE, VNONE;
    }

    const fn chained_kind(self: &Self, b: &Body, bk: Block, v: Value, kind: u8) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v < bk.start || v >= bk.start + bk.len || self.rcount[v as usize] != 1 {
            return false;
        }
        let (vk, _, _) = self.assoc_node(b, bk, v);
        if vk != kind {
            return false;
        }
        let u = self.ruser[v as usize];
        if u == NONE {
            return false;
        }
        let (uk, _, _) = self.assoc_node(b, bk, u);
        return uk == kind && b.insts[u as usize].ty == b.insts[v as usize].ty;
    }

    const fn place_preheader(self: &Self, b: &Body, h: u32) u32 {
        if self.preh[h as usize] != NONE {
            return self.preh[h as usize];
        }
        let mut outside = NONE;
        let mut n: u32 = 0;
        for p in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
            let q = self.preds[p as usize];
            if !self.in_loop(h, q) {
                outside = q;
                n += 1;
            }
        }
        if n != 1 {
            return NONE;
        }
        let pt = term(b, outside);
        if pt.op == O_BR && b.edge_target(pt.b) == h != (b.edge_target(pt.c) == h) {
            return outside;
        }
        return NONE;
    }

    const fn accessed_in_pre(pk: &Package, b: &Body, pre: u32, addr: Value, off: u32, min_bytes: u32, any_off: bool) bool {
        let bk = b.blocks[pre as usize];
        let mut seen = false;
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0 && t.a == addr {
                if any_off {
                    seen = true;
                } else if t.c == off {
                    let tt = if t.op == O_LOAD {
                        t.ty
                    } else {
                        b.type_of(t.b)
                    };
                    if type_bytes(tt, pk.ptr_bytes) >= min_bytes {
                        seen = true;
                    }
                }
            } else if t.op != O_LOAD && t.op != O_STORE && (writes_memory(t) || t.op == O_VAARG) {
                seen = false;
            }
        }
        return seen;
    }

    const fn must_access(
        self: &Self,
        pk: &Package,
        b: &Body,
        h: u32,
        start: u32,
        addr: Value,
        off: u32,
        min_bytes: u32,
        any_off: bool,
        has_cold: bool,
    ) bool {
        if !self.in_loop(h, start) || has_cold && self.is_cold_sync(pk, b, h, start) {
            return false;
        }
        let mut queued = StaticVector::<u32, 8>::new();
        let mut work = StaticVector::<u32, 8>::new();
        queued.push(start);
        work.push(start);
        while work.len() != 0 {
            let cur = work.pop().unwrap();
            let bk = b.blocks[cur as usize];
            let mut hit = false;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0 && t.a == addr {
                    if any_off {
                        hit = true;
                        break;
                    }
                    let tt = if t.op == O_LOAD {
                        t.ty
                    } else {
                        b.type_of(t.b)
                    };
                    if t.c == off && type_bytes(tt, pk.ptr_bytes) >= min_bytes {
                        hit = true;
                        break;
                    }
                }
                if t.op != O_LOAD && t.op != O_STORE && (writes_memory(t) || t.op == O_VAARG || t.op >= O_SDIV && t.op <= O_UREM || t.op == O_FPTOSI || t.op == O_FPTOUI) {
                    return false;
                }
            }
            if hit {
                continue;
            }
            let te = b.insts[(bk.start + bk.len - 1) as usize];
            if te.op != O_JMP && te.op != O_BR {
                return false;
            }
            let ns: u32 = ast::pick(te.op == O_JMP, 1, 2);
            for eq in 0..ns {
                let e = ast::pick(te.op == O_JMP, te.a, ast::pick(eq == 0, te.b, te.c));
                let s = b.edge_target(e);
                if !self.in_loop(h, s) || has_cold && self.is_cold_sync(pk, b, h, s) {
                    return false;
                }
                if self.rpo[s as usize] <= self.rpo[cur as usize] {
                    return false;
                }
                let mut seen = false;
                for q in 0..queued.len() {
                    if queued[q] == s {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    if queued.len() == 8 {
                        return false;
                    }
                    queued.push(s);
                    work.push(s);
                }
            }
        }
        return true;
    }

    const fn place_apart(
        self: &Self,
        pk: &Package,
        b: &Body,
        h: u32,
        cand: u32,
        s: Inst,
        ty: u8,
        n: i64,
        lo: i64,
        cls: u8,
        i: u32,
        t: Inst,
        tt: u8,
    ) bool {
        let c = self.loop_acc(i, h);
        let qlo = (t.c as i32) as i64;
        let o = self.aobj[i as usize];
        let both = self.member(cand) & self.member(i);
        let cl2 = self.base_at(cls, both, self.sbits);
        let cs2 = self.base_at(c, both, self.sbits);
        return cl2 < CL_MANY && cs2 < CL_MANY && cl2 != cs2 || cl2 == cs2 && t.a == s.a && (qlo + type_bytes(
            tt,
            pk.ptr_bytes,
        ) as i64 <= lo || lo + n <= qlo) || (cs2 >= CL_MANY || cs2 == CL_OTHER) && (tbaa(t) != 0 && tbaa(s) != 0 && tbaa(
            t,
        ) != tbaa(s) || tbaa(t) >= TBAA_COUNT_DELTA as usize != tbaa(s) >= TBAA_COUNT_DELTA as usize) || o != NONE && self.aobj[cand as usize] != NONE && o != self.aobj[cand as usize] || tt == ty && self.below_place(
            b,
            h,
            s,
            t,
        );
    }

    const fn is_cold_sync(self: &Self, pk: &Package, b: &Body, h: u32, x: u32) bool {
        if x == h || (b.blocks[x as usize].flags & BLOCK_RARE) == 0 {
            return false;
        }
        let bk = b.blocks[x as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_CALLIND || t.op == O_CALL && (self.call_fx(pk, b, t) & (FX_WRITE | FX_ARG | FX_READ | FX_PREEMPT)) != 0 {
                return true;
            }
        }
        return false;
    }

    const fn call_place_apart(
        self: &Self,
        pk: &Package,
        b: &Body,
        j: u32,
        t: Inst,
        s: Inst,
        lo: i64,
        hi: i64,
        cls: u8,
        ro_hot: bool,
        stat: bool,
    ) bool {
        if stat || cls < CL_NOALIAS || cls >= CL_FROZEN || (class_bit(cls) & self.sbits) != 0 {
            return false;
        }
        let cbit = class_bit(cls);
        if (self.owned_args(pk, b, t) & cbit) != 0 {
            return false;
        }
        let sy = pk.syms[b.syms[t.a as usize] as usize];
        let (base, off) = address_of(b, s.a);
        let writes = self.writes_inst(pk, b, t);
        for aq in 0..t.aux as u32 {
            let av = b.pool[(t.c + aq) as usize];
            if (self.under_bits(self.acc(b, j, av)) & cbit) == 0 {
                continue;
            }
            if ro_hot && !writes {
                continue;
            }
            if !Opt::arg_span_apart(pk, b, sy, base, off, lo, hi, aq, av) {
                return false;
            }
        }
        return true;
    }

    // Collects up to `MAX_PROM_PLACES` loop-invariant scalar memory locations (noalias pointer or
    // static global) inside loop `h` that are free of volatile/aliasing conflicts on hot paths,
    // returning the loop preheader block id or `NONE` if the loop shape is ineligible.
    fn collect_places(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        h: u32,
        allow_cold: bool,
        out: &mut StaticVector<PromPlace, MAX_PROM_PLACES>,
        has_cold_out: &mut bool,
    ) u32 {
        self.gcmp = NONE;
        *has_cold_out = false;
        if self.inner[h as usize] != h || (b.blocks[h as usize].flags & BLOCK_RARE) != 0 {
            return NONE;
        }
        let pre = self.place_preheader(b, h);
        if pre == NONE || self.touched[pre as usize] {
            return NONE;
        }
        let r = self.lb_at[h as usize];
        let (shape_ok, has_cold) = self.check_place_shape(pk, b, h, allow_cold, true);
        if !shape_ok {
            return NONE;
        }
        let mut cold_w: u64 = 0;
        if has_cold {
            for q in (r >> 32) as u32..r as u32 {
                let x = self.lbs[q as usize];
                if !self.is_cold_sync(pk, b, h, x) {
                    continue;
                }
                let bk = b.blocks[x as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if (op_flags(t.op) & OF_MEM_WRITE) != 0 && self.writes_inst(pk, b, t) {
                        cold_w |= self.read_bits(pk, b, i, t);
                    }
                }
            }
            let mut hot_latch = false;
            for p in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                let u = self.preds[p as usize];
                if !self.in_loop(h, u) || !self.dominates(h, u) {
                    continue;
                }
                if self.is_cold_sync(pk, b, h, u) {
                    continue;
                }
                let mut dom_by_cold = false;
                for q in (r >> 32) as u32..r as u32 {
                    let x = self.lbs[q as usize];
                    if self.is_cold_sync(pk, b, h, x) && self.dominates(x, u) {
                        dom_by_cold = true;
                        break;
                    }
                }
                if !dom_by_cold {
                    hot_latch = true;
                    break;
                }
            }
            if !hot_latch {
                return NONE;
            }
        }
        let pt = term(b, pre);
        let passes: u32 = ast::pick(has_cold, 2, 1);
        let mut checked_cands: u32 = 0;
        for pass in 0..passes {
            for q in (r >> 32) as u32..r as u32 {
                if out.len() == MAX_PROM_PLACES || checked_cands >= 64 {
                    break;
                }
                let x = self.lbs[q as usize];
                let x_cold = has_cold && self.is_cold_sync(pk, b, h, x);
                if x_cold {
                    continue;
                }
                let bk = b.blocks[x as usize];
                for i in bk.start..bk.start + bk.len {
                    if out.len() == MAX_PROM_PLACES || checked_cands >= 64 {
                        break;
                    }
                    let s = b.insts[i as usize];
                    let want_op = ast::pick(pass == 0, O_STORE, O_LOAD);
                    if s.op != want_op || (s.aux & MEM_VOLATILE) != 0 || !self.outside(s.a, h) {
                        continue;
                    }
                    let mut dup = false;
                    for ep in 0..out.len() {
                        let es = b.insts[out[ep].inst as usize];
                        if es.a == s.a && es.c == s.c {
                            dup = true;
                            break;
                        }
                    }
                    if dup {
                        continue;
                    }
                    let cls = self.loop_acc(i, h);
                    let stat = pass == 0 && !has_cold && self.static_place(pk, i);
                    if !(cls >= CL_NOALIAS && cls < CL_MANY || stat) {
                        continue;
                    }
                    if pass == 1 && (cold_w & class_bit(cls)) == 0 {
                        continue;
                    }
                    if stat && out.len() != 0 {
                        continue;
                    }
                    let ty = if pass == 0 {
                        b.type_of(s.b)
                    } else {
                        s.ty
                    };
                    if !(is_int(ty) && ty != T_I128 || ty == T_PTR || ty == T_F32 || ty == T_F64) {
                        continue;
                    }
                    checked_cands += 1;
                    let n = type_bytes(ty, pk.ptr_bytes) as i64;
                    let lo = (s.c as i32) as i64;
                    let mut read = pass == 1;
                    let mut ok = true;
                    for q2 in (r >> 32) as u32..r as u32 {
                        let x2 = self.lbs[q2 as usize];
                        if has_cold && self.is_cold_sync(pk, b, h, x2) {
                            continue;
                        }
                        let bk2 = b.blocks[x2 as usize];
                        for j in bk2.start..bk2.start + bk2.len {
                            let t = b.insts[j as usize];
                            if t.op != O_LOAD && t.op != O_STORE {
                                if t.op == O_CALL {
                                    if !self.call_place_apart(pk, b, j, t, s, lo, lo + n, cls, pass == 1, stat) {
                                        ok = false;
                                        break;
                                    }
                                } else if t.op == O_MEMCPY || t.op == O_MEMSET {
                                    if stat || (t.aux & MEM_VOLATILE) != 0 || cls < CL_NOALIAS || cls >= CL_FROZEN || (class_bit(
                                        cls,
                                    ) & self.sbits) != 0 || (self.under_bits(self.acc(b, j, t.a)) & class_bit(cls)) != 0 || t.op == O_MEMCPY && (self.under_bits(
                                        self.acc(b, j, t.b),
                                    ) & class_bit(cls)) != 0 {
                                        ok = false;
                                        break;
                                    }
                                } else if writes_memory(t) || t.op == O_VAARG {
                                    ok = false;
                                    break;
                                }
                                continue;
                            }
                            let tt = if t.op == O_LOAD {
                                t.ty
                            } else {
                                b.type_of(t.b)
                            };
                            if t.a == s.a && t.c == s.c {
                                if tt != ty || (t.aux & MEM_VOLATILE) != 0 || pass == 1 && t.op == O_STORE {
                                    ok = false;
                                    break;
                                }
                                read = read || t.op == O_LOAD;
                                continue;
                            }
                            if pass == 1 && t.op == O_LOAD {
                                continue;
                            }
                            if !self.place_apart(pk, b, h, i, s, ty, n, lo, cls, j, t, tt) {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    if !ok || !read {
                        continue;
                    }
                    let ld = Inst { op: O_LOAD, ty: ty, aux: s.aux, a: s.a, b: VNONE, c: s.c };
                    let sl = self.safe_load(pk, b, ld);
                    let pre_safe = sl || Opt::accessed_in_pre(pk, b, pre, s.a, s.c, n as u32, false) || self.must_access(
                        pk,
                        b,
                        h,
                        h,
                        s.a,
                        s.c,
                        n as u32,
                        false,
                        has_cold,
                    );
                    if !pre_safe {
                        if !(out.len() == 0 && pt.op == O_JMP && self.guarded(b, h, s)) {
                            continue;
                        }
                    }
                    if has_cold && !sl {
                        let mut rl_ok = true;
                        for q2 in (r >> 32) as u32..r as u32 {
                            let x2 = self.lbs[q2 as usize];
                            if !self.is_cold_sync(pk, b, h, x2) {
                                continue;
                            }
                            if Opt::accessed_in_pre(pk, b, x2, s.a, s.c, n as u32, true) {
                                continue;
                            }
                            let te2 = term(b, x2);
                            let ns2 = edge_count(te2);
                            for eq in 0..ns2 {
                                let e2 = edge_of(b, te2, eq);
                                let to2 = b.edge_target(e2);
                                if self.in_loop(h, to2) && !self.is_cold_sync(pk, b, h, to2) {
                                    if !self.must_access(pk, b, h, to2, s.a, s.c, n as u32, true, true) {
                                        rl_ok = false;
                                        break;
                                    }
                                }
                            }
                            if !rl_ok {
                                break;
                            }
                        }
                        if !rl_ok {
                            if out.len() == 0 {
                                self.gcmp = NONE;
                            }
                            continue;
                        }
                    }
                    out.push(
                        PromPlace {
                            inst: i,
                            addr: s.a,
                            off: s.c,
                            aux: s.aux,
                            written: pass == 0,
                            stat: stat,
                            al: 0,
                            ty: ty,
                            slot: 0,
                            sa: VNONE,
                            init_v: VNONE,
                        },
                    );
                    if stat {
                        *has_cold_out = false;
                        return pre;
                    }
                }
            }
        }
        *has_cold_out = has_cold;
        return pre;
    }

    const fn below_place(self: &Self, b: &Body, h: u32, s: Inst, t: Inst) bool {
        if (s.a & (VPARAM | VFLAG)) != 0 || (t.a & (VPARAM | VFLAG)) != 0 || s.a == VNONE || t.a == VNONE || s.c != t.c {
            return false;
        }
        let (sa, ta) = (b.insts[s.a as usize], b.insts[t.a as usize]);
        if sa.op != O_PTRADD || ta.op != O_PTRADD || sa.a != ta.a || (sa.aux & PTR_SCALE) != (ta.aux & PTR_SCALE) || sa.c != ta.c || (sa.aux & PTR_SCALE) == 0 || (sa.aux & ta.aux & PTR_INBOUNDS) == 0 {
            return false;
        }
        let hb = b.blocks[h as usize];
        let q = ta.b;
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE {
            return false;
        }
        let c = b.insts[th.a as usize];
        let taken = self.in_loop(h, b.edge_target(th.b));
        if c.op != O_ICMP || taken == self.in_loop(h, b.edge_target(th.c)) {
            return false;
        }
        let n = if taken && c.aux == C_ULT && c.a == q || !taken && c.aux == C_UGE && c.a == q {
            c.b
        } else if taken && c.aux == C_UGT && c.b == q || !taken && c.aux == C_ULE && c.b == q {
            c.a
        } else {
            VNONE
        };
        return n != VNONE && n == sa.b;
    }

    const fn check_place_shape(self: &Self, pk: &Package, b: &Body, h: u32, allow_cold: bool, check_touched: bool) (
        bool,
        bool
    ) {
        let r = self.lb_at[h as usize];
        let mut has_cold = false;
        let mut nested = false;
        let mut hot_blks: u32 = 0;
        let mut cold_blks: u32 = 0;
        let mut hot_insts: u32 = 0;
        let mut exit_edges: u32 = 0;
        let mut cold_edges: u32 = 0;
        for q in (r >> 32) as u32..r as u32 {
            let x = self.lbs[q as usize] as usize;
            if check_touched && self.touched[x] {
                return (false, false);
            }
            if self.inner[x] != h {
                if !allow_cold {
                    return (false, false);
                }
                nested = true;
            }
            let bk = b.blocks[x];
            let term_t = b.insts[(bk.start + bk.len - 1) as usize];
            let te = term_t.op;
            if te != O_JMP && te != O_BR && te != O_SWITCH {
                return (false, false);
            }
            let x_cold = allow_cold && self.is_cold_sync(pk, b, h, x as u32);
            if x_cold {
                cold_blks += 1;
            } else {
                hot_blks += 1;
                hot_insts += bk.len;
            }
            for ei in 0..edge_count(term_t) {
                let to = b.edge_target(edge_of(b, term_t, ei));
                if !self.in_loop(h, to) {
                    exit_edges += 1;
                } else if !x_cold && allow_cold && self.is_cold_sync(pk, b, h, to) {
                    cold_edges += 1;
                }
            }
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_LOAD || t.op == O_STORE {
                    continue;
                }
                if writes_memory(t) || t.op == O_VAARG {
                    if allow_cold && x_cold && (t.op == O_CALL || t.op == O_CALLIND) {
                        has_cold = true;
                    } else if allow_cold && !x_cold && (t.op == O_CALL || (t.op == O_MEMCPY || t.op == O_MEMSET) && (t.aux & MEM_VOLATILE) == 0) {
                        // Verified per candidate place in `collect_places` via `call_place_apart`/class check.
                    } else {
                        return (false, false);
                    }
                }
            }
        }
        if (has_cold || nested) && (hot_blks > 192 || hot_insts > 1200 || cold_blks > 32 || cold_edges > 48 || exit_edges > 32) {
            return (false, false);
        }
        return (true, has_cold);
    }

    const fn placeable(self: &Self, pk: &Package, b: &Body, allow_cold: bool) bool {
        for h in 0..b.blocks.len() as u32 {
            if self.inner[h as usize] != h || (b.blocks[h as usize].flags & BLOCK_RARE) != 0 || self.place_preheader(
                b,
                h,
            ) == NONE {
                continue;
            }
            let r = self.lb_at[h as usize];
            let (ok, has_cold) = self.check_place_shape(pk, b, h, allow_cold, false);
            if !ok {
                continue;
            }
            for q in (r >> 32) as u32..r as u32 {
                let x = self.lbs[q as usize];
                if has_cold && self.is_cold_sync(pk, b, h, x) {
                    continue;
                }
                let bk = b.blocks[x as usize];
                for i in bk.start..bk.start + bk.len {
                    let s = b.insts[i as usize];
                    if has_cold && s.op == O_LOAD && (s.aux & MEM_VOLATILE) == 0 && self.outside(s.a, h) {
                        return true;
                    }
                    if s.op != O_STORE || (s.aux & MEM_VOLATILE) != 0 || !self.outside(s.a, h) {
                        continue;
                    }
                    for q2 in (r >> 32) as u32..r as u32 {
                        let x2 = self.lbs[q2 as usize];
                        if has_cold && self.is_cold_sync(pk, b, h, x2) {
                            continue;
                        }
                        let lk = b.blocks[x2 as usize];
                        for j in lk.start..lk.start + lk.len {
                            let t = b.insts[j as usize];
                            if t.op == O_LOAD && t.a == s.a && t.c == s.c {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    fn guarded(self: &mut Self, b: &Body, h: u32, s: Inst) bool {
        self.gchain.truncate(0);
        let hb = b.blocks[h as usize];
        for i in hb.start..hb.start + hb.len {
            let t = b.insts[i as usize];
            if (t.op == O_LOAD || t.op == O_STORE) && t.a == s.a && t.c == s.c {
                return true;
            }
        }
        if hb.len != 2 {
            return false;
        }
        let c = b.insts[hb.start as usize];
        let tm = b.insts[(hb.start + 1) as usize];
        if c.op != O_ICMP || tm.op != O_BR || tm.a != hb.start || !self.entry_val(b, h, c.a) || !self.entry_val(
            b,
            h,
            c.b,
        ) {
            return false;
        }
        let bt = self.in_loop(h, b.edge_target(tm.b));
        let ct = self.in_loop(h, b.edge_target(tm.c));
        if bt == ct {
            return false;
        }
        let (into, out) = if bt {
            (tm.b, tm.c)
        } else {
            (tm.c, tm.b)
        };
        if b.edge_nargs(into) != 0 {
            return false;
        }
        for k in 0..b.edge_nargs(out) {
            if !self.entry_val(b, h, b.edge_arg(out, k)) {
                return false;
            }
        }
        let mut x = b.edge_target(into);
        for _ in 0..b.blocks.len() {
            let bk = b.blocks[x as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if (t.op == O_LOAD || t.op == O_STORE) && t.a == s.a && t.c == s.c {
                    for k in 0..self.rpo.len() {
                        if self.rpo[k] == NONE || self.in_loop(h, k as u32) || !self.dominates(h, k as u32) {
                            continue;
                        }
                        let ok = b.blocks[k];
                        for oi in ok.start..ok.start + ok.len {
                            for oq in self.ops_at[oi as usize]..self.ops_at[oi as usize + 1] {
                                if !self.outside(self.ops[oq as usize], h) {
                                    return false;
                                }
                            }
                        }
                    }
                    self.gcmp = hb.start;
                    self.gout = out;
                    self.gstay = bt;
                    return true;
                }
                if writes_memory(t) || t.op == O_VAARG {
                    return false;
                }
            }
            let e = b.insts[(bk.start + bk.len - 1) as usize];
            let again = e.op == O_BR && !self.outside(e.a, h) && self.entry_cmp(b, h, e.a);
            if e.op != O_BR || !self.outside(e.a, h) && !again || b.edge_nargs(e.b) != 0 || b.edge_nargs(e.c) != 0 {
                return false;
            }
            let (on, side, stay) = if self.in_loop(h, b.edge_target(e.b)) && self.ends_run(b, h, b.edge_target(e.c)) {
                (e.b, e.c, true)
            } else if self.in_loop(h, b.edge_target(e.c)) && self.ends_run(b, h, b.edge_target(e.b)) {
                (e.c, e.b, false)
            } else {
                return false;
            };
            self.gchain.push(e.a);
            self.gchain.push(b.edge_target(side));
            self.gchain.push(stay as u32 | again as u32 << 1);
            x = b.edge_target(on);
        }
        return false;
    }

    fn entry_cmp(self: &Self, b: &Body, h: u32, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let t = b.insts[v as usize];
        return t.op == O_ICMP && !is_vec(t.ty) && self.entry_expr(b, h, t.a, ENTRY_DEPTH) && self.entry_expr(
            b,
            h,
            t.b,
            ENTRY_DEPTH,
        );
    }

    fn entry_expr(self: &Self, b: &Body, h: u32, v: Value, depth: u32) bool {
        if self.entry_val(b, h, v) {
            return true;
        }
        if depth == 0 || (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let t = b.insts[v as usize];
        return (t.op == O_ADD || t.op == O_SUB || t.op == O_MUL) && is_int(t.ty) && !is_vec(t.ty) && t.ty != T_I128 && self.entry_expr(
            b,
            h,
            t.a,
            depth - 1,
        ) && self.entry_expr(b, h, t.b, depth - 1);
    }

    fn entry_again(self: &Self, b: &mut Body, h: u32, args: []Value, v: Value, loc: u32) Value {
        if self.entry_val(b, h, v) {
            return Opt::entry_of(b, h, args, v);
        }
        let t = b.insts[v as usize];
        let x = self.entry_again(b, h, args, t.a, loc);
        let y = self.entry_again(b, h, args, t.b, loc);
        return b.emit(Inst { op: t.op, ty: t.ty, aux: 0, a: x, b: y, c: VNONE }, loc);
    }

    const fn entry_val(self: &Self, b: &Body, h: u32, v: Value) bool {
        let hb = b.blocks[h as usize];
        return (v & VPARAM) != 0 && (v & ~VPARAM) >= hb.param_start && (v & ~VPARAM) < hb.param_start + hb.param_len as u32 || self.outside(
            v,
            h,
        );
    }

    pub(module) const fn entry_of(b: &Body, h: u32, args: []Value, v: Value) Value {
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 && (v & ~VPARAM) >= hb.param_start && (v & ~VPARAM) < hb.param_start + hb.param_len as u32 {
            return args[((v & ~VPARAM) - hb.param_start) as usize];
        }
        return v;
    }

    fn ends_run(self: &Self, b: &Body, h: u32, x: u32) bool {
        let bk = b.blocks[x as usize];
        if self.in_loop(h, x) || bk.param_len != 0 || bk.len == 0 {
            return false;
        }
        let e = b.insts[(bk.start + bk.len - 1) as usize].op;
        if e != O_UNREACHABLE && e != O_PANIC {
            return false;
        }
        let mut ops = Vector::<Value>::new();
        for i in bk.start..bk.start + bk.len {
            lv::uses(b, b.insts[i as usize], &mut ops);
            for q in 0..ops.len() {
                if !self.outside(ops[q], h) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) const fn rodata(self: &Self, pk: &Package, i: u32) bool {
        let o = self.aobj[i as usize];
        if o == NONE || (o & (lu::OBJ_SLOT | lu::OBJ_PRIVATE | lu::OBJ_FRESH)) != 0 {
            return false;
        }
        let y = pk.syms[o as usize];
        return y.kind == SK_DATA && y.def != NONE && pk.data[y.def as usize].readonly;
    }

    const fn static_place(self: &Self, pk: &Package, i: u32) bool {
        let o = self.aobj[i as usize];
        if o == NONE || (o & (lu::OBJ_SLOT | lu::OBJ_PRIVATE | lu::OBJ_FRESH)) != 0 {
            return false;
        }
        let y = pk.syms[o as usize];
        return (y.kind == SK_DATA || y.kind == SK_TLS) && y.def != NONE && !pk.data[y.def as usize].readonly;
    }

    pub(module) fn preheaders(self: &mut Self, b: &mut Body, undo: bool) bool {
        let nb = b.blocks.len();
        let mut any = false;
        fill(&mut self.pnew, nb, false);
        self.pundo.truncate(0);
        self.phd.truncate(0);
        self.saved_on = false;
        self.plen = [
            b.insts.len() as u32,
            b.locs.len() as u32,
            b.inl.len() as u32,
            b.params.len() as u32,
            b.pool.len() as u32,
            nb as u32,
        ];
        for h in 0..nb as u32 {
            if self.inner[h as usize] != h || self.preh[h as usize] != NONE || self.rpo[h as usize] == NONE {
                continue;
            }
            let mut ok = true;
            let mut n: u32 = 0;
            let mut one = NONE;
            for x in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                let q = self.preds[x as usize];
                if !self.in_loop(h, q) {
                    let t = term(b, q);
                    ok = ok && (t.op == O_JMP || t.op == O_BR);
                    n += 1;
                    one = if t.op == O_JMP {
                        t.a
                    } else if b.edge_target(t.b) == h {
                        t.b
                    } else {
                        t.c
                    };
                    if t.op == O_BR && b.edge_target(t.b) == h && b.edge_target(t.c) == h {
                        n += 1;
                    }
                }
            }
            if !ok || n == 0 {
                continue;
            }
            let hb = b.blocks[h as usize];
            self.ptypes.truncate(0);
            self.pargs.truncate(0);
            if n == 1 {
                for q in 0..b.edge_nargs(one) {
                    self.pargs.push(b.edge_arg(one, q));
                }
            } else {
                for q in hb.param_start..hb.param_start + hb.param_len as u32 {
                    self.ptypes.push(b.params[q as usize]);
                }
            }
            let loc = b.locs[hb.start as usize];
            let have_counts = b.counts.len() == b.blocks.len();
            let mut entry_c: u64 = 0;
            if have_counts {
                for y in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                    let q = self.preds[y as usize];
                    if !self.in_loop(h, q) {
                        entry_c = entry_c.saturating_add(b.counts[q as usize]);
                    }
                }
                entry_c = entry_c.min(b.counts[h as usize]);
            }
            let x = b.add_block(&self.ptypes);
            if have_counts {
                b.counts.push(entry_c);
            }
            for q in 0..self.ptypes.len() as u32 {
                self.pargs.push(b.param(x, q));
            }
            b.begin(x);
            self.pnew.push(true);
            self.phd.push(h);
            let into = b.edge(h, &self.pargs);
            let _ = b.emit(jump(into), loc);
            if b.inl.len() != 0 {
                b.inl.push(0);
            }
            for y in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                let q = self.preds[y as usize];
                if self.in_loop(h, q) {
                    continue;
                }
                let i = (b.blocks[q as usize].start + b.blocks[q as usize].len - 1) as usize;
                let mut t = b.insts[i];
                self.pundo.push((i as u32, t));
                if t.op == O_JMP {
                    t.a = Opt::redirect(b, t.a, h, x, n == 1);
                } else {
                    t.b = Opt::redirect(b, t.b, h, x, n == 1);
                    t.c = Opt::redirect(b, t.c, h, x, n == 1);
                }
                b.insts[i] = t;
            }
            any = true;
        }
        if any {
            if undo {
                self.save_tables();
            }
            self.enter_tables(b, nb);
        }
        return any;
    }

    pub(module) fn splice_ops(self: &mut Self, b: &Body) {
        let oat = replace(&mut self.ops_at, replace(&mut self.xat, Vector::<u32>::new()));
        let oarg = replace(&mut self.ops_arg, replace(&mut self.xarg, Vector::<u32>::new()));
        let oops = replace(&mut self.ops, replace(&mut self.xops, Vector::<Value>::new()));
        self.ops_at.truncate(0);
        self.ops_arg.truncate(0);
        self.ops.truncate(0);
        let ni = b.insts.len();
        self.ops_at.reserve(ni + 1);
        self.ops_arg.reserve(ni);
        self.ops.reserve(ni * 2);
        self.counted = false;
        let ni0 = oat.len() - 1;
        let mut c: usize = 0;
        let mut i: usize = 0;
        for _ in 0..self.lsort.len() + 1 {
            let next = if c < self.lsort.len() {
                self.lsort[c] as usize
            } else {
                ni0
            };
            let a0 = oat[i] as usize;
            let a1 = oat[next] as usize;
            let d = self.ops.len() as i64 - oat[i] as i64;
            for j in i..next {
                self.ops_at.push((oat[j] as i64 + d) as u32);
                self.ops_arg.push((oarg[j] as i64 + d) as u32);
            }
            self.ops.extend_from_slice(oops[a0..a1]);
            if next == ni0 {
                break;
            }
            let fl = self.operands_of(b, next);
            self.body_ops |= fl;
            self.body_ext |= inst_ext_flags(b.insts[next]);
            let bk = self.blk_of[next];
            if bk != NONE && bk as usize < self.blk_ops.len() {
                self.blk_ops[bk as usize] |= fl;
            }
            while c < self.lsort.len() && self.lsort[c] as usize == next {
                c += 1;
            }
            i = next + 1;
        }
        for j in ni0..b.insts.len() {
            let fl = self.operands_of(b, j);
            self.body_ops |= fl;
            self.body_ext |= inst_ext_flags(b.insts[j]);
            let bk = self.blk_of[j];
            if bk != NONE && bk as usize < self.blk_ops.len() {
                self.blk_ops[bk as usize] |= fl;
            }
        }
        self.ops_at.push(self.ops.len() as u32);
        self.xat = oat;
        self.xarg = oarg;
        self.xops = oops;
        self.splices += 1;
    }

    fn enter_tables(self: &mut Self, b: &Body, nb0: usize) {
        let nb = b.blocks.len();
        let m = nb - nb0;
        for q in 0..self.pundo.len() {
            let i = self.pundo[q].0;
            let k = self.blk_of[i as usize] as usize;
            b.succ_edges(b.insts[i as usize], &mut self.edges);
            let s0 = self.succ_at[k] as usize;
            assert(s0 + self.edges.len() == self.succ_at[k + 1] as usize, "opt: a preheader keeps the edge count");
            for e in 0..self.edges.len() {
                self.succs[s0 + e] = b.edge_target(self.edges[e]);
            }
        }
        for q in 0..m {
            self.succs.push(self.phd[q]);
            self.succ_at.push(self.succs.len() as u32);
        }
        fill(&mut self.mark, nb0, NONE);
        for q in 0..m {
            self.mark[self.phd[q] as usize] = (nb0 + q) as u32;
        }
        self.work.truncate(0);
        for i in 0..self.order.len() {
            let k = self.order[i];
            if self.mark[k as usize] != NONE {
                self.work.push(self.mark[k as usize]);
            }
            self.work.push(k);
        }
        let fresh = replace(&mut self.work, Vector::<u32>::new());
        self.work = replace(&mut self.order, fresh);
        fill(&mut self.rpo, nb, NONE);
        for i in 0..self.order.len() {
            self.rpo[self.order[i] as usize] = i as u32;
        }
        self.pred_lists(nb);
        for x in nb0..nb {
            let bk = b.blocks[x];
            for _ in 0..bk.param_len {
                self.pblock.push(x as u32);
            }
            for _ in 0..bk.len {
                self.blk_of.push(x as u32);
            }
        }
        assert(
            self.blk_of.len() == b.insts.len() && self.pblock.len() == b.params.len(),
            "opt: the preheaders' blocks come last",
        );
        for _ in 0..m {
            self.blk_ops.push(0);
        }
        self.lsort.truncate(0);
        for q in 0..self.pundo.len() {
            self.lsort.push(self.pundo[q].0);
        }
        self.lsort.sort();
        self.splice_ops(b);
        for q in 0..m {
            self.idom.push(self.idom[self.phd[q] as usize]);
        }
        for q in 0..m {
            self.idom[self.phd[q] as usize] = (nb0 + q) as u32;
        }
        self.dom_tree(nb);
        self.stack.truncate(0);
        for q in 0..m {
            let h = self.phd[q] as usize;
            self.inner.push(self.lparent[h]);
            self.lparent.push(NONE);
            self.preh.push(NONE);
            self.lb_at.push(0);
            self.preh[h] = (nb0 + q) as u32;
            let mut l = self.lparent[h];
            while l != NONE {
                self.stack.push(self.rpo[l as usize] as u64 << 32 | (nb0 + q) as u64);
                l = self.lparent[l as usize];
            }
        }
        self.stack.sort();
        let old = replace(&mut self.lbs, replace(&mut self.work, Vector::<u32>::new()));
        self.lbs.truncate(0);
        let mut p: usize = 0;
        for i in 0..self.order.len() {
            let k = self.order[i] as usize;
            if self.inner[k] != k as u32 {
                continue;
            }
            let r = self.lb_at[k];
            let s0 = self.lbs.len() as u64;
            self.lbs.extend_from_slice(old[(r >> 32) as usize..(r as u32) as usize]);
            while p < self.stack.len() && (self.stack[p] >> 32) as usize == i {
                self.lbs.push(self.stack[p] as u32);
                p += 1;
            }
            self.lb_at[k] = s0 << 32 | self.lbs.len() as u64;
        }
        assert(p == self.stack.len(), "opt: each preheader's loops are headers");
        self.work = old;
        self.kept = K_NEST;
        self.bump_ep();
    }

    fn save_tables(self: &mut Self) {
        if self.saved.len() == 0 {
            for _ in 0..15 {
                self.saved.push(Vector::<u32>::new());
            }
        }
        self.saved.index_mut(0).truncate(0);
        self.saved.index_mut(0).extend_copy(&self.succ_at);
        self.saved.index_mut(1).truncate(0);
        self.saved.index_mut(1).extend_copy(&self.succs);
        self.saved.index_mut(2).truncate(0);
        self.saved.index_mut(2).extend_copy(&self.rpo);
        self.saved.index_mut(3).truncate(0);
        self.saved.index_mut(3).extend_copy(&self.order);
        self.saved.index_mut(4).truncate(0);
        self.saved.index_mut(4).extend_copy(&self.pred_at);
        self.saved.index_mut(5).truncate(0);
        self.saved.index_mut(5).extend_copy(&self.preds);
        self.saved.index_mut(6).truncate(0);
        self.saved.index_mut(6).extend_copy(&self.idom);
        self.saved.index_mut(7).truncate(0);
        self.saved.index_mut(7).extend_copy(&self.kid_at);
        self.saved.index_mut(8).truncate(0);
        self.saved.index_mut(8).extend_copy(&self.kids);
        self.saved.index_mut(9).truncate(0);
        self.saved.index_mut(9).extend_copy(&self.dpre);
        self.saved.index_mut(10).truncate(0);
        self.saved.index_mut(10).extend_copy(&self.dpost);
        self.saved.index_mut(11).truncate(0);
        self.saved.index_mut(11).extend_copy(&self.inner);
        self.saved.index_mut(12).truncate(0);
        self.saved.index_mut(12).extend_copy(&self.lparent);
        self.saved.index_mut(13).truncate(0);
        self.saved.index_mut(13).extend_copy(&self.preh);
        self.saved.index_mut(14).truncate(0);
        self.saved.index_mut(14).extend_copy(&self.lbs);
        self.saved_lb.truncate(0);
        self.saved_lb.extend_copy(&self.lb_at);
        self.saved_ni = self.blk_of.len() as u32;
        self.saved_np = self.pblock.len() as u32;
        self.saved_nb = self.blk_ops.len() as u32;
        self.saved_splice = self.splices + 1;
        self.saved_ep = self.ep;
        self.saved_on = true;
    }

    fn restore_tables(self: &mut Self) {
        let t0 = replace(&mut self.succ_at, Vector::<u32>::new());
        self.succ_at = replace(self.saved.index_mut(0), t0);
        let t1 = replace(&mut self.succs, Vector::<u32>::new());
        self.succs = replace(self.saved.index_mut(1), t1);
        let t2 = replace(&mut self.rpo, Vector::<u32>::new());
        self.rpo = replace(self.saved.index_mut(2), t2);
        let t3 = replace(&mut self.order, Vector::<u32>::new());
        self.order = replace(self.saved.index_mut(3), t3);
        let t4 = replace(&mut self.pred_at, Vector::<u32>::new());
        self.pred_at = replace(self.saved.index_mut(4), t4);
        let t5 = replace(&mut self.preds, Vector::<u32>::new());
        self.preds = replace(self.saved.index_mut(5), t5);
        let t6 = replace(&mut self.idom, Vector::<u32>::new());
        self.idom = replace(self.saved.index_mut(6), t6);
        let t7 = replace(&mut self.kid_at, Vector::<u32>::new());
        self.kid_at = replace(self.saved.index_mut(7), t7);
        let t8 = replace(&mut self.kids, Vector::<u32>::new());
        self.kids = replace(self.saved.index_mut(8), t8);
        let t9 = replace(&mut self.dpre, Vector::<u32>::new());
        self.dpre = replace(self.saved.index_mut(9), t9);
        let t10 = replace(&mut self.dpost, Vector::<u32>::new());
        self.dpost = replace(self.saved.index_mut(10), t10);
        let t11 = replace(&mut self.inner, Vector::<u32>::new());
        self.inner = replace(self.saved.index_mut(11), t11);
        let t12 = replace(&mut self.lparent, Vector::<u32>::new());
        self.lparent = replace(self.saved.index_mut(12), t12);
        let t13 = replace(&mut self.preh, Vector::<u32>::new());
        self.preh = replace(self.saved.index_mut(13), t13);
        let t14 = replace(&mut self.lbs, Vector::<u32>::new());
        self.lbs = replace(self.saved.index_mut(14), t14);
        let tl = replace(&mut self.lb_at, Vector::<u64>::new());
        self.lb_at = replace(&mut self.saved_lb, tl);
        assert(self.splices == self.saved_splice, "opt: the spares hold the operand lists before the preheaders");
        let ta = replace(&mut self.ops_at, Vector::<u32>::new());
        self.ops_at = replace(&mut self.xat, ta);
        let tg = replace(&mut self.ops_arg, Vector::<u32>::new());
        self.ops_arg = replace(&mut self.xarg, tg);
        let tv = replace(&mut self.ops, Vector::<Value>::new());
        self.ops = replace(&mut self.xops, tv);
        self.blk_of.truncate(self.saved_ni as usize);
        self.pblock.truncate(self.saved_np as usize);
        self.blk_ops.truncate(self.saved_nb as usize);
        self.saved_on = false;
        self.kept = K_NEST;
        if self.saved_ep != 0 {
            self.ep = self.saved_ep;
        } else {
            self.bump_ep();
        }
    }

    pub(module) fn unpreheaders(self: &mut Self, b: &mut Body) {
        let n = self.pundo.len();
        for q in 0..n {
            let (i, t) = self.pundo[n - 1 - q];
            b.insts[i as usize] = t;
        }
        b.insts.truncate(self.plen[0] as usize);
        b.locs.truncate(self.plen[1] as usize);
        b.inl.truncate(self.plen[2] as usize);
        b.params.truncate(self.plen[3] as usize);
        b.pool.truncate(self.plen[4] as usize);
        b.blocks.truncate(self.plen[5] as usize);
        if b.counts.len() > self.plen[5] as usize {
            b.counts.truncate(self.plen[5] as usize);
        }
        self.pundo.truncate(0);
        if self.saved_on {
            self.restore_tables();
        } else {
            self.forget();
        }
    }

    pub(module) fn unenter(self: &mut Self, b: &mut Body) {
        self.forget();
        for q in 0..self.hoisted.len() {
            let k = (self.hoisted[q] >> 32) as usize;
            if k < self.pnew.len() {
                self.pnew[k] = false;
            }
        }
        let mut args = Vector::<Value>::new();
        for k in 0..b.blocks.len() {
            let i = (b.blocks[k].start + b.blocks[k].len - 1) as usize;
            let mut t = b.insts[i];
            if t.op == O_JMP {
                t.a = self.unentered(b, t.a, &mut args);
            } else if t.op == O_BR {
                t.b = self.unentered(b, t.b, &mut args);
                t.c = self.unentered(b, t.c, &mut args);
            }
            b.insts[i] = t;
        }
    }

    fn unentered(self: &Self, b: &mut Body, e: u32, args: &mut Vector<Value>) u32 {
        let x = b.edge_target(e);
        if x as usize >= self.pnew.len() || !self.pnew[x as usize] || b.blocks[x as usize].param_len != 0 {
            return e;
        }
        let j = b.insts[b.blocks[x as usize].start as usize].a;
        args.truncate(0);
        for q in 0..b.edge_nargs(j) {
            args.push(b.edge_arg(j, q));
        }
        return b.edge(b.edge_target(j), args.as_slice());
    }

    pub(module) fn redirect(b: &mut Body, e: u32, h: u32, x: u32, bare: bool) u32 {
        if b.edge_target(e) != h {
            return e;
        }
        let na = b.edge_nargs(e);
        if bare || na == 0 {
            let empty: [Value; 0] = [];
            return b.edge(x, empty[0..0]);
        }
        if na <= 16 {
            let mut buf: [Value; 16] = [VNONE; 16];
            for q in 0..na {
                buf[q as usize] = b.edge_arg(e, q);
            }
            return b.edge(x, buf[0..na as usize]);
        }
        let mut args = Vector::<Value>::with_capacity(na as usize);
        for q in 0..na {
            args.push(b.edge_arg(e, q));
        }
        return b.edge(x, &args);
    }
}

const fn reassoc_op(op: u8, ty: u8) bool {
    if !is_int(ty) || ty == T_I128 || is_vec(ty) {
        return false;
    }
    return op == O_ADD || op == O_MUL || op == O_XOR || (op == O_AND || op == O_OR) && ty != T_I8;
}

const fn reassoc_extra(fk0: u8, fk1: u8) u32 {
    return ast::pick(fk0 == 2 && fk1 != 0 || fk1 == 2 && fk0 != 0, 1u32, 0u32);
}

const fn is_all_ones_const(b: &Body, v: Value, bits: u32) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICONST {
        return false;
    }
    let m = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let t = b.insts[v as usize];
    return ((t.a as u64 | t.b as u64 << 32) & m) == m;
}
