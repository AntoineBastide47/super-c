// `Seq`, `Dict`, `Slice`, `Vector`, and view symbolic lowering, bounds checks,
// range decomposition, and sequence extensionality facts.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import ir::core as ir;
import ir::inline as inl;
import ir::layout as lay;
import prove::prove::types as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::places as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::arith as *;
import prove::prove::calls as *;

extend Prover {
    pub(module) fn goal_seq_facts(self: &mut Self, pc: &Vector<u32>, goal: u32, out: &mut Vector<u32>) {
        if !self.has_seq_term {
            return;
        }
        let ps = unsafe &mut *self.ps.get();
        let mut seq_eq = replace(&mut ps.gs_eq, HashU32U32::new());
        seq_eq.clear();
        let mut parts = self.take_u32();
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            for q in 0..parts.len() {
                let e = self.tm.at(parts[q]);
                if e.op != T_EQ {
                    continue;
                }
                let ka = self.sq_of(e.a);
                let kb = self.sq_of(e.b);
                let ca = ka == SQ_PUSH || ka == SQ_UPD || ka == SQ_SUB || ka == SQ_CAT || ka == SQ_VIEWA || ka == SQ_FILL || ka == SQ_EMPTY;
                let cb = kb == SQ_PUSH || kb == SQ_UPD || kb == SQ_SUB || kb == SQ_CAT || kb == SQ_VIEWA || kb == SQ_FILL || kb == SQ_EMPTY;
                if cb && !ca {
                    seq_eq.insert(e.a, e.b);
                } else if ca && !cb {
                    seq_eq.insert(e.b, e.a);
                }
            }
        }
        self.put_u32(parts);
        if seq_eq.len() == 0 {
            ps.gs_eq = seq_eq;
            return;
        }
        let mut seen = replace(&mut ps.gs_seen, HashU32Set::new());
        seen.clear();
        let mut stack = self.take_u32();
        let mut ops = self.take_u32();
        stack.push(goal);
        for _s in 0..LIN_MAX * 16 {
            if stack.len() == 0 || out.len() >= 32 {
                break;
            }
            let t = stack.pop().unwrap();
            if seen.contains_key(&t) {
                continue;
            }
            seen.insert(t, true);
            let x = self.tm.at(t);
            let k = self.sq_of(t);
            if k == SQ_LEN {
                let s = self.tm.args[x.a as usize];
                if let Some(s2p) = seq_eq.get(&s) {
                    let s2 = *s2p;
                    let raw = self.sq1(SQ_LEN, s2, W_NAT, false);
                    let v = self.seq_len(s2);
                    if v != raw {
                        let eq = self.tm.cmp(T_EQ, t, v);
                        if !out.contains(&eq) {
                            out.push(eq);
                        }
                        if let Some(d) = self.def_of.get(&v) {
                            let df = self.defs[(*d) as usize];
                            if !out.contains(&df) {
                                out.push(df);
                            }
                        }
                    }
                }
            } else if k == SQ_AT {
                let s = self.tm.args[x.a as usize];
                if let Some(s2p) = seq_eq.get(&s) {
                    let s2 = *s2p;
                    let i = self.tm.args[(x.a + 1) as usize];
                    let raw = self.sq2(SQ_AT, s2, i, x.w, x.sg);
                    let v = self.seq_at(s2, i, x.w, x.sg);
                    if v != raw {
                        let eq = self.tm.cmp(T_EQ, t, v);
                        if !out.contains(&eq) {
                            out.push(eq);
                        }
                        if let Some(d) = self.def_of.get(&v) {
                            let df = self.defs[(*d) as usize];
                            if !out.contains(&df) {
                                out.push(df);
                            }
                        }
                    }
                }
            } else if x.op == T_SEL && self.sq_of(x.a) == SQ_AT {
                let ax = self.tm.at(x.a);
                let s = self.tm.args[ax.a as usize];
                if let Some(s2p) = seq_eq.get(&s) {
                    let s2 = *s2p;
                    let k2 = self.sq_of(s2);
                    let elem = if k2 == SQ_PUSH {
                        self.tm.args[(self.tm.at(s2).a + 1) as usize]
                    } else if k2 == SQ_UPD {
                        self.tm.args[(self.tm.at(s2).a + 2) as usize]
                    } else {
                        NONE
                    };
                    if elem != NONE {
                        let raw = self.tm.make0(T_SEL, elem, x.b, x.w, x.sg);
                        let v = self.sel(elem, x.b, x.w, x.sg);
                        if v != raw {
                            let eq = self.tm.cmp(T_EQ, raw, v);
                            if !out.contains(&eq) {
                                out.push(eq);
                            }
                        }
                    }
                }
            }
            self.tm.operands(t, &mut ops);
            for j in 0..ops.len() {
                stack.push(ops[j]);
            }
        }
        self.put_u32(ops);
        self.put_u32(stack);
        ps.gs_seen = seen;
        ps.gs_eq = seq_eq;
    }

    pub(module) fn raw_ptr_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        return self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_POINTER;
    }

    pub(module) fn slice_elem(self: &Self, m: ModuleId, ty: TypeId) (ModuleId, TypeId) {
        let (rm, rt) = self.resolve(m, ty);
        let sy = *self.ast_of(rm).type_at(rt);
        if sy.kind != TypeKind::TYPE_INSTANCE {
            return rm, TYPE_NONE;
        }
        return rm, self.ast_of(rm).instance(sy.as_data.inst).args[0];
    }

    pub(module) fn is_str_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        let (dm, dd) = self.decl_of(m, ty);
        return dd != NODE_NONE && dm == self.strv.mid && dd == self.strv.node;
    }

    pub(module) fn is_slice_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        if self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_SLICE {
            return true;
        }
        let (dm, dd) = self.decl_of(m, ty);
        return dd != NODE_NONE && (dm == self.slice.mid && dd == self.slice.node || dm == self.smut.mid && dd == self.smut.node);
    }

    pub(module) fn view_read(
        self: &mut Self,
        cm: ModuleId,
        state: &Vector<u32>,
        rk: u8,
        sx: u32,
        sty: TypeId,
        k: u32,
        ety: TypeId,
    ) u32 {
        if !self.tm.is_int(k) {
            return NONE;
        }
        let (w, sg) = self.ty_of(cm, ety);
        let x = self.tm.at(sx);
        if rk == RK_STR && x.op == T_AGG && x.b == 2 && self.ptr_slice.contains_key(&self.tm.args[x.a as usize]) {
            let e = *self.ptr_slice.get(&self.tm.args[x.a as usize]).unwrap();
            let n2 = self.tm.args[(x.a + 1) as usize];
            let ki = self.index_key(k);
            self.rd_conds.push(self.tm.cmp(T_LT, ki, n2));
            return self.view_read(
                cm,
                state,
                (e & 0xFF) as u8,
                (e >> 8 & 0xFFFFFFFFu64) as u32,
                (e >> 40) as TypeId,
                k,
                ety,
            );
        }
        let (view, n) = if rk == RK_STR {
            (self.view_v(sx), self.vlen(sx, self.pw, false))
        } else {
            let ep = if rk == RK_SLICE_MUT {
                state[state.len() - 1]
            } else {
                self.slice_ep(cm, sty, state)
            };
            (self.view_s(sx, ep), self.slice_field(sx, true))
        };
        let ki = self.index_key(k);
        let z = self.tm.int(Num::zero(), 64, false);
        let lo = self.tm.cmp(T_LE, z, ki);
        let hi = self.tm.cmp(T_LT, ki, n);
        self.rd_conds.push(self.tm.and(lo, hi));
        let e = self.seq_at(view, k, w, sg);
        return pick(w == W_OTHER, self.eta(cm, ety, e, 0), e);
    }

    pub(module) fn take_rd(self: &mut Self, conds: &mut Vector<u32>) {
        if self.rd_conds.len() == 0 {
            return;
        }
        for q in 0..self.rd_conds.len() {
            conds.push(self.rd_conds[q]);
        }
        self.rd_conds.clear_copy();
        self.def_cut = true;
    }

    pub(module) fn mut_view_ty(self: &Self, m: ModuleId, ty: TypeId) u8 {
        let (rm, rt) = self.resolve(m, ty);
        let y = self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_POINTER {
            return pick(y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, 2u8, 0u8);
        }
        let (dm, dd) = self.decl_of(m, ty);
        return pick(dd != NODE_NONE && dm == self.smut.mid && dd == self.smut.node, 1u8, 0u8);
    }

    pub(module) fn view_read_in(
        self: &mut Self,
        cm: ModuleId,
        state: &Vector<u32>,
        rk: u8,
        sx: u32,
        sty: TypeId,
        k: u32,
        ety: TypeId,
    ) u32 {
        if !self.tm.is_int(k) || rk == RK_STR {
            return NONE;
        }
        let n = self.slice_field(sx, true);
        let ki = self.sq_strip(self.index_key(k));
        let hi = self.tm.cmp(T_LT, ki, n);
        if !self.holds_within(self.wpc_ref(), hi, FACT_STEPS) {
            return NONE;
        }
        let r0 = self.rd_conds.len();
        let e = self.view_read(cm, state, rk, sx, sty, k, ety);
        self.rd_conds.truncate_copy(r0);
        return e;
    }

    pub(module) fn array_view(self: &mut Self, state: &Vector<u32>, pc: &mut Vector<u32>, x: u32, l: u32, mutable: bool) u32 {
        let sv = self.tm.var(W_OTHER, false);
        let n = self.slice_field(sv, true);
        let ln = if self.tm.at(l).w == self.pw && !self.tm.at(l).sg {
            l
        } else {
            self.tm.unary(T_CAST, l, self.pw, false)
        };
        let e = self.tm.cmp(T_EQ, n, ln);
        let lx = self.tm.at(ln);
        let e2 = if lx.op == T_CAST && exact_w(self.tm.at(lx.a).w) {
            self.tm.and(e, self.tm.cmp(T_EQ, n, lx.a))
        } else {
            e
        };
        let mut e3 = e2;
        if lx.op == T_CAST && exact_w(self.tm.at(lx.a).w) && self.tm.at(lx.a).op == T_DIV && self.tm.at(
            self.tm.at(lx.a).b,
        ).op == T_INT {
            let num = self.tm.at(lx.a).a;
            let d = self.tm.at(lx.a).b;
            let wn = self.widened(n, W_INT, true);
            let ni = pick(wn != NONE, wn, n);
            let dn = self.tm.arith(T_MUL, d, ni, W_INT, true);
            let lo = self.tm.cmp(T_LE, dn, num);
            let hi = self.tm.cmp(T_LT, num, self.tm.arith(T_ADD, dn, d, W_INT, true));
            let d1 = self.tm.arith(T_SUB, d, self.tm.int(Num::one(), W_INT, true), W_INT, true);
            let top = self.tm.cmp(T_LE, self.tm.arith(T_SUB, num, d1, W_INT, true), dn);
            e3 = self.tm.and(e3, self.tm.and(lo, self.tm.and(hi, top)));
        }
        self.anchor(n, e3);
        pc.push(e3);
        let va = self.seq_make2(SQ_VIEWA, x, ln);
        let ep0 = self.tm.boolean(false);
        self.sdef.insert(sv as u64 << 32 | ep0 as u64, va);
        if mutable {
            self.sdef.insert(sv as u64 << 32 | state[state.len() - 1] as u64, va);
        }
        return sv;
    }

    pub(module) fn arr_of(self: &mut Self, s: u32) u32 {
        let mut xs = Vector::<u32>::new();
        xs.push(s);
        return self.tm.call(ARR_OF_KEY, &xs, W_OTHER, false);
    }

    pub(module) fn arr_len_place(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, pl: u32) u32 {
        let p = cb.place(pl);
        let mut binds = Vector::<u64>::new();
        if p.proj_len != 0 && cb.proj(p.proj_start + p.proj_len - 1).kind == ir::PJ_FIELD {
            let bty = self.proj_base_ty(cb, &p, p.proj_len - 1);
            let (bm, bt) = self.resolve(cm, bty);
            let y = *self.ast_of(bm).type_at(bt);
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.ast_of(bm).instance(y.as_data.inst);
                if it.decl != NODE_NONE && self.pkg().modules.at(it.module as usize).has_ast {
                    let da = self.ast_of(it.module);
                    let k = da.at_const(it.decl).kind;
                    if k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM {
                        let gs = da.ext(it.decl).aggregate.generics;
                        for i in 0..gs.len.min(it.n) {
                            let g = da.list(gs)[i as usize];
                            let (am, at) = self.resolve(bm, it.args[i as usize]);
                            binds.push(it.module as u64 << 32 | g as u64);
                            binds.push(am as u64 << 32 | at as u64);
                        }
                    }
                }
            }
        }
        let n0 = self.subst.len();
        for j in 0..binds.len() {
            self.subst.push(binds[j]);
        }
        let l = self.arr_len_term(cm, p.ty);
        self.subst.truncate_copy(n0);
        return l;
    }

    pub(module) fn arr_len_term(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        if ty == TYPE_NONE {
            return NONE;
        }
        let (rm, rt, sf) = self.resolve_at(m, ty, 0);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_ARRAY && y.kind != TypeKind::TYPE_SIMD && y.kind != TypeKind::TYPE_MASK {
            return NONE;
        }
        if !y.arr_sym() {
            return self.tm.int(wide(y.as_data.arr.len), self.pw, false);
        }
        return self.const_type_term_from(rm, y.as_data.arr.len as TypeId, sf);
    }

    pub(module) fn str_ptr_field(self: &Self, pj: &ir::Projection) bool {
        let sa = self.ast_of(self.strv.mid);
        return pj.sub != NODE_NONE && self.text(self.strv.mid, sa.at_const(sa.at_const(pj.sub).as_data.field.name).span) == "ptr";
    }

    pub(module) fn slice_field(self: &mut Self, v: u32, len: bool) u32 {
        let n = self.sq1(SQ_SLEN, v, self.pw, false);
        let x = self.tm.at(v);
        if x.op == T_AGG && x.b == 2 && !self.tflag(n, TF_PTRD) {
            self.tflag_set(n, TF_PTRD);
            let m1 = self.sel(v, self.tm.int(Num::one(), 64, false), self.pw, false);
            let e = self.tm.cmp(T_EQ, n, m1);
            self.anchor(n, e);
        }
        if len {
            return n;
        }
        let p = self.sel(v, self.tm.int(Num::zero(), 64, false), W_OTHER, false);
        if !self.tflag(p, TF_PTRD) {
            self.tflag_set(p, TF_PTRD);
            let z = self.tm.int(Num::zero(), self.pw, false);
            let e = self.tm.cmp(T_EQ, n, z);
            let nl = self.null_ptr();
            let nn = self.tm.cmp(T_NE, p, nl);
            let f = self.tm.or(e, nn);
            self.anchor(p, f);
        }
        return p;
    }

    pub(module) fn table_bounds(self: &mut Self, r: u32, key: u32, kw: u16, ksg: bool) {
        let vx = self.tm.at(self.tm.at(r).a);
        let first = self.tm.at(self.tm.args[vx.a as usize]);
        if first.op != T_INT {
            return;
        }
        let (mut lo, mut hi) = (self.tm.num(&first), self.tm.num(&first));
        for j in 1..vx.b {
            let m = self.tm.at(self.tm.args[(vx.a + j) as usize]);
            if m.op != T_INT {
                return;
            }
            lo = pick(self.tm.num(&m) < lo, self.tm.num(&m), lo);
            hi = pick(hi < self.tm.num(&m), self.tm.num(&m), hi);
        }
        let (w, sg) = (self.tm.at(r).w, self.tm.at(r).sg);
        let z = self.tm.int(Num::zero(), kw, ksg);
        let n = self.tm.int(wide(vx.b), kw, ksg);
        let c1 = self.tm.cmp(T_LE, z, key);
        let c2 = self.tm.cmp(T_LT, key, n);
        let inr = self.tm.and(c1, c2);
        let lot = self.tm.int(lo, w, sg);
        let hit = self.tm.int(hi, w, sg);
        let b1 = self.tm.cmp(T_LE, lot, r);
        let b2 = self.tm.cmp(T_LE, r, hit);
        let inb = self.tm.and(b1, b2);
        let f = self.imp(inr, inb);
        self.anchor(r, f);
    }

    @inline
    pub(module) fn sqk(op: u64) Num {
        return cached_seq_tag(op);
    }

    @inline
    pub(module) const fn sq_of(self: &Self, t: u32) u64 {
        let x = self.tm.ref_at(t);
        if x.op != T_CALL {
            return 0;
        }
        let xk = self.tm.num_ref(x);
        if !xk.is_seq_tag() {
            return 0;
        }
        return xk.limb(0);
    }

    pub(module) fn sq(self: &mut Self, op: u64, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        self.has_seq_term = true;
        return self.tm.call_k(Prover::sqk(op), xs, w, sg);
    }

    fn sq_s(self: &mut Self, op: u64, xs: []u32, w: u16, sg: bool) u32 {
        self.has_seq_term = true;
        return self.tm.call_ks(Prover::sqk(op), xs, w, sg);
    }

    pub(module) fn sq1(self: &mut Self, op: u64, a: u32, w: u16, sg: bool) u32 {
        let xs: [u32; 1] = [a];
        return self.sq_s(op, xs[0..1], w, sg);
    }

    pub(module) fn sq2(self: &mut Self, op: u64, a: u32, b: u32, w: u16, sg: bool) u32 {
        let xs: [u32; 2] = [a, b];
        return self.sq_s(op, xs[0..2], w, sg);
    }

    pub(module) fn sq_index(self: &mut Self, i0: u32) u32 {
        let i = self.sq_strip(i0);
        let t = self.tm.at(i);
        if t.op == T_INT || t.w <= W_BOOL || t.w == W_OTHER {
            return i;
        }
        let (base, c) = self.tm.off_split(i, t.w, t.sg);
        if base == i || base == NONE {
            return i;
        }
        let b = self.sq_index(base);
        let neg = c.is_negative();
        let k = self.tm.int(pick(neg, Num::zero() - c, c), W_INT, true);
        return self.tm.arith(pick(neg, T_SUB, T_ADD), b, k, W_INT, true);
    }

    pub(module) fn sq_strip(self: &mut Self, i: u32) u32 {
        let t = self.tm.at(i);
        if t.op == T_INT {
            return self.tm.int(self.tm.num(&t), W_INT, true);
        }
        if t.op == T_CAST && self.tm.at(t.a).w > W_BOOL && self.tm.at(t.a).w != W_OTHER && (exact_w(t.w) || !t.sg && !self.tm.at(
            t.a,
        ).sg && t.w > self.tm.at(t.a).w) {
            return self.sq_strip(t.a);
        }
        return i;
    }

    pub(module) fn not_negative(self: &Self, t: u32) bool {
        let x = self.tm.at(t);
        if x.op == T_INT {
            return !self.tm.num(&x).is_negative();
        }
        if x.w == W_NAT && self.tm.nat_valued(t, 0) || x.w <= 64 && !x.sg && x.w != W_OTHER && x.w != W_BOOL {
            return true;
        }
        return x.op == T_CAST && exact_w(x.w) && self.not_negative(x.a);
    }

    pub(module) fn seq_len(self: &mut Self, s: u32) u32 {
        let op = self.sq_of(s);
        if op == SQ_EMPTY {
            return self.tm.int(Num::zero(), W_NAT, false);
        }
        if op == SQ_UPD {
            return self.seq_len(self.tm.args[self.tm.at(s).a as usize]);
        }
        if op == SQ_VIEWA {
            let n = self.tm.args[(self.tm.at(s).a + 1) as usize];
            if self.tm.at(n).op == T_INT {
                return n;
            }
        }
        if op == SQ_SUB {
            let x = self.tm.at(s);
            let lo = self.tm.args[(x.a + 1) as usize];
            let hi = self.tm.args[(x.a + 2) as usize];
            let ilo = self.tm.at(lo).op == T_INT;
            if ilo && self.tm.ref_at(lo).k_ix == 0 && self.not_negative(hi) {
                return hi;
            }
            if ilo && self.tm.at(hi).op == T_INT && !self.tm.num_at(lo).is_negative() {
                let d = self.tm.arith(T_SUB, hi, lo, W_INT, true);
                if self.tm.at(d).op == T_INT && !self.tm.num_at(d).is_negative() {
                    return self.tm.int(self.tm.num_at(d), W_NAT, false);
                }
            }
        }
        if op == SQ_PUSH || op == SQ_CAT {
            let x = self.tm.at(s);
            let n0 = self.seq_len(self.tm.args[x.a as usize]);
            let n1 = if op == SQ_PUSH {
                self.tm.int(Num::one(), W_NAT, false)
            } else {
                self.seq_len(self.tm.args[(x.a + 1) as usize])
            };
            return self.tm.arith(T_ADD, n0, n1, W_NAT, false);
        }
        return self.sq1(SQ_LEN, s, W_NAT, false);
    }

    pub(module) fn seq_at(self: &mut Self, s: u32, i0: u32, w: u16, sg: bool) u32 {
        if self.sq_of(s) == SQ_VIEWA {
            let sx = self.tm.at(s);
            let a0 = self.tm.args[sx.a as usize];
            let arr = if let Some(src) = self.eta_src.get(&a0) {
                *src
            } else {
                a0
            };
            let key = self.index_key(self.sq_strip(i0));
            return self.sel(arr, key, w, sg);
        }
        let i = self.sq_index(i0);
        if self.sq_of(s) == SQ_UPD {
            let sa = self.tm.at(s).a;
            let x = self.tm.args[(sa + 2) as usize];
            if self.tm.args[(sa + 1) as usize] == i && self.tm.at(x).w == w && self.tm.at(x).sg == sg {
                return x;
            }
        }
        let r = self.sq2(SQ_AT, s, i, w, sg);
        if self.tflag(r, TF_SELD) {
            return r;
        }
        self.tflag_set(r, TF_SELD);
        if let Some(ub) = self.view_ub.get(&s) {
            let ub_t = *ub;
            if self.tm.is_int(r) {
                let wr = self.widened(r, W_INT, true);
                if wr != NONE {
                    let z0 = self.tm.int(Num::zero(), W_INT, true);
                    let g0 = self.tm.cmp(T_LE, z0, i);
                    let g1 = self.tm.cmp(T_LT, i, self.seq_len(s));
                    let g = self.tm.and(g0, g1);
                    let f = self.imp(g, self.tm.cmp(T_LE, wr, ub_t));
                    self.anchor(r, f);
                }
            }
        }
        let op = self.sq_of(s);
        let sx = self.tm.at(s);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let c0 = self.tm.cmp(T_LE, z, i);
        let f = if op == SQ_PUSH {
            let s0 = self.tm.args[sx.a as usize];
            let x = self.tm.args[(sx.a + 1) as usize];
            let n0 = self.seq_len(s0);
            let c1 = self.tm.cmp(T_LE, i, n0);
            let g = self.tm.and(c0, c1);
            let last = self.tm.cmp(T_EQ, i, n0);
            let e1 = self.tm.cmp(T_EQ, r, x);
            let a1 = self.tm.and(last, e1);
            let inner = self.seq_at(s0, i, w, sg);
            let e2 = self.tm.cmp(T_EQ, r, inner);
            let nl = self.tm.not(last);
            let a2 = self.tm.and(nl, e2);
            let b = self.tm.or(a1, a2);
            self.imp(g, b)
        } else if op == SQ_UPD {
            let s0 = self.tm.args[sx.a as usize];
            let j = self.tm.args[(sx.a + 1) as usize];
            let x = self.tm.args[(sx.a + 2) as usize];
            let n0 = self.seq_len(s0);
            let cj0 = self.tm.cmp(T_LE, z, j);
            let cj1 = self.tm.cmp(T_LT, j, n0);
            let ci1 = self.tm.cmp(T_LT, i, n0);
            let g1 = self.tm.and(cj0, cj1);
            let g2 = self.tm.and(c0, ci1);
            let g = self.tm.and(g1, g2);
            let at = self.tm.cmp(T_EQ, i, j);
            let e1 = self.tm.cmp(T_EQ, r, x);
            let a1 = self.tm.and(at, e1);
            let inner = self.seq_at(s0, i, w, sg);
            let e2 = self.tm.cmp(T_EQ, r, inner);
            let na = self.tm.not(at);
            let a2 = self.tm.and(na, e2);
            let b = self.tm.or(a1, a2);
            self.imp(g, b)
        } else if op == SQ_SUB {
            let s0 = self.tm.args[sx.a as usize];
            let lo = self.tm.args[(sx.a + 1) as usize];
            let hi = self.tm.args[(sx.a + 2) as usize];
            let g0 = self.sub_ok(s0, lo, hi);
            let d = self.tm.arith(T_SUB, hi, lo, W_INT, true);
            let ci1 = self.tm.cmp(T_LT, i, d);
            let gi = self.tm.and(c0, ci1);
            let g = self.tm.and(g0, gi);
            let li = self.tm.arith(T_ADD, lo, i, W_INT, true);
            let inner = self.seq_at(s0, li, w, sg);
            let e = self.tm.cmp(T_EQ, r, inner);
            self.imp(g, e)
        } else if op == SQ_CAT {
            let s0 = self.tm.args[sx.a as usize];
            let s1 = self.tm.args[(sx.a + 1) as usize];
            let n0 = self.seq_len(s0);
            let n1 = self.seq_len(s1);
            let n = self.tm.arith(T_ADD, n0, n1, W_INT, true);
            let ci1 = self.tm.cmp(T_LT, i, n);
            let g = self.tm.and(c0, ci1);
            let left = self.tm.cmp(T_LT, i, n0);
            let in0 = self.seq_at(s0, i, w, sg);
            let e1 = self.tm.cmp(T_EQ, r, in0);
            let a1 = self.tm.and(left, e1);
            let k = self.tm.arith(T_SUB, i, n0, W_INT, true);
            let in1 = self.seq_at(s1, k, w, sg);
            let e2 = self.tm.cmp(T_EQ, r, in1);
            let nleft = self.tm.not(left);
            let a2 = self.tm.and(nleft, e2);
            let b = self.tm.or(a1, a2);
            self.imp(g, b)
        } else if op == SQ_FILL && w == 8 {
            let ci1 = self.tm.cmp(T_LT, i, self.tm.args[(sx.a + 1) as usize]);
            let g = self.tm.and(c0, ci1);
            let c = self.tm.unary(T_CAST, self.tm.args[sx.a as usize], 8, sg);
            let e = self.tm.cmp(T_EQ, r, c);
            self.imp(g, e)
        } else {
            self.tm.boolean(true)
        };
        if !self.tm.is_true(f) {
            self.anchor(r, f);
        }
        if let Some(al) = self.alias.get(&s) {
            let (st, n) = (*al >> 32, *al & 0xFFFFFFFFu64);
            for j in st..st + n {
                let v = self.alias_pool[j as usize];
                let rv = self.seq_at(v, i, w, sg);
                let ne = self.tm.cmp(T_NE, s, v);
                let e = self.tm.cmp(T_EQ, r, rv);
                let g = self.tm.or(ne, e);
                self.anchor(r, g);
            }
        }
        return r;
    }

    pub(module) fn view_arr(self: &Self, s: u32) u32 {
        if self.sq_of(s) != SQ_VIEWA {
            return NONE;
        }
        let a0 = self.tm.args[self.tm.at(s).a as usize];
        return if let Some(src) = self.eta_src.get(&a0) {
            *src
        } else {
            a0
        };
    }

    fn sub_ok(self: &mut Self, s: u32, lo: u32, hi: u32) u32 {
        let z = self.tm.int(Num::zero(), W_INT, true);
        let n = self.seq_len(s);
        let a = self.tm.cmp(T_LE, z, lo);
        let b = self.tm.cmp(T_LE, lo, hi);
        let c = self.tm.cmp(T_LE, hi, n);
        let ab = self.tm.and(a, b);
        return self.tm.and(ab, c);
    }

    fn len_is(self: &mut Self, s: u32, n: u32) bool {
        if self.same_int(n, self.seq_len(s)) {
            return true;
        }
        if self.sq_of(s) != SQ_VIEWS {
            return false;
        }
        let l = self.sq1(SQ_SLEN, self.tm.args[self.tm.at(s).a as usize], self.pw, false);
        return self.same_int(n, l);
    }

    fn same_int(self: &Self, a: u32, b: u32) bool {
        let mut x = a;
        let mut y = b;
        for _d in 0..8 {
            if x == y {
                return true;
            }
            let tx = self.tm.at(x);
            let ty = self.tm.at(y);
            if tx.op == T_INT && ty.op == T_INT {
                return self.tm.num(&tx) == self.tm.num(&ty);
            }
            if tx.op == T_CAST && (tx.w == W_INT || tx.w == W_NAT) {
                x = tx.a;
            } else if ty.op == T_CAST && (ty.w == W_INT || ty.w == W_NAT) {
                y = ty.a;
            } else if tx.op == T_ADD && ty.op == T_ADD {
                return self.same_int(tx.a, ty.a) && self.same_int(tx.b, ty.b) || self.same_int(tx.a, ty.b) && self.same_int(
                    tx.b,
                    ty.a,
                );
            } else {
                return false;
            }
        }
        return false;
    }

    pub(module) fn seq_make(self: &mut Self, op: u64, xs: &Vector<u32>) u32 {
        return self.seq_make_s(op, xs.as_slice());
    }

    @inline
    pub(module) fn seq_make0(self: &mut Self, op: u64) u32 {
        let xs: [u32; 0] = [];
        return self.seq_make_s(op, xs[0..0]);
    }

    @inline
    pub(module) fn seq_make2(self: &mut Self, op: u64, a: u32, b: u32) u32 {
        let xs: [u32; 2] = [a, b];
        return self.seq_make_s(op, xs[0..2]);
    }

    @inline
    pub(module) fn seq_make3(self: &mut Self, op: u64, a: u32, b: u32, c: u32) u32 {
        let xs: [u32; 3] = [a, b, c];
        return self.seq_make_s(op, xs[0..3]);
    }

    fn seq_make_s(self: &mut Self, op: u64, xs: []u32) u32 {
        if op == SQ_SUB && self.tm.at(xs[1]).op == T_INT && self.tm.ref_at(xs[1]).k_ix == 0 {
            if self.len_is(xs[0], xs[2]) {
                let c = self.sq_s(op, xs, W_OTHER, false);
                if !self.tflag(c, TF_SELD) {
                    self.tflag_set(c, TF_SELD);
                    let e = self.tm.cmp(T_EQ, c, xs[0]);
                    self.anchor(xs[0], e);
                }
                return xs[0];
            }
            if self.sq_of(xs[0]) == SQ_CAT {
                let a = self.tm.args[self.tm.at(xs[0]).a as usize];
                if self.len_is(a, xs[2]) {
                    return a;
                }
            }
        }
        let c = self.sq_s(op, xs, W_OTHER, false);
        if self.tflag(c, TF_SELD) {
            return c;
        }
        self.tflag_set(c, TF_SELD);
        let n = self.seq_len(c);
        let f = if op == SQ_EMPTY {
            let z = self.tm.int(Num::zero(), W_NAT, false);
            self.tm.cmp(T_EQ, n, z)
        } else if op == SQ_PUSH {
            let n0 = self.seq_len(xs[0]);
            let one = self.tm.int(Num::one(), W_NAT, false);
            let m = self.tm.arith(T_ADD, n0, one, W_NAT, false);
            self.tm.cmp(T_EQ, n, m)
        } else if op == SQ_SUB {
            let z = self.tm.int(Num::zero(), W_INT, true);
            let g0 = self.tm.cmp(T_LE, z, xs[1]);
            let g1 = self.tm.cmp(T_LE, xs[1], xs[2]);
            let g = self.tm.and(g0, g1);
            let d = self.tm.arith(T_SUB, xs[2], xs[1], W_INT, true);
            let e = self.tm.cmp(T_EQ, n, d);
            self.imp(g, e)
        } else if op == SQ_CAT {
            let n0 = self.seq_len(xs[0]);
            let n1 = self.seq_len(xs[1]);
            let m = self.tm.arith(T_ADD, n0, n1, W_NAT, false);
            self.tm.cmp(T_EQ, n, m)
        } else if op == SQ_VIEWA || op == SQ_FILL {
            self.tm.cmp(T_EQ, n, xs[1])
        } else if op == SQ_VIEWS {
            let l = self.sq1(SQ_SLEN, xs[0], self.pw, false);
            self.tm.cmp(T_EQ, n, l)
        } else {
            self.tm.boolean(true)
        };
        if !self.tm.is_true(f) {
            self.anchor(c, f);
        }
        return c;
    }

    pub(module) fn names_seq(self: &Self, t: u32) bool {
        return self.names_in_term(t, false);
    }

    pub(module) fn seq_ext(self: &mut Self, e: u32, x: u32, y: u32, w: u16, sg: bool, em: ModuleId, et: TypeId) {
        if self.tflag(e, TF_SELD) || self.tm.is_true(e) || self.tm.is_false(e) {
            return;
        }
        self.tflag_set(e, TF_SELD);
        let nx = self.seq_len(x);
        let ny = self.seq_len(y);
        let ne = self.tm.cmp(T_NE, nx, ny);
        let k = self.tm.var(W_INT, true);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let a = self.tm.cmp(T_LE, z, k);
        let b = self.tm.cmp(T_LT, k, nx);
        let ax = self.seq_at(x, k, w, sg);
        let ay = self.seq_at(y, k, w, sg);
        let d = if et != TYPE_NONE && w == W_OTHER {
            self.seqt.insert(e, em as u64 << 32 | et as u64);
            let ee = self.struct_ext(em, et, ax, ay);
            self.tm.not(ee)
        } else {
            self.tm.cmp(T_NE, ax, ay)
        };
        let ab = self.tm.and(a, b);
        let wit = self.tm.and(ab, d);
        let o = self.tm.or(ne, wit);
        let f0 = self.tm.or(e, o);
        self.seqwit.insert(e, f0);
        self.seqw.insert(e, w as u32 << 1 | pick(sg, 1u32, 0u32));
        let ne0 = self.tm.not(e);
        let le = self.tm.cmp(T_EQ, nx, ny);
        let f1 = self.tm.or(ne0, le);
        self.anchor(e, f1);
        self.seqeqs.push(e);
        self.seqeqs.push(x);
        self.seqeqs.push(y);
    }

    pub(module) fn struct_ext(self: &mut Self, m: ModuleId, ty: TypeId, x: u32, y: u32) u32 {
        let e = self.tm.cmp(T_EQ, x, y);
        if self.tm.is_true(e) || self.tm.is_false(e) {
            return e;
        }
        let lit = pick(self.tm.at(y).op == T_AGG, y, x);
        let tg = self.tag_is(m, ty, pick(lit == y, x, y), lit);
        if tg != NONE {
            if !self.tflag(e, TF_SELD) {
                self.tflag_set(e, TF_SELD);
                let f = self.imp(e, tg);
                self.anchor(e, f);
            }
            return e;
        }
        let ex = self.eta(m, ty, x, 0);
        let ey = self.eta(m, ty, y, 0);
        if ex == x && ey == y {
            return e;
        }
        let me = self.tm.cmp(T_EQ, ex, ey);
        if !self.tflag(e, TF_SELD) {
            self.tflag_set(e, TF_SELD);
            let f = self.imp(me, e);
            self.anchor(e, f);
        }
        return self.tm.or(e, me);
    }

    fn key_same(self: &mut Self, km: ModuleId, kt: TypeId, a: u32, b: u32) u32 {
        if kt == TYPE_NONE {
            return self.tm.cmp(T_EQ, a, b);
        }
        return self.equiv_term(km, kt, a, b);
    }

    pub(module) fn dict_has(self: &mut Self, km: ModuleId, kt: TypeId, d: u32, k: u32) u32 {
        let r = self.dict_has0(km, kt, d, k);
        if self.dlen_on {
            self.has_len(km, kt, r, d);
        } else {
            self.dhas_wait.push(r);
            self.dhas_wait.push(d);
            self.dhas_wty.push(km as u64 << 32 | kt as u64);
        }
        return r;
    }

    pub(module) fn eq_len(self: &mut Self, km: ModuleId, kt: TypeId, e: u32, x: u32, y: u32) {
        let nx = self.dict_len(km, kt, x);
        let ny = self.dict_len(km, kt, y);
        let same = self.tm.cmp(T_EQ, nx, ny);
        let f = self.imp(e, same);
        self.anchor(e, f);
    }

    fn has_len(self: &mut Self, km: ModuleId, kt: TypeId, r: u32, d: u32) {
        if self.tflag(r, TF_CAPD) {
            return;
        }
        self.tflag_set(r, TF_CAPD);
        let n = self.dict_len(km, kt, d);
        let one = self.tm.int(Num::one(), W_INT, true);
        let ge = self.tm.cmp(T_LE, one, n);
        let f = self.imp(r, ge);
        self.anchor(r, f);
    }

    fn dict_len(self: &mut Self, km: ModuleId, kt: TypeId, d: u32) u32 {
        if !self.dlen_on {
            self.dlen_on = true;
            let ws = replace(&mut self.dhas_wait, Vector::<u32>::new());
            let wt = replace(&mut self.dhas_wty, Vector::<u64>::new());
            for q in 0..wt.len() {
                self.has_len((wt[q] >> 32) as ModuleId, (wt[q] & 0xFFFFFFFFu64) as TypeId, ws[2 * q], ws[2 * q + 1]);
            }
            let es = replace(&mut self.deq_wait, Vector::<u32>::new());
            let et = replace(&mut self.deq_wty, Vector::<u64>::new());
            for q in 0..et.len() {
                self.eq_len(
                    (et[q] >> 32) as ModuleId,
                    (et[q] & 0xFFFFFFFFu64) as TypeId,
                    es[3 * q],
                    es[3 * q + 1],
                    es[3 * q + 2],
                );
            }
        }
        let r = self.sq1(SQ_DLEN, d, W_INT, true);
        if self.tflag(r, TF_SELD) {
            return r;
        }
        self.tflag_set(r, TF_SELD);
        let op = self.sq_of(d);
        let dx = self.tm.at(d);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let mut f = self.tm.cmp(T_LE, z, r);
        if op == SQ_DEMPTY {
            f = self.tm.cmp(T_EQ, r, z);
        } else if op == SQ_DINS || op == SQ_DREM {
            let d0 = self.tm.args[dx.a as usize];
            let k0 = self.tm.args[(dx.a + 1) as usize];
            let n0 = self.dict_len(km, kt, d0);
            let h0 = self.dict_has0(km, kt, d0, k0);
            let one = self.tm.int(Num::one(), W_INT, true);
            let moved = if op == SQ_DINS {
                self.tm.arith(T_ADD, n0, one, W_INT, true)
            } else {
                self.tm.arith(T_SUB, n0, one, W_INT, true)
            };
            let e_same = self.tm.cmp(T_EQ, r, n0);
            let e_moved = self.tm.cmp(T_EQ, r, moved);
            let (if_has, if_not) = if op == SQ_DINS {
                (e_same, e_moved)
            } else {
                (e_moved, e_same)
            };
            let a = self.tm.and(h0, if_has);
            let nh = self.tm.not(h0);
            let b2 = self.tm.and(nh, if_not);
            let g = self.tm.or(a, b2);
            f = self.tm.and(f, g);
        }
        self.anchor(r, f);
        return r;
    }

    fn dict_has0(self: &mut Self, km: ModuleId, kt: TypeId, d: u32, k: u32) u32 {
        let op = self.sq_of(d);
        let dx = self.tm.at(d);
        let known = op == SQ_DEMPTY || (op == SQ_DINS || op == SQ_DREM) && self.tm.args[(dx.a + 1) as usize] == k;
        let r = self.sq2(SQ_DHAS, d, k, W_BOOL, false);
        if known {
            if !self.tflag(r, TF_SELD) {
                self.tflag_set(r, TF_SELD);
                let c = self.tm.boolean(op == SQ_DINS);
                let e = self.tm.cmp(T_EQ, r, c);
                self.anchor(r, e);
            }
            return r;
        }
        if op != SQ_DINS && op != SQ_DREM || self.tflag(r, TF_SELD) {
            return r;
        }
        self.tflag_set(r, TF_SELD);
        let d0 = self.tm.args[dx.a as usize];
        let k0 = self.tm.args[(dx.a + 1) as usize];
        let same = self.key_same(km, kt, k0, k);
        let h0 = self.dict_has(km, kt, d0, k);
        let f = if op == SQ_DINS {
            self.tm.or(same, h0)
        } else {
            let ns = self.tm.not(same);
            self.tm.and(ns, h0)
        };
        let e = self.tm.cmp(T_EQ, r, f);
        self.anchor(r, e);
        return r;
    }

    pub(module) fn dict_get(self: &mut Self, km: ModuleId, kt: TypeId, d: u32, k: u32, w: u16, sg: bool) u32 {
        let op = self.sq_of(d);
        let dx = self.tm.at(d);
        let r = self.sq2(SQ_DGET, d, k, w, sg);
        if op == SQ_DINS && self.tm.args[(dx.a + 1) as usize] == k {
            if !self.tflag(r, TF_SELD) {
                self.tflag_set(r, TF_SELD);
                let e = self.tm.cmp(T_EQ, r, self.tm.args[(dx.a + 2) as usize]);
                self.anchor(r, e);
            }
            return r;
        }
        if op != SQ_DINS && op != SQ_DREM || self.tflag(r, TF_SELD) {
            return r;
        }
        self.tflag_set(r, TF_SELD);
        let d0 = self.tm.args[dx.a as usize];
        let k0 = self.tm.args[(dx.a + 1) as usize];
        let same = self.key_same(km, kt, k0, k);
        let g0 = self.dict_get(km, kt, d0, k, w, sg);
        let e0 = self.tm.cmp(T_EQ, r, g0);
        let f = if op == SQ_DINS {
            let v = self.tm.args[(dx.a + 2) as usize];
            let ev = self.tm.cmp(T_EQ, r, v);
            let a = self.tm.and(same, ev);
            let ns = self.tm.not(same);
            let b = self.tm.and(ns, e0);
            self.tm.or(a, b)
        } else {
            self.tm.or(same, e0)
        };
        self.anchor(r, f);
        return r;
    }

    const fn dict_base(self: &Self, d: u32) u32 {
        let mut x = d;
        for _ in 0..8 {
            let op = self.sq_of(x);
            if op != SQ_DINS && op != SQ_DREM {
                return x;
            }
            x = self.tm.args[self.tm.at(x).a as usize];
        }
        return x;
    }

    fn dict_keys(self: &Self, d: u32, out: &mut Vector<u32>) {
        let mut x = d;
        for _ in 0..8 {
            let op = self.sq_of(x);
            if op != SQ_DINS && op != SQ_DREM {
                return;
            }
            let t = self.tm.at(x);
            let key = self.tm.args[(t.a + 1) as usize];
            if !out.contains(&key) {
                out.push(key);
            }
            x = self.tm.args[t.a as usize];
        }
    }

    pub(module) fn dict_ext(
        self: &mut Self,
        km: ModuleId,
        kt: TypeId,
        e: u32,
        x: u32,
        y: u32,
        kw: u16,
        ksg: bool,
        vw: u16,
        vsg: bool,
    ) {
        if self.tflag(e, TF_SELD) || self.tm.is_true(e) || self.tm.is_false(e) {
            return;
        }
        self.tflag_set(e, TF_SELD);
        if self.dlen_on {
            self.eq_len(km, kt, e, x, y);
        } else {
            self.deq_wait.push(e);
            self.deq_wait.push(x);
            self.deq_wait.push(y);
            self.deq_wty.push(km as u64 << 32 | kt as u64);
        }
        let k = self.tm.var(kw, ksg);
        let hx = self.dict_has(km, kt, x, k);
        let hy = self.dict_has(km, kt, y, k);
        let dh = self.tm.cmp(T_NE, hx, hy);
        let gx = self.dict_get(km, kt, x, k, vw, vsg);
        let gy = self.dict_get(km, kt, y, k, vw, vsg);
        let dg = self.tm.cmp(T_NE, gx, gy);
        let dv = self.tm.and(hx, dg);
        let o = self.tm.or(dh, dv);
        let mut f0 = self.tm.or(e, o);
        let mut ks = Vector::<u32>::new();
        self.dict_keys(x, &mut ks);
        self.dict_keys(y, &mut ks);
        for i in 0..ks.len() {
            for j in i + 1..ks.len() {
                let ai = self.key_same(km, kt, ks[i], k);
                let aj = self.key_same(km, kt, ks[j], k);
                let both = self.tm.and(ai, aj);
                let cij = self.key_same(km, kt, ks[i], ks[j]);
                let cji = self.key_same(km, kt, ks[j], ks[i]);
                let c = self.tm.and(cij, cji);
                let nb = self.tm.not(both);
                let law = self.tm.or(nb, c);
                f0 = self.tm.and(f0, law);
                let same = self.tm.cmp(T_EQ, ai, aj);
                let ncij = self.tm.not(cij);
                let ncji = self.tm.not(cji);
                let l2 = self.tm.or(ncij, same);
                let l3 = self.tm.or(ncji, same);
                f0 = self.tm.and(f0, l2);
                f0 = self.tm.and(f0, l3);
            }
        }
        let bx = self.dict_base(x);
        let by = self.dict_base(y);
        for q in 0..2 {
            let b = if q == 0 {
                bx
            } else {
                by
            };
            if q == 1 && by == bx {
                break;
            }
            let hw = self.dict_has(km, kt, b, k);
            let gw = self.dict_get(km, kt, b, k, vw, vsg);
            for i in 0..ks.len() {
                let sa = self.key_same(km, kt, ks[i], k);
                let nsa = self.tm.not(sa);
                let ha = self.dict_has(km, kt, b, ks[i]);
                let eh = self.tm.cmp(T_EQ, ha, hw);
                let ga = self.dict_get(km, kt, b, ks[i], vw, vsg);
                let eg = self.tm.cmp(T_EQ, ga, gw);
                let nha = self.tm.not(ha);
                let lg = self.tm.or(nha, eg);
                let both = self.tm.and(eh, lg);
                let law = self.tm.or(nsa, both);
                f0 = self.tm.and(f0, law);
            }
        }
        self.seqwit.insert(e, f0);
        self.dictw.insert(e, kw as u64 << 18 | pick(ksg, 1u64 << 17, 0u64) | vw as u64 << 1 | pick(vsg, 1u64, 0u64));
        self.dictk.insert(e, km as u64 << 32 | kt as u64);
        self.seqeqs.push(e);
        self.seqeqs.push(x);
        self.seqeqs.push(y);
    }

    pub(module) fn dict_types(self: &Self, m: ModuleId, ty: TypeId) (TypeId, TypeId) {
        if ty == TYPE_NONE || self.dictd == NODE_NONE {
            return TYPE_NONE, TYPE_NONE;
        }
        let mut t = ty;
        let a = self.ast_of(m);
        for _k in 0..4 {
            if a.type_at(t).kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            t = a.type_at(t).as_data.elem;
        }
        let y = a.type_at(t);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return TYPE_NONE, TYPE_NONE;
        }
        let inst = a.instance(y.as_data.inst);
        if inst.module != self.dictm as ModuleId || inst.decl != self.dictd || inst.n < 2 {
            return TYPE_NONE, TYPE_NONE;
        }
        return inst.args[0], inst.args[1];
    }

    pub(module) fn seq_elem(self: &Self, m: ModuleId, ty: TypeId) TypeId {
        if ty == TYPE_NONE || self.seqd == NODE_NONE {
            return TYPE_NONE;
        }
        let mut t = ty;
        let a = self.ast_of(m);
        for _k in 0..4 {
            if a.type_at(t).kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            t = a.type_at(t).as_data.elem;
        }
        let y = a.type_at(t);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return TYPE_NONE;
        }
        let inst = a.instance(y.as_data.inst);
        if inst.module != self.seqm as ModuleId || inst.decl != self.seqd || inst.n == 0 {
            return TYPE_NONE;
        }
        return inst.args[0];
    }

    fn tag_is(self: &mut Self, m: ModuleId, ty: TypeId, r: u32, v: u32) u32 {
        let vx = self.tm.at(v);
        if vx.op != T_AGG || vx.k_ix == 0 {
            return NONE;
        }
        let (dm, dn) = self.decl_of(m, ty);
        if dn == NODE_NONE {
            return NONE;
        }
        let vi = (self.tm.num(&vx) - Num::one()).to_i64();
        let mut tag = vi;
        let mut neg = false;
        if self.enum_explicit_cached(dm, dn) && !lay::variant_tag(self.pkg(), dm, dn, vi, &mut tag, &mut neg) {
            return NONE;
        }
        let t = self.tm.make0(T_TAG, r, 0, 32, neg);
        let kt = self.tm.int(wide(tag), 32, neg);
        return self.tm.cmp(T_EQ, t, kt);
    }

    pub(module) fn variant_parts(self: &mut Self, m: ModuleId, ty: TypeId, r: u32, v: u32) u32 {
        let mut f = self.tag_is(m, ty, r, v);
        if f == NONE {
            return NONE;
        }
        let vx = self.tm.at(v);
        let vi = (self.tm.num(&vx) - Num::one()).to_i64();
        let down = self.tm.make_k(T_DOWN, r, 0, W_OTHER, false, wide(vi));
        for j in 0..vx.b {
            let mv = self.tm.args[(vx.a + j) as usize];
            let mt = self.tm.at(mv);
            let key = self.tm.int(wide(j), 64, false);
            let s = self.sel(down, key, mt.w, mt.sg);
            let e = self.tm.cmp(T_EQ, s, mv);
            f = self.tm.and(f, e);
        }
        return f;
    }

    pub(module) fn sq_kind(self: &Self, cb: &ir::CoreBody, cm: ModuleId, t: &ir::Terminator) u64 {
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return 0;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let nm = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        let (rm, rd) = if t.args_len != 0 {
            self.decl_of(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty)
        } else {
            (0 as ModuleId, NODE_NONE)
        };
        let (om, od) = if t.dests_len == 1 {
            self.decl_of(cm, cb.place(cb.dest_arg(t.dests_start as usize)).ty)
        } else {
            (0 as ModuleId, NODE_NONE)
        };
        if nm == "view" && d.module == self.vecl.mid && self.vecl.node != NODE_NONE {
            return pick(self.m == self.vecl.mid, 0u64, SQ_VIEW);
        }
        if nm == "view" && d.module == self.strl.mid && self.strl.node != NODE_NONE {
            return pick(self.m == self.strl.mid, 0u64, SQ_VIEW);
        }
        if self.dictm >= 0 && d.module == self.dictm as ModuleId {
            if nm == "empty" && om == self.dictm as ModuleId && od == self.dictd {
                return SQ_DEMPTY;
            }
            if rm != self.dictm as ModuleId || rd != self.dictd {
                return 0;
            }
            return if nm == "has" {
                SQ_DHAS
            } else if nm == "get" {
                SQ_DGET
            } else if nm == "insert" {
                SQ_DINS
            } else if nm == "remove" {
                SQ_DREM
            } else if nm == "len" {
                SQ_DLEN
            } else {
                0
            };
        }
        if self.seqm >= 0 && d.module == self.seqm as ModuleId {
            if nm == "view" {
                return SQ_VIEW;
            }
            if nm == "block" {
                return SQ_BLOCK;
            }
            let on_seq = rm == self.seqm as ModuleId && rd == self.seqd;
            if nm == "empty" && om == self.seqm as ModuleId && od == self.seqd {
                return SQ_EMPTY;
            }
            if !on_seq {
                return 0;
            }
            return if nm == "len" {
                SQ_LEN
            } else if nm == "index" {
                SQ_AT
            } else if nm == "push" {
                SQ_PUSH
            } else if nm == "update" {
                SQ_UPD
            } else if nm == "subrange" {
                SQ_SUB
            } else if nm == "take" {
                SQ_TAKE
            } else if nm == "skip" {
                SQ_SKIP
            } else if nm == "concat" {
                SQ_CAT
            } else {
                0
            };
        }
        let mp = self.pkg().modules.at(d.module as usize).path.as_str();
        if !mp.starts_with("std::") && !mp.starts_with("__std::") {
            return 0;
        }
        let vec = rm == self.vecl.mid && rd == self.vecl.node && rd != NODE_NONE;
        if rm == self.strv.mid && rd == self.strv.node && rd != NODE_NONE {
            return if nm == "len" {
                VK_LEN
            } else if nm == "index" {
                VK_INDEX
            } else if nm == "index_range" {
                VK_RANGE
            } else if nm == "ptr" && t.args_len == 1 {
                VK_SPTR
            } else {
                0
            };
        }
        if vec {
            if self.m == self.vecl.mid && self.owner.module == d.module && self.owner.node == d.node {
                return 0;
            }
            return if nm == "index" || nm == "at" {
                VK_INDEX
            } else if nm == "index_mut" {
                VK_INDEX_MUT
            } else if nm == "as_slice" || nm == "as_mut_slice" {
                VK_AS_SLICE
            } else if nm == "index_range" {
                VK_RANGE
            } else if nm == "index_range_mut" {
                VK_RANGE_MUT
            } else {
                0
            };
        }
        let view = rd != NODE_NONE && (rm == self.smut.mid && rd == self.smut.node || rm == self.slice.mid && rd == self.slice.node);
        if view && nm == "index_mut" && rm == self.smut.mid && rd == self.smut.node {
            return VK_SINDEX_MUT;
        }
        if view && nm == "len" {
            return VK_SLEN;
        }
        if view && (nm == "as_ptr" || nm == "as_mut_ptr") {
            return VK_SPTR;
        }
        if view && nm == "as_slice" && rm == self.smut.mid && rd == self.smut.node {
            return VK_SHARE;
        }
        if view && (nm == "index" || nm == "get" || nm == "at") {
            return VK_SINDEX;
        }
        if view && nm == "index_range" {
            return VK_RANGE;
        }
        if view && nm == "index_range_mut" && rm == self.smut.mid && rd == self.smut.node {
            return VK_RANGE_MUT;
        }
        return 0;
    }

    fn recv_cont(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) (u32, u32) {
        let v = self.recv_value(b, b.module, &mut path.state, t, false);
        if v == NONE {
            return NONE, NONE;
        }
        let mut ty = b.operand(b.oper_arg(t.args_start as usize)).ty;
        let a = self.ast_of(b.module);
        if a.type_at(ty).kind == TypeKind::TYPE_REFERENCE || a.type_at(ty).kind == TypeKind::TYPE_POINTER {
            ty = a.type_at(ty).as_data.elem;
        }
        let (dm, dd) = self.decl_of(b.module, ty);
        if dd == NODE_NONE {
            return NONE, NONE;
        }
        if dm == self.slice.mid && dd == self.slice.node || dm == self.smut.mid && dd == self.smut.node {
            let ep = self.slice_ep(b.module, ty, &path.state);
            return self.sq1(SQ_SLEN, v, self.pw, false), self.view_s(v, ep);
        }
        if dm == self.vecl.mid && dd == self.vecl.node {
            self.vec_fields(v);
        }
        if dm == self.vecl.mid && dd == self.vecl.node || dm == self.strl.mid && dd == self.strl.node || dm == self.strv.mid && dd == self.strv.node {
            return self.vlen(v, self.pw, false), self.view_v(v);
        }
        if dm == self.arrl.mid && dd == self.arrl.node {
            let (rm, rt) = self.resolve(b.module, ty);
            let ry = *self.ast_of(rm).type_at(rt);
            if ry.kind == TypeKind::TYPE_INSTANCE {
                let inst = self.ast_of(rm).instance(ry.as_data.inst);
                if inst.n >= 2 {
                    let n = self.const_type_term(rm, inst.args[1]);
                    if n != NONE {
                        return n, NONE;
                    }
                }
            }
        }
        return NONE, NONE;
    }

    pub(module) fn vec_inv(self: &Self) bool {
        let a = self.ast_of(self.vecl.mid);
        let (cs, ce) = a.contracts_of(self.vecl.node);
        return ce > cs;
    }

    pub(module) fn vec_fields(self: &mut Self, v: u32) {
        if self.m != self.vecl.mid || v == NONE || self.vdef.contains_key(&v) || !self.vec_inv() {
            return;
        }
        let a = self.ast_of(self.vecl.mid);
        let ms = a.ext(self.vecl.node).aggregate.members;
        let (mut ip, mut il) = (-1i64, -1i64);
        for j in 0..ms.len {
            let mn = a.at_const(a.list(ms)[j as usize]);
            if mn.kind != NodeKind::NODE_FIELD {
                continue;
            }
            let nm = self.text(self.vecl.mid, a.at_const(mn.as_data.field.name).span);
            if nm == "ptr" {
                ip = j;
            } else if nm == "len" {
                il = j;
            }
        }
        if ip < 0 || il < 0 {
            return;
        }
        let ok = self.tm.int(wide(ip) + Num::one().shl(OWN_KEY_SHIFT), 64, false);
        let blk = self.tm.sel(v, ok, W_OTHER, false);
        let lk = self.tm.int(wide(il), 64, false);
        let n = self.tm.sel(v, lk, self.pw, false);
        let z0 = self.tm.int(Num::zero(), W_INT, true);
        let view = self.seq_make3(SQ_SUB, blk, z0, n);
        self.vdef.insert(v, view);
    }

    pub(module) fn bounds_check(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        let sbk = inl::std_bounds_kind(self.pkg(), t.callee, t.args_len);
        let k = self.sq_kind(b, b.module, t);
        let sq_elem = k == VK_INDEX || k == VK_SINDEX || k == VK_INDEX_MUT || k == VK_SINDEX_MUT;
        let sq_range = k == VK_RANGE || k == VK_RANGE_MUT;
        let is_sq = (sq_elem || sq_range) && t.args_len == 2;
        if !is_sq && sbk == ir::SBK_NONE {
            return;
        }
        let (n, _view) = self.recv_cont(b, path, t);
        if n == NONE {
            return;
        }
        let c = if sbk == ir::SBK_STR_SLICE {
            let lo = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            let hi = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 2) as usize), false);
            if !self.tm.is_int(lo) || !self.tm.is_int(hi) {
                return;
            }
            let l1 = self.tm.cmp(T_LE, lo, hi);
            let h1 = self.tm.cmp(T_LE, hi, n);
            self.tm.and(l1, h1)
        } else if sq_elem || sbk == ir::SBK_ELEM_PTR || sbk == ir::SBK_ARR_ELEM_PTR || sbk == ir::SBK_STR_BYTE_AT || sbk == ir::SBK_ELEM_SET || sbk == ir::SBK_SLICE_SET || sbk == ir::SBK_ARR_SET {
            let x = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            if !self.tm.is_int(x) {
                return;
            }
            self.tm.cmp(T_LT, x, n)
        } else {
            let x = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            let (lo, hi, inc) = self.range_parts(x);
            if lo == NONE {
                return;
            }
            let l1 = self.tm.cmp(T_LE, lo, hi);
            let h1 = self.tm.cmp(T_LE, hi, n);
            let ex = self.tm.and(l1, h1);
            let h2 = self.tm.cmp(T_LT, hi, n);
            let one = self.tm.int(Num::one(), W_INT, true);
            let hi1 = self.tm.arith(T_ADD, hi, one, W_INT, true);
            let l2 = self.tm.cmp(T_LE, lo, hi1);
            let incl = self.tm.and(h2, l2);
            let a = self.tm.and(self.tm.not(inc), ex);
            let bb = self.tm.and(inc, incl);
            self.tm.or(a, bb)
        };
        if sbk != ir::SBK_NONE && b as *const ir::CoreBody == self.b && path.blk <= ir::FACT_CALL_MASK {
            self.note_check(true, ir::FACT_CALL_BOUNDS | path.blk, &path.pc, c);
        }
        if (self.in_ghost || self.no_panic) && (is_sq || !self.has_clause(t.callee, CT_PANICS)) {
            let key = pick(self.in_ghost, OB_GHOST, OB_PANIC) << 56 | 3 << 53 | t.span.start as u64;
            self.oblige_str(
                &path.pc,
                c,
                key,
                t.span,
                "cannot prove that this index is in bounds",
                pick(self.in_ghost, "ghost code never runs: each of its checks is an obligation", NO_PANIC_NOTE),
            );
        }
        if !path.pc.contains(&c) {
            path.pc.push(c);
        }
    }

    fn range_parts(self: &mut Self, r: u32) (u32, u32, u32) {
        if r == NONE || self.tm.at(r).w != W_OTHER {
            return NONE, NONE, NONE;
        }
        let k0 = self.tm.int(Num::zero(), 64, false);
        let k1 = self.tm.int(Num::one(), 64, false);
        let k2 = self.tm.int(wide(2), 64, false);
        let lo = self.sel(r, k0, self.pw, false);
        let hi = self.sel(r, k1, self.pw, false);
        let inc = self.sel(r, k2, W_BOOL, false);
        return lo, hi, inc;
    }

    fn recv_value(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        let oid = cb.oper_arg(t.args_start as usize);
        let op = cb.operand(oid);
        if self.autoref(cb, cm, t, 0) {
            return self.read_place(cb, cm, state, op.data, all);
        }
        let x = self.operand(cb, cm, state, oid, all);
        let y = self.ast_of(cm).type_at(op.ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return self.deref(state, x, cm, y.as_data.elem);
        }
        return x;
    }

    fn pointee_w(self: &Self, m: ModuleId, ty: TypeId) (u16, bool) {
        let y = *self.ast_of(m).type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            return self.ty_of(m, y.as_data.elem);
        }
        return W_OTHER, false;
    }

    // Symbolically lowers `std::spec::seq`, `std::spec::dict`, `Vector`, and `Slice` pure query calls
    // (`view`, `empty`, `len`, `at`, `take`/`skip`/`push`/`upd`/`sub`/`cat`, `dict` ops, `vlen`/`sptr`/`index`)
    // into native theory terms (`SEQ_*`, `T_VIEW`, `T_SEL`).
    pub(module) fn sq_value(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        let k = self.sq_kind(cb, cm, t);
        if k == 0 {
            return NONE;
        }
        let rty = if t.dests_len == 1 {
            cb.place(cb.dest_arg(t.dests_start as usize)).ty
        } else {
            TYPE_NONE
        };
        // Phase 1: `Seq::view`, `Seq::empty`, `Dict` queries (`dempty`/`dlen`/`dhas`/`dget`/`dset`/`drem`), and `block`.
        let mut xs = Vector::<u32>::new();
        if k == SQ_VIEW {
            let rt = cb.operand(cb.oper_arg(t.args_start as usize)).ty;
            let v = self.recv_value(cb, cm, state, t, all);
            let (vm, vd) = self.decl_of(cm, rt);
            let vx = self.tm.at(v);
            let slice = vm == self.slice.mid && vd == self.slice.node || vm == self.smut.mid && vd == self.smut.node;
            if vx.op == T_VIEW {
                xs.push(vx.a);
                xs.push(self.tm.int(self.tm.num(&vx), W_NAT, false));
                return self.seq_make(SQ_VIEWA, &xs);
            }
            if slice {
                let ep = self.slice_ep(cm, rt, state);
                return self.view_s(v, ep);
            }
            return self.view_v(v);
        }
        if k == SQ_EMPTY {
            return self.seq_make(SQ_EMPTY, &xs);
        }
        if k == SQ_DEMPTY {
            return self.sq(SQ_DEMPTY, &xs, W_OTHER, false);
        }
        if k == SQ_DLEN {
            let d = self.recv_value(cb, cm, state, t, all);
            let (kt, _vt) = self.dict_types(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty);
            return self.dict_len(cm, kt, d);
        }
        if k >= SQ_DHAS && k <= SQ_DREM {
            let d = self.recv_value(cb, cm, state, t, all);
            let key = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 1) as usize), all);
            let (kt, _vt) = self.dict_types(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty);
            if k == SQ_DHAS {
                return self.dict_has(cm, kt, d, key);
            }
            if k == SQ_DGET {
                let (w, sg) = self.ty_of(cm, rty);
                return self.dict_get(cm, kt, d, key, w, sg);
            }
            xs.push(d);
            xs.push(key);
            if k == SQ_DINS {
                xs.push(self.operand(cb, cm, state, cb.oper_arg((t.args_start + 2) as usize), all));
            }
            return self.sq(k, &xs, W_OTHER, false);
        }
        if k == SQ_BLOCK {
            let op = cb.operand(cb.oper_arg(t.args_start as usize));
            if op.kind != ir::OP_CONST {
                let pl = cb.place(op.data);
                if pl.proj_len != 0 {
                    let fj = pl.proj_len - 1;
                    let pj = cb.proj(pl.proj_start + fj);
                    let bty = self.proj_base_ty(cb, &pl, fj);
                    if self.owned_field(cm, bty, &pj) && (all || self.tracked[pl.base as usize]) {
                        let sv = self.read_prefix(cb, cm, state, &pl, fj, all);
                        let k2 = self.own_key(cm, bty, &pj);
                        return self.sel(sv, k2, W_OTHER, false);
                    }
                }
            }
            return self.tm.var(W_OTHER, false);
        }
        // Phase 2: `Seq` combinators (`len`, `at`, `take`/`skip`, `push`/`upd`/`sub`/`cat`) and `Vector`/`Slice` accessors.
        if k == SQ_LEN {
            let s = self.recv_value(cb, cm, state, t, all);
            return self.seq_len(s);
        }
        if k == SQ_AT {
            let s = self.recv_value(cb, cm, state, t, all);
            let i = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 1) as usize), all);
            let (w, sg) = self.pointee_w(cm, rty);
            let e = self.seq_at(s, i, w, sg);
            let y = *self.ast_of(cm).type_at(rty);
            let ev = pick(w == W_OTHER && y.kind == TypeKind::TYPE_REFERENCE, self.eta(cm, y.as_data.elem, e, 0), e);
            return self.tm.unary(T_REF, ev, W_OTHER, false);
        }
        if (k == SQ_TAKE || k == SQ_SKIP) && t.args_len == 2 {
            let sv = self.recv_value(cb, cm, state, t, all);
            let n = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 1) as usize), all);
            let ni = self.sq_index(n);
            xs.push(sv);
            if k == SQ_TAKE {
                xs.push(self.tm.int(Num::zero(), W_INT, true));
                xs.push(ni);
            } else {
                xs.push(ni);
                xs.push(self.seq_len(sv));
            }
            return self.seq_make(SQ_SUB, &xs);
        }
        if k == SQ_PUSH || k == SQ_UPD || k == SQ_SUB || k == SQ_CAT {
            xs.push(self.recv_value(cb, cm, state, t, all));
            for j in 1..t.args_len {
                let x = self.operand(cb, cm, state, cb.oper_arg((t.args_start + j) as usize), all);
                xs.push(
                    if j == 1 && k != SQ_PUSH && k != SQ_CAT || j == 2 && k == SQ_SUB {
                        self.sq_index(x)
                    } else {
                        x
                    },
                );
            }
            return self.seq_make(k, &xs);
        }
        let v = self.recv_value(cb, cm, state, t, all);
        let (w, sg) = self.ty_of(cm, rty);
        if k == VK_LEN || k == VK_SLEN {
            self.len_cap(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty, v);
        }
        if k == VK_LEN {
            return self.vlen(v, w, sg);
        }
        if k == VK_SPTR {
            return self.sel(v, self.tm.int(Num::zero(), 64, false), W_OTHER, false);
        }
        if k == VK_SLEN || k == VK_SINDEX {
            let vx = self.tm.at(v);
            if k == VK_SLEN {
                if vx.op == T_VIEW {
                    return self.tm.int(self.tm.num(&vx), w, sg);
                }
                let n = self.slice_field(v, true);
                return if w == self.pw && !sg {
                    n
                } else {
                    self.tm.unary(T_CAST, n, w, sg)
                };
            }
            let i = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 1) as usize), all);
            let (ew, esg) = self.pointee_w(cm, rty);
            let e = if vx.op == T_VIEW {
                let key = self.index_key(i);
                self.sel(vx.a, key, ew, esg)
            } else {
                let ep = self.slice_ep(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty, state);
                let view = self.view_s(v, ep);
                self.seq_at(view, i, ew, esg)
            };
            let y = *self.ast_of(cm).type_at(rty);
            let ev = pick(ew == W_OTHER && y.kind == TypeKind::TYPE_REFERENCE, self.eta(cm, y.as_data.elem, e, 0), e);
            return self.tm.unary(T_REF, ev, W_OTHER, false);
        }
        if k == VK_INDEX {
            let i = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 1) as usize), all);
            let view = self.view_v(v);
            let (ew, esg) = self.pointee_w(cm, rty);
            let e = self.seq_at(view, i, ew, esg);
            let y = *self.ast_of(cm).type_at(rty);
            let ev = pick(ew == W_OTHER && y.kind == TypeKind::TYPE_REFERENCE, self.eta(cm, y.as_data.elem, e, 0), e);
            return self.tm.unary(T_REF, ev, W_OTHER, false);
        }
        return NONE;
    }

    pub(module) fn seq_make1(self: &mut Self, op: u64, a: u32) u32 {
        if a != NONE {
            let xs: [u32; 1] = [a];
            return self.seq_make_s(op, xs[0..1]);
        }
        let empty: []u32 = [];
        return self.seq_make_s(op, empty);
    }

    pub(module) fn view_defs(self: &mut Self, f: u32, depth: u32) {
        let x = self.tm.at(f);
        if x.op == T_AND && depth < 8 {
            self.view_defs(x.a, depth + 1);
            self.view_defs(x.b, depth + 1);
            return;
        }
        if x.op != T_EQ {
            return;
        }
        for side in 0..2 {
            let (v, e) = pick(side == 0, (x.a, x.b), (x.b, x.a));
            if self.sq_of(v) == SQ_VIEWV {
                let ov = self.tm.args[self.tm.at(v).a as usize];
                if !self.vdef.contains_key(&ov) && self.sq_of(e) != SQ_VIEWV {
                    self.vdef.insert(ov, e);
                }
                return;
            }
            if self.sq_of(v) == SQ_VIEWS {
                let a = self.tm.at(v).a;
                let key = self.tm.args[a as usize] as u64 << 32 | self.tm.args[(a + 1) as usize] as u64;
                if !self.sdef.contains_key(&key) && self.sq_of(e) != SQ_VIEWS {
                    self.sdef.insert(key, e);
                }
                return;
            }
        }
    }

    pub(module) fn view_v(self: &mut Self, v: u32) u32 {
        if let Some(d) = self.vdef.get(&v) {
            return *d;
        }
        return self.seq_make1(SQ_VIEWV, v);
    }

    pub(module) fn slice_ep(self: &mut Self, m: ModuleId, ty: TypeId, state: &Vector<u32>) u32 {
        let (dm, dd) = self.decl_of(m, ty);
        if dd != NODE_NONE && dm == self.smut.mid && dd == self.smut.node {
            return state[state.len() - 1];
        }
        return self.tm.boolean(false);
    }

    pub(module) fn view_s(self: &mut Self, xs: u32, ep: u32) u32 {
        self.fp_bad = self.fp_bad || self.fp_col;
        if let Some(d) = self.sdef.get(&(xs as u64 << 32 | ep as u64)) {
            return *d;
        }
        let a: [u32; 2] = [xs, ep];
        return self.seq_make_s(SQ_VIEWS, a[0..2]);
    }

    pub(module) fn vlen(self: &mut Self, v: u32, w: u16, sg: bool) u32 {
        let n = self.sq1(SQ_VLEN, v, self.pw, false);
        if !self.tflag(n, TF_SELD) {
            self.tflag_set(n, TF_SELD);
            let view = self.view_v(v);
            let m = self.seq_len(view);
            let f = self.tm.cmp(T_EQ, n, m);
            self.anchor(n, f);
        }
        if w == self.pw && !sg {
            return n;
        }
        return self.tm.unary(T_CAST, n, w, sg);
    }

    pub(module) fn recv_target(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
    ) u32 {
        let r = self.recv_ref(cb, cm, state, t);
        if r == NONE {
            return NONE;
        }
        return self.ref_target(r);
    }

    pub(module) fn recv_ref(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
    ) u32 {
        let oid = cb.oper_arg(t.args_start as usize);
        let op = cb.operand(oid);
        if op.kind == ir::OP_CONST {
            return NONE;
        }
        let p = cb.place(op.data);
        if self.autoref(cb, cm, t, 0) {
            return self.place_ref(cb, cm, state, &p);
        }
        let x = self.operand(cb, cm, state, oid, false);
        if self.tm.at(x).op == T_MREF || self.tm.at(x).op == T_PREF {
            return x;
        }
        return NONE;
    }

    pub(module) fn sq_effect(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) bool {
        let k = self.sq_kind(b, b.module, t);
        if k != VK_INDEX_MUT && k != VK_AS_SLICE && k != VK_SINDEX_MUT && k != VK_SHARE && k != VK_RANGE && k != VK_RANGE_MUT {
            return false;
        }
        let cm = b.module;
        let dest = if t.dests_len == 1 {
            b.dest_arg(t.dests_start as usize)
        } else {
            ir::IR_NONE
        };
        if k == VK_SINDEX_MUT {
            let s = self.recv_value(b, cm, &mut path.state, t, false);
            let i = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            let i2 = self.sq_index(i);
            let r = self.sq2(SQ_SEREF, s, i2, W_OTHER, false);
            if dest != ir::IR_NONE {
                self.write_place(b, cm, &mut path.state, dest, r, false);
            }
            return true;
        }
        if k == VK_SHARE {
            if dest == ir::IR_NONE {
                return true;
            }
            let sv = self.recv_value(b, cm, &mut path.state, t, false);
            let ov = self.view_s(sv, path.state[path.state.len() - 1]);
            let xs = self.fresh(cm, b.place(dest).ty);
            self.sdef.insert(xs as u64 << 32 | self.tm.boolean(false) as u64, ov);
            let sl = self.sq1(SQ_SLEN, xs, self.pw, false);
            let ol = self.sq1(SQ_SLEN, sv, self.pw, false);
            path.pc.push(self.tm.cmp(T_EQ, sl, ol));
            self.write_place(b, cm, &mut path.state, dest, xs, false);
            return true;
        }
        if k == VK_RANGE || k == VK_RANGE_MUT {
            if dest == ir::IR_NONE {
                return true;
            }
            let dty = b.place(dest).ty;
            let xs = self.fresh(cm, dty);
            let (n, view) = self.recv_cont(b, path, t);
            let r = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            let (lo, hi0, inc) = self.range_parts(r);
            if n != NONE && lo != NONE && (self.tm.is_false(inc) || self.tm.is_true(inc)) {
                let hi = if self.tm.is_true(inc) {
                    let one = self.tm.int(Num::one(), W_INT, true);
                    self.tm.arith(T_ADD, hi0, one, W_INT, true)
                } else {
                    hi0
                };
                let sl = self.sq1(SQ_SLEN, xs, self.pw, false);
                let d = self.tm.arith(T_SUB, hi, lo, W_INT, true);
                path.pc.push(self.tm.cmp(T_EQ, sl, d));
                let slo = self.sq_index(lo);
                let shi = self.sq_index(hi);
                let sub = self.seq_make3(SQ_SUB, view, slo, shi);
                let ep = self.slice_ep(cm, dty, &path.state);
                self.sdef.insert(xs as u64 << 32 | ep as u64, sub);
            }
            self.write_place(b, cm, &mut path.state, dest, xs, false);
            if k == VK_RANGE_MUT {
                let tg = self.recv_target(b, cm, &mut path.state, t);
                if tg != NONE {
                    self.escape(tg);
                }
            }
            return true;
        }
        if k == VK_AS_SLICE {
            if dest == ir::IR_NONE {
                return true;
            }
            let tg = self.recv_target(b, cm, &mut path.state, t);
            let cv = self.recv_value(b, cm, &mut path.state, t, false);
            let mut rty = b.operand(b.oper_arg(t.args_start as usize)).ty;
            if self.ast_of(cm).type_at(rty).kind == TypeKind::TYPE_REFERENCE {
                rty = self.ast_of(cm).type_at(rty).as_data.elem;
            }
            let (rdm, rdd) = self.decl_of(cm, rty);
            if rdd != NODE_NONE && rdm == self.vecl.mid && rdd == self.vecl.node {
                self.vec_fields(cv);
            }
            let ov = self.view_v(cv);
            let xs = self.fresh(cm, b.place(dest).ty);
            let ep = self.slice_ep(cm, b.place(dest).ty, &path.state);
            self.sdef.insert(xs as u64 << 32 | ep as u64, ov);
            let sl = self.sq1(SQ_SLEN, xs, self.pw, false);
            let ol = self.seq_len(ov);
            path.pc.push(self.tm.cmp(T_EQ, sl, ol));
            self.write_place(b, cm, &mut path.state, dest, xs, false);
            let (dm, dd) = self.decl_of(cm, b.place(dest).ty);
            let rpl = b.operand(b.oper_arg(t.args_start as usize)).data;
            let member = self.autoref(b, cm, t, 0) && member_of_ref(b, rpl);
            if member && dd != NODE_NONE && dm == self.smut.mid && dd == self.smut.node && rdd != NODE_NONE && rdm == self.vecl.mid && rdd == self.vecl.node {
                self.links.push(rpl as u64 << 32 | xs as u64);
                if tg != NONE {
                    self.escape_as(tg, NONE);
                }
            } else if tg != NONE && dd != NODE_NONE && dm == self.smut.mid && dd == self.smut.node {
                self.escape_as(tg, xs);
            }
            return true;
        }
        let rr = self.recv_ref(b, cm, &mut path.state, t);
        if rr == NONE {
            return false;
        }
        let old = self.ref_get(&path.state, rr);
        if old == NONE {
            return false;
        }
        if k == VK_INDEX_MUT {
            let i = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            let i2 = self.sq_index(i);
            let r = self.sq2(SQ_EREF, rr, i2, W_OTHER, false);
            if dest != ir::IR_NONE {
                self.write_place(b, cm, &mut path.state, dest, r, false);
            }
            return true;
        }
        return false;
    }

    pub(module) fn handoff_arg(self: &Self, b: &ir::CoreBody, oi: u32) bool {
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            for j in 0..t.args_len {
                if b.oper_arg((t.args_start + j) as usize) != oi {
                    continue;
                }
                let cb = switch self.contract_body(self.contract_of(t.callee)) {
                    Some(b0) => b0,
                    None => {
                        return false;
                    },
                };
                for k in 0..cb.blocks_len() {
                    let u = cb.block(k as u32).term;
                    if u.kind != ir::TM_CALL || u.args_len == 0 || !(self.is_pre(u.callee, 0) || self.is_pre(
                        u.callee,
                        1,
                    )) {
                        continue;
                    }
                    let a0 = cb.operand(cb.oper_arg(u.args_start as usize));
                    if a0.kind != ir::OP_CONST && cb.place(a0.data).base == cb.returns + j {
                        return true;
                    }
                }
            }
        }
        return false;
    }
}
