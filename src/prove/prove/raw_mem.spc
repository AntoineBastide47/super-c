// Unions, layout size/align terms, raw-pointer arithmetic and byte memory operations,
// allocation/call events, cell refresh, and parameter-view/ownership tracking.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import ir::core as ir;
import std::collections::heap as hp;
import ir::facts as fx;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::rvalues as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

// Flattened leaf field descriptor (`off` byte offset, `size`, scalar width `w`) inside a union
// overlay so writes to one union variant invalidate overlapping leaves in sibling variants.
@derive(Copy)
struct UnionLeaf {
    off: i64,
    size: u32,
    w: u16,
    k0: u32, // start index in key-path pool
    kn: u32, // length of key-path
}

extend Prover {
    fn global_alloc(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let g = self.globall;
        if g.node == NODE_NONE {
            return false;
        }
        if t.recv != TYPE_NONE {
            let (m2, t2) = self.resolve(b.module, t.recv);
            let (dm, dd) = self.decl_of(m2, t2);
            if dm == g.mid && dd == g.node {
                return true;
            }
        }
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        let (dm, dd) = self.decl_of(d.module, a.type_of(a.ext(c).extend_def.target_type));
        return dm == g.mid && dd == g.node;
    }

    pub(module) fn alloc_call(self: &Self, d: DefId) u32 {
        let nm = self.iface_method(d, &self.walloc);
        return if nm == "alloc" {
            AK_ALLOC
        } else if nm == "realloc" {
            AK_REALLOC
        } else if nm == "dealloc" {
            AK_DEALLOC
        } else {
            AK_NONE
        };
    }

    pub(module) fn null_const(self: &Self, cb: &ir::CoreBody, cm: ModuleId, c: &ir::Constant, ty: TypeId) bool {
        let cty = pick(ty != TYPE_NONE, ty, c.ty);
        if cty != TYPE_NONE {
            return self.ast_of(cm).type_at(cty).kind == TypeKind::TYPE_POINTER;
        }
        let sm = pick(c.item.node != NODE_NONE, c.item.module, cb.module);
        return c.raw.end == c.raw.start + 4 && self.text(sm, c.raw) == "null";
    }

    fn member_sizes(self: &mut Self, m: ModuleId, ty: TypeId, t: u32) {
        let y = *self.ast_of(m).type_at(ty);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return;
        }
        let (dm, dn) = self.decl_of(m, ty);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast {
            return;
        }
        let da = self.ast_of(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return;
        }
        let ag = da.ext_agg(dn);
        if ag.is_union || ag.is_tuple || ag.members.len as u64 > ETA_MAX {
            return;
        }
        let mut mts = Vector::<TypeId>::with_capacity(ag.members.len as usize);
        for j in 0..ag.members.len {
            mts.push(da.member_ty(da.list(ag.members)[j as usize]));
        }
        let mut gens = Vector::<NodeId>::with_capacity(ag.generics.len as usize);
        for j in 0..ag.generics.len {
            gens.push(da.list(ag.generics)[j as usize]);
        }
        let mut binds = self.subst.clone();
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(m).instance(y.as_data.inst);
            if it.n as usize != gens.len() {
                return;
            }
            for j in 0..gens.len() {
                binds.push(dm as u64 << 32 | gens[j] as u64);
                binds.push(m as u64 << 32 | it.args[j] as u64);
            }
        }
        let mut f = self.tm.boolean(true);
        let outer = replace(&mut self.subst, binds);
        for j in 0..mts.len() {
            let s = self.size_term(dm, mts[j]);
            if self.tm.at(s).op != T_INT {
                f = self.tm.and(f, self.tm.cmp(T_LE, s, t));
            }
        }
        self.subst = outer;
        if !self.tm.is_true(f) {
            self.anchor(t, f);
        }
    }

    pub(module) fn size_term(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        let (rm, rt) = self.resolve(m, ty);
        let l = self.lsv.layout(rm, rt);
        if l.ok {
            return self.tm.int(wide(l.size as i64), self.pw, false);
        }
        let none = Vector::<u32>::new();
        let key = skey_mix(9, self.layout_key(rm, rt, 0));
        let t = self.tm.call(key, &none, self.pw, false);
        if !self.tflag(t, TF_SELD) {
            self.tflag_set(t, TF_SELD);
            let imax = self.tm.int(wide(((1u64 << self.pw - 1) - 1) as i64), self.pw, false);
            let f = self.tm.cmp(T_LE, t, imax);
            self.anchor(t, f);
            self.member_sizes(rm, rt, t);
        }
        return t;
    }

    pub(module) fn align_term(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        let (rm, rt) = self.resolve(m, ty);
        let l = self.lsv.layout(rm, rt);
        if l.ok {
            return self.tm.int(wide(l.align as i64), self.pw, false);
        }
        let none = Vector::<u32>::new();
        let key = skey_mix(15, self.layout_key(rm, rt, 0));
        let t = self.tm.call(key, &none, self.pw, false);
        if !self.tflag(t, TF_SELD) {
            self.tflag_set(t, TF_SELD);
            let mut lo: u64 = 1;
            let mut mts = Vector::<u64>::new();
            self.member_types(rm, rt, &mut mts);
            for j in 0..mts.len() {
                let ml = self.lsv.layout((mts[j] >> 32) as ModuleId, (mts[j] & 0xFFFFFFFFu64) as TypeId);
                if ml.ok && ml.align > lo {
                    lo = ml.align;
                }
            }
            let lo_t = self.tm.int(wide(lo as i64), self.pw, false);
            let mut f = self.tm.cmp(T_LE, lo_t, t);
            for wi in 0..2 {
                let (w, sg) = if wi == 0 {
                    (self.pw, false)
                } else {
                    (W_INT, true)
                };
                let one_w = self.tm.int(Num::one(), w, sg);
                let t1 = self.tm.arith(T_SUB, t, one_w, w, sg);
                let low = self.tm.arith(T_BAND, t, t1, w, sg);
                let z = self.tm.int(Num::zero(), w, sg);
                f = self.tm.and(f, self.tm.cmp(T_EQ, low, z));
            }
            self.anchor(t, f);
        }
        return t;
    }

    pub(module) fn ptr_addr(self: &mut Self, p: u32) u32 {
        let mut xs = Vector::<u32>::new();
        xs.push(p);
        let r = self.tm.call(skey_mix(18, 0), &xs, self.pw, false);
        if !self.tflag(r, TF_PTRD) {
            self.tflag_set(r, TF_PTRD);
            let nl = self.null_ptr();
            let isn = self.tm.cmp(T_EQ, p, nl);
            let z = self.tm.int(Num::zero(), self.pw, false);
            let az = self.tm.cmp(T_EQ, r, z);
            let mut f = self.tm.cmp(T_EQ, isn, az);
            let px = self.tm.at(p);
            if px.op != T_CALL || px.b != 1 || self.tm.num(&px) != u64_val(skey_mix(17, 0)) {
                let mut ys = Vector::<u32>::new();
                ys.push(r);
                let back = self.tm.call(skey_mix(17, 0), &ys, W_OTHER, false);
                f = self.tm.and(f, self.tm.cmp(T_EQ, back, p));
            }
            self.anchor(r, f);
        }
        return r;
    }

    // Runtime pointer arithmetic stays inside its object (non-null, non-wrapping); ghost code
    // never executes, so `ghost_blk` emits no in-bounds/non-null offset facts.
    pub(module) fn ptr_offset(self: &mut Self, op: u8, p: u32, n: u32, es: u32) u32 {
        let mut xs = Vector::<u32>::new();
        xs.push(p);
        xs.push(n);
        xs.push(es);
        let r = self.tm.call(skey_mix(16, op), &xs, W_OTHER, false);
        if !self.tflag(r, TF_PTRD) && !self.ghost_blk {
            self.tflag_set(r, TF_PTRD);
            let nl = self.null_ptr();
            let a = self.tm.cmp(T_EQ, p, nl);
            let c = self.tm.cmp(T_NE, r, nl);
            let nn = self.tm.or(a, c);
            let ar = self.ptr_addr(r);
            let ap = self.ptr_addr(p);
            let wr = self.widened(ar, W_INT, true);
            let wp = self.widened(ap, W_INT, true);
            let wn = self.widened(n, W_INT, true);
            let we = self.widened(es, W_INT, true);
            let mut f = if wr != NONE && wp != NONE && wn != NONE && we != NONE {
                let d = self.tm.arith(T_MUL, wn, we, W_INT, true);
                let s = self.tm.arith(op, wp, d, W_INT, true);
                let at = self.tm.cmp(T_EQ, wr, s);
                self.tm.and(nn, at)
            } else {
                nn
            };
            let xn = self.tm.at(n);
            let xe = self.tm.at(es);
            if xn.w == self.pw && !xn.sg && xe.w == self.pw && !xe.sg {
                let d = self.tm.arith(T_MUL, n, es, self.pw, false);
                let s = self.tm.arith(op, ap, d, self.pw, false);
                f = self.tm.and(f, self.tm.cmp(T_EQ, ar, s));
            }
            self.anchor(r, f);
        }
        return r;
    }

    pub(module) fn ptr_at(self: &mut Self, a: u32) u32 {
        let x = self.tm.at(a);
        if x.op == T_CALL && x.b == 1 && self.tm.num(&x) == u64_val(skey_mix(18, 0)) {
            return self.tm.args[x.a as usize];
        }
        let mut xs = Vector::<u32>::new();
        xs.push(a);
        let r = self.tm.call(skey_mix(17, 0), &xs, W_OTHER, false);
        if !self.tflag(r, TF_PTRD) {
            self.tflag_set(r, TF_PTRD);
            let ar = self.ptr_addr(r);
            let f = self.tm.cmp(T_EQ, ar, a);
            self.anchor(r, f);
        }
        return r;
    }

    pub(module) fn type_key(self: &Self, m: ModuleId, ty: TypeId, depth: u32) u64 {
        let (rm, rt) = self.resolve(m, ty);
        if rt == TYPE_NONE || depth > 6 {
            return skey_mix(rm, rt);
        }
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_GENERIC {
            return skey_mix(10, y.module as u64 << 32 | y.as_data.decl as u64);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            let mut k = skey_mix(11, it.module as u64 << 32 | it.decl as u64);
            for i in 0..it.n {
                k = skey_mix(k, self.type_key(rm, it.args[i as usize], depth + 1));
            }
            return k;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return skey_mix(
                skey_mix(12, y.kind as u64 << 8 | y.qualifier as u64),
                self.type_key(rm, y.as_data.elem, depth + 1),
            );
        }
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            return skey_mix(skey_mix(13, y.as_data.arr.len), self.type_key(rm, y.as_data.arr.elem, depth + 1));
        }
        if !y.has_pat() && y.kind == TypeKind::TYPE_BUILTIN {
            return skey_mix(skey_mix(14, 0), y.builtin() as u64);
        }
        if !y.has_pat() && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM) {
            return skey_mix(skey_mix(15, 0), y.module as u64 << 32 | y.as_data.decl as u64);
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = self.ast_of(rm).const_lin_at(y.as_data.inst);
            let mut k = skey_mix(16, l.n as u64);
            k = skey_mix(k, l.k.to_i64() as u64);
            k = skey_mix(k, l.k.shr(64).to_i64() as u64);
            let dv = l.div_of();
            k = skey_mix(k, dv.to_i64() as u64);
            k = skey_mix(k, dv.shr(64).to_i64() as u64);
            for i in 0..l.n {
                let p = l.p[i as usize];
                let c = l.c[i as usize];
                k = skey_mix(k, p.module as u64 << 32 | p.node as u64);
                k = skey_mix(k, c.to_i64() as u64);
                k = skey_mix(k, c.shr(64).to_i64() as u64);
            }
            return k;
        }
        return skey_mix(rm, rt);
    }

    pub(module) fn next_write(self: &mut Self, state: &Vector<u32>, addr: u32, v: u32, cm: ModuleId, ty: TypeId) {
        self.mi_next.set = false;
        self.mi_sub_on = false;
        if self.omi_lend && self.wpc != null {
            let g = self.own_cover(addr, cm, ty);
            let sp = self.wsp;
            self.oblige(
                self.wpc_ref(),
                g,
                OB_TYPE_INV << 56 | INV_SUB_OMI_WRITE << INV_SUB_SHIFT | sp.start as u64,
                sp,
                String::from_str("cannot prove that this write lies outside the blocks a shared parameter lends"),
                String::from_str(
                    "a shared parameter's invariant reads the memory of its blocks: a write lies inside a block a callee gave or a '&mut' parameter or 'requires' named",
                ),
            );
        }
        let mut keys = Vector::<u32>::new();
        let mut tys = Vector::<TypeId>::new();
        let mut sub = Vector::<u64>::new();
        let (root, rt) = if v != NONE && !self.ma_base.is_empty() {
            self.ma_path(addr, cm, ty, &mut keys, &mut tys, &mut sub)
        } else {
            (NONE, 0u64)
        };
        if root == NONE {
            self.mi_next = MiWrite { ptr: addr, val: v, m: cm, ty: ty, set: true };
            return;
        }
        let rm = (rt >> 32) as ModuleId;
        let rty = (rt & 0xFFFFFFFFu64) as TypeId;
        let mut vals = Vector::<u32>::with_capacity(keys.len());
        let outer = replace(&mut self.subst, sub);
        let mut cur = self.deref(state, root, rm, rty);
        for q in 0..keys.len() {
            vals.push(cur);
            let (w, sg) = self.ty_of(rm, tys[q]);
            cur = self.sel(cur, keys[q], w, sg);
        }
        let mut nv = v;
        for q in 0..keys.len() {
            let j = keys.len() - 1 - q;
            nv = self.tm.upd(vals[j], keys[j], nv);
        }
        self.mi_sub = replace(&mut self.subst, outer);
        self.mi_sub_on = true;
        self.mi_next = MiWrite { ptr: root, val: nv, m: rm, ty: rty, set: true };
    }

    fn maddr(self: &mut Self, base: u32, key: u32, m: ModuleId, bty: TypeId, mty: TypeId) u32 {
        let tk = self.tm.int(u64_val(self.layout_key(m, bty, 0)), 64, false);
        let mut xs = Vector::<u32>::with_capacity(3);
        xs.push(base);
        xs.push(key);
        xs.push(tk);
        let r = self.sq(SQ_MADDR, &xs, W_OTHER, false);
        if !self.ma_base.contains_key(&r) {
            self.ma_base.insert(r, m as u64 << 32 | bty as u64);
            self.ma_ty.insert(r, mty);
            self.ma_sub.insert(r, self.subst.clone());
            let (rm, rt) = self.resolve(m, mty);
            let y = *self.ast_of(rm).type_at(rt);
            let n = pick(y.kind == TypeKind::TYPE_ARRAY, self.array_len(rm, rt), -1);
            if n > 0 {
                let s = self.size_term(rm, y.as_data.arr.elem);
                if self.tm.at(s).op != T_INT {
                    let imax = self.tm.int(wide(((1u64 << self.pw - 1) - 1) as i64), W_INT, true);
                    let ws = self.widened(s, W_INT, true);
                    if ws != NONE {
                        let c = self.tm.int(wide(n), W_INT, true);
                        let f = self.tm.cmp(T_LE, self.tm.arith(T_MUL, c, ws, W_INT, true), imax);
                        self.anchor(s, f);
                    }
                }
            }
        }
        return r;
    }

    pub(module) fn maddr_of(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        all: bool,
    ) u32 {
        if p.proj_len < 2 || cb.proj(p.proj_start).kind != ir::PJ_DEREF || !self.raw_ptr_ty(cm, cb.local(p.base).ty) {
            return NONE;
        }
        let mut cur = self.local_val(cb, cm, state, p.base);
        let op = self.tm.at(cur).op;
        if op == T_MREF || op == T_PREF || op == T_REF {
            return NONE;
        }
        let mut ty = cb.proj(p.proj_start).ty;
        for j in 1..p.proj_len {
            let pj = cb.proj(p.proj_start + j);
            let (rm, rt) = self.resolve(cm, ty);
            let yk = self.ast_of(rm).type_at(rt).kind;
            let field = pj.kind == ir::PJ_FIELD && pj.data == ir::IR_NONE && (yk == TypeKind::TYPE_STRUCT || yk == TypeKind::TYPE_INSTANCE && self.field_index(
                cm,
                ty,
                pj.sub,
            ) >= 0);
            let elem = (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) && yk == TypeKind::TYPE_ARRAY && self.ptr_index(
                cb,
                cm,
                p,
                j,
            ) != PI_MEM;
            if !field && !elem {
                return NONE;
            }
            let k = self.proj_key(cb, cm, state, &pj, ty, all);
            cur = self.maddr(cur, k, cm, ty, pj.ty);
            ty = pj.ty;
        }
        return cur;
    }

    pub(module) fn ma_path(
        self: &mut Self,
        a0: u32,
        cm: ModuleId,
        ty: TypeId,
        keys: &mut Vector<u32>,
        tys: &mut Vector<TypeId>,
        sub: &mut Vector<u64>,
    ) (u32, u64) {
        let ek = u64_val(skey_mix(7, 0));
        let ak = u64_val(skey_mix(16, T_ADD));
        let mut a = a0;
        let mut extra = self.tm.int(Num::zero(), 64, false);
        let mut es = NONE;
        let mut elem = false;
        for _d in 0..PTR_DEPTH {
            if let Some(e) = self.ma_res.get(&a) {
                a = *e;
            }
            let x = self.tm.at(a);
            if x.op == T_CALL && self.tm.num(&x) == ek && x.b == 2 {
                let off = self.index_key(self.tm.args[(x.a + 1) as usize]);
                extra = self.tm.arith(T_ADD, extra, off, 64, false);
                elem = true;
            } else if x.op == T_CALL && self.tm.num(&x) == ak && x.b == 3 && (es == NONE || es == self.tm.args[(x.a + 2) as usize]) {
                let off = self.index_key(self.tm.args[(x.a + 1) as usize]);
                extra = self.tm.arith(T_ADD, extra, off, 64, false);
                es = self.tm.args[(x.a + 2) as usize];
            } else {
                break;
            }
            a = self.tm.args[x.a as usize];
        }
        let (bm, mty) = switch self.ma_base.get(&a) {
            Some(v) => ((*v >> 32) as ModuleId, *self.ma_ty.get(&a).unwrap()),
            None => {
                return NONE, 0;
            },
        };
        let lk = self.layout_key(cm, ty, 0);
        let outer = replace(&mut self.subst, self.ma_sub.get(&a).unwrap().clone());
        let mk = self.layout_key(bm, mty, 0);
        let inner = lk != mk;
        let bad = inner && (cm != bm || self.first_key(bm, mty) != lk || elem && self.member_count(bm, mty) != 1) || es != NONE && es != self.size_term(
            bm,
            mty,
        );
        sub.clear_copy();
        sub.extend_copy(&self.subst);
        self.subst = outer;
        if bad {
            return NONE, 0;
        }
        let moved = !(self.tm.ref_at(extra).k_ix == 0) || self.tm.at(extra).op != T_INT;
        let mut ks = Vector::<u32>::new();
        let mut ts = Vector::<TypeId>::new();
        let mut cur = a;
        let mut first = true;
        for _d in 0..PTR_DEPTH * 4 {
            let e = switch self.ma_base.get(&cur) {
                Some(v) => *v,
                None => {
                    break;
                },
            };
            let x = self.tm.at(cur);
            let mut k = self.tm.args[(x.a + 1) as usize];
            if first && (moved || elem) {
                let (rm, rt) = self.resolve(bm, (e & 0xFFFFFFFFu64) as TypeId);
                if self.ast_of(rm).type_at(rt).kind != TypeKind::TYPE_ARRAY {
                    return NONE, 0;
                }
                let k0 = self.index_key(k);
                k = self.tm.arith(T_ADD, k0, extra, 64, false);
            }
            if first && inner {
                ks.push(self.tm.int(Num::zero(), 64, false));
                ts.push(ty);
            }
            first = false;
            ks.push(k);
            ts.push(*self.ma_ty.get(&cur).unwrap());
            cur = self.tm.args[x.a as usize];
            if !self.ma_base.contains_key(&cur) {
                keys.clear_copy();
                tys.clear();
                for q in 0..ks.len() {
                    keys.push(ks[ks.len() - 1 - q]);
                    tys.push(ts[ts.len() - 1 - q]);
                }
                return cur, e;
            }
        }
        return NONE, 0;
    }

    pub(module) fn load_of(self: &mut Self, r: u32, ep: u32, m: ModuleId, ty: TypeId) u32 {
        let (w, sg) = self.ty_of(m, ty);
        let k = u64_val(self.layout_key(m, ty, 0));
        return self.tm.make_k(T_LOAD, r, ep, w, sg, k);
    }

    // Byte-layout identity key: omits type parameters that affect no member's bytes (e.g.
    // allocator parameters) so two generic views of identical bytes unify.
    pub(module) fn layout_key(self: &mut Self, m: ModuleId, ty: TypeId, depth: u32) u64 {
        if depth == 0 {
            let mut mk = skey_mix(m, ty);
            for j in 0..self.subst.len() {
                mk = skey_mix(mk, self.subst[j]);
            }
            if let Some(k) = self.lk_memo.get(&mk) {
                return *k;
            }
            let k = self.layout_key(m, ty, 1);
            self.lk_memo.insert(mk, k);
            return k;
        }
        let (rm, rt) = self.resolve(m, ty);
        if rt == TYPE_NONE || depth > 7 {
            return self.type_key(m, ty, 0);
        }
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            let mut k = skey_mix(11, it.module as u64 << 32 | it.decl as u64);
            for i in 0..it.n {
                k = skey_mix(
                    k,
                    if self.param_bytes(it.module, it.decl, i) {
                        self.layout_key(rm, it.args[i as usize], depth + 1)
                    } else {
                        0
                    },
                );
            }
            return k;
        }
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            return skey_mix(skey_mix(13, y.as_data.arr.len), self.layout_key(rm, y.as_data.arr.elem, depth + 1));
        }
        return self.type_key(m, ty, 0);
    }

    fn param_bytes(self: &mut Self, dm: ModuleId, dn: NodeId, i: u32) bool {
        let key = (dm as u64 << 32 | dn as u64) << 8 | i as u64;
        if let Some(v) = self.pb_memo.get(&key) {
            return *v != 1;
        }
        let da = self.ast_of(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return true;
        }
        let ag = da.ext_agg(dn);
        if i >= ag.generics.len {
            return true;
        }
        let g = da.list(ag.generics)[i as usize];
        self.pb_memo.insert(key, 3);
        let mut r = false;
        for j in 0..ag.members.len {
            let mt = self.ast_of(dm).member_ty(self.ast_of(dm).list(ag.members)[j as usize]);
            r = r || self.ty_bytes_use(dm, mt, dm, g, 0);
        }
        self.pb_memo.insert(key, pick(r, 2u8, 1u8));
        return r;
    }

    fn ty_bytes_use(self: &mut Self, m: ModuleId, ty: TypeId, gm: ModuleId, g: NodeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 6 {
            return true;
        }
        let y = *self.ast_of(m).type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            return y.module == gm && y.as_data.decl == g;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return false;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return y.arr_sym() || self.ty_bytes_use(m, y.as_data.arr.elem, gm, g, depth + 1);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(m).instance(y.as_data.inst);
            for j in 0..it.n {
                if self.ty_bytes_use(m, it.args[j as usize], gm, g, depth + 1) && self.param_bytes(
                    it.module,
                    it.decl,
                    j,
                ) {
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return false;
        }
        return true;
    }

    pub(module) fn null_ptr(self: &mut Self) u32 {
        let none = Vector::<u32>::new();
        return self.tm.call(skey_mix(8, 0), &none, W_OTHER, false);
    }

    pub(module) fn is_union_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.ast_of(m).type_at(ty);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(m, ty);
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).at_const(dn).kind == NodeKind::NODE_STRUCT && self.ast_of(
            dm,
        ).ext_agg(dn).is_union;
    }

    fn union_leaves(
        self: &mut Self,
        m: ModuleId,
        ty: TypeId,
        off: i64,
        keys: &mut Vector<u32>,
        pool: &mut Vector<u32>,
        out: &mut Vector<UnionLeaf>,
        depth: u32,
    ) {
        if ty == TYPE_NONE || off < 0 || depth > 4 || out.len() >= UNION_LEAVES {
            return;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let (w, sg) = self.ty_of(rm, rt);
            let l = self.lsv.layout(rm, rt);
            if sg || w <= W_BOOL || exact_w(w) || !l.ok || l.size * 8 != w as u64 {
                return;
            }
            let k0 = pool.len() as u32;
            pool.extend_copy(keys);
            out.push(UnionLeaf { off: off, size: l.size as u32, w: w, k0: k0, kn: keys.len() as u32 });
            return;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let n = self.array_len(rm, rt);
            let el = self.lsv.layout(rm, y.as_data.arr.elem);
            if n < 0 || n > UNION_LEAVES as i64 || !el.ok {
                return;
            }
            for k in 0..n {
                keys.push(self.tm.int(wide(k), 64, false));
                self.union_leaves(rm, y.as_data.arr.elem, off + k * el.size as i64, keys, pool, out, depth + 1);
                let _ = keys.pop();
            }
            return;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE || self.is_union_ty(rm, rt) {
            return;
        }
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return;
        }
        let mut mtys = Vector::<u64>::new();
        self.member_types(rm, rt, &mut mtys);
        let ms = self.ast_of(dm).ext(dn).aggregate.members;
        for j in 0..ms.len.min(mtys.len() as u32) {
            let f = self.ast_of(dm).list(ms)[j as usize];
            let fo = self.lsv.field_offset(rm, rt, f);
            if fo < 0 {
                continue;
            }
            keys.push(self.tm.int(wide(j), 64, false));
            let mt = mtys[j as usize];
            self.union_leaves(
                (mt >> 32) as ModuleId,
                (mt & 0xFFFFFFFFu64) as TypeId,
                off + fo,
                keys,
                pool,
                out,
                depth + 1,
            );
            let _ = keys.pop();
        }
    }

    fn leaf_term(self: &mut Self, u: u32, l: &UnionLeaf, pool: &Vector<u32>) u32 {
        let mut v = u;
        for q in 0..l.kn {
            let last = q + 1 == l.kn;
            v = self.sel(v, pool[(l.k0 + q) as usize], pick(last, l.w, W_OTHER), false);
        }
        return v;
    }

    // Relate overlapping unsigned integer leaves of union `u` in little-endian byte order
    // (shared by all supported targets), anchored once per union term (`TF_COHD`).
    pub(module) fn union_coherence(self: &mut Self, m: ModuleId, ty: TypeId, u: u32) {
        if u == NONE || self.tflag(u, TF_COHD) || !self.is_union_ty(m, ty) {
            return;
        }
        self.tflag_set(u, TF_COHD);
        let (dm, dn) = self.decl_of(m, ty);
        let mut mtys = Vector::<u64>::new();
        self.member_types(m, ty, &mut mtys);
        let nm = self.ast_of(dm).ext(dn).aggregate.members.len.min(mtys.len() as u32);
        let mut pool = Vector::<u32>::new();
        let mut keys = Vector::<u32>::new();
        let mut leaves = Vector::<UnionLeaf>::new();
        let mut starts = Vector::<u32>::new();
        for j in 0..nm {
            starts.push(leaves.len() as u32);
            keys.push(self.tm.int(wide(j), 64, false));
            let mt = mtys[j as usize];
            self.union_leaves(
                (mt >> 32) as ModuleId,
                (mt & 0xFFFFFFFFu64) as TypeId,
                0,
                &mut keys,
                &mut pool,
                &mut leaves,
                0,
            );
            let _ = keys.pop();
        }
        starts.push(leaves.len() as u32);
        for t in 0..nm {
            for s in 0..nm {
                if s == t {
                    continue;
                }
                for li in starts[t as usize]..starts[(t + 1) as usize] {
                    let l = leaves[li as usize];
                    let lt = self.leaf_term(u, &l, &pool);
                    let mut acc = NONE;
                    let mut covered = true;
                    let mut src0 = NONE;
                    for b in 0..l.size as i64 {
                        let at = l.off + b;
                        let mut src = NONE;
                        for si in starts[s as usize]..starts[(s + 1) as usize] {
                            let x = leaves[si as usize];
                            if x.off <= at && at < x.off + x.size as i64 {
                                src = si;
                                break;
                            }
                        }
                        if src == NONE || src0 != NONE && src != src0 {
                            covered = false;
                            break;
                        }
                        src0 = src;
                        let x = leaves[src as usize];
                        if b == 0 && x.off == l.off && x.size == l.size {
                            acc = self.leaf_term(u, &x, &pool);
                            break;
                        }
                        let xt = self.leaf_term(u, &x, &pool);
                        let shifted = if at == x.off {
                            xt
                        } else {
                            let sh = self.tm.int(wide(8 * (at - x.off)), x.w, false);
                            self.tm.arith(T_SHR, xt, sh, x.w, false)
                        };
                        let byte = if x.w == 8 {
                            shifted
                        } else {
                            self.tm.unary(T_CAST, shifted, 8, false)
                        };
                        let wide_b = if l.w == 8 {
                            byte
                        } else {
                            self.tm.unary(T_CAST, byte, l.w, false)
                        };
                        let piece = if b == 0 {
                            wide_b
                        } else {
                            let k = self.tm.int(wide(8 * b), l.w, false);
                            self.tm.arith(T_SHL, wide_b, k, l.w, false)
                        };
                        acc = if acc == NONE {
                            piece
                        } else {
                            self.tm.arith(T_BOR, acc, piece, l.w, false)
                        };
                    }
                    if covered && acc != NONE {
                        let e = self.tm.cmp(T_EQ, lt, acc);
                        self.anchor(lt, e);
                    }
                }
            }
        }
    }

    pub(module) fn literal_blocks(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        rv: &ir::Rvalue,
        xs: &Vector<u32>,
        agg: u32,
    ) u32 {
        let y = *self.ast_of(cm).type_at(rv.target);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return agg;
        }
        let (dm, dn) = self.decl_of(cm, rv.target);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return agg;
        }
        let ms = self.ast_of(dm).ext(dn).aggregate.members;
        let mut out = agg;
        for j in 0..ms.len {
            let f = self.ast_of(dm).list(ms)[j as usize];
            if j as usize >= xs.len() || self.ast_of(dm).attr_of(f, AttrKind::ATTR_OWNED) == null {
                continue;
            }
            let o = cb.oper_arg((rv.a + j) as usize);
            if o == ir::IR_NONE {
                continue;
            }
            let pt = *self.ast_of(cm).type_at(cb.operand(o).ty);
            let et = pick(pt.kind == TypeKind::TYPE_POINTER, pt.as_data.elem, TYPE_NONE);
            let k = self.tm.int(wide(j) + Num::one().shl(OWN_KEY_SHIFT), 64, false);
            let sb = self.own_src_block(cb, cm, state, xs[j as usize]);
            let no = if sb != NONE {
                sb
            } else {
                self.own_after(cm, et, xs[j as usize])
            };
            if sb == NONE && et != TYPE_NONE && xs[j as usize] != self.null_ptr() {
                let z = self.tm.int(Num::zero(), W_INT, true);
                let (w, sg) = self.ty_of(cm, et);
                let e0 = self.seq_at(no, z, w, sg);
                let addr = self.elem_addr(xs[j as usize], z);
                let ld = self.deref(state, addr, cm, et);
                let f = self.tm.cmp(T_EQ, e0, ld);
                self.anchor(no, f);
            }
            out = self.tm.upd(out, k, no);
        }
        return out;
    }

    pub(module) fn block_of_ptr(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, pv: u32, et: &mut TypeId) u32 {
        for l in 0..state.len() - 1 {
            let v = state[l];
            if v == NONE {
                continue;
            }
            let ty = if l < b.locals_len() {
                b.local(l as u32).ty
            } else {
                self.slot_ty[l - b.locals_len()]
            };
            let (dm, dn) = self.struct_decl_of(b.module, ty);
            if dn == NODE_NONE || !self.holds_owned(b.module, ty, 0) {
                continue;
            }
            let y = *self.ast_of(b.module).type_at(ty);
            let ms = self.ast_of(dm).ext(dn).aggregate.members;
            for j in 0..ms.len {
                let f = self.ast_of(dm).list(ms)[j as usize];
                if self.ast_of(dm).attr_of(f, AttrKind::ATTR_OWNED) == null {
                    continue;
                }
                let fk = self.tm.int(wide(j), 64, false);
                if self.tm.sel(v, fk, W_OTHER, false) == pv {
                    let ft = self.ast_of(dm).type_of(f);
                    let fy = *self.ast_of(dm).type_at(ft);
                    *et = TYPE_NONE;
                    if fy.kind == TypeKind::TYPE_POINTER {
                        let e = fy.as_data.elem;
                        let ey = *self.ast_of(dm).type_at(e);
                        if ey.kind == TypeKind::TYPE_GENERIC && y.kind == TypeKind::TYPE_INSTANCE {
                            let it = *self.ast_of(b.module).instance(y.as_data.inst);
                            let gs = self.ast_of(dm).ext(dn).aggregate.generics;
                            for g in 0..gs.len {
                                if self.ast_of(dm).list(gs)[g as usize] == ey.as_data.decl && g < it.n as u32 {
                                    *et = it.args[g as usize];
                                }
                            }
                        } else if dm == b.module {
                            *et = e;
                        }
                    }
                    let ok = self.tm.int(wide(j) + Num::one().shl(OWN_KEY_SHIFT), 64, false);
                    return self.sel(v, ok, W_OTHER, false);
                }
            }
        }
        let mut keys = Vector::<u32>::new();
        let mut tys = Vector::<TypeId>::new();
        let mut kms = Vector::<ModuleId>::new();
        for l in 0..state.len() - 1 {
            let v = state[l];
            if v == NONE {
                continue;
            }
            let ty = if l < b.locals_len() {
                b.local(l as u32).ty
            } else {
                self.slot_ty[l - b.locals_len()]
            };
            keys.clear_copy();
            tys.clear();
            kms.clear();
            if self.owned_path(b.module, ty, v, pv, NONE, 0, &mut keys, &mut tys, &mut kms) {
                let n = tys.len() - 1;
                let (rm, rt) = self.resolve(kms[n], tys[n]);
                *et = pick(rm == b.module, self.ast_of(rm).type_at(rt).as_data.elem, TYPE_NONE);
                return self.path_val(v, &keys, &tys, &kms);
            }
        }
        return NONE;
    }

    fn pref_make(
        self: &mut Self,
        m: ModuleId,
        tg: u32,
        tgty: TypeId,
        keys: &Vector<u32>,
        tys: &Vector<TypeId>,
        kms: &Vector<ModuleId>,
    ) u32 {
        let start = self.pref_key.len() as u32;
        for q in 0..keys.len() {
            self.pref_key.push(keys[q]);
            self.pref_ty.push(tys[q]);
            self.pref_km.push(kms[q]);
        }
        return self.pref_new(start, tg, tgty, m);
    }

    fn owned_path(
        self: &mut Self,
        m: ModuleId,
        ty: TypeId,
        v: u32,
        pv: u32,
        es: u32,
        depth: u32,
        keys: &mut Vector<u32>,
        tys: &mut Vector<TypeId>,
        kms: &mut Vector<ModuleId>,
    ) bool {
        if depth >= PTR_DEPTH || !self.holds_owned(m, ty, 0) {
            return false;
        }
        let (dm, dn) = self.decl_of(m, ty);
        let ms = self.ast_of(dm).ext(dn).aggregate.members;
        let mut mts = self.take_u64();
        self.member_types(m, ty, &mut mts);
        let mut hit = false;
        for j in 0..ms.len {
            if j as usize >= mts.len() {
                break;
            }
            let f = self.ast_of(dm).list(ms)[j as usize];
            let (fm, ft) = ((mts[j as usize] >> 32) as ModuleId, (mts[j as usize] & 0xFFFFFFFFu64) as TypeId);
            let is_owned = self.ast_of(dm).attr_of(f, AttrKind::ATTR_OWNED) != null;
            if !is_owned && (depth + 1 >= PTR_DEPTH || !self.holds_owned(fm, ft, 0)) {
                continue;
            }
            let key = self.tm.int(wide(j), 64, false);
            let (w, sg) = self.ty_of(fm, ft);
            let mv = self.tm.sel(v, key, w, sg);
            if is_owned {
                let (rm, rt) = self.resolve(fm, ft);
                let fy = *self.ast_of(rm).type_at(rt);
                if mv == pv && fy.kind == TypeKind::TYPE_POINTER {
                    let (em, et) = self.arg_of(m, ty, rm, fy.as_data.elem);
                    if es == NONE || self.size_term(em, et) == es {
                        keys.push(self.tm.int(wide(j) + Num::one().shl(OWN_KEY_SHIFT), 64, false));
                        tys.push(ft);
                        kms.push(fm);
                        hit = true;
                        break;
                    }
                }
                continue;
            }
            keys.push(key);
            tys.push(ft);
            kms.push(fm);
            if self.owned_path(fm, ft, mv, pv, es, depth + 1, keys, tys, kms) {
                hit = true;
                break;
            }
            keys.pop();
            tys.pop();
            kms.pop();
        }
        self.put_u64(mts);
        return hit;
    }

    pub(module) fn ptr_target(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, pv: u32, es: u32) (
        u32,
        u32,
        bool,
        u32
    ) {
        let mut offs = Vector::<u32>::new();
        let p = self.ptr_base(pv, es, &mut offs);
        let x = self.tm.at(p);
        let mut r = NONE;
        let mut val = NONE;
        let mut idx = self.tm.int(Num::zero(), 64, false);
        let mut blk = false;
        if x.op == T_PREF {
            let e = x.a as usize;
            let n = self.pref_n[e];
            if n >= 2 {
                let (am, aty) = self.pref_cty(e, n - 1);
                let (m1, t1) = self.resolve(am, aty);
                let ay = *self.ast_of(m1).type_at(t1);
                if ay.kind == TypeKind::TYPE_ARRAY && (es == NONE || self.size_term(m1, ay.as_data.arr.elem) == es) {
                    idx = self.pref_key[(self.pref_at[e] + n - 1) as usize];
                    r = self.pref_array(p);
                }
            }
        } else if x.op != T_MREF && x.op != T_REF {
            let mut keys = Vector::<u32>::new();
            let mut tys = Vector::<TypeId>::new();
            let mut kms = Vector::<ModuleId>::new();
            for l in 0..state.len() - 1 {
                let v = state[l];
                if v == NONE {
                    continue;
                }
                let ty = if l < b.locals_len() {
                    b.local(l as u32).ty
                } else {
                    self.slot_ty[l - b.locals_len()]
                };
                keys.clear_copy();
                tys.clear();
                kms.clear();
                let vx = self.tm.at(v);
                let yt = *self.ast_of(b.module).type_at(ty);
                if yt.kind == TypeKind::TYPE_REFERENCE && yt.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && vx.op != T_MREF && vx.op != T_PREF {
                    let rv = if vx.op == T_REF {
                        vx.a
                    } else {
                        self.deref(state, v, b.module, yt.as_data.elem)
                    };
                    if self.owned_path(b.module, yt.as_data.elem, rv, p, es, 0, &mut keys, &mut tys, &mut kms) {
                        val = self.path_val(rv, &keys, &tys, &kms);
                        blk = true;
                        break;
                    }
                    continue;
                }
                if self.owned_path(b.module, ty, v, p, es, 0, &mut keys, &mut tys, &mut kms) {
                    r = self.pref_make(b.module, l as u32, ty, &keys, &tys, &kms);
                    blk = true;
                    break;
                }
            }
        }
        if r != NONE {
            val = self.ref_get(state, r);
        }
        if val == NONE {
            return NONE, NONE, false, NONE;
        }
        if let Some(src) = self.eta_src.get(&val) {
            val = *src;
        }
        return r, self.add_offs(idx, &offs), blk, val;
    }

    fn path_val(self: &mut Self, v: u32, keys: &Vector<u32>, tys: &Vector<TypeId>, kms: &Vector<ModuleId>) u32 {
        let mut x = v;
        for q in 0..keys.len() {
            let (w, sg) = self.ty_of(kms[q], tys[q]);
            x = self.sel(x, keys[q], w, sg);
        }
        return x;
    }

    fn ptr_base(self: &Self, pv: u32, es: u32, offs: &mut Vector<u32>) u32 {
        let add = u64_val(skey_mix(16, T_ADD));
        let mut p = pv;
        for _d in 0..PTR_DEPTH {
            let x = self.tm.at(p);
            if x.op != T_CALL || self.tm.num(&x) != add || x.b != 3 || es != NONE && self.tm.args[(x.a + 2) as usize] != es {
                break;
            }
            offs.push(self.tm.args[(x.a + 1) as usize]);
            p = self.tm.args[x.a as usize];
        }
        return p;
    }

    pub(module) fn key_int(self: &mut Self, k: u32) u32 {
        let x = self.tm.at(k);
        if x.op == T_CAST && x.w == 64 && !x.sg && !self.tm.at(x.a).sg && self.tm.at(x.a).w < 64 {
            return self.key_int(x.a);
        }
        if x.op == T_SUB && !x.sg && x.w > W_BOOL && x.w <= 64 {
            let wk = self.widened(k, W_INT, true);
            let a = self.key_int(x.a);
            let b = self.key_int(x.b);
            if wk != NONE && a != NONE && b != NONE && !self.tflag(k, TF_SELD) {
                self.tflag_set(k, TF_SELD);
                let d = self.tm.arith(T_SUB, a, b, W_INT, true);
                let wraps = self.tm.cmp(T_LT, a, b);
                let e = self.tm.cmp(T_EQ, wk, d);
                let f = self.tm.or(wraps, e);
                self.anchor(k, f);
            }
            return wk;
        }
        if x.op != T_ADD || x.sg || x.w <= W_BOOL || x.w > 64 {
            return self.widened(k, W_INT, true);
        }
        let a = self.key_int(x.a);
        let b = self.key_int(x.b);
        if a == NONE || b == NONE {
            return NONE;
        }
        let s = self.tm.arith(T_ADD, a, b, W_INT, true);
        let wk = self.widened(k, W_INT, true);
        if !self.tflag(k, TF_SELD) {
            self.tflag_set(k, TF_SELD);
            if wk != NONE {
                let top = self.tm.int(Num::one().shl(x.w as usize), W_INT, true);
                let big = self.tm.cmp(T_LE, top, s);
                let e = self.tm.cmp(T_EQ, wk, s);
                let f = self.tm.or(big, e);
                self.anchor(k, f);
            }
        }
        return pick(x.w == 64, s, wk);
    }

    fn add_offs(self: &mut Self, idx: u32, offs: &Vector<u32>) u32 {
        let mut k = idx;
        for j in 0..offs.len() {
            let o = self.index_key(offs[j]);
            k = self.tm.arith(T_ADD, k, o, 64, false);
        }
        return k;
    }

    pub(module) fn str_view_from_parts(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        state: &Vector<u32>,
        agg: u32,
        ptr: u32,
        len: u32,
    ) {
        let es = self.tm.int(Num::one(), self.pw, false);
        let e = switch self.ptr_slice.get(&ptr) {
            Some(ep0) => *ep0,
            None => 0u64,
        };
        let rk = (e & 0xFF) as u8;
        if rk == RK_SLICE || rk == RK_SLICE_MUT {
            let sx = (e >> 8 & 0xFFFFFFFFu64) as u32;
            let sty = (e >> 40) as TypeId;
            let (em, et) = self.slice_elem(cm, sty);
            if et != TYPE_NONE && self.size_term(em, et) == es && len == self.slice_field(sx, true) {
                let ep = self.slice_ep(cm, sty, state);
                let vv = self.view_s(sx, ep);
                self.vdef.insert(agg, vv);
                return;
            }
        }
        let (ss, si) = self.src_bytes(b, state, ptr, es);
        let wi = if ss != NONE {
            self.key_int(si)
        } else {
            NONE
        };
        let wn = self.widened(len, W_INT, true);
        if wi != NONE && wn != NONE {
            let hi = self.tm.arith(T_ADD, wi, wn, W_INT, true);
            let sub = self.seq_make3(SQ_SUB, ss, wi, hi);
            self.vdef.insert(agg, sub);
        }
    }

    pub(module) fn src_bytes(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, pv: u32, es: u32) (u32, u32) {
        {
            let mut offs = Vector::<u32>::new();
            let pb = self.ptr_base(pv, es, &mut offs);
            if let Some(av) = self.vptr_v.get(&pb) {
                let av = *av;
                let k = *self.vptr_k.get(&pb).unwrap();
                let e = *self.vptr_t.get(&pb).unwrap();
                let (am, at) = ((e >> 32) as ModuleId, (e & 0xFFFFFFFFu64) as TypeId);
                let y = *self.ast_of(am).type_at(at);
                if es == NONE || self.size_term(am, y.as_data.arr.elem) == es {
                    let ln = if y.arr_sym() {
                        self.arr_len_term(am, at)
                    } else {
                        self.tm.int(wide(self.array_len(am, at)), W_NAT, false)
                    };
                    return self.seq_make2(SQ_VIEWA, av, ln), self.add_offs(k, &offs);
                }
            }
        }
        let (r, idx, blk, old) = self.ptr_target(b, state, pv, es);
        if old != NONE {
            return self.target_seq(b, r, old, blk), idx;
        }
        let (sx, ty, k) = self.ptr_member(b, state, pv, es);
        if sx == NONE {
            return NONE, NONE;
        }
        if self.is_slice_ty(b.module, ty) {
            let ep = self.slice_ep(b.module, ty, state);
            return self.view_s(sx, ep), k;
        }
        return self.view_v(sx), k;
    }

    pub(module) fn ptr_member(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, pv: u32, es: u32) (
        u32,
        TypeId,
        u32
    ) {
        let mut offs = Vector::<u32>::new();
        let p = self.ptr_base(pv, es, &mut offs);
        let x = self.tm.at(p);
        if x.op != T_SEL || !self.tm.is_int(x.b) || self.tm.at(x.b).op != T_INT || !(self.tm.ref_at(x.b).k_ix == 0) {
            return NONE, TYPE_NONE, NONE;
        }
        for l in 0..state.len() - 1 {
            if state[l] == NONE {
                continue;
            }
            let lt = if l < b.locals_len() {
                b.local(l as u32).ty
            } else {
                self.slot_ty[l - b.locals_len()]
            };
            let ly = *self.ast_of(b.module).type_at(lt);
            let by_ref = ly.kind == TypeKind::TYPE_REFERENCE && ly.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
            let ty = pick(by_ref, ly.as_data.elem, lt);
            let (dm, dd) = self.decl_of(b.module, ty);
            let is_str = dd != NODE_NONE && dm == self.strv.mid && dd == self.strv.node;
            if !self.is_slice_ty(b.module, ty) && !is_str {
                continue;
            }
            if es != NONE && !is_str {
                let (rm, rt) = self.resolve(b.module, ty);
                let sy = *self.ast_of(rm).type_at(rt);
                let et = if sy.kind == TypeKind::TYPE_INSTANCE {
                    self.ast_of(rm).instance(sy.as_data.inst).args[0]
                } else {
                    TYPE_NONE
                };
                if et == TYPE_NONE || self.size_term(rm, et) != es {
                    continue;
                }
            }
            let v = if by_ref {
                self.deref(state, state[l], b.module, ty)
            } else {
                state[l]
            };
            if v == x.a {
                let z = self.tm.int(Num::zero(), 64, false);
                return x.a, ty, self.add_offs(z, &offs);
            }
        }
        return NONE, TYPE_NONE, NONE;
    }

    pub(module) fn unal_kind(self: &Self, d: DefId) u8 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || self.pkg().modules.at(d.module as usize).path.as_str() != "std::mem::ptr" {
            return 0;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let n = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        return if n == "read_unaligned" {
            1
        } else if n == "write_unaligned" {
            2
        } else {
            0
        };
    }

    pub(module) fn byte_at(self: &mut Self, at: u32, k: u32, n: u32) u32 {
        let j = pick(self.big, n - 1 - k, k);
        if j == 0 {
            return at;
        }
        let jt = self.tm.int(wide(j), 64, false);
        return self.tm.arith(T_ADD, at, jt, 64, false);
    }

    pub(module) fn unal_read(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        if t.dests_len != 1 || t.args_len != 1 || self.unal_kind(t.callee) != 1 {
            return NONE;
        }
        let (w, sg) = self.ty_of(cm, cb.place(cb.dest_arg(t.dests_start as usize)).ty);
        if w != 8 && w != 16 && w != 32 && w != 64 {
            return NONE;
        }
        let one = self.tm.int(Num::one(), self.pw, false);
        let pv = self.operand(cb, cm, state, cb.oper_arg(t.args_start as usize), all);
        let (ss, si) = self.src_bytes(cb, state, pv, one);
        let wi = if ss == NONE {
            NONE
        } else {
            self.key_int(si)
        };
        if wi == NONE {
            return NONE;
        }
        let n = w as u32 / 8;
        let nt = self.tm.int(wide(n), W_INT, true);
        let hi = self.tm.arith(T_ADD, wi, nt, W_INT, true);
        let inside = self.tm.cmp(T_LE, hi, self.seq_len(ss));
        if self.def_walk {
            self.rd_conds.push(inside);
        } else if !self.holds_within(pc, inside, FACT_STEPS) {
            return NONE;
        }
        let mut v = NONE;
        for k in 0..n {
            let byte = self.seq_at(ss, self.byte_at(si, k, n), 8, false);
            let c = self.tm.unary(T_CAST, byte, w, false);
            let part = if k == 0 {
                c
            } else {
                self.tm.arith(T_SHL, c, self.tm.int(wide(8 * k), w, false), w, false)
            };
            v = if v == NONE {
                part
            } else {
                self.tm.arith(T_BOR, v, part, w, false)
            };
        }
        return if sg {
            self.tm.unary(T_CAST, v, w, true)
        } else {
            v
        };
    }

    pub(module) fn unal_write(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) bool {
        if t.args_len != 2 || self.unal_kind(t.callee) != 2 {
            return false;
        }
        let cm = b.module;
        let vid = b.oper_arg((t.args_start + 1) as usize);
        let (w, _sg) = self.ty_of(cm, b.operand(vid).ty);
        if w != 8 && w != 16 && w != 32 && w != 64 {
            return false;
        }
        let one = self.tm.int(Num::one(), self.pw, false);
        let pv = self.operand(b, cm, &mut path.state, b.oper_arg(t.args_start as usize), false);
        let (sx, sty, si) = self.ptr_member(b, &path.state, pv, one);
        if sx == NONE || self.mut_view_ty(cm, sty) != 1 {
            return false;
        }
        let wi = self.key_int(si);
        if wi == NONE {
            return false;
        }
        let n = w as u32 / 8;
        let ep0 = path.state[path.state.len() - 1];
        let view0 = self.view_s(sx, ep0);
        let nt = self.tm.int(wide(n), W_INT, true);
        let hi = self.tm.arith(T_ADD, wi, nt, W_INT, true);
        let inside = self.tm.cmp(T_LE, hi, self.seq_len(view0));
        if !self.holds_within(&path.pc, inside, FACT_STEPS) {
            return false;
        }
        let x0 = self.operand(b, cm, &mut path.state, vid, false);
        let x = self.tm.unary(T_CAST, x0, w, false);
        let mut nview = view0;
        for k in 0..n {
            let sh = if k == 0 {
                x
            } else {
                self.tm.arith(T_SHR, x, self.tm.int(wide(8 * k), w, false), w, false)
            };
            let bidx = self.sq_index(self.byte_at(si, k, n));
            let bval = self.tm.unary(T_CAST, sh, 8, false);
            nview = self.seq_make3(SQ_UPD, nview, bidx, bval);
        }
        self.mem_event(b, cm, &mut path.state);
        let mut own: u64 = 0;
        for l in b.returns..b.returns + b.args {
            if path.state[l as usize] == sx {
                own |= param_bit(b, l);
            }
        }
        if own != 0 {
            self.keep_param_views(b, cm, &path.state, ep0, own);
        }
        let ep1 = path.state[path.state.len() - 1];
        self.sdef.insert(sx as u64 << 32 | ep1 as u64, nview);
        return true;
    }

    pub(module) const fn pend_get(self: &Self, v: u32) u32 {
        for j in 0..self.pend.len() {
            if (self.pend[j] >> 32) as u32 == v {
                return (self.pend[j] & 0xFFFFFFFFu64) as u32;
            }
        }
        return NONE;
    }

    fn pend_set(self: &mut Self, v: u32, blk: u32) {
        for j in 0..self.pend.len() {
            if (self.pend[j] >> 32) as u32 == v {
                self.pend.set(j, v as u64 << 32 | blk as u64);
                return;
            }
        }
        self.pend.push(v as u64 << 32 | blk as u64);
    }

    fn pend_target(self: &mut Self, m: ModuleId, et: TypeId, pv: u32, offs: &mut Vector<u32>) (u32, u32) {
        let one = self.tm.int(Num::one(), self.pw, false);
        let p = self.ptr_base(pv, one, offs);
        if !self.alloc_of.contains_key(&p) || et == TYPE_NONE || self.size_term(m, et) != one {
            return NONE, NONE;
        }
        let pb = self.pend_get(p);
        if pb != NONE {
            return p, pb;
        }
        return p, self.own_after(m, et, p);
    }

    pub(module) fn mem_compare(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) bool {
        if t.args_len != 3 || t.dests_len != 1 || !self.is_memcmp(t.callee) {
            return false;
        }
        let cm = b.module;
        let one = self.tm.int(Num::one(), self.pw, false);
        let pa = self.operand(b, cm, &mut path.state, b.oper_arg(t.args_start as usize), false);
        let pb = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
        let n0 = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 2) as usize), false);
        let (sa0, ia0) = self.src_bytes(b, &path.state, pa, one);
        let (sb0, ib0) = self.src_bytes(b, &path.state, pb, one);
        let mut uz = self.tm.boolean(true);
        let mut ews: (u16, bool) = (W_OTHER, false);
        let (sa, ia, sb, ib, n) = if sa0 != NONE && sb0 != NONE {
            (sa0, ia0, sb0, ib0, self.index_key(n0))
        } else {
            let (xa, ta, ka) = self.ptr_member(b, &path.state, pa, NONE);
            let (xb, tb, kb) = self.ptr_member(b, &path.state, pb, NONE);
            if xa == NONE || xb == NONE || !self.is_slice_ty(cm, ta) || !self.is_slice_ty(cm, tb) {
                return false;
            }
            let (ma, ea) = self.slice_elem(cm, ta);
            let (mb, eb) = self.slice_elem(cm, tb);
            if ea == TYPE_NONE || eb == TYPE_NONE || self.type_key(ma, ea, 0) != self.type_key(mb, eb, 0) {
                return false;
            }
            let es = self.size_term(ma, ea);
            let nx = self.tm.at(n0);
            let cnt = if nx.op == T_MUL && nx.b == es {
                nx.a
            } else if nx.op == T_MUL && nx.a == es {
                nx.b
            } else {
                NONE
            };
            if cnt == NONE {
                return false;
            }
            uz = self.uenc(ma, ea);
            ews = self.ty_of(ma, ea);
            let epa = self.slice_ep(cm, ta, &path.state);
            let epb = self.slice_ep(cm, tb, &path.state);
            (self.view_s(xa, epa), ka, self.view_s(xb, epb), kb, self.index_key(cnt))
        };
        let wa = self.key_int(ia);
        let wb = self.key_int(ib);
        let wn = self.key_int(n);
        if wa == NONE || wb == NONE || wn == NONE {
            return false;
        }
        let ha = if self.tm.at(wa).op == T_INT && self.tm.ref_at(wa).k_ix == 0 {
            wn
        } else {
            self.tm.arith(T_ADD, wa, wn, W_INT, true)
        };
        let hb = if self.tm.at(wb).op == T_INT && self.tm.ref_at(wb).k_ix == 0 {
            wn
        } else {
            self.tm.arith(T_ADD, wb, wn, W_INT, true)
        };
        let la = self.seq_len(sa);
        let lb = self.seq_len(sb);
        let ga = self.tm.cmp(T_LE, ha, la);
        let gb = self.tm.cmp(T_LE, hb, lb);
        let g = self.tm.and(ga, gb);
        self.oblige(
            &path.pc,
            g,
            OB_BLOCK << 56 | 2 << 40 | t.span.start as u64,
            t.span,
            format("cannot prove that the bytes of this comparison are inside the sequences they are in"),
            String::from_str("both operands must hold the bytes it names"),
        );
        path.pc.push(g);
        let dp = b.dest_arg(t.dests_start as usize);
        let (w, sg) = self.ty_of(cm, b.place(dp).ty);
        let r = self.tm.var(w, sg);
        let z = self.tm.int(Num::zero(), w, sg);
        let rz = self.tm.cmp(T_EQ, r, z);
        let za = self.tm.int(Num::zero(), W_INT, true);
        let fa = self.tm.cmp(T_EQ, wa, za);
        let fla = self.tm.cmp(T_EQ, ha, la);
        let fb = self.tm.cmp(T_EQ, wb, za);
        let flb = self.tm.cmp(T_EQ, hb, lb);
        let whole_a = self.tm.and(fa, fla);
        let whole_b = self.tm.and(fb, flb);
        let xa = if self.holds_within(&path.pc, whole_a, STAGE_STEPS) {
            sa
        } else {
            self.seq_make3(SQ_SUB, sa, wa, ha)
        };
        let xb = if self.holds_within(&path.pc, whole_b, STAGE_STEPS) {
            sb
        } else {
            self.seq_make3(SQ_SUB, sb, wb, hb)
        };
        let same = self.tm.cmp(T_EQ, xa, xb);
        path.pc.push(self.imp(rz, same));
        let back = self.imp(same, rz);
        path.pc.push(self.imp(uz, back));
        let bytes = sa0 != NONE && sb0 != NONE || ews.0 == 8 && !ews.1;
        if bytes && self.wbless.node != NODE_NONE {
            let ra = self.seq_make3(SQ_SUB, sa, wa, ha);
            let rb = self.seq_make3(SQ_SUB, sb, wb, hb);
            let key = skey_mix(0, self.wbless.mid as u64 << 32 | self.wbless.node as u64);
            let mut xs = Vector::<u32>::new();
            xs.push(ra);
            xs.push(rb);
            let lab = self.tm.call(key, &xs, W_BOOL, false);
            xs[0] = rb;
            xs[1] = ra;
            let lba = self.tm.call(key, &xs, W_BOOL, false);
            let neg = self.tm.cmp(T_LT, r, z);
            let pos = self.tm.cmp(T_LT, z, r);
            path.pc.push(self.tm.cmp(T_EQ, neg, lab));
            path.pc.push(self.tm.cmp(T_EQ, pos, lba));
        }
        if sa0 == NONE || sb0 == NONE {
            self.seq_ext(same, xa, xb, ews.0, ews.1, 0, TYPE_NONE);
            if let Some(f) = self.seqwit.get(&same) {
                let wf = *f;
                let _ = self.seqwit.remove(&same);
                self.anchor(same, wf);
            }
        }
        self.write_place(b, cm, &mut path.state, dp, r, false);
        return true;
    }

    pub(module) fn member_elem(self: &mut Self, p: u32) (u32, u32, TypeId, ModuleId) {
        let ek = u64_val(skey_mix(7, 0));
        let ak = u64_val(skey_mix(16, T_ADD));
        let mut a = p;
        let mut extra = self.tm.int(Num::zero(), 64, false);
        let mut es = NONE;
        for _d in 0..PTR_DEPTH {
            if let Some(e) = self.ma_res.get(&a) {
                a = *e;
            }
            let x = self.tm.at(a);
            if x.op == T_CALL && self.tm.num(&x) == ek && x.b == 2 {
                let off = self.index_key(self.tm.args[(x.a + 1) as usize]);
                extra = self.tm.arith(T_ADD, extra, off, 64, false);
            } else if x.op == T_CALL && self.tm.num(&x) == ak && x.b == 3 && (es == NONE || es == self.tm.args[(x.a + 2) as usize]) {
                let off = self.index_key(self.tm.args[(x.a + 1) as usize]);
                extra = self.tm.arith(T_ADD, extra, off, 64, false);
                es = self.tm.args[(x.a + 2) as usize];
            } else {
                break;
            }
            a = self.tm.args[x.a as usize];
        }
        let e = switch self.ma_base.get(&a) {
            Some(v) => *v,
            None => {
                return NONE, NONE, 0, 0;
            },
        };
        let (bm, aty) = ((e >> 32) as ModuleId, (e & 0xFFFFFFFFu64) as TypeId);
        let base = self.tm.args[self.tm.at(a).a as usize];
        if !self.ma_base.contains_key(&base) || *self.ma_ty.get(&base).unwrap() != aty {
            return NONE, NONE, 0, 0;
        }
        let (rm, rt) = self.resolve(bm, aty);
        let ay = *self.ast_of(rm).type_at(rt);
        if ay.kind != TypeKind::TYPE_ARRAY {
            return NONE, NONE, 0, 0;
        }
        let outer = replace(&mut self.subst, self.ma_sub.get(&a).unwrap().clone());
        let ok = es == NONE || es == self.size_term(rm, ay.as_data.arr.elem);
        self.subst = outer;
        if !ok {
            return NONE, NONE, 0, 0;
        }
        let k = self.index_key(self.tm.args[(self.tm.at(a).a + 1) as usize]);
        return base, self.tm.arith(T_ADD, k, extra, 64, false), aty, bm;
    }

    fn div_size(self: &mut Self, t: u32, es: u32, depth: u32) u32 {
        let x = self.tm.at(t);
        let ex = self.tm.at(es);
        if depth > PTR_DEPTH {
            return NONE;
        }
        if x.op == T_MUL && (x.a == es || x.b == es) {
            return pick(x.a == es, x.b, x.a);
        }
        if x.op == T_INT && x.k_ix == 0 {
            return t;
        }
        if t == es {
            return self.tm.int(Num::one(), x.w, x.sg);
        }
        if x.op == T_INT && ex.op == T_INT && ex.k_ix != 0 && (self.tm.num(&x) % self.tm.num(&ex)).is_zero() {
            return self.tm.int(self.tm.num(&x) / self.tm.num(&ex), x.w, x.sg);
        }
        if x.op == T_MUL && ex.op == T_INT && ex.k_ix != 0 && self.tm.at(x.a).op == T_INT && (self.tm.num_at(x.a) % self.tm.num(
            &ex,
        )).is_zero() {
            let c = self.tm.int(self.tm.num_at(x.a) / self.tm.num(&ex), x.w, x.sg);
            return self.tm.arith(T_MUL, c, x.b, x.w, x.sg);
        }
        if x.op == T_MUL {
            let a = self.div_size(x.a, es, depth + 1);
            if a != NONE {
                return self.tm.arith(T_MUL, a, x.b, x.w, x.sg);
            }
            let b = self.div_size(x.b, es, depth + 1);
            if b != NONE {
                return self.tm.arith(T_MUL, x.a, b, x.w, x.sg);
            }
        }
        if x.op == T_NEG {
            let a = self.div_size(x.a, es, depth + 1);
            return pick(a == NONE, NONE, self.tm.unary(T_NEG, a, x.w, x.sg));
        }
        if x.op == T_ADD || x.op == T_SUB {
            let a = self.div_size(x.a, es, depth + 1);
            let b = self.div_size(x.b, es, depth + 1);
            if a == NONE || b == NONE {
                return NONE;
            }
            return self.tm.arith(x.op, a, b, x.w, x.sg);
        }
        return NONE;
    }

    fn mem_copy_member(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator, dst: u32) bool {
        if t.intr == ir::CI_MEMSET || self.ma_base.is_empty() {
            return false;
        }
        let cm = b.module;
        let src = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
        let (da, di, dty, dm) = self.member_elem(dst);
        let (sa, si, sty, sm) = self.member_elem(src);
        if da == NONE || sa == NONE {
            return false;
        }
        let dsub = self.ma_sub.get(&da).unwrap().clone();
        let ssub = self.ma_sub.get(&sa).unwrap().clone();
        let walk = replace(&mut self.subst, dsub.clone());
        let (r1, t1) = self.resolve(dm, dty);
        self.subst = ssub.clone();
        let (r2, t2) = self.resolve(sm, sty);
        self.subst = walk.clone();
        let (dy, sy) = (*self.ast_of(r1).type_at(t1), *self.ast_of(r2).type_at(t2));
        let dn = self.array_len(r1, t1);
        let sn = self.array_len(r2, t2);
        if dn < 0 || sn < 0 || self.layout_key(r1, dy.as_data.arr.elem, 0) != self.layout_key(
            r2,
            sy.as_data.arr.elem,
            0,
        ) {
            return false;
        }
        self.subst = dsub.clone();
        let es = self.size_term(r1, dy.as_data.arr.elem);
        self.subst = walk.clone();
        let n0 = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 2) as usize), false);
        let cnt = self.div_size(n0, es, 0);
        if cnt == NONE {
            return false;
        }
        let n = self.index_key(cnt);
        let wdi = self.key_int(di);
        let wsi = self.key_int(si);
        let wn = self.key_int(n);
        if wdi == NONE || wsi == NONE || wn == NONE {
            return false;
        }
        let dhi = self.tm.arith(T_ADD, wdi, wn, W_INT, true);
        let shi = self.tm.arith(T_ADD, wsi, wn, W_INT, true);
        let dl = self.tm.int(wide(dn), W_INT, true);
        let sl = self.tm.int(wide(sn), W_INT, true);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let g = self.tm.and(
            self.tm.and(self.tm.cmp(T_LE, z, wdi), self.tm.cmp(T_LE, dhi, dl)),
            self.tm.and(self.tm.cmp(T_LE, z, wsi), self.tm.cmp(T_LE, shi, sl)),
        );
        self.oblige(
            &path.pc,
            g,
            OB_BLOCK << 56 | 1 << 40 | t.span.start as u64,
            t.span,
            format("cannot prove that the bytes of this copy are inside the block or the array they are in"),
            String::from_str("its destination and its source must hold the bytes it names"),
        );
        path.pc.push(g);
        self.subst = dsub.clone();
        let old = self.deref(&path.state, da, r1, t1);
        self.subst = ssub;
        let sv = self.deref(&path.state, sa, r2, t2);
        self.subst = dsub;
        let wsn = self.tm.int(wide(sn), W_NAT, false);
        let sview = self.seq_make2(SQ_VIEWA, sv, wsn);
        let part = self.seq_make3(SQ_SUB, sview, wsi, shi);
        let mut ys = Vector::<u32>::new();
        ys.push(old);
        ys.push(di);
        ys.push(part);
        ys.push(n);
        let nv = self.tm.call(skey_mix(19, 0), &ys, W_OTHER, false);
        self.next_write(&path.state, da, nv, r1, t1);
        self.subst = walk;
        let ep0 = path.state[path.state.len() - 1];
        self.mem_event(b, cm, &mut path.state);
        if self.mi_next.set {
            self.mi_forward(&path.state, ep0);
        }
        if t.dests_len == 1 {
            self.write_place(b, cm, &mut path.state, b.dest_arg(t.dests_start as usize), dst, false);
        }
        return true;
    }

    fn mem_copy_slice(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator, dst: u32) bool {
        if t.intr == ir::CI_MEMSET {
            return false;
        }
        let cm = b.module;
        let (dsx0, dty0, _) = self.ptr_member(b, &path.state, dst, NONE);
        if dsx0 == NONE {
            return false;
        }
        let (dm, dd) = self.decl_of(cm, dty0);
        if dd == NODE_NONE || dm != self.smut.mid || dd != self.smut.node {
            return false;
        }
        let (em, et) = self.slice_elem(cm, dty0);
        if et == TYPE_NONE {
            return false;
        }
        let es = self.size_term(em, et);
        let (dsx, _, didx) = self.ptr_member(b, &path.state, dst, es);
        if dsx == NONE {
            return false;
        }
        let n0 = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 2) as usize), false);
        let cnt = self.div_size(n0, es, 0);
        if cnt == NONE {
            return false;
        }
        let n = self.index_key(cnt);
        let wdi = self.key_int(didx);
        let wn = self.key_int(n);
        if wdi == NONE || wn == NONE {
            return false;
        }
        let ep0 = path.state[path.state.len() - 1];
        let ds = self.view_s(dsx, ep0);
        let dn = self.seq_len(ds);
        let src = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
        let (ss, si) = self.src_bytes(b, &path.state, src, es);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let hi = self.tm.arith(T_ADD, wdi, wn, W_INT, true);
        let mut g = self.tm.and(self.tm.cmp(T_LE, z, wdi), self.tm.cmp(T_LE, hi, dn));
        let mut part = NONE;
        if ss != NONE {
            let wsi = self.key_int(si);
            if wsi != NONE {
                let shi = self.tm.arith(T_ADD, wsi, wn, W_INT, true);
                let sn = self.seq_len(ss);
                let gs = self.tm.and(self.tm.cmp(T_LE, z, wsi), self.tm.cmp(T_LE, shi, sn));
                g = self.tm.and(g, gs);
                part = self.seq_make3(SQ_SUB, ss, wsi, shi);
            }
        }
        self.oblige(
            &path.pc,
            g,
            OB_BLOCK << 56 | 1 << 40 | t.span.start as u64,
            t.span,
            format("cannot prove that the bytes of this copy are inside the block or the array they are in"),
            String::from_str("its destination and its source must hold the bytes it names"),
        );
        path.pc.push(g);
        if part == NONE {
            part = self.tm.var(W_OTHER, false);
            let pn = self.seq_len(part);
            let f = self.tm.cmp(T_EQ, pn, wn);
            self.anchor(part, f);
        }
        let head = self.seq_make3(SQ_SUB, ds, z, wdi);
        let tail = self.seq_make3(SQ_SUB, ds, hi, dn);
        let hp = self.seq_make2(SQ_CAT, head, part);
        let nv = self.seq_make2(SQ_CAT, hp, tail);
        self.mem_event(b, cm, &mut path.state);
        let mut own: u64 = 0;
        for l in b.returns..b.returns + b.args {
            if path.state[l as usize] == dsx {
                own |= param_bit(b, l);
            }
        }
        if own != 0 {
            self.keep_param_views(b, cm, &mut path.state, ep0, own);
        }
        let ep1 = path.state[path.state.len() - 1];
        self.sdef.insert(dsx as u64 << 32 | ep1 as u64, nv);
        if self.mi_next.set {
            self.mi_forward(&path.state, ep0);
        }
        if t.dests_len == 1 {
            self.write_place(b, cm, &mut path.state, b.dest_arg(t.dests_start as usize), dst, false);
        }
        return true;
    }

    pub(module) fn mem_copy(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) bool {
        if t.args_len != 3 || t.intr != ir::CI_MEMCPY && t.intr != ir::CI_MEMMOVE && t.intr != ir::CI_MEMSET {
            return false;
        }
        let cm = b.module;
        let one = self.tm.int(Num::one(), self.pw, false);
        let dst = self.operand(b, cm, &mut path.state, b.oper_arg(t.args_start as usize), false);
        let n0 = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 2) as usize), false);
        let mut es = one;
        let mut n_raw = n0;
        let (mut r0, mut idx0, mut blk0, mut old0) = self.ptr_target(b, &path.state, dst, one);
        if r0 == NONE && t.intr != ir::CI_MEMSET {
            let (tr1, _, tblk1, _) = self.ptr_target(b, &path.state, dst, NONE);
            if tr1 != NONE {
                let (tm, tt) = self.ref_ty(b, tr1);
                let (rm, rt) = self.resolve(tm, tt);
                let ry = *self.ast_of(rm).type_at(rt);
                let (em, et) = if tblk1 && ry.kind == TypeKind::TYPE_POINTER {
                    let x1 = self.tm.at(tr1);
                    if x1.op == T_PREF && self.pref_n[x1.a as usize] >= 1 {
                        let (hm, ht) = self.pref_cty(x1.a as usize, self.pref_n[x1.a as usize] - 1);
                        self.arg_of(hm, ht, rm, ry.as_data.elem)
                    } else {
                        (rm, ry.as_data.elem)
                    }
                } else if !tblk1 && ry.kind == TypeKind::TYPE_ARRAY {
                    let x1 = self.tm.at(tr1);
                    if x1.op == T_PREF && self.pref_n[x1.a as usize] >= 1 {
                        let (hm, ht) = self.pref_cty(x1.a as usize, self.pref_n[x1.a as usize] - 1);
                        self.arg_of(hm, ht, rm, ry.as_data.arr.elem)
                    } else {
                        (rm, ry.as_data.arr.elem)
                    }
                } else {
                    (rm, TYPE_NONE)
                };
                if et != TYPE_NONE {
                    let tes = self.size_term(em, et);
                    let cnt = self.div_size(n0, tes, 0);
                    if cnt != NONE {
                        let (tr2, tidx2, tblk2, told2) = self.ptr_target(b, &path.state, dst, tes);
                        if tr2 != NONE {
                            es = tes;
                            n_raw = cnt;
                            r0 = tr2;
                            idx0 = tidx2;
                            blk0 = tblk2;
                            old0 = told2;
                        }
                    }
                }
            }
        }
        let mut pp = NONE;
        let (r, idx, blk, old) = if r0 != NONE {
            (r0, idx0, blk0, old0)
        } else {
            let dty = b.operand(b.oper_arg(t.args_start as usize)).ty;
            let (rm, rt) = self.resolve(cm, dty);
            let dy = *self.ast_of(rm).type_at(rt);
            let et = pick(dy.kind == TypeKind::TYPE_POINTER, dy.as_data.elem, TYPE_NONE);
            let mut offs = Vector::<u32>::new();
            let (p, pb) = self.pend_target(rm, et, dst, &mut offs);
            if pb == NONE {
                return self.mem_copy_member(b, path, t, dst) || self.mem_copy_slice(b, path, t, dst);
            }
            pp = p;
            let z = self.tm.int(Num::zero(), 64, false);
            (NONE, self.add_offs(z, &offs), true, pb)
        };
        let src = if t.intr == ir::CI_MEMSET {
            NONE
        } else {
            self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false)
        };
        let n = self.index_key(n_raw);
        let (ss, si) = if src == NONE {
            (NONE, NONE)
        } else {
            self.src_bytes(b, &path.state, src, es)
        };
        let ds = self.target_seq(b, r, old, blk);
        let dn = self.seq_len(ds);
        let wi = self.key_int(idx);
        let wn = self.key_int(n);
        if wi == NONE || wn == NONE {
            return false;
        }
        let hi = self.tm.arith(T_ADD, wi, wn, W_INT, true);
        let mut g = self.tm.cmp(T_LE, hi, dn);
        let mut part = NONE;
        if ss != NONE {
            let wsi = self.key_int(si);
            if wsi != NONE {
                let shi = self.tm.arith(T_ADD, wsi, wn, W_INT, true);
                let sn = self.seq_len(ss);
                let gs = self.tm.cmp(T_LE, shi, sn);
                g = self.tm.and(g, gs);
                part = self.seq_make3(SQ_SUB, ss, wsi, shi);
            }
        }
        self.oblige(
            &path.pc,
            g,
            OB_BLOCK << 56 | 1 << 40 | t.span.start as u64,
            t.span,
            format("cannot prove that the bytes of this copy are inside the block or the array they are in"),
            String::from_str("its destination and its source must hold the bytes it names"),
        );
        path.pc.push(g);
        if t.intr == ir::CI_MEMSET {
            let fill_v = self.operand(b, cm, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            part = self.seq_make2(SQ_FILL, fill_v, wn);
        }
        if part == NONE {
            part = self.tm.var(W_OTHER, false);
            let pn = self.seq_len(part);
            let f = self.tm.cmp(T_EQ, pn, wn);
            self.anchor(part, f);
        }
        let nv = if blk {
            let z = self.tm.int(Num::zero(), W_INT, true);
            let head = self.seq_make3(SQ_SUB, ds, z, wi);
            let tail = self.seq_make3(SQ_SUB, ds, hi, dn);
            let hp = self.seq_make2(SQ_CAT, head, part);
            self.seq_make2(SQ_CAT, hp, tail)
        } else {
            let mut xs = Vector::<u32>::new();
            xs.push(old);
            xs.push(idx);
            xs.push(part);
            xs.push(n);
            self.tm.call(skey_mix(19, 0), &xs, W_OTHER, false)
        };
        if pp != NONE {
            self.pend_set(pp, nv);
        } else {
            self.ref_set(b, &mut path.state, r, nv);
        }
        if t.dests_len == 1 {
            self.write_place(b, cm, &mut path.state, b.dest_arg(t.dests_start as usize), dst, false);
        }
        return true;
    }

    pub(module) fn target_seq(self: &mut Self, b: &ir::CoreBody, r: u32, old: u32, blk: bool) u32 {
        if blk {
            return old;
        }
        let (rm, rt) = self.ref_ty(b, r);
        let (m1, t1) = self.resolve(rm, rt);
        let mut xs = Vector::<u32>::new();
        xs.push(old);
        let y = *self.ast_of(m1).type_at(t1);
        let ln = if y.kind == TypeKind::TYPE_ARRAY && y.arr_sym() {
            self.arr_len_term(m1, t1)
        } else {
            NONE
        };
        xs.push(
            if ln != NONE {
                ln
            } else {
                self.tm.int(wide(self.array_len(m1, t1)), W_NAT, false)
            },
        );
        return self.seq_make(SQ_VIEWA, &xs);
    }

    fn ptr_elem(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pv: u32,
        i: u32,
        m: ModuleId,
        ty: TypeId,
        write: bool,
    ) (u32, u32, bool, u32) {
        let es = self.size_term(m, ty);
        let (r, idx, blk, old) = self.ptr_target(b, state, pv, es);
        if old == NONE || write && r == NONE {
            return NONE, NONE, false, NONE;
        }
        let k = if i == NONE {
            idx
        } else {
            let ki = self.index_key(i);
            self.tm.arith(T_ADD, idx, ki, 64, false)
        };
        let sq = self.target_seq(b, r, old, blk);
        let ki = self.key_int(k);
        self.own_chk.push(pick(ki != NONE, ki, k));
        self.own_chk.push(sq);
        self.own_chk.push(es);
        return r, k, blk, old;
    }

    pub(module) fn ptr_write(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pv: u32,
        i: u32,
        v: u32,
        ty: TypeId,
    ) bool {
        if self.havoc_idx {
            let es = self.size_term(cm, ty);
            let (r, _idx, blk, old) = self.ptr_target(b, state, pv, es);
            if r == NONE {
                return false;
            }
            let nv = if blk {
                self.same_len(old)
            } else {
                let (rm, rt) = self.ref_ty(b, r);
                self.fresh_in(rm, rt, self.pref_union(r))
            };
            self.ref_set(b, state, r, nv);
            return true;
        }
        let (r, k, blk, old) = self.ptr_elem(b, state, pv, i, cm, ty, true);
        if r == NONE {
            return false;
        }
        let x = if v == NONE {
            self.fresh(cm, ty)
        } else {
            v
        };
        let nv = if blk {
            let sqk = self.sq_index(k);
            self.seq_make3(SQ_UPD, old, sqk, x)
        } else {
            self.tm.upd(old, k, x)
        };
        self.leak(x);
        self.ref_set(b, state, r, nv);
        return true;
    }

    pub(module) fn ptr_read(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        state: &Vector<u32>,
        pv: u32,
        i: u32,
        ty: TypeId,
    ) u32 {
        let (_r, k, blk, old) = self.ptr_elem(b, state, pv, i, cm, ty, false);
        if old == NONE {
            return NONE;
        }
        let (w, sg) = self.ty_of(cm, ty);
        let v = if blk {
            self.seq_at(old, k, w, sg)
        } else {
            self.sel(old, k, w, sg)
        };
        return pick(w == W_OTHER, self.eta(cm, ty, v, 0), v);
    }

    pub(module) fn alloc_event(
        self: &mut Self,
        b: &ir::CoreBody,
        path: &mut Path,
        t: &ir::Terminator,
        ak: u32,
        recv: u32,
    ) {
        self.keep_own = ak != AK_NONE || recv != NONE;
        self.skip_recv = recv != NONE;
        let keep_st = self.keep_own && t.callee.node != NODE_NONE && t.callee.module != b.module;
        let sv = self.st_save(&path.state, !keep_st);
        let mut dv = Vector::<u32>::new();
        if ak != AK_NONE && self.global_alloc(b, t) {
            for q in 0..self.mi_dirty.len() / 3 {
                let (r, m, ty) = (self.mi_dirty[3 * q], self.mi_dirty[3 * q + 1] as ModuleId, self.mi_dirty[3 * q + 2]);
                dv.push(self.deref(&path.state, r, m, ty));
            }
        }
        let ep_pre = path.state[path.state.len() - 1];
        let ov_pre = self.ov;
        self.call_event(b, path, t);
        self.alloc_frame(b, path, t, ak, ep_pre, ov_pre);
        if dv.len() != 0 {
            let ep = path.state[path.state.len() - 1];
            for q in 0..dv.len() {
                let (r, m, ty) = (self.mi_dirty[3 * q], self.mi_dirty[3 * q + 1] as ModuleId, self.mi_dirty[3 * q + 2]);
                let now = self.load_of(r, ep, m, ty);
                if now != dv[q] {
                    self.fwd_put(now, dv[q], m, ty);
                }
            }
        }
        self.skip_recv = false;
        self.keep_own = false;
        if recv != NONE {
            let v = self.fresh(b.module, b.place(recv).ty);
            self.write_place(b, b.module, &mut path.state, recv, v, false);
        }
        self.st_carry(b.module, &path.state, &sv);
    }

    pub(module) fn field_path(self: &Self, b: &ir::CoreBody, pl: &ir::Place, n: u32) bool {
        if n == 0 {
            return false;
        }
        for k in 0..n {
            let pj = b.proj(pl.proj_start + k);
            if pj.kind == ir::PJ_FIELD && pj.data != ir::PJ_UNION_FIELD {
                continue;
            }
            let y = *self.ast_of(b.module).type_at(b.local(pl.base).ty);
            if pj.kind == ir::PJ_DEREF && k == 0 && pl.base >= b.returns && pl.base < b.returns + b.args && y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                continue;
            }
            return false;
        }
        return true;
    }

    pub(module) fn elem_call(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if t.kind != ir::TM_CALL || t.args_len == 0 || !self.autoref(b, b.module, t, 0) {
            return false;
        }
        let op0 = b.operand(b.oper_arg(t.args_start as usize));
        let opl = b.place(op0.data);
        return self.owned_elem(b, &opl) && self.borrow_ends(b, t);
    }

    pub(module) fn owned_elem(self: &Self, b: &ir::CoreBody, pl: &ir::Place) bool {
        return pl.proj_len >= 2 && self.ptr_index(b, b.module, pl, pl.proj_len - 1) == PI_OWNED && self.field_path(
            b,
            pl,
            pl.proj_len - 1,
        );
    }

    pub(module) fn forget_elems(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, pid: u32) {
        let pl = b.place(pid);
        let deref = b.proj(pl.proj_start).kind == ir::PJ_DEREF;
        let l = if deref {
            let r = state[pl.base as usize];
            if r == NONE || self.tm.at(r).op != T_MREF && self.tm.at(r).op != T_PREF {
                let _ = self.havoc_write(b, state, pid);
                return;
            }
            self.ref_target(r)
        } else {
            pl.base
        };
        if !self.owned_elem(b, &pl) {
            self.forget(b, b.module, state, l);
            return;
        }
        let p = pl;
        let v = state[l as usize];
        let nv = self.forget_block(b, state, &p, pick(deref, 1u32, 0u32), v);
        state.set(l as usize, nv);
    }

    fn forget_block(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, p: &ir::Place, j: u32, v: u32) u32 {
        let pj = b.proj(p.proj_start + j);
        let bty = self.proj_base_ty(b, p, j);
        if j + 2 == p.proj_len {
            let k = self.own_key(b.module, bty, &pj);
            let old = self.sel(v, k, W_OTHER, false);
            let ix = b.proj(p.proj_start + j + 1);
            let i = if ix.kind == ir::PJ_INDEX_OP {
                self.operand(b, b.module, state, ix.data, false)
            } else {
                self.tm.int(wide(ix.data), W_INT, true)
            };
            let et = self.ast_of(b.module).type_at(pj.ty).as_data.elem;
            let fx = self.fresh(b.module, et);
            let sqi = self.sq_index(i);
            return self.tm.upd(v, k, self.seq_make3(SQ_UPD, old, sqi, fx));
        }
        let k = self.proj_key(b, b.module, state, &pj, bty, false);
        let sub = self.sel(v, k, W_OTHER, false);
        let ns = self.forget_block(b, state, p, j + 1, sub);
        return self.tm.upd(v, k, ns);
    }

    pub(module) fn one_mut_write(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) bool {
        self.mi_next.set = false;
        if t.callee.node != NODE_NONE && (self.is_ghost(t.callee) || self.alloc_call(t.callee) != AK_NONE) {
            return false;
        }
        let mut binds = Vector::<u64>::new();
        let _ = self.call_binds(b, b.module, t, &mut binds);
        if t.callee.node != NODE_NONE && self.foot_of(t.callee, &binds) != FP_ALL {
            return false;
        }
        let mut at = NONE;
        for j in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            if op.kind == ir::OP_CONST || op.ty == TYPE_NONE || self.arg_shared(b, t, j) || self.shared_read(b, t, j) {
                continue;
            }
            if self.arg_foreign(b, path, t, j) {
                if at != NONE {
                    return false;
                }
                at = j;
                continue;
            }
            let (rm, rt) = self.resolve(b.module, op.ty);
            let y = *self.ast_of(rm).type_at(rt);
            let vt = if !self.autoref(b, b.module, t, j) && y.kind == TypeKind::TYPE_REFERENCE {
                y.as_data.elem
            } else {
                rt
            };
            if !self.holds_no_ref(rm, vt, 0) {
                return false;
            }
        }
        if at == NONE {
            return false;
        }
        let oid = b.oper_arg((t.args_start + at) as usize);
        let op = b.operand(oid);
        let (rm, rt) = self.resolve(b.module, op.ty);
        let y = *self.ast_of(rm).type_at(rt);
        let (addr, ty) = if self.autoref(b, b.module, t, at) {
            let p = b.place(op.data);
            (self.place_ref(b, b.module, &mut path.state, &p), op.ty)
        } else if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
            (self.operand(b, b.module, &mut path.state, oid, false), y.as_data.elem)
        } else {
            (NONE, TYPE_NONE)
        };
        if addr == NONE || !self.holds_no_ref(b.module, ty, 0) {
            return false;
        }
        let fx = self.fresh(b.module, ty);
        self.mi_ghost = false;
        self.next_write(&path.state, addr, fx, b.module, ty);
        return self.mi_next.set;
    }

    fn call_event(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        let ep0 = path.state[path.state.len() - 1];
        let mut passed: u64 = 0;
        let mut vx = Vector::<u32>::new();
        let ak = pick(t.callee.node != NODE_NONE, self.alloc_call(t.callee), AK_NONE);
        for j in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            if op.kind == ir::OP_CONST || j == 0 && self.skip_recv || self.shared_read(b, t, j) || self.cell_read(
                b,
                t,
                j,
            ) {
                continue;
            }
            let pl = b.place(op.data);
            if ak == AK_ALLOC || ak == AK_DEALLOC && (j == 0 || j == 1 && pl.proj_len == 0 && self.mi_fresh.contains(
                &path.state[pl.base as usize],
            )) {
                continue;
            }
            if pl.proj_len == 0 && param_bit(b, pl.base) == 0 && self.autoref(b, b.module, t, j) && self.owns(
                b.module,
                b.local(pl.base).ty,
            ) {
                continue;
            }
            passed |= self.reached_params(b, &mut path.state, pl.base, op.ty, &mut vx);
        }
        let keep = passed != ~0u64;
        let wrote = self.one_mut_write(b, path, t);
        self.mem_event_keep(b, b.module, &mut path.state, keep, &vx);
        if wrote {
            self.mi_forward(&path.state, ep0);
        }
        self.lent(b, &mut path.state, t);
        self.keep_param_views(b, b.module, &path.state, ep0, passed);
        for j in 0..t.args_len {
            if !(j == 0 && self.skip_recv) && self.cell_read(b, t, j) {
                let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                self.cell_refresh_arg(b, &mut path.state, op.data);
            }
        }
    }

    pub(module) fn loop_reach(self: &Self, b: &ir::CoreBody, ldef: &Map<u32, u32>, t: &ir::Terminator) u64 {
        if t.kind == ir::TM_DROP {
            let pl = b.place(t.a);
            return pick(
                pl.proj_len == 0 && self.owns(b.module, b.local(pl.base).ty) || self.owned_elem(b, &pl),
                0u64,
                ~0u64,
            );
        }
        if self.elem_call(b, t) {
            return 0;
        }
        let mut m: u64 = 0;
        for j in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            if op.kind == ir::OP_CONST || self.frozen(b.module, op.ty) {
                continue;
            }
            if b.place(op.data).proj_len != 0 {
                return ~0u64;
            }
            let o = ref_origin(b, ldef, b.place(op.data).base);
            if param_bit(b, o) != 0 {
                m |= param_bit(b, o);
            } else if o as usize >= b.locals_len() || !self.owns(b.module, b.local(o).ty) {
                return ~0u64;
            }
        }
        return m;
    }

    pub(module) fn share_arg(
        self: &mut Self,
        am: ModuleId,
        aty: TypeId,
        pm: ModuleId,
        pty: TypeId,
        x: u32,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) u32 {
        if x == NONE || self.slice.node == NODE_NONE || aty == TYPE_NONE || pty == TYPE_NONE {
            return x;
        }
        let (dam, dad) = self.decl_of(am, aty);
        let (dpm, dpd) = self.decl_of(pm, pty);
        if dad == NODE_NONE || dpd == NODE_NONE || dam != self.smut.mid || dad != self.smut.node || dpm != self.slice.mid || dpd != self.slice.node {
            return x;
        }
        let ov = self.view_s(x, state[state.len() - 1]);
        let xs = self.fresh(pm, pty);
        self.sdef.insert(xs as u64 << 32 | self.tm.boolean(false) as u64, ov);
        let sl = self.sq1(SQ_SLEN, xs, self.pw, false);
        let ol = self.sq1(SQ_SLEN, x, self.pw, false);
        pc.push(self.tm.cmp(T_EQ, sl, ol));
        return xs;
    }

    fn reached_params(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &mut Vector<u32>,
        l: u32,
        ty: TypeId,
        vx: &mut Vector<u32>,
    ) u64 {
        if self.frozen(b.module, ty) {
            return 0;
        }
        let own = param_bit(b, l);
        if own != 0 {
            return own;
        }
        let v = state[l as usize];
        if v == NONE {
            return ~0u64;
        }
        if self.tm.at(v).op == T_MREF || self.tm.at(v).op == T_PREF {
            let x = self.ref_target(v);
            let xb = param_bit(b, x);
            if xb != 0 {
                return xb;
            }
            let xt = if x as usize >= b.locals_len() {
                self.slot_ty[x as usize - b.locals_len()]
            } else {
                b.local(x).ty
            };
            return pick(self.owns(b.module, xt), 0u64, ~0u64);
        }
        let mut m: u64 = 0;
        for p in b.returns..b.returns + b.args {
            if state[p as usize] == v {
                m |= param_bit(b, p);
            }
        }
        for q in 0..self.views.len() {
            let x = (self.views[q] >> 32) as u32;
            if self.views[q] as u32 == v && x as usize < b.locals_len() && param_bit(b, x) == 0 && self.owns(
                b.module,
                b.local(x).ty,
            ) {
                vx.push(v);
                return m;
            }
        }
        return pick(m != 0, m, ~0u64);
    }

    pub(module) fn shared_read(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, j: u32) bool {
        let op = b.operand(b.oper_arg((t.args_start + j) as usize));
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE || !self.shared_param(t, j) {
            return false;
        }
        let oy = *self.ast_of(b.module).type_at(op.ty);
        let vty = pick(oy.kind == TypeKind::TYPE_REFERENCE, oy.as_data.elem, op.ty);
        if self.cf_assumed.len() != 0 {
            return self.no_cell_in(b.module, vty, 0, 0, NODE_NONE, false);
        }
        let ck = b.module as u64 << 32 | vty as u64;
        let cache = unsafe &mut *self.cell_shallow.get();
        if let Some(hit) = cache.get(&ck) {
            return *hit;
        }
        let r = self.no_cell_in(b.module, vty, 0, 0, NODE_NONE, false);
        cache.insert(ck, r);
        return r;
    }

    pub(module) fn cell_read(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, j: u32) bool {
        let op = b.operand(b.oper_arg((t.args_start + j) as usize));
        if op.kind == ir::OP_CONST || self.shared_read(b, t, j) {
            return false;
        }
        let pl0 = b.place(op.data);
        if pl0.proj_len == 0 && pl0.base as usize < self.cell_tmp.len() && self.cell_tmp[pl0.base as usize] {
            return true;
        }
        if pl0.proj_len == 0 && self.ast_of(b.module).type_at(b.local(pl0.base).ty).kind == TypeKind::TYPE_REFERENCE {
            let ry = *self.ast_of(b.module).type_at(b.local(pl0.base).ty);
            return self.shared_param(t, j) && self.ref_free_results(b, t) && self.plain_struct_ref(
                b.module,
                ry.as_data.elem,
            );
        }
        if !self.autoref(b, b.module, t, j) || !self.shared_param(t, j) {
            return false;
        }
        if pl0.proj_len > 1 || pl0.proj_len == 1 && b.proj(pl0.proj_start).kind != ir::PJ_DEREF {
            return false;
        }
        if !self.ref_free_results(b, t) {
            return false;
        }
        let oy = *self.ast_of(b.module).type_at(op.ty);
        let vty = pick(oy.kind == TypeKind::TYPE_REFERENCE, oy.as_data.elem, op.ty);
        let vy = *self.ast_of(b.module).type_at(vty);
        if vy.kind != TypeKind::TYPE_STRUCT && vy.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(b.module, vty);
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).at_const(dn).kind == NodeKind::NODE_STRUCT && !self.ast_of(
            dm,
        ).ext_agg(dn).is_union;
    }

    pub(module) fn ref_free_results(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        for q in t.dests_start..t.dests_start + t.dests_len {
            if !self.holds_no_ref(b.module, b.place(b.dest_arg(q as usize)).ty, 0) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn holds_no_ref(self: &Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 4 {
            return false;
        }
        let y = *self.ast_of(m).type_at(ty);
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_GENERIC {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.holds_no_ref(m, y.as_data.arr.elem, depth + 1);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(m, ty);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        let da = self.ast_of(dm);
        let ms = da.ext(dn).aggregate.members;
        for j in 0..ms.len {
            let ft = da.type_of(da.list(ms)[j as usize]);
            if ft == TYPE_NONE {
                return false;
            }
            let fk = da.type_at(ft).kind;
            if fk != TypeKind::TYPE_GENERIC && fk != TypeKind::TYPE_BUILTIN {
                return false;
            }
        }
        let it = *self.ast_of(m).instance(y.as_data.inst);
        for j in 0..it.n as usize {
            if !self.holds_no_ref(m, it.args[j], depth + 1) {
                return false;
            }
        }
        return true;
    }

    fn ref_param(self: &Self, t: &ir::Terminator, j: u32, is_mut: bool) bool {
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let ps = a.ext(d.node).function.params;
        if j >= ps.len {
            return false;
        }
        let pt = a.type_of(a.list(ps)[j as usize]);
        if pt == TYPE_NONE || a.type_at(pt).kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        return a.type_at(pt).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 == is_mut;
    }

    pub(module) fn shared_param(self: &Self, t: &ir::Terminator, j: u32) bool {
        return self.ref_param(t, j, false);
    }

    pub(module) fn mut_param(self: &Self, t: &ir::Terminator, j: u32) bool {
        return self.ref_param(t, j, true);
    }

    pub(module) fn mut_arg(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        j: u32,
    ) u64 {
        if !self.mut_param(t, j) {
            return MA_NONE;
        }
        let oid = cb.oper_arg((t.args_start + j) as usize);
        let op = cb.operand(oid);
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
            return MA_UNKNOWN;
        }
        if self.ast_of(cm).type_at(op.ty).kind != TypeKind::TYPE_REFERENCE {
            return MA_PLACE << 32 | op.data as u64;
        }
        let x = self.operand(cb, cm, state, oid, true);
        if self.tm.at(x).op == T_MREF && (self.tm.at(x).b == 1 || (self.ghost_blk || self.soft_check_k != 0) && !self.def_walk && self.chain_depth == 0) {
            return MA_SLOT << 32 | self.tm.at(x).a as u64;
        }
        return MA_UNKNOWN;
    }

    pub(module) fn plain_struct_ref(self: &Self, m: ModuleId, ty: TypeId) bool {
        let oy = *self.ast_of(m).type_at(ty);
        if oy.kind == TypeKind::TYPE_REFERENCE && oy.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
            return false;
        }
        let vty = pick(oy.kind == TypeKind::TYPE_REFERENCE, oy.as_data.elem, ty);
        let vy = *self.ast_of(m).type_at(vty);
        if vy.kind != TypeKind::TYPE_STRUCT && vy.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(m, vty);
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).at_const(dn).kind == NodeKind::NODE_STRUCT && !self.ast_of(
            dm,
        ).ext_agg(dn).is_union;
    }

    pub(module) fn cell_refresh_arg(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, pl: u32) {
        let p = b.place(pl);
        if p.proj_len == 0 && self.ast_of(b.module).type_at(b.local(p.base).ty).kind == TypeKind::TYPE_REFERENCE {
            let r = state[p.base as usize];
            let ry = *self.ast_of(b.module).type_at(b.local(p.base).ty);
            if r == NONE || self.tm.at(r).op != T_MREF || ry.kind != TypeKind::TYPE_REFERENCE {
                return;
            }
            let at = self.ref_target(r) as usize;
            if at < state.len() && state[at] != NONE {
                state.set(at, self.cell_refresh(b.module, ry.as_data.elem, state[at]));
            }
            return;
        }
        let at = if p.proj_len == 0 {
            p.base as usize
        } else {
            let r = state[p.base as usize];
            if r == NONE || self.tm.at(r).op != T_MREF {
                return;
            }
            self.ref_target(r) as usize
        };
        let ty = if p.proj_len == 0 {
            b.local(p.base).ty
        } else {
            b.proj(p.proj_start).ty
        };
        if at < state.len() && state[at] != NONE {
            state.set(at, self.cell_refresh(b.module, ty, state[at]));
        }
    }

    fn cell_refresh(self: &mut Self, m: ModuleId, ty: TypeId, v: u32) u32 {
        if v == NONE || ty == TYPE_NONE || self.cell_free_of(m, ty, NODE_NONE) {
            return v;
        }
        let out0 = self.own_forget(m, ty, v, 0, true);
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return out0;
        }
        let ag = self.ast_of(dm).ext_agg(dn);
        let mut out = out0;
        for j in 0..ag.members.len {
            let f = self.ast_of(dm).list(ag.members)[j as usize];
            let mt = self.ast_of(dm).member_ty(f);
            let my = *self.ast_of(dm).type_at(mt);
            if mt == TYPE_NONE || my.kind == TypeKind::TYPE_POINTER || self.ast_of(dm).attr_of(f, AttrKind::ATTR_OWNED) != null {
                continue;
            }
            let (mut fm, mut ft) = (dm, mt);
            let mut free = false;
            if my.kind == TypeKind::TYPE_GENERIC {
                ft = TYPE_NONE;
                if y.kind == TypeKind::TYPE_INSTANCE {
                    let it = *self.ast_of(rm).instance(y.as_data.inst);
                    for i in 0..ag.generics.len {
                        if self.ast_of(dm).list(ag.generics)[i as usize] == my.as_data.decl && i as u8 < it.n {
                            fm = rm;
                            ft = it.args[i as usize];
                            free = self.no_cell_in(rm, ft, 0, 0, NODE_NONE, false);
                        }
                    }
                }
            } else {
                free = self.no_cell_in(dm, mt, 0, 0, NODE_NONE, false);
            }
            if !free {
                let k = self.tm.int(wide(j), 64, false);
                let nv = if ft == TYPE_NONE {
                    self.tm.var(W_OTHER, false)
                } else {
                    self.fresh(fm, ft)
                };
                out = self.tm.upd(out, k, nv);
            }
        }
        return out;
    }

    pub(module) fn cell_free_of(self: &mut Self, m0: ModuleId, ty0: TypeId, gd: NodeId) bool {
        let (m, ty) = self.resolve(m0, ty0);
        if self.subst.len() != 0 && self.mentions_generic(m, ty, 0) || self.cf_assumed.len() != 0 {
            return self.no_cell(m, ty, 0, pick(gd == NODE_NONE, 0, m), gd);
        }
        let k = m as u64 << 32 | ty as u64;
        if let Some(e) = self.cell_free.get(&k) {
            if *e >> 1 == gd as u64 {
                return (*e & 1) != 0;
            }
        }
        let r = self.no_cell(m, ty, 0, pick(gd == NODE_NONE, 0, m), gd);
        self.cell_free.insert(k, gd as u64 << 1 | r as u64);
        return r;
    }

    fn no_cell(self: &Self, m: ModuleId, ty: TypeId, depth: u32, gm: ModuleId, gd: NodeId) bool {
        return self.no_cell_in(m, ty, depth, gm, gd, true);
    }

    pub(module) fn no_cell_in(self: &Self, m: ModuleId, ty: TypeId, depth: u32, gm: ModuleId, gd: NodeId, through: bool) bool {
        if ty == TYPE_NONE || depth > 10 {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_CONST || y.kind == TypeKind::TYPE_CONST_EXPR || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return !through || self.no_cell_in(rm, y.as_data.elem, depth + 1, gm, gd, through);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.no_cell_in(rm, y.as_data.arr.elem, depth + 1, gm, gd, through);
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            if self.cf_assumed.contains(&(y.module as u64 << 32 | y.as_data.decl as u64)) {
                return true;
            }
            let ga = self.ast_of(y.module);
            if ga.at_const(y.as_data.decl).kind == NodeKind::NODE_GENERIC_PARAM {
                if ga.ext_gparam(y.as_data.decl).is_const {
                    return true;
                }
                let bs = ga.ext(y.as_data.decl).generic_param.bounds;
                for k in 0..bs.len {
                    let bd = ga.resolution_def(ga.list(bs)[k as usize]);
                    if bd.node != NODE_NONE {
                        let sub = bd.module as u64 << 32 | bd.node as u64;
                        if self.whash.node != NODE_NONE && self.iface_within(
                            sub,
                            self.whash.mid as u64 << 32 | self.whash.node as u64,
                            0,
                        ) || self.wbhash.node != NODE_NONE && self.iface_within(
                            sub,
                            self.wbhash.mid as u64 << 32 | self.wbhash.node as u64,
                            0,
                        ) || self.word.node != NODE_NONE && self.iface_within(
                            sub,
                            self.word.mid as u64 << 32 | self.word.node as u64,
                            0,
                        ) {
                            return true;
                        }
                    }
                }
            }
            if gd == NODE_NONE || y.module != gm || !self.pkg().modules.at(gm as usize).has_ast {
                return false;
            }
            let gs = self.ast_of(gm).ext(gd).aggregate.generics;
            for i in 0..gs.len {
                if self.ast_of(gm).list(gs)[i as usize] == y.as_data.decl {
                    return true;
                }
            }
            return false;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let cache_nc = depth == 0 && gd == NODE_NONE && self.subst.len() == 0 && self.cf_assumed.len() == 0;
        let nc_ck = through as u64 << 63 | rm as u64 << 32 | rt as u64;
        if cache_nc {
            let ps = unsafe &mut *self.ps.get();
            if let Some(v) = ps.no_cell_cache.get(&nc_ck) {
                return *v != 0;
            }
        }
        let mut res = false;
        let (dm, dn) = self.decl_of(rm, rt);
        if dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast {
            let dk = self.ast_of(dm).at_const(dn).kind;
            if (dk == NodeKind::NODE_STRUCT || dk == NodeKind::NODE_ENUM) && !(dm == self.wcore.mid && dn == self.wcore.node) {
                let it = if y.kind == TypeKind::TYPE_INSTANCE {
                    *self.ast_of(rm).instance(y.as_data.inst)
                } else {
                    TyInstance { module: 0, decl: NODE_NONE, n: 0, args: [TYPE_NONE; 8], lts: 0 }
                };
                res = true;
                if through {
                    for i in 0..it.n {
                        if !self.no_cell_in(rm, it.args[i as usize], depth + 1, gm, gd, through) {
                            res = false;
                            break;
                        }
                    }
                }
                if res {
                    let ag = self.ast_of(dm).ext_agg(dn);
                    for j in 0..ag.members.len {
                        let mid = self.ast_of(dm).list(ag.members)[j as usize];
                        let mn = *self.ast_of(dm).at_const(mid);
                        if dk == NodeKind::NODE_STRUCT {
                            if !self.member_no_cell(dm, dn, self.ast_of(dm).member_ty(mid), rm, &it, depth, through) {
                                res = false;
                                break;
                            }
                        } else if mn.kind == NodeKind::NODE_VARIANT {
                            let ps = mn.as_data.variant.payload;
                            for p in 0..ps.len {
                                let mt = self.ast_of(dm).member_ty(self.ast_of(dm).list(ps)[p as usize]);
                                if !self.member_no_cell(dm, dn, mt, rm, &it, depth, through) {
                                    res = false;
                                    break;
                                }
                            }
                            if !res {
                                break;
                            }
                        }
                    }
                }
            }
        }
        if cache_nc {
            (unsafe &mut *self.ps.get()).no_cell_cache.insert(nc_ck, res as u32);
        }
        return res;
    }

    fn member_no_cell(
        self: &Self,
        dm: ModuleId,
        dn: NodeId,
        mt: TypeId,
        rm: ModuleId,
        it: &TyInstance,
        depth: u32,
        through: bool,
    ) bool {
        if through {
            return self.no_cell_in(dm, mt, depth + 1, dm, dn, through);
        }
        let my = *self.ast_of(dm).type_at(mt);
        if my.kind == TypeKind::TYPE_GENERIC {
            let gs = self.ast_of(dm).ext(dn).aggregate.generics;
            let mut a = TYPE_NONE;
            for i in 0..gs.len {
                if my.module == dm && self.ast_of(dm).list(gs)[i as usize] == my.as_data.decl && i as u8 < it.n {
                    a = it.args[i as usize];
                }
            }
            return self.no_cell_in(rm, a, depth + 1, 0, NODE_NONE, false);
        }
        return self.no_cell_in(dm, mt, depth + 1, 0, NODE_NONE, false);
    }

    pub(module) fn owns(self: &Self, m: ModuleId, ty: TypeId) bool {
        if self.frozen(m, ty) {
            return true;
        }
        let (dm, dd) = self.decl_of(m, ty);
        if dd == NODE_NONE {
            return false;
        }
        if dm == self.strl.mid && dd == self.strl.node {
            return true;
        }
        if dm != self.vecl.mid || dd != self.vecl.node {
            return false;
        }
        let (m1, t1) = self.resolve(m, ty);
        let y = self.ast_of(m1).type_at(t1);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let inst = self.ast_of(m1).instance(y.as_data.inst);
        return inst.n >= 1 && self.frozen(m1, inst.args[0]);
    }

    pub(module) fn lent(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, t: &ir::Terminator) {
        for j in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            if op.kind == ir::OP_CONST || self.shared_read(b, t, j) {
                continue;
            }
            let p = b.place(op.data);
            if self.autoref(b, b.module, t, j) && !(j == 0 && self.skip_recv) && !self.has_deref(b, &p, 0) && !self.mem_from(
                b,
                &p,
                0,
            ) && !self.is_mem[p.base as usize] {
                self.forget(b, b.module, state, p.base);
                continue;
            }
            if p.proj_len == 0 && self.scoped_in.contains_key(&p.base) {
                let l = *self.scoped_in.get(&p.base).unwrap();
                self.forget(b, b.module, state, l);
                continue;
            }
            if p.proj_len != 0 || state[p.base as usize] == NONE {
                continue;
            }
            let r = state[p.base as usize];
            let v = self.tm.at(r);
            if self.scoped[p.base as usize] {
                if v.op == T_MREF && v.a as usize != p.base as usize {
                    self.forget(b, b.module, state, v.a);
                } else if v.op == T_PREF {
                    let (rm, rty) = self.ref_ty(b, r);
                    let f = self.fresh(rm, rty);
                    self.ref_set(b, state, r, f);
                }
            } else if v.op == T_PREF && !self.esc.contains(&self.ref_target(r)) {
                let (om, ot) = self.resolve(b.module, op.ty);
                let oy = *self.ast_of(om).type_at(ot);
                if oy.kind == TypeKind::TYPE_REFERENCE && oy.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    let (rm, rty) = self.ref_ty(b, r);
                    let f = self.fresh_in(rm, rty, self.pref_union(r));
                    self.ref_set(b, state, r, f);
                }
            }
        }
    }

    pub(module) fn keep_param_views(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &Vector<u32>,
        ep0: u32,
        skip: u64,
    ) {
        let wm = self.param_writes(cb.owner, cb) | skip;
        let ep1 = state[state.len() - 1];
        for l in cb.returns..cb.returns + cb.args {
            let k = l - cb.returns;
            if k >= 64 || (wm >> k as u64 & 1) != 0 || state[l as usize] == NONE {
                continue;
            }
            let (dm, dd) = self.decl_of(cm, cb.local(l).ty);
            if dd == NODE_NONE || dm != self.smut.mid || dd != self.smut.node {
                continue;
            }
            let xs = state[l as usize];
            let v = self.view_s(xs, ep0);
            self.sdef.insert(xs as u64 << 32 | ep1 as u64, v);
        }
    }

    pub(module) fn through_ptr(self: &Self, m: ModuleId, cb: &ir::CoreBody, pl: u32) bool {
        let p = cb.place(pl);
        for j in 0..p.proj_len {
            let k = cb.proj(p.proj_start + j).kind;
            if k == ir::PJ_DEREF || (k == ir::PJ_INDEX_OP || k == ir::PJ_INDEX_CONST) && self.ast_of(m).type_at(
                self.proj_base_ty(cb, &p, j),
            ).kind == TypeKind::TYPE_POINTER {
                return true;
            }
        }
        return false;
    }

    pub(module) fn param_writes(self: &mut Self, d: DefId, cb: &ir::CoreBody) u64 {
        self.note_read(d);
        let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
        if let Some(m) = self.pwrites.get(&key) {
            return *m;
        }
        let mut m: u64 = 0;
        let ptr_cast = self.has_ptr_cast(d.module, cb);
        for sid in 0..cb.stmts_len() {
            let s = cb.stmt(sid as u32);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            if !self.through_ptr(d.module, cb, s.place) {
                m |= param_bit(cb, cb.place(s.place).base);
            }
            let rv = cb.rvalue(s.rvalue);
            if (rv.kind == ir::RV_ADDR || rv.kind == ir::RV_REF && (rv.b != 0 || ptr_cast) || rv.kind == ir::RV_SLICE) && !self.through_ptr(
                d.module,
                cb,
                rv.a,
            ) {
                m |= param_bit(cb, cb.place(rv.a).base);
            }
        }
        for bi in 0..cb.blocks_len() {
            let t = cb.block(bi as u32).term;
            if t.kind == ir::TM_CALL {
                for j in t.dests_start..t.dests_start + t.dests_len {
                    m |= param_bit(cb, cb.place(cb.dest_arg(j as usize)).base);
                }
            }
        }
        self.pwrites.insert(key, m);
        return m;
    }
}
