// Type invariants (`inv_*`), static invariants, ownership monotonicity (`ov_frame`/`ov_back`),
// framing and disjointness (`frame_holds`/`apart_holds`), launder checks, and owned-memory covers.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import std::collections::heap as hp;
import ir::layout as lay;
import ir::tailcall as tcl;
import utils::diag_codes as dc;
import prove::prove::types as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;
import prove::prove::driver as *;

extend Prover {
    fn inv_method_core(self: &Self, rm: ModuleId, rt: TypeId, y: Ty, binds: *mut Vector<u64>) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast {
            return none;
        }
        if dm != self.m && self.wide_bits(rm, rt).0 > 1 {
            return none;
        }
        let a = self.ast_of(dm);
        let (cs, ce) = a.contracts_of(dn);
        if cs == ce || a.contracts.at(cs as usize).binder == NODE_NONE {
            return none;
        }
        let gs = a.ext(dn).aggregate.generics;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            if it.n as u32 != gs.len {
                return none;
            }
            if binds != null || self.subst.len() != 0 {
                for j in 0..gs.len {
                    let (am, at) = self.resolve(rm, it.args[j as usize]);
                    if self.subst.len() != 0 && !self.bound_generic(rm, it.args[j as usize]) && self.mentions_generic(
                        am,
                        at,
                        0,
                    ) {
                        return none;
                    }
                    if binds != null {
                        let bs = unsafe &mut *binds;
                        bs.push(dm as u64 << 32 | a.list(gs)[j as usize] as u64);
                        bs.push(am as u64 << 32 | at as u64);
                    }
                }
            }
        } else if gs.len != 0 {
            return none;
        }
        return DefId { module: dm, node: a.contracts.at(cs as usize).binder };
    }

    fn inv_method(self: &Self, m: ModuleId, ty: TypeId, binds: &mut Vector<u64>) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if ty == TYPE_NONE {
            return none;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return none;
        }
        return self.inv_method_core(rm, rt, y, binds);
    }

    pub(module) fn inv_method_of(self: &Self, m: ModuleId, ty: TypeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if ty == TYPE_NONE {
            return none;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return none;
        }
        let cache_im = self.subst.len() == 0;
        let im_ck = (self.m == self.wint.mid) as u64 << 63 | rm as u64 << 32 | rt as u64;
        if cache_im {
            let ps = unsafe &mut *self.ps.get();
            if let Some(v) = ps.inv_method_cache.get(&im_ck) {
                let pv = *v;
                return DefId { module: (pv >> 32) as ModuleId, node: pv as NodeId };
            }
        }
        let out = self.inv_method_core(rm, rt, y, null);
        if cache_im {
            (unsafe &mut *self.ps.get()).inv_method_cache.insert(im_ck, out.module as u64 << 32 | out.node as u64);
        }
        return out;
    }

    pub(module) fn inv_of(self: &mut Self, m: ModuleId, ty: TypeId, v: u32, state: &Vector<u32>) u32 {
        let mut binds = self.take_u64();
        let d = self.inv_method(m, ty, &mut binds);
        if d.node == NODE_NONE && v != NONE {
            self.put_u64(binds);
            let ef = self.enum_inv(m, ty, v, state);
            if ef != NONE {
                return ef;
            }
            return self.struct_fields_inv(m, ty, v, state);
        }
        if d.node == NODE_NONE || v == NONE {
            self.put_u64(binds);
            return NONE;
        }
        let arg = self.tm.unary(T_REF, v, W_OTHER, false);
        return self.inv_term(d, binds, arg, v, state);
    }

    pub(module) fn inv_term(self: &mut Self, d: DefId, binds: Vector<u64>, arg: u32, v: u32, state: &Vector<u32>) u32 {
        let xs: [u32; 1] = [arg];
        let ik0 = skey_mix(0, d.module as u64 << 32 | d.node as u64);
        let vk = self.mentions_owns(d);
        let ik1 = pick(vk, skey_mix(ik0, OV_KEY | self.ov as u64), ik0);
        let ep_inv = state.len() != 0 && self.omi_has(d.module as u64 << 32 | d.node as u64);
        let ik = if ep_inv {
            skey_mix(ik1, EP_KEY | state[state.len() - 1] as u64)
        } else {
            ik1
        };
        if ep_inv && self.inv_no_ref(d) {
            let mut e = state[state.len() - 1];
            for _d in 0..FRAME_DEPTH {
                let wi = switch self.wr_ep.get(&e) {
                    Some(x) => (*x) as usize,
                    None => {
                        break;
                    },
                };
                if !self.wr_loc[wi] {
                    break;
                }
                e = self.wr_prev[wi];
                let r0 = self.tm.call_s(skey_mix(ik1, EP_KEY | e as u64), xs[0..1], W_BOOL, false);
                if self.tflag(r0, TF_INV_TERM) {
                    self.put_u64(binds);
                    return r0;
                }
            }
        }
        let r = self.tm.call_s(ik, xs[0..1], W_BOOL, false);
        self.tflag_set(r, TF_INV_TERM);
        self.has_inv_term = true;
        let ck = d.module as u64 << 32 | d.node as u64;
        if self.unfold < NEST_MAX && !self.unfolding.contains(&ck) {
            let outer = replace(&mut self.subst, binds);
            self.unfolding.push(ck);
            self.define(r, d, xs[0..1], state, false);
            let _ = self.unfolding.pop();
            let used = replace(&mut self.subst, outer);
            self.put_u64(used);
        } else {
            self.put_u64(binds);
        }
        if vk {
            let x = pick(ep_inv, skey_mix(v, EP_KEY | state[state.len() - 1] as u64), v);
            self.ov_frame(ik0, x, r);
        }
        return r;
    }

    pub(module) fn static_addr(self: &mut Self, cb: &ir::CoreBody, l: u32) u32 {
        let f = self.static_inv_fn(cb, l);
        if f == NODE_NONE {
            return NONE;
        }
        let d = cb.local(l).item;
        let none: []u32 = [];
        let r = self.tm.call_s(skey_mix(20, d.module as u64 << 32 | d.node as u64), none, W_OTHER, false);
        if !self.st_inv.contains_key(&r) {
            self.st_inv.insert(r, d.module as u64 << 32 | f as u64);
            self.st_decl.insert(r, d.node);
        }
        return r;
    }

    pub(module) fn static_inv_fn(self: &Self, cb: &ir::CoreBody, l: u32) NodeId {
        if l as usize >= cb.locals_len() {
            return NODE_NONE;
        }
        let ld = cb.local(l);
        let d = ld.item;
        if ld.storage != ir::LS_STATIC_REF || d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return NODE_NONE;
        }
        let a = self.ast_of(d.module);
        let n = a.at_const(d.node);
        if n.kind != NodeKind::NODE_CONST || !n.as_const_def().is_static_mut {
            return NODE_NONE;
        }
        let (cs, ce) = a.contracts_of(d.node);
        if cs == ce {
            return NODE_NONE;
        }
        return a.contracts.at(cs as usize).binder;
    }

    pub(module) fn static_tinv(self: &Self, cb: &ir::CoreBody, l: u32) bool {
        if l as usize >= cb.locals_len() {
            return false;
        }
        let ld = cb.local(l);
        let d = ld.item;
        if ld.storage != ir::LS_STATIC_REF || d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let n = self.ast_of(d.module).at_const(d.node);
        return n.kind == NodeKind::NODE_CONST && n.as_const_def().is_static_mut && self.mi_type(cb.module, ld.ty);
    }

    pub(module) fn st_inv_of(self: &mut Self, r: u32, v: u32, state: &Vector<u32>) u32 {
        let e = *self.st_inv.get(&r).unwrap();
        let d = DefId { module: (e >> 32) as ModuleId, node: (e & 0xFFFFFFFFu64) as u32 };
        return self.inv_term(d, Vector::<u64>::new(), v, v, state);
    }

    pub(module) fn static_val(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &Vector<u32>, l: u32, r: u32) u32 {
        let ty = cb.local(l).ty;
        let x = self.deref(state, r, cm, ty);
        let mut listed = false;
        for q in 0..self.st_list.len() / 2 {
            listed = listed || self.st_list[2 * q] == r;
        }
        if !listed {
            self.st_list.push(r);
            self.st_list.push(ty);
        }
        let mut open = false;
        for q in 0..self.mi_dirty.len() / 3 {
            open = open || self.mi_dirty[3 * q] == r;
        }
        if !open && self.tm.at(x).op == T_LOAD && !self.tflag(x, TF_MI_SEEN) {
            self.tflag_set(x, TF_MI_SEEN);
            let ov0 = replace(&mut self.ov, OV_MEM);
            let f = self.st_inv_of(r, x, state);
            self.ov = ov0;
            self.anchor(x, f);
        }
        return x;
    }

    pub(module) fn static_here(self: &mut Self, cb: &ir::CoreBody, l: u32) u32 {
        let r = self.static_addr(cb, l);
        if r == NONE || (*self.st_inv.get(&r).unwrap() >> 32) as ModuleId != cb.module {
            return NONE;
        }
        return r;
    }

    // Ownership monotonicity: `owns` appears positively in invariants, so an earlier version's
    // term implies the current one whenever no block it held was removed along the version chain.
    pub(module) fn ov_frame(self: &mut Self, ik0: u64, x: u64, r: u32) {
        let v = self.ov;
        if v as usize >= self.ov_kind.len() {
            return;
        }
        let k = skey_mix(skey_mix(ik0, x), 0x5645);
        let (found, w, taken) = self.ov_back(k, v);
        self.ov_terms.insert(skey_mix(k, v), r);
        let later = switch self.ov_later.get(&k) {
            Some(l) => l.clone(),
            None => Vector::<u64>::new(),
        };
        for e in later.iter() {
            let (w2, t2) = ((*e >> 32) as u32, (*e & 0xFFFFFFFFu64) as u32);
            if t2 != r && !self.ov_fr.contains_key(&t2) {
                let (f2, u2, tk2) = self.ov_back(k, w2);
                if f2 == r {
                    self.ov_link(t2, f2, u2, &tk2);
                }
            }
        }
        if later.len() < 64 {
            if !self.ov_later.contains_key(&k) {
                self.ov_later.insert(k, Vector::<u64>::new());
            }
            self.ov_later.get_mut(&k).unwrap().push(v as u64 << 32 | r as u64);
        }
        if found != NONE {
            self.ov_link(r, found, w, &taken);
        }
    }

    fn ov_back(self: &Self, k: u64, v: u32) (u32, u32, Vector<u32>) {
        let mut w = v;
        let mut taken = Vector::<u32>::new();
        let mut found = NONE;
        for _s in 0..64 {
            if w as usize >= self.ov_kind.len() || self.ov_kind[w as usize] == OV_BASE {
                break;
            }
            if self.ov_kind[w as usize] == OV_REMOVE {
                let st = self.ov_pst[w as usize] as usize;
                for j in st..st + self.ov_psn[w as usize] as usize {
                    taken.push(self.ov_ps[j]);
                }
            } else if self.ov_psn[w as usize] == NONE {
                break;
            }
            w = self.ov_prev[w as usize];
            if let Some(t) = self.ov_terms.get(&skey_mix(k, w)) {
                found = *t;
                break;
            }
        }
        return found, w, taken;
    }

    fn ov_link(self: &mut Self, r: u32, found: u32, w: u32, taken: &Vector<u32>) {
        let mut hg = Vector::<u64>::new();
        self.held_g(found, w, &mut hg);
        if self.hg_cut {
            return;
        }
        let mut side = self.tm.boolean(true);
        for i in 0..hg.len() {
            let h = (hg[i] >> 32) as u32;
            let gh = self.guard_or(h, (hg[i] & 0xFFFFFFFFu64) as u32);
            let ph = (*self.held_p.get(&h).unwrap() >> 32) as u32;
            let mut j: usize = 0;
            while j < taken.len() {
                let pc = (*self.held_p.get(&taken[j]).unwrap() >> 32) as u32;
                let d = self.apart(gh, ph, taken[j + 1], pc);
                side = self.tm.and(side, d);
                j += 2;
            }
        }
        let a = self.tm.and(found, side);
        let na = self.tm.not(a);
        let f = self.tm.or(na, r);
        self.anchor(r, f);
        self.ov_fr.insert(r, found as u64 << 32 | side as u64);
    }

    pub(module) fn ensure_claims(self: &mut Self, f: u32) u64 {
        if let Some(sp) = self.claims_span.get(&f) {
            return *sp;
        }
        let mut raw = self.take_u64();
        let mut budget: u32 = 4096;
        let t = self.tm.boolean(true);
        self.held_g_at(f, t, NONE, &mut raw, &mut budget, 0);
        let mut out = self.take_u64();
        self.merge_guards(&raw, &mut out);
        self.put_u64(raw);
        let off = self.claims_pool.len() as u32;
        for j in 0..out.len() {
            let h = (out[j] >> 32) as u32;
            let g = (out[j] & 0xFFFFFFFFu64) as u32;
            if g == NONE {
                continue;
            }
            let ng = self.tm.not(g);
            self.claims_pool.push(self.tm.or(ng, h));
            self.claims_pool.push((*self.held_p.get(&h).unwrap() >> 32) as u32);
        }
        self.put_u64(out);
        let len = self.claims_pool.len() as u32 - off;
        let span = off as u64 << 32 | len as u64;
        self.claims_span.insert(f, span);
        return span;
    }

    pub(module) fn on_ptrs(self: &Self, f: u32, ps: &Vector<u32>) bool {
        let sc = unsafe &mut *self.ps.get();
        sc.tw_begin_one(self.tm.ts.len(), f);
        let mut left = (LIN_MAX * 16) as usize;
        for _w in 0..(LIN_MAX * 16) as usize {
            let cur = sc.tw_step(&mut left);
            if cur == NONE {
                break;
            }
            if let Some(pv) = self.held_p.get(&cur) {
                if ps.contains(&((*pv >> 32) as u32)) {
                    return true;
                }
                continue;
            }
            let x = self.tm.at(cur);
            if (x.op == T_EQ || x.op == T_NE) && ps.contains(&x.a) && ps.contains(&x.b) {
                return true;
            }
            if x.op == T_AND || x.op == T_OR || x.op == T_NOT {
                self.tm.push_ops(cur, &mut sc.tw_stack);
            }
        }
        return false;
    }

    pub(module) fn elem_facts(self: &mut Self, pc: &Vector<u32>, ps: &Vector<u32>, few: &mut Vector<u32>, bodies: bool) {
        let mut idx = Vector::<u32>::new();
        for j in 0..ps.len() {
            let mut e = ps[j];
            if self.sq_of(e) != SQ_AT {
                let d = match_def(&self.def_of, &self.defs, e);
                if d == NONE {
                    continue;
                }
                if !few.contains(&d) {
                    few.push(d);
                }
                let x = self.tm.at(d);
                if x.op != T_EQ {
                    continue;
                }
                e = if x.a == e {
                    x.b
                } else {
                    x.a
                };
                if self.sq_of(e) != SQ_AT {
                    continue;
                }
            }
            let i = self.tm.args[(self.tm.at(e).a + 1) as usize];
            if !idx.contains(&i) {
                idx.push(i);
            }
        }
        if idx.len() == 0 {
            return;
        }
        let mut parts = Vector::<u32>::new();
        if bodies {
            for j in 0..pc.len() {
                parts.clear_copy();
                self.conjuncts(pc[j], &mut parts, 0);
                for t in 0..parts.len() {
                    let mut x = self.tm.at(parts[t]);
                    if x.op == T_NOT {
                        x = self.tm.at(x.a);
                    }
                    let cmp = x.op == T_EQ || x.op == T_NE || x.op == T_LT || x.op == T_LE;
                    if cmp && (idx.contains(&x.a) || idx.contains(&x.b)) && !few.contains(&parts[t]) {
                        few.push(parts[t]);
                    }
                }
            }
        }
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            let n = parts.len();
            for t in 0..n {
                let b = pick(
                    bodies && self.tm.at(parts[t]).op == T_CALL && !self.qof.contains_key(&parts[t]),
                    self.def_body(parts[t]),
                    NONE,
                );
                if b != NONE && b != parts[t] && parts.len() < 64 {
                    let d = match_def(&self.def_of, &self.defs, parts[t]);
                    if d != NONE && !few.contains(&d) {
                        few.push(d);
                    }
                    self.conjuncts(b, &mut parts, 0);
                }
            }
            for t in 0..parts.len() {
                let c = switch self.qof.get(&parts[t]) {
                    Some(c) => *c,
                    None => {
                        continue;
                    },
                };
                for r in 0..idx.len() {
                    let f0 = self.instance(parts[t], c, idx[r]);
                    let f = pick(bodies, f0, self.imp(parts[t], f0));
                    if self.tm.is_true(f) || few.contains(&f) {
                        continue;
                    }
                    few.push(f);
                    if !bodies {
                        continue;
                    }
                    let e = *self.qinst_e.get(&(parts[t] as u64 << 32 | idx[r] as u64)).unwrap();
                    let out = self.tm.not(self.quant_range(c, idx[r]));
                    let b = self.tm.or(out, e);
                    if !few.contains(&b) {
                        few.push(b);
                    }
                    self.inst_defs(b, few, 0);
                }
            }
        }
    }

    fn compared(self: &Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        let x = self.tm.at(f);
        if depth > 48 {
            return;
        }
        if x.op == T_AND || x.op == T_OR {
            self.compared(x.a, out, depth + 1);
            self.compared(x.b, out, depth + 1);
        } else if x.op == T_NOT {
            self.compared(x.a, out, depth + 1);
        } else if x.op == T_NE && self.held_by_ptr.contains_key(&x.a) && self.held_by_ptr.contains_key(&x.b) {
            push_uniq(out, x.a);
            push_uniq(out, x.b);
        }
    }

    pub(module) fn frame_back(self: &mut Self, pc: &Vector<u32>, ctx: &mut Vector<u32>, t: u32, visits: &mut u32) u32 {
        *visits += 1;
        if *visits > 256 {
            return t;
        }
        let x = self.tm.at(t);
        if self.ov_fr.contains_key(&t) {
            let parts = *self.ov_fr.get(&t).unwrap();
            let (found, side) = ((parts >> 32) as u32, (parts & 0xFFFFFFFFu64) as u32);
            if self.side_holds(pc, ctx, side) {
                return found;
            }
            return t;
        }
        if self.held_p.contains_key(&t) {
            return self.held_back(pc, ctx, t);
        }
        if x.op != T_AND && x.op != T_OR {
            return t;
        }
        let other_b = if x.op == T_OR {
            self.tm.not(x.b)
        } else {
            NONE
        };
        if other_b != NONE {
            ctx.push(other_b);
        }
        let a = self.frame_back(pc, ctx, x.a, visits);
        if other_b != NONE {
            let _ = ctx.pop();
        }
        let other_a = if x.op == T_OR {
            self.tm.not(x.a)
        } else {
            x.a
        };
        ctx.push(other_a);
        let b = self.frame_back(pc, ctx, x.b, visits);
        let _ = ctx.pop();
        if a == x.a && b == x.b {
            return t;
        }
        if x.op == T_AND {
            return self.tm.and(a, b);
        }
        return self.tm.or(a, b);
    }

    fn side_holds(self: &mut Self, pc: &Vector<u32>, ctx: &Vector<u32>, side: u32) bool {
        if self.tm.is_true(side) || self.apart_holds(ctx, side) {
            return true;
        }
        let mut all = self.take_u32();
        all.extend_copy(pc);
        all.extend_copy(ctx);
        let ok = self.apart_holds(&all, side);
        self.put_u32(all);
        return ok;
    }

    fn held_back(self: &mut Self, pc: &Vector<u32>, ctx: &Vector<u32>, h: u32) u32 {
        let pv = *self.held_p.get(&h).unwrap();
        let p = (pv >> 32) as u32;
        let k = *self.held_k.get(&h).unwrap();
        let mut xs = Vector::<u32>::new();
        self.tm.operands(h, &mut xs);
        let mut vs = Vector::<u32>::new();
        let mut w = (pv & 0xFFFFFFFFu64) as u32;
        for _s in 0..64 {
            if w as usize >= self.ov_kind.len() || self.ov_kind[w as usize] == OV_BASE || self.ov_psn[w as usize] == NONE {
                break;
            }
            vs.push(w);
            w = self.ov_prev[w as usize];
        }
        if vs.len() == 0 {
            return h;
        }
        let ov0 = replace(&mut self.ov, w);
        let first = self.held_atom(k, p, xs[1], xs[2]);
        self.ov = ov0;
        let mut hy = ctx.clone();
        hy.push(first);
        let mut i = vs.len();
        while i > 0 {
            i -= 1;
            let u = vs[i];
            if self.ov_kind[u as usize] == OV_REMOVE {
                let mut side = self.tm.boolean(true);
                let st = self.ov_pst[u as usize] as usize;
                let mut j = st;
                while j < st + self.ov_psn[u as usize] as usize {
                    let px = (*self.held_p.get(&self.ov_ps[j]).unwrap() >> 32) as u32;
                    let ng = self.tm.not(self.ov_ps[j + 1]);
                    let e = self.tm.cmp(T_EQ, p, px);
                    let ne = self.tm.not(e);
                    let d = self.tm.or(ng, ne);
                    side = self.tm.and(side, d);
                    j += 2;
                }
                if !self.side_holds(pc, &hy, side) {
                    return h;
                }
            }
            if i > 0 {
                let ov1 = replace(&mut self.ov, u);
                let hu = self.held_atom(k, p, xs[1], xs[2]);
                self.ov = ov1;
                hy.push(hu);
            }
        }
        return first;
    }

    pub(module) fn frame_holds(self: &mut Self, pc: &Vector<u32>, goal: u32) bool {
        if self.fr_depth > 8 {
            return false;
        }
        let parts = *self.ov_fr.get(&goal).unwrap();
        let (found, side) = ((parts >> 32) as u32, (parts & 0xFFFFFFFFu64) as u32);
        if !self.tm.is_true(side) && !self.apart_holds(pc, side) {
            return false;
        }
        if pc.contains(&found) || self.stated_part(pc, found) {
            return true;
        }
        self.fr_depth += 1;
        let ok = self.holds(pc, found);
        self.fr_depth -= 1;
        return ok;
    }

    pub(module) fn apart_holds(self: &mut Self, pc: &Vector<u32>, goal: u32) bool {
        let mut hyps = self.take_u32();
        hyps.extend_copy(pc);
        let mut ptrs = self.take_u32();
        self.compared(goal, &mut ptrs, 0);
        for j in 0..pc.len() {
            let span = self.ensure_claims(pc[j]);
            let off = (span >> 32) as usize;
            let end = off + (span & 0xFFFFFFFFu64) as usize;
            let mut q = off;
            while q < end {
                let c0 = self.claims_pool[q];
                let c1 = self.claims_pool[q + 1];
                if ptrs.contains(&c1) && !hyps.contains(&c0) {
                    hyps.push(c0);
                }
                q += 2;
            }
        }
        self.put_u32(ptrs);
        let w = self.tw1.get_mut();
        w.begin_one(self.tm.ts.len(), goal);
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            if self.held_p.contains_key(&t) {
                let f = match_def(&self.def_of, &self.defs, t);
                if f != NONE {
                    push_uniq(&mut hyps, f);
                    w.stack.push(f);
                }
                self.tm.operands(t, &mut w.ops);
                for j in 1..w.ops.len() {
                    if let Some(d) = self.def_of.get(&w.ops[j]) {
                        let fd = self.defs[(*d) as usize];
                        push_uniq(&mut hyps, fd);
                    }
                }
                continue;
            }
            let op = self.tm.at(t).op;
            if op == T_AND || op == T_OR || op == T_NOT || op == T_EQ || op == T_NE {
                w.push_ops(&self.tm, t);
            }
            if let Some(ds) = self.ptr_apart.get(&t) {
                for j in 0..ds.len() {
                    if !hyps.contains(&ds[j]) {
                        hyps.push(ds[j]);
                        w.stack.push(ds[j]);
                    }
                }
            }
            if let Some(hs) = self.held_by_ptr.get(&t) {
                w.stack.extend_copy(hs);
            }
        }
        let mut parts = self.take_u32();
        self.conjuncts(goal, &mut parts, 0);
        let mut pq = self.take_u32();
        let mut few = self.take_u32();
        let mut all = true;
        for q in 0..parts.len() {
            if !all {
                break;
            }
            pq.clear_copy();
            self.compared(parts[q], &mut pq, 0);
            few.clear_copy();
            for j in 0..hyps.len() {
                if self.on_ptrs(hyps[j], &pq) {
                    few.push(hyps[j]);
                }
            }
            for j in 0..pq.len() {
                if let Some(ds) = self.ptr_apart.get(&pq[j]) {
                    for i in 0..ds.len() {
                        if !few.contains(&ds[i]) {
                            few.push(ds[i]);
                        }
                    }
                }
            }
            self.elem_facts(pc, &pq, &mut few, false);
            all = self.capped(&few, parts[q]);
        }
        self.put_u32(few);
        self.put_u32(pq);
        self.put_u32(parts);
        let ok = if all {
            true
        } else {
            self.sv.implies(&self.tm, &hyps, goal, false)
        };
        self.put_u32(hyps);
        return ok;
    }

    pub(module) fn apart_goal(self: &mut Self, pc: &Vector<u32>, goal: u32, depth: u32) bool {
        if depth > 4 {
            return false;
        }
        if let Some(c) = self.qof.get(&goal) {
            let ci = *c;
            let k = self.qclo[ci as usize].k;
            let ex = (self.qclo[ci as usize].quant().flags & ir::QF_EXISTS) != 0;
            if ex || k == NONE {
                return false;
            }
            let inr = self.quant_range(ci, k);
            let mut pc1 = self.take_u32();
            pc1.extend_copy(pc);
            pc1.push(inr);
            let e = self.body_at(ci, k, &pc1);
            let ok = e != NONE && self.apart_goal(&pc1, e, depth + 1);
            self.put_u32(pc1);
            return ok;
        }
        let mut pairs = self.take_u32();
        self.ne_pairs(goal, &mut pairs, 0);
        let mut gifted = false;
        for r in 0..pairs.len() {
            if let Some(l) = self.held_by_ptr.get(&pairs[r]) {
                for i in 0..l.len() {
                    gifted = gifted || self.gift.contains_key(&l[i]);
                }
            }
        }
        if !gifted {
            self.put_u32(pairs);
            return false;
        }
        let mut hyps = self.take_u32();
        hyps.extend_copy(pc);
        let mut qs = self.take_u32();
        for j in 0..pc.len() {
            self.closures_of(pc[j], &mut qs, 0);
        }
        for r in 0..pairs.len() {
            self.defs_near(pairs[r], &mut hyps, &mut qs, 0);
        }
        for r in 0..pairs.len() {
            if self.sq_of(pairs[r]) != SQ_AT {
                continue;
            }
            let i = self.tm.args[(self.tm.at(pairs[r]).a + 1) as usize];
            for j in 0..qs.len() {
                let c = *self.qof.get(&qs[j]).unwrap();
                let f0 = self.instance(qs[j], c, i);
                let f = self.imp(qs[j], f0);
                if !self.tm.is_true(f) && !hyps.contains(&f) {
                    hyps.push(f);
                }
            }
        }
        let mut kinds = self.take_u32();
        let mut kk = self.take_u64();
        let mut cand = self.take_u32();
        let n_inst = hyps.len();
        for r in pc.len()..n_inst {
            self.held_named(hyps[r], &mut cand, 0);
            self.wrap_defs(hyps[r], &mut hyps, 0);
        }
        let mut j = self.held_all.len();
        while j > 0 && cand.len() < 2 * APART_KINDS {
            j -= 1;
            cand.push(self.held_all[j]);
        }
        for c in 0..cand.len() {
            if kk.len() >= APART_KINDS {
                break;
            }
            let h = cand[c];
            let x = self.tm.at(h);
            let (n, a) = (self.tm.args[(x.a + 1) as usize], self.tm.args[(x.a + 2) as usize]);
            let k = *self.held_k.get(&h).unwrap();
            let mut seen = false;
            for q in 0..kk.len() {
                seen = seen || kk[q] == k && kinds[2 * q] == n && kinds[2 * q + 1] == a;
            }
            if !seen {
                kk.push(k);
                kinds.push(n);
                kinds.push(a);
            }
        }
        let mut gl = self.take_u32();
        let mut q: usize = 0;
        while q < pairs.len() {
            for side in 0..2usize {
                let (g, x) = if side == 0 {
                    (pairs[q], pairs[q + 1])
                } else {
                    (pairs[q + 1], pairs[q])
                };
                gl.clear_copy();
                if let Some(l) = self.held_by_ptr.get(&g) {
                    gl.extend_copy(l);
                }
                for i in 0..gl.len() {
                    if !self.gift.contains_key(&gl[i]) {
                        continue;
                    }
                    let va = (*self.held_p.get(&gl[i]).unwrap() & 0xFFFFFFFFu64) as u32;
                    let ov0 = self.ov;
                    self.ov = va;
                    for r in 0..kk.len() {
                        let _ = self.held_atom(kk[r], x, kinds[2 * r], kinds[2 * r + 1]);
                    }
                    self.ov = ov0;
                }
            }
            q += 2;
        }
        let res = self.apart_holds(&hyps, goal);
        self.put_u32(gl);
        self.put_u32(cand);
        self.put_u64(kk);
        self.put_u32(kinds);
        self.put_u32(qs);
        self.put_u32(hyps);
        self.put_u32(pairs);
        return res;
    }

    fn wrap_defs(self: &mut Self, f: u32, hyps: &mut Vector<u32>, depth: u32) {
        if depth > 8 {
            return;
        }
        let x = self.tm.at(f);
        if x.op == T_AND || x.op == T_OR {
            self.wrap_defs(x.a, hyps, depth + 1);
            self.wrap_defs(x.b, hyps, depth + 1);
        } else if x.op == T_NOT {
            self.wrap_defs(x.a, hyps, depth + 1);
        } else if x.op == T_CALL && self.sq_of(f) == 0 && !self.held_p.contains_key(&f) {
            let d = match_def(&self.def_of, &self.defs, f);
            if d != NONE && !hyps.contains(&d) {
                hyps.push(d);
                self.wrap_defs(d, hyps, depth + 1);
            }
        }
    }

    fn inst_defs(self: &mut Self, f: u32, hyps: &mut Vector<u32>, depth: u32) {
        let mut stack = Vector::<u32>::new();
        let mut seen = Map::<u32, bool>::new();
        stack.push(f);
        for _s in 0..LIN_MAX * 16 {
            if stack.len() == 0 {
                return;
            }
            let t = stack.pop().unwrap();
            if seen.contains_key(&t) {
                continue;
            }
            seen.insert(t, true);
            let x = self.tm.at(t);
            if x.op == T_AND || x.op == T_OR {
                stack.push(x.a);
                stack.push(x.b);
            } else if x.op == T_NOT {
                stack.push(x.a);
            } else if x.op == T_CALL && self.sq_of(t) == 0 && !self.held_p.contains_key(&t) {
                let d = match_def(&self.def_of, &self.defs, t);
                if d != NONE && !hyps.contains(&d) {
                    hyps.push(d);
                    if depth < 8 {
                        self.inst_defs(d, hyps, depth + 1);
                    }
                }
            }
        }
    }

    fn held_named(self: &mut Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        if depth > 12 || out.len() >= APART_KINDS {
            return;
        }
        if self.held_p.contains_key(&f) {
            if !out.contains(&f) {
                out.push(f);
            }
            return;
        }
        let x = self.tm.at(f);
        if x.op == T_AND || x.op == T_OR {
            self.held_named(x.a, out, depth + 1);
            self.held_named(x.b, out, depth + 1);
        } else if x.op == T_NOT {
            self.held_named(x.a, out, depth + 1);
        } else if x.op == T_CALL && self.sq_of(f) == 0 {
            let d = self.def_body(f);
            if d != NONE && d != f {
                self.held_named(d, out, depth + 1);
            }
        }
    }

    fn closures_of(self: &mut Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        if depth > 16 {
            return;
        }
        if self.qof.contains_key(&f) {
            if !out.contains(&f) {
                out.push(f);
            }
            return;
        }
        let x = self.tm.at(f);
        if x.op == T_AND || x.op == T_OR {
            self.closures_of(x.a, out, depth + 1);
            self.closures_of(x.b, out, depth + 1);
        } else if x.op == T_CALL && depth < 4 {
            let body = self.def_body(f);
            if body != NONE && body != f {
                self.closures_of(body, out, depth + 1);
            }
        }
    }

    fn defs_near(self: &mut Self, t: u32, hyps: &mut Vector<u32>, qs: &mut Vector<u32>, depth: u32) {
        if depth > 4 {
            return;
        }
        if let Some(d) = self.def_of.get(&t) {
            let f = self.defs[(*d) as usize];
            if !hyps.contains(&f) {
                hyps.push(f);
                self.closures_of(f, qs, 0);
            }
        }
        let mut ops = Vector::<u32>::new();
        self.tm.operands(t, &mut ops);
        for j in 0..ops.len() {
            self.defs_near(ops[j], hyps, qs, depth + 1);
        }
    }

    fn ne_pairs(self: &Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        if depth > 48 {
            return;
        }
        let x = self.tm.at(f);
        if x.op == T_AND || x.op == T_OR {
            self.ne_pairs(x.a, out, depth + 1);
            self.ne_pairs(x.b, out, depth + 1);
        } else if x.op == T_NE {
            out.push(x.a);
            out.push(x.b);
        } else if x.op == T_NOT && self.tm.at(x.a).op == T_EQ {
            let e = self.tm.at(x.a);
            out.push(e.a);
            out.push(e.b);
        }
    }

    fn stated_part(self: &Self, pc: &Vector<u32>, t: u32) bool {
        let mut parts = Vector::<u32>::new();
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            if parts.contains(&t) {
                return true;
            }
            if self.tm.at(pc[j]).op != T_CALL {
                continue;
            }
            let body = self.def_body(pc[j]);
            if body == NONE {
                continue;
            }
            parts.clear_copy();
            self.conjuncts(body, &mut parts, 0);
            if parts.contains(&t) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn inv_here(self: &Self, m: ModuleId, ty: TypeId) bool {
        if self.struct_inv_here(m, ty) {
            return true;
        }
        let ps = unsafe &mut *self.ps.get();
        let mut es = replace(&mut ps.s_u64_a, Vector::<u64>::new());
        es.clear_copy();
        self.enum_invs(m, ty, &mut es);
        let mut q: usize = 2;
        while q < es.len() {
            if es[q] != 0 {
                ps.s_u64_a = es;
                return true;
            }
            q += 3;
        }
        ps.s_u64_a = es;
        let mut fs = replace(&mut ps.s_u64_b, Vector::<u64>::new());
        fs.clear_copy();
        self.struct_field_invs(m, ty, &mut fs);
        let found = fs.len() != 0;
        ps.s_u64_b = fs;
        return found;
    }

    fn struct_inv_here(self: &Self, m: ModuleId, ty: TypeId) bool {
        let d = self.inv_method_of(m, ty);
        return d.node != NODE_NONE && d.module == self.m;
    }

    pub(module) fn payload_moved(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, sid: u32) {
        if self.inv_locs.len() == 0 {
            return;
        }
        let st = b.stmt(sid);
        if st.kind != ir::ST_ASSIGN {
            return;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind != ir::RV_USE {
            return;
        }
        let op = b.operand(rv.a);
        if op.kind == ir::OP_CONST {
            return;
        }
        let p = b.place(op.data);
        if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DOWNCAST || !self.inv_locs.contains(&p.base) {
            return;
        }
        if op.kind == ir::OP_MOVE || self.inv_owns(b.module, b.local(p.base).ty) {
            state.set(p.base as usize, NONE);
        }
    }

    fn enum_inv(self: &mut Self, m: ModuleId, ty: TypeId, v: u32, state: &Vector<u32>) u32 {
        if !self.inv_here(m, ty) {
            return NONE;
        }
        let mut es = self.take_u64();
        self.enum_invs(m, ty, &mut es);
        if es.len() == 0 {
            self.put_u64(es);
            return NONE;
        }
        let vx0 = self.tm.at(v);
        let lit = vx0.op == T_AGG && vx0.k_ix != 0;
        let t = self.tm.make0(T_TAG, v, 0, 32, false);
        let mut f = self.tm.boolean(true);
        let mut some = self.tm.boolean(false);
        let mut q: usize = 0;
        while q < es.len() {
            let ord = es[q];
            let tag = es[q + 1];
            let (pm, pt) = ((es[q + 2] >> 32) as ModuleId, (es[q + 2] & 0xFFFFFFFFu64) as TypeId);
            q += 3;
            let kt0 = self.tm.int(wide(tag as i64), 32, false);
            let is0 = self.tm.cmp(T_EQ, t, kt0);
            some = self.tm.or(some, is0);
            if es[q - 1] == 0 || lit && self.tm.num(&vx0) != wide(ord as i64 + 1) {
                continue;
            }
            let vx = self.tm.at(v);
            let dv = if vx.op == T_AGG && self.tm.num(&vx) == wide(ord as i64 + 1) {
                let mut ms = Vector::<u32>::new();
                self.tm.operands(v, &mut ms);
                self.tm.pool(T_AGG, &ms, Num::zero())
            } else {
                self.tm.make_k(T_DOWN, v, 0, W_OTHER, false, wide(ord as i64))
            };
            let key = self.tm.int(Num::zero(), 64, false);
            let (w, sg) = self.ty_of(pm, pt);
            let x0 = self.sel(dv, key, w, sg);
            let x = if w == W_OTHER {
                self.eta(pm, pt, x0, 0)
            } else {
                x0
            };
            let fi = self.payload_inv(m, ty, pm, pt, x, state);
            if fi == NONE {
                continue;
            }
            if lit {
                f = self.tm.and(f, fi);
            } else {
                let ni = self.tm.not(is0);
                let c = self.tm.or(ni, fi);
                f = self.tm.and(f, c);
            }
        }
        self.put_u64(es);
        return if lit {
            f
        } else {
            self.tm.and(f, some)
        };
    }

    fn payload_inv(self: &mut Self, m: ModuleId, ty: TypeId, pm: ModuleId, pt: TypeId, x: u32, state: &Vector<u32>) u32 {
        let mut binds = Vector::<u64>::new();
        let d = self.inv_method(pm, pt, &mut binds);
        if d.node == NODE_NONE {
            return NONE;
        }
        let mut q: usize = 1;
        while q < binds.len() {
            let (am, at) = ((binds[q] >> 32) as ModuleId, (binds[q] & 0xFFFFFFFFu64) as TypeId);
            let (sm, st) = self.arg_of(m, ty, am, at);
            binds.set(q, sm as u64 << 32 | st as u64);
            q += 2;
        }
        let arg = self.tm.unary(T_REF, x, W_OTHER, false);
        return self.inv_term(d, binds, arg, x, state);
    }

    pub(module) fn struct_field_invs(self: &Self, m: ModuleId, ty: TypeId, out: &mut Vector<u64>) {
        if ty == TYPE_NONE || self.struct_inv_here(m, ty) {
            return;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return;
        }
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return;
        }
        let da = self.ast_of(dm);
        let ms = da.ext(dn).aggregate.members;
        let mut fidx: u64 = 0;
        for j in 0..ms.len {
            let fid = da.list(ms)[j as usize];
            let mn = da.at_const(fid);
            if mn.kind != NodeKind::NODE_FIELD {
                continue;
            }
            let ft = da.member_ty(fid);
            let (pm, ptt) = self.arg_of(rm, rt, dm, ft);
            if self.struct_inv_here(pm, ptt) {
                out.push(fidx);
                out.push(pm as u64 << 32 | ptt as u64);
            }
            fidx += 1;
        }
    }

    fn struct_fields_inv(self: &mut Self, m: ModuleId, ty: TypeId, v: u32, state: &Vector<u32>) u32 {
        let mut fs = self.take_u64();
        self.struct_field_invs(m, ty, &mut fs);
        if fs.len() == 0 {
            self.put_u64(fs);
            return NONE;
        }
        let mut f = self.tm.boolean(true);
        let mut any = false;
        let mut q: usize = 0;
        while q < fs.len() {
            let fidx = fs[q];
            let (pm, pt) = ((fs[q + 1] >> 32) as ModuleId, (fs[q + 1] & 0xFFFFFFFFu64) as TypeId);
            q += 2;
            let key = self.tm.int(wide(fidx as i64), 64, false);
            let (w, sg) = self.ty_of(pm, pt);
            let x0 = self.sel(v, key, w, sg);
            let x = if w == W_OTHER {
                self.eta(pm, pt, x0, 0)
            } else {
                x0
            };
            let fi = self.payload_inv(m, ty, pm, pt, x, state);
            if fi != NONE {
                f = self.tm.and(f, fi);
                any = true;
            }
        }
        self.put_u64(fs);
        return pick(any, f, NONE);
    }

    pub(module) fn enum_invs(self: &Self, m: ModuleId, ty: TypeId, out: &mut Vector<u64>) {
        if ty == TYPE_NONE {
            return;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return;
        }
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_ENUM {
            return;
        }
        let ms = self.ast_of(dm).ext(dn).aggregate.members;
        let mut ord: i64 = 0;
        for j in 0..ms.len {
            let mn = *self.ast_of(dm).at_const(self.ast_of(dm).list(ms)[j as usize]);
            if mn.kind != NodeKind::NODE_VARIANT {
                continue;
            }
            let mut tag = ord;
            let mut neg = false;
            if self.enum_explicit_cached(dm, dn) && !lay::variant_tag(self.pkg(), dm, dn, ord, &mut tag, &mut neg) {
                out.clear();
                return;
            }
            let ps = mn.as_data.variant.payload;
            let mut pay: u64 = 0;
            if ps.len == 1 {
                let pt = self.ast_of(dm).member_ty(self.ast_of(dm).list(ps)[0]);
                let (pm, ptt) = self.arg_of(rm, rt, dm, pt);
                if self.struct_inv_here(pm, ptt) {
                    pay = pm as u64 << 32 | ptt as u64;
                }
            }
            out.push(ord as u64);
            out.push(tag as u64 & 0xFFFFFFFFu64);
            out.push(pay);
            ord += 1;
        }
    }

    // Outside a struct's own module its invariant is assumed on every value; inside its own module
    // a body may temporarily break it and must re-prove it at exits and unwind points (`inv_need`).
    pub(module) fn inv_fact(self: &mut Self, m: ModuleId, ty: TypeId, v: u32) {
        if v == NONE || self.tflag(v, TF_INV_FACT) {
            return;
        }
        let d = self.inv_method_of(m, ty);
        if d.node == NODE_NONE || d.module == self.m {
            return;
        }
        self.tflag_set(v, TF_INV_FACT);
        let mut st = self.take_u32();
        st.push(self.tm.var(W_OTHER, false));
        let ov0 = replace(&mut self.ov, OV_VALUE);
        let f = self.inv_of(m, ty, v, &st);
        self.ov = ov0;
        self.put_u32(st);
        if f == NONE {
            return;
        }
        if let Some(i) = self.def_of.get(&v) {
            let j = (*i) as usize;
            let g = self.tm.and(self.defs[j], f);
            self.defs.set(j, g);
            return;
        }
        self.def_of.insert(v, self.defs.len() as u32);
        self.tflag_set(v, TF_HAS_DEF);
        self.defs.push(f);
    }

    pub(module) fn inv_need(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pc: &Vector<u32>,
        ty: TypeId,
        v: u32,
        key: u64,
        sp: tok::Span,
        what: str,
    ) u32 {
        if self.ghost_fn || v == NONE || !self.inv_here(b.module, ty) {
            return NONE;
        }
        let f = self.inv_of(b.module, ty, v, state);
        if f == NONE || pc.contains(&f) {
            return f;
        }
        let ok0 = !self.over && !(self.refining && !self.refine_all);
        self.inv_goal = true;
        if let Some(example) = self.oblige_core(
            pc,
            f,
            OB_TYPE_INV << 56 | key,
            sp,
            "cannot prove the invariant of this struct",
        ) {
            let (dm, dn) = self.decl_of(b.module, ty);
            let a = self.ast_of(dm);
            let name = self.text(dm, a.at_const(a.ext_name(dn)).span);
            self.report2(
                OB_TYPE_INV << 56 | key,
                dc::CANNOT_PROVE_CONTRACT,
                sp,
                format("cannot prove the invariant of '{}' {}", name, what),
                String::from_str(
                    "the code of a struct's file proves its invariant wherever a value leaves a body, and where a panic may unwind past it",
                ),
                example,
            );
        }
        self.inv_goal = false;
        return pick(ok0 && !self.over && !self.failed.contains_key(&(OB_TYPE_INV << 56 | key)), f, NONE);
    }

    pub(module) fn inv_unwind(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pc: &Vector<u32>,
        key: u64,
        sp: tok::Span,
        what: str,
        skip: u32,
    ) Vector<u32> {
        return self.inv_unwind_at(b, state, pc, key, sp, what, skip, 0, state);
    }

    fn inv_unwind_at(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pc: &Vector<u32>,
        key: u64,
        sp: tok::Span,
        what: str,
        skip: u32,
        uw_post: u64,
        uw_st: &Vector<u32>,
    ) Vector<u32> {
        let mut out = Vector::<u32>::new();
        if self.ghost_fn {
            return out;
        }
        let mut pcp = Vector::<u32>::new();
        let sub = key >> INV_SUB_SHIFT;
        let own = sub == INV_SUB_ASSERT_UNWIND || sub == INV_SUB_STMT_UNWIND || sub == INV_SUB_SAFEPOINT_UNWIND;
        let cond = own && self.no_panic && self.pan_cond != NONE;
        if cond {
            pcp = self.take_u32();
            pcp.extend_copy(pc);
            pcp.push(self.pan_cond);
        }
        let pu = pick(cond, &pcp, pc);
        let sep = sub == INV_SUB_CALL_UNWIND || sub == INV_SUB_DROP_UNWIND || sub == INV_SUB_LOOP_BACK;
        let mut ats = if sep {
            self.take_u32()
        } else {
            Vector::<u32>::new()
        };
        for j in 0..self.inv_locs.len() {
            let l = self.inv_locs[j] as usize;
            if l as u32 == skip || self.inv_dead.contains(&(l as u32)) {
                continue;
            }
            let v = state[l];
            let ty = self.loc_ty(b, l);
            let post = (uw_post & drv_bit(j)) != 0;
            let f = if post {
                let _ = self.inv_need(b, uw_st, pu, ty, uw_st[l], key | l as u64 << 32, sp, what);
                self.inv_of(b.module, ty, v, state)
            } else {
                self.inv_need(b, state, pu, ty, v, key | l as u64 << 32, sp, what)
            };
            if f != NONE && !cond && !post {
                out.push(f);
            }
            if sep && f != NONE {
                let ov = self.ov;
                let mut hg = self.take_u64();
                let ex0 = replace(&mut self.hg_exact, true);
                self.held_g(f, ov, &mut hg);
                self.hg_exact = ex0;
                for q in 0..hg.len() {
                    let h = (hg[q] >> 32) as u32;
                    let g = self.guard_or(h, (hg[q] & 0xFFFFFFFFu64) as u32);
                    ats.push(h);
                    ats.push(g);
                    ats.push(l as u32);
                }
                self.put_u64(hg);
            }
        }
        if sep && ats.len() != 0 {
            let mut pl = self.take_u32();
            pl.extend_copy(pu);
            self.lent_claims(b, state, &mut pl, &mut ats);
            if ats.len() > 3 {
                self.gift_pc.clear_copy();
                self.gift_pc.extend_copy(&pl);
                let g = self.apart_all(&ats);
                self.gift_pc.clear_copy();
                if !self.tm.is_true(g) && !self.apart_holds(&pl, g) {
                    if let Some(example) = self.oblige_core(
                        &pl,
                        g,
                        OB_TYPE_INV << 56 | key | 0x3FFFFu64 << 32,
                        sp,
                        "cannot prove that the values left hold distinct blocks",
                    ) {
                        self.report2(
                            OB_TYPE_INV << 56 | key | 0x3FFFFu64 << 32,
                            dc::CANNOT_PROVE_CONTRACT,
                            sp,
                            format("cannot prove that the values left {} hold distinct blocks", what),
                            String::from_str("each block has one holder: two values that hold one block free it twice"),
                            example,
                        );
                    }
                }
            }
            self.put_u32(pl);
        }
        if sep {
            self.put_u32(ats);
        }
        if cond {
            self.put_u32(pcp);
        }
        return out;
    }

    pub(module) fn overwrite_state(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        t: &ir::Terminator,
        dead: u32,
    ) (Vector<u32>, u32) {
        let mut st = state.clone();
        let nb = b.block(t.t0);
        if nb.stmt_len == 0 {
            return st, dead;
        }
        let s = b.stmt(nb.stmt_start);
        if s.kind != ir::ST_ASSIGN || s.place != t.a {
            return st, dead;
        }
        let rv = b.rvalue(s.rvalue);
        if rv.kind != ir::RV_USE || rv.b != 0 {
            return st, dead;
        }
        let op = b.operand(rv.a);
        if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 {
            return st, dead;
        }
        let src = b.place(op.data).base;
        let lt = b.local(src).ty;
        if src == b.place(t.a).base || !self.inv_locs.contains(&src) || self.ast_of(b.module).type_at(lt).kind == TypeKind::TYPE_REFERENCE || !self.inv_owns(
            b.module,
            lt,
        ) {
            return st, dead;
        }
        let v = state[src as usize];
        let p = b.place(t.a);
        let (holder, from) = if p.proj_len != 0 && b.proj(p.proj_start).kind == ir::PJ_DEREF {
            (self.slot_of[p.base as usize], 1u32)
        } else {
            (p.base, 0u32)
        };
        if v == NONE || holder == NONE {
            return st, dead;
        }
        for j in from..p.proj_len {
            let pj = b.proj(p.proj_start + j);
            if pj.kind != ir::PJ_FIELD || pj.data == ir::PJ_UNION_FIELD {
                return st, dead;
            }
        }
        let old = st[holder as usize];
        let nv = if from == p.proj_len {
            v
        } else if old == NONE {
            NONE
        } else {
            self.update(b, b.module, &mut st, &p, from, old, v, false)
        };
        if nv == NONE {
            return st, dead;
        }
        st.set(holder as usize, nv);
        return st, src;
    }

    pub(module) fn inv_proved(pc: &mut Vector<u32>, fs: &Vector<u32>) {
        for j in 0..fs.len() {
            if !pc.contains(&fs[j]) {
                pc.push(fs[j]);
            }
        }
    }

    pub(module) fn op_panics(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, rv: &ir::Rvalue) u32 {
        if rv.kind != ir::RV_BINARY {
            return NONE;
        }
        let op = rv.c;
        let xty = cb.operand(rv.a).ty;
        if xty != TYPE_NONE && self.raw_ptr_ty(cm, xty) {
            return self.tm.boolean(false);
        }
        if self.float_w(cm, xty) != 0 {
            return self.tm.boolean(false);
        }
        let x = self.operand(cb, cm, state, rv.a, false);
        let y = self.operand(cb, cm, state, rv.b, false);
        if !self.tm.is_int(x) || !self.tm.is_int(y) {
            return NONE;
        }
        let xt = self.tm.at(x);
        if xt.w <= W_BOOL || exact_w(xt.w) || self.tm.at(y).w != xt.w || self.tm.at(y).sg != xt.sg {
            return NONE;
        }
        let to = if op == tt::TokenType::Plus as u8 {
            T_ADD
        } else if op == tt::TokenType::Minus as u8 {
            T_SUB
        } else if op == tt::TokenType::Star as u8 {
            T_MUL
        } else {
            0
        };
        if to != 0 {
            let e = self.tm.arith(to, x, y, xt.w, xt.sg);
            let fits = self.tm.in_range(e);
            return self.tm.not(fits);
        }
        if (op == tt::TokenType::Slash as u8 || op == tt::TokenType::Percent as u8) && !xt.sg {
            let z = self.tm.int(Num::zero(), xt.w, false);
            return self.tm.cmp(T_EQ, y, z);
        }
        return NONE;
    }

    pub(module) const fn may_panic(rv: &ir::Rvalue) bool {
        if rv.kind == ir::RV_BINARY {
            let op = rv.c;
            return op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8 || op == tt::TokenType::Star as u8 || op == tt::TokenType::Slash as u8 || op == tt::TokenType::Percent as u8 || op == tt::TokenType::LeftShift as u8 || op == tt::TokenType::RightShift as u8;
        }
        if rv.kind == ir::RV_UNARY {
            return rv.b as u8 == tt::TokenType::Minus as u8;
        }
        if rv.kind == ir::RV_CAST {
            return rv.b == ir::CAST_COERCE_FROM as u32;
        }
        if rv.kind == ir::RV_SIMD {
            return rv.c == ir::SIMD_ABS || rv.c == ir::SIMD_NARROW_CHECKED || rv.c == ir::SIMD_GATHER || rv.c == ir::SIMD_SCATTER || rv.c == ir::SIMD_LOAD_MASKED || rv.c == ir::SIMD_STORE_MASKED || rv.c == ir::SIMD_COMPRESS_STORE;
        }
        return rv.kind == ir::RV_INTRINSIC && ir::is_check(rv.c);
    }

    pub(module) const fn loc_ty(self: &Self, b: &ir::CoreBody, l: usize) TypeId {
        return if l < b.locals_len() {
            b.local(l as u32).ty
        } else {
            self.slot_ty[l - b.locals_len()]
        };
    }

    pub(module) fn inv_scan(self: &mut Self, b: &ir::CoreBody) {
        self.inv_locs.clear_copy();
        self.inv_end = NONE;
        if self.ghost_fn {
            return;
        }
        let ends = self.iface_method(b.owner, &self.freel) == "free" && b.args != 0;
        let recv = b.returns as usize;
        let recv_slot = if ends {
            self.slot_of[recv]
        } else {
            NONE
        };
        self.inv_end = recv_slot;
        for l in 0..b.locals_len() + self.slot_ty.len() {
            if ends && (l == recv || l as u32 == recv_slot) {
                continue;
            }
            if self.inv_here(b.module, self.loc_ty(b, l)) {
                self.inv_locs.push(l as u32);
            }
        }
    }

    fn arg_target(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator, j: u32) (TypeId, u32) {
        let oid = b.oper_arg((t.args_start + j) as usize);
        let op = b.operand(oid);
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
            return TYPE_NONE, NONE;
        }
        let x = self.operand(b, b.module, &mut path.state, oid, false);
        if self.autoref(b, b.module, t, j) {
            return op.ty, x;
        }
        let y = *self.ast_of(b.module).type_at(op.ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return y.as_data.elem, self.deref(&path.state, x, b.module, y.as_data.elem);
        }
        return op.ty, x;
    }

    const fn foreign(self: &Self, x: u32) bool {
        if x == NONE {
            return false;
        }
        let op = self.tm.at(x).op;
        return op != T_MREF && op != T_PREF && op != T_REF;
    }

    pub(module) fn foreign_deref(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, p: &ir::Place) u32 {
        for k in 0..p.proj_len {
            if b.proj(p.proj_start + k).kind == ir::PJ_DEREF && self.foreign(
                self.read_prefix(b, b.module, state, p, k, false),
            ) {
                return k;
            }
        }
        return p.proj_len;
    }

    pub(module) fn arg_foreign(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator, j: u32) bool {
        let oid = b.oper_arg((t.args_start + j) as usize);
        let op = b.operand(oid);
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
            return false;
        }
        if self.autoref(b, b.module, t, j) {
            let p = b.place(op.data);
            return self.foreign_deref(b, &mut path.state, &p) < p.proj_len;
        }
        if self.ast_of(b.module).type_at(op.ty).kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        let x = self.operand(b, b.module, &mut path.state, oid, false);
        return self.foreign(x);
    }

    fn inv_assume_arg(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator, j: u32) u32 {
        let (ty, v) = self.arg_target(b, path, t, j);
        if v == NONE || !self.inv_here(b.module, ty) {
            return NONE;
        }
        let f = self.inv_of(b.module, ty, v, &path.state);
        if f != NONE && !path.pc.contains(&f) {
            path.pc.push(f);
        }
        return f;
    }

    fn wrapper_field_target(self: &Self, b: &ir::CoreBody, p: &ir::Place) u32 {
        let mut tg = NONE;
        let mut fi: u32 = 0;
        if p.proj_len == 1 {
            if self.slot_of[p.base as usize] != NONE {
                return NONE;
            }
            tg = p.base;
            fi = p.proj_start;
        } else if p.proj_len == 2 {
            let sl = self.slot_of[p.base as usize];
            if sl == NONE || b.proj(p.proj_start).kind != ir::PJ_DEREF {
                return NONE;
            }
            tg = sl;
            fi = p.proj_start + 1;
        } else {
            return NONE;
        }
        let fj = b.proj(fi);
        if fj.kind != ir::PJ_FIELD || fj.data == ir::PJ_UNION_FIELD {
            return NONE;
        }
        let tty = self.loc_ty(b, tg as usize);
        let mut fs = Vector::<u64>::new();
        self.struct_field_invs(b.module, tty, &mut fs);
        if fs.len() != 2 {
            return NONE;
        }
        let fidx = if fj.data == ir::IR_NONE {
            self.field_index(b.module, tty, fj.sub)
        } else {
            fj.data as i64
        };
        return pick(fidx >= 0 && fidx as u64 == fs[0], tg, NONE);
    }

    pub(module) fn inv_call(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        if self.ghost_fn || self.facts_only || self.is_ghost(t.callee) || self.exits(t.callee) {
            return;
        }
        for j in 0..t.args_len {
            let shared = self.arg_shared(b, t, j);
            if self.arg_foreign(b, path, t, j) {
                let f = self.inv_assume_arg(b, path, t, j);
                self.src_mark(f, 1 + j | SRC_MEM);
                self.ov_name_as(f, 1 + j | pick(shared, SRC_REF, 0u32), !shared);
                continue;
            }
            let (ty, v) = self.arg_target(b, path, t, j);
            let f = self.inv_need(
                b,
                &path.state,
                &path.pc,
                ty,
                v,
                INV_SUB_CALL_ARG << INV_SUB_SHIFT | j as u64 << 32 | t.span.start as u64,
                t.span,
                "at this call",
            );
            self.ov_name_as(f, 1 + j | pick(shared, SRC_REF, 0u32), !shared);
            if f != NONE && !path.pc.contains(&f) {
                path.pc.push(f);
            }
        }
        let (rw, far) = if self.inv_locs.len() != 0 || self.inv_end != NONE {
            self.gives_mem(b, path, t)
        } else {
            (0u64, 0u64)
        };
        self.uw_far = far;
        self.uw_took = false;
        self.uw_reach = if rw != 0 && self.may_write(b, t) {
            rw
        } else {
            0
        };
        self.uw_pre.clear_copy();
        if t.intr != ir::CI_NONE || self.unwind_free(t.callee, 0) {
            for j in 0..self.inv_locs.len() {
                let l = self.inv_locs[j];
                let v = path.state[l as usize];
                if v != NONE {
                    let s0 = replace(&mut self.ov_src, SRC_LOC | l);
                    let f = self.inv_of(b.module, self.loc_ty(b, l as usize), v, &path.state);
                    self.src_mark(f, SRC_LOC | l);
                    self.ov_src = s0;
                    self.uw_pre.push(l);
                    self.uw_pre.push(f);
                }
            }
            return;
        }
        if self.uw_reach != 0 {
            for j in 0..self.inv_locs.len() {
                let l = self.inv_locs[j];
                let v = path.state[l as usize];
                if v != NONE && (self.uw_reach & drv_bit(j)) != 0 && self.inv_raw(b.module, self.loc_ty(b, l as usize)) {
                    let f = self.inv_of(b.module, self.loc_ty(b, l as usize), v, &path.state);
                    self.uw_pre.push(l);
                    self.uw_pre.push(f);
                }
            }
        }
        let mut uw_post: u64 = 0;
        if self.uw_reach != 0 {
            let mut passed_whole: u64 = 0;
            for aj in 0..t.args_len {
                if self.arg_shared(b, t, aj) || self.arg_foreign(b, path, t, aj) {
                    continue;
                }
                let oid = b.oper_arg((t.args_start + aj) as usize);
                let op = b.operand(oid);
                if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
                    continue;
                }
                let p = b.place(op.data);
                let target = if self.autoref(b, b.module, t, aj) {
                    if p.proj_len == 0 {
                        let sl = self.slot_of[p.base as usize];
                        pick(sl != NONE, sl, p.base)
                    } else {
                        self.wrapper_field_target(b, &p)
                    }
                } else if self.ast_of(b.module).type_at(op.ty).kind == TypeKind::TYPE_REFERENCE {
                    let x = self.operand(b, b.module, &mut path.state, oid, false);
                    let rt = self.ref_target(x);
                    if rt != NONE {
                        rt
                    } else if p.proj_len == 0 {
                        self.slot_of[p.base as usize]
                    } else {
                        NONE
                    }
                } else if p.proj_len == 0 {
                    p.base
                } else {
                    NONE
                };
                if target != NONE {
                    for j in 0..self.inv_locs.len() {
                        if self.inv_locs[j] == target {
                            passed_whole |= drv_bit(j);
                        }
                    }
                }
            }
            for j in 0..self.inv_locs.len() {
                let l = self.inv_locs[j] as usize;
                if (self.uw_reach & ~passed_whole & drv_bit(j)) != 0 && self.inv_raw(b.module, self.loc_ty(b, l)) {
                    uw_post |= drv_bit(j);
                }
            }
        }
        let mut uw_st = Vector::<u32>::new();
        if uw_post != 0 {
            let wrote = self.one_mut_write(b, path, t);
            if wrote && self.ghost_unwind_tail(b, t) {
                self.mi_next.set = false;
                uw_post = 0;
            } else {
                let ep0 = path.state[path.state.len() - 1];
                uw_st = path.state.clone();
                uw_st.set(uw_st.len() - 1, self.tm.var(W_OTHER, false));
                if wrote {
                    self.mi_forward(&uw_st, ep0);
                }
            }
        }
        let fs = self.inv_unwind_at(
            b,
            &path.state,
            &path.pc,
            INV_SUB_CALL_UNWIND << INV_SUB_SHIFT | t.span.start as u64,
            t.span,
            "where this call may panic",
            NONE,
            uw_post,
            pick(uw_post != 0, &uw_st, &path.state),
        );
        Self::inv_proved(&mut path.pc, &fs);
    }

    // Checks whether a ghost call terminator's continuation `t.t0` is a pure unwind/return tail
    // (no observable writes, branches to non-trivial blocks, or live return value mutations) so
    // the caller can soundly elide trailing invariant checks on ghost-only exit paths.
    fn ghost_unwind_tail(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if t.dests_len > 1 || t.t0 as usize >= b.blocks_len() {
            return false;
        }
        if t.callee.node != NODE_NONE {
            let c = self.contract_of(t.callee);
            if c.node != NODE_NONE && self.has_clause(c, CT_ENSURES) {
                return false;
            }
            if self.cmp_member(t.callee) || self.alloc_call(t.callee) != AK_NONE || self.sq_kind(b, b.module, t) != 0 {
                return false;
            }
            let a = self.ast_of(t.callee.module);
            if a.at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION && a.ext(t.callee.node).function.is_extern() {
                return false;
            }
            if self.iface_method(t.callee, &self.wclone) == "clone" || self.iface_method(t.callee, &self.weq) == "eq" || self.iface_method(
                t.callee,
                &self.wdefault,
            ) == "default" {
                return false;
            }
        }
        let mut dest = NONE;
        if t.dests_len == 1 {
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.proj_len != 0 {
                return false;
            }
            dest = dp.base;
        }
        let nb = b.blocks_len();
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        let mut res_locs = Vector::<u32>::new();
        if dest != NONE {
            res_locs.push(dest);
        }
        let mut stack = Vector::<u32>::new();
        let mut ops = Vector::<u32>::new();
        // Phase 1: bounded CFG DFS from `t.t0` confirming every reachable block exits via return/drop only.
        let mut reached_ret = false;
        if t.t0 as usize < nb {
            seen.set(t.t0 as usize, true);
            stack.push(t.t0);
        }
        for _step in 0..nb + 1 {
            if stack.len() == 0 {
                return reached_ret;
            }
            let blk = stack.pop().unwrap();
            let mut ens_cont = NONE;
            for ci in 0..b.contracts.len() {
                let cs = b.contracts[ci];
                if cs.chain == blk && cs.kind == ir::CT_ENSURES {
                    ens_cont = cs.cont;
                    break;
                }
            }
            if ens_cont != NONE {
                if ens_cont as usize < nb && !seen[ens_cont as usize] {
                    seen.set(ens_cont as usize, true);
                    stack.push(ens_cont);
                }
                continue;
            }
            let bb = b.block(blk);
            let is_gb = self.gblk[blk as usize];
            for j in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(j);
                if st.kind == ir::ST_STORAGE_LIVE || st.kind == ir::ST_STORAGE_DEAD {
                    continue;
                }
                if st.kind != ir::ST_ASSIGN {
                    if !is_gb {
                        return false;
                    }
                    continue;
                }
                let p = b.place(st.place);
                let rv = b.rvalue(st.rvalue);
                let to_ret = p.base < b.returns && p.proj_len == 0;
                let copy_res = !is_gb && p.proj_len == 0 && rv.kind == ir::RV_USE && b.operand(rv.a).kind != ir::OP_CONST && b.place(
                    b.operand(rv.a).data,
                ).proj_len == 0 && res_locs.contains(&b.place(b.operand(rv.a).data).base);
                if copy_res {
                    if !to_ret && !res_locs.contains(&p.base) {
                        res_locs.push(p.base);
                    }
                    continue;
                }
                if !is_gb && !to_ret && b.local(p.base).dkind != ir::LK_GHOST && !self.ghost_field_place(b, &p) {
                    return false;
                }
                if !to_ret && res_locs.len() != 0 {
                    if tcl::rv_place(&rv) && res_locs.contains(&b.place(rv.a).base) {
                        return false;
                    }
                    tcl::rv_operands(b, &rv, &mut ops);
                    for q in 0..ops.len() {
                        let op = b.operand(ops[q]);
                        if op.kind != ir::OP_CONST && res_locs.contains(&b.place(op.data).base) {
                            return false;
                        }
                    }
                }
            }
            let term = bb.term;
            if term.kind == ir::TM_RETURN {
                reached_ret = true;
            } else if term.kind == ir::TM_GOTO {
                if term.t0 as usize < nb && !seen[term.t0 as usize] {
                    seen.set(term.t0 as usize, true);
                    stack.push(term.t0);
                }
            } else if term.kind == ir::TM_CALL {
                if term.callee.node == NODE_NONE || !self.is_ghost(term.callee) {
                    return false;
                }
                if res_locs.len() != 0 {
                    for j in 0..term.args_len {
                        let op = b.operand(b.oper_arg((term.args_start + j) as usize));
                        if op.kind != ir::OP_CONST && res_locs.contains(&b.place(op.data).base) {
                            return false;
                        }
                    }
                }
                if term.t0 as usize < nb && !seen[term.t0 as usize] {
                    seen.set(term.t0 as usize, true);
                    stack.push(term.t0);
                }
            } else if is_gb && (term.kind == ir::TM_ASSERT || term.kind == ir::TM_SWITCH) {
                if term.t0 as usize < nb && !seen[term.t0 as usize] {
                    seen.set(term.t0 as usize, true);
                    stack.push(term.t0);
                }
                if term.kind == ir::TM_SWITCH {
                    for j in term.sw_start..term.sw_start + term.sw_len {
                        let nxt = (b.switch_pair(j as usize) & 0xFFFFFFFFu64) as u32;
                        if nxt as usize < nb && !seen[nxt as usize] {
                            seen.set(nxt as usize, true);
                            stack.push(nxt);
                        }
                    }
                }
            } else {
                return false;
            }
        }
        return false;
    }

    fn unwind_free(self: &mut Self, d: DefId, depth: u32) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        if self.panics(d) {
            return self.exits(d);
        }
        let a = self.ast_of(d.module);
        if self.is_ghost(d) || a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_extern() {
            return true;
        }
        if self.iface_fn(d) {
            return false;
        }
        if self.total(d) || self.unal_kind(d) != 0 || self.wide_kind(d) != 0 || self.soft_kind(d) != 0 {
            return true;
        }
        let c = self.contract_of(d);
        if self.may_panic_clause(c) {
            return false;
        }
        if depth > UNWIND_DEPTH {
            self.uw_open = true;
            return false;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(v) = self.uw_memo.get(&key) {
            return *v;
        }
        if self.uw_busy.contains(&key) {
            // Do not memoize answers that hit a recursion cycle or depth cap so results stay query-order independent.
            self.uw_open = true;
            return true;
        }
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                self.uw_memo.insert(key, false);
                return false;
            },
        };
        if !self.proves_no_panic(d, c) && self.may_panic_fn(d, 0) != 0 {
            self.uw_memo.insert(key, false);
            return false;
        }
        let open0 = replace(&mut self.uw_open, false);
        self.uw_busy.push(key);
        let mut r = true;
        for blk in 0..cb.blocks_len() {
            if !r || self.site_block(cb, blk) {
                continue;
            }
            let t = cb.block(blk as u32).term;
            if t.kind == ir::TM_DROP || t.kind == ir::TM_CALL && t.intr == ir::CI_NONE && !self.unwind_free(
                t.callee,
                depth + 1,
            ) {
                r = false;
            }
        }
        let _ = self.uw_busy.pop();
        if !self.uw_open {
            self.uw_memo.insert(key, r);
        }
        self.uw_open = self.uw_open || open0;
        return r;
    }

    fn inv_raw(self: &mut Self, m: ModuleId, ty: TypeId) bool {
        let d = self.inv_method_of(m, ty);
        return d.node == NODE_NONE || self.reads_raw(d);
    }

    fn gives_mem(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) (u64, u64) {
        let mut r: u64 = 0;
        if t.callee.node == NODE_NONE && t.a != NONE {
            r = self.op_drv(b, t.a);
        }
        let mut all = r;
        for j in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
                continue;
            }
            let from = self.drv[b.place(op.data).base as usize];
            all |= from;
            if self.arg_shared(b, t, j) || self.shared_read(b, t, j) {
                continue;
            }
            if self.arg_foreign(b, path, t, j) {
                r |= from;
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
                r |= from;
            }
        }
        return r, all;
    }

    // Held-block reachability: a block owned by an invariant-bearing value can be reached only
    // through that value or pointers derived from it, never via statics, foreign memory, integers,
    // or unrelated holders (`launder_check` enforces this).
    pub(module) fn drv_scan(self: &mut Self, b: &ir::CoreBody) {
        let n = b.locals_len();
        self.drv.clear_copy();
        if self.inv_locs.len() == 0 && self.inv_end == NONE {
            self.drv.resize_default(n);
            return;
        }
        let mut flows = Vector::<bool>::with_capacity(n);
        let mut holds = Vector::<bool>::with_capacity(n);
        for l in 0..n {
            self.drv.push(0);
            flows.push(!self.no_borrow(b.module, b.local(l as u32).ty, 0));
            holds.push(self.holder_ty(b.module, b.local(l as u32).ty));
        }
        for j in 0..self.inv_locs.len() {
            self.drv_seed(b, self.inv_locs[j], drv_bit(j), 0);
        }
        if self.inv_end != NONE {
            self.drv_seed(b, self.inv_end, 1u64 << 63, 0);
        }
        let mut ops = self.take_u32();
        let mut back = self.take_u32();
        let mut moved = Vector::<bool>::new();
        let mut changed = true;
        let mut rounds: usize = 0;
        while changed {
            assert(rounds <= 64 * n, "each round of drv_scan grows a set");
            rounds += 1;
            changed = false;
            for k in 0..b.stmts_len() {
                let st = b.stmt(k as u32);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                let d = b.place(st.place).base;
                let mut m: u64 = 0;
                back.clear_copy();
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                    let pb = b.place(rv.a).base;
                    m = self.drv[pb as usize];
                    back.push(pb);
                } else if tcl::rv_place(&rv) {
                    m = self.drv[b.place(rv.a).base as usize];
                }
                tcl::rv_operands(b, &rv, &mut ops);
                for i in 0..ops.len() {
                    m |= self.op_drv(b, ops[i]);
                    let op = b.operand(ops[i]);
                    if op.kind != ir::OP_CONST && self.ptr_like(b.module, op.ty) {
                        back.push(b.place(op.data).base);
                    }
                }
                changed = self.drv_add(&flows, d, m) || changed;
                let md = self.drv[d as usize];
                for i in 0..back.len() {
                    changed = self.drv_add(&flows, back[i], md) || changed;
                }
            }
            for k in 0..b.blocks_len() {
                let t = b.block(k as u32).term;
                if t.kind != ir::TM_CALL {
                    continue;
                }
                let mut m: u64 = 0;
                if t.callee.node == NODE_NONE && t.a != NONE {
                    m = self.op_drv(b, t.a);
                }
                moved.clear_copy();
                for j in 0..t.args_len {
                    let o = b.oper_arg((t.args_start + j) as usize);
                    let op = b.operand(o);
                    let mv = op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 && holds[b.place(op.data).base as usize] && !self.autoref(
                        b,
                        b.module,
                        &t,
                        j,
                    );
                    moved.push(mv);
                    if !mv {
                        m |= self.op_drv(b, o);
                    }
                }
                for j in 0..t.dests_len {
                    let dp = b.place(b.dest_arg((t.dests_start + j) as usize));
                    if dp.proj_len != 0 || !holds[dp.base as usize] {
                        changed = self.drv_add(&flows, dp.base, m) || changed;
                    }
                }
                for j in 0..t.args_len {
                    let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                    if op.kind == ir::OP_CONST || moved[j as usize] {
                        continue;
                    }
                    let base = b.place(op.data).base;
                    let oy = *self.ast_of(b.module).type_at(op.ty);
                    let lent = if self.autoref(b, b.module, &t, j) {
                        b.place(op.data).proj_len == 0 && holds[base as usize]
                    } else {
                        oy.kind == TypeKind::TYPE_REFERENCE && self.holder_ty(b.module, oy.as_data.elem)
                    };
                    if !lent {
                        changed = self.drv_add(&flows, base, m) || changed;
                    }
                }
            }
        }
        self.put_u32(ops);
        self.put_u32(back);
    }

    const fn seed_holder_taint(
        self: &Self,
        b: &ir::CoreBody,
        l: u32,
        bit: u64,
        ltaint: &mut Vector<u64>,
        seeded: &mut Vector<bool>,
    ) bool {
        let n = b.locals_len();
        if l as usize < n {
            ltaint.set(l as usize, ltaint[l as usize] | bit);
            seeded.set(l as usize, true);
            return true;
        }
        let mut any = false;
        for p in b.returns..b.returns + b.args {
            if self.slot_of[p as usize] == l {
                ltaint.set(p as usize, ltaint[p as usize] | bit);
                seeded.set(p as usize, true);
                any = true;
            }
        }
        return any;
    }

    fn place_has_deref(self: &Self, b: &ir::CoreBody, dp: &ir::Place) bool {
        let d_ptr = self.ptr_like(b.module, b.local(dp.base).ty);
        for j in dp.proj_start..dp.proj_start + dp.proj_len {
            let pk = b.proj(j).kind;
            if pk == ir::PJ_DEREF || d_ptr && (pk == ir::PJ_INDEX_CONST || pk == ir::PJ_INDEX_OP) {
                return true;
            }
        }
        return false;
    }

    fn rvalue_taint(
        self: &Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        ltaint: &Vector<u64>,
        from_int: &Vector<bool>,
        seeded: &Vector<bool>,
        holds: &Vector<bool>,
        ops: &mut Vector<u32>,
    ) (u64, bool) {
        let mut m: u64 = 0;
        let mut fi = false;
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
            let sp = b.place(rv.a);
            let pb = sp.base as usize;
            if ltaint[pb] != 0 && (!seeded[pb] || sp.proj_len != 0) {
                m |= ltaint[pb];
                fi = fi || from_int[pb];
            }
        } else if tcl::rv_place(rv) {
            let sp = b.place(rv.a);
            let pb = sp.base as usize;
            if ltaint[pb] != 0 && (!seeded[pb] || !self.no_borrow(b.module, sp.ty, 0)) {
                m |= ltaint[pb];
                fi = fi || from_int[pb];
            }
        }
        tcl::rv_operands(b, rv, ops);
        let mut ptr_to_int = false;
        if rv.kind == ir::RV_CAST && ops.len() != 0 {
            let src_ty = b.operand(ops[0]).ty;
            let (rm, rt) = self.resolve(b.module, rv.target);
            if self.ptr_like(b.module, src_ty) && self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_BUILTIN {
                ptr_to_int = true;
            }
        }
        let mut ptr_diff = false;
        if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Minus as u8 && ops.len() == 2 {
            let o0 = b.operand(ops[0]);
            let o1 = b.operand(ops[1]);
            if o0.kind != ir::OP_CONST && o1.kind != ir::OP_CONST {
                let b0 = b.place(o0.data).base as usize;
                let b1 = b.place(o1.data).base as usize;
                if from_int[b0] && from_int[b1] && ltaint[b0] != 0 && ltaint[b0] == ltaint[b1] {
                    ptr_diff = true;
                }
            }
        }
        for i in 0..ops.len() {
            if ptr_diff {
                break;
            }
            let op = b.operand(ops[i]);
            if op.kind == ir::OP_CONST {
                continue;
            }
            let sp = b.place(op.data);
            let pb = sp.base as usize;
            if sp.proj_len == 0 && holds[pb] && (rv.kind == ir::RV_USE || rv.kind == ir::RV_AGGREGATE) {
                continue;
            }
            if ltaint[pb] == 0 || !from_int[pb] && !ptr_to_int && self.no_borrow(b.module, op.ty, 0) {
                continue;
            }
            m |= ltaint[pb];
            fi = fi || from_int[pb] || ptr_to_int;
        }
        return m, fi;
    }

    // Reject laundering a pointer derived from an invariant-holding value through a `static`,
    // unrelated memory, or a pointer-to-integer cast passed to a writing callee or returned.
    pub(module) fn launder_check(self: &mut Self, b: &ir::CoreBody) {
        const LAUNDER_HINT: str<'static> = "blocks an invariant holds must be reached only through their holding value";
        if self.ghost_fn {
            return;
        }
        let n = b.locals_len();
        let mut ltaint = Vector::<u64>::new();
        ltaint.resize_default(n);
        let mut own_dst = Vector::<u64>::new();
        own_dst.resize_default(n);
        let mut seeded = Vector::<bool>::new();
        seeded.resize_default(n);
        let mut holds = Vector::<bool>::with_capacity(n);
        let mut stat = Vector::<bool>::with_capacity(n);
        let mut from_int = Vector::<bool>::new();
        from_int.resize_default(n);
        // Phase 1: seed taint bitmasks on every invariant-holding local and parameter.
        let mut any_seed = false;
        for l in 0..n {
            holds.push(self.holder_ty(b.module, b.local(l as u32).ty));
            stat.push(b.local(l as u32).storage == ir::LS_STATIC_REF);
        }
        let mut next_bit: u32 = 0;
        for j in 0..self.inv_locs.len() {
            let l = self.inv_locs[j];
            let ty = self.loc_ty(b, l as usize);
            if !self.inv_raw(b.module, ty) && self.no_borrow(b.module, ty, 0) {
                continue;
            }
            if next_bit >= 62 {
                break;
            }
            let bit = 1u64 << next_bit;
            next_bit += 1;
            if self.seed_holder_taint(b, l, bit, &mut ltaint, &mut seeded) {
                any_seed = true;
            }
        }
        if self.inv_end != NONE {
            let ty = self.loc_ty(b, self.inv_end as usize);
            if self.inv_raw(b.module, ty) || !self.no_borrow(b.module, ty, 0) {
                if self.seed_holder_taint(b, self.inv_end, 1u64 << 63, &mut ltaint, &mut seeded) {
                    any_seed = true;
                }
            }
        }
        for l in b.returns..b.returns + b.args {
            if next_bit >= 62 {
                break;
            }
            let y = *self.ast_of(b.module).type_at(b.local(l).ty);
            if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && self.inv_here(
                b.module,
                y.as_data.elem,
            ) && (self.inv_raw(b.module, y.as_data.elem) || !self.no_borrow(b.module, y.as_data.elem, 0)) {
                let bit = 1u64 << next_bit;
                next_bit += 1;
                if self.seed_holder_taint(b, l, bit, &mut ltaint, &mut seeded) {
                    any_seed = true;
                }
            }
        }
        if !any_seed {
            return;
        }
        let mut ops = Vector::<u32>::new();
        let mut changed = true;
        // Phase 2: monotone forward taint fixpoint over non-ghost blocks (bounded by `64 * n + 8` rounds).
        let mut rounds: usize = 0;
        while changed {
            assert(rounds <= 64 * n + 8, "each round of launder_check grows a set");
            rounds += 1;
            changed = false;
            for blk in 0..b.blocks_len() {
                if self.gblk[blk] {
                    continue;
                }
                let bb = b.block(blk as u32);
                for k in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                    let st = b.stmt(k);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let dp = b.place(st.place);
                    let d = dp.base as usize;
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                        let pb = b.place(rv.a).base as usize;
                        if stat[pb] && !stat[d] && self.ptr_like(b.module, b.local(d as u32).ty) {
                            stat.set(d, true);
                            changed = true;
                        }
                    } else if rv.kind == ir::RV_USE {
                        let op = b.operand(rv.a);
                        if op.kind != ir::OP_CONST && stat[b.place(op.data).base as usize] && !stat[d] && self.ptr_like(
                            b.module,
                            b.local(d as u32).ty,
                        ) {
                            stat.set(d, true);
                            changed = true;
                        }
                    }
                    if dp.proj_len == 0 && holds[d] {
                        continue;
                    }
                    let dst_deref = self.place_has_deref(b, &dp);
                    if seeded[d] && dp.proj_len != 0 && rv.kind == ir::RV_USE {
                        let op = b.operand(rv.a);
                        if op.kind != ir::OP_CONST {
                            let sp = b.place(op.data);
                            if sp.proj_len == 0 && !seeded[sp.base as usize] && self.ptr_like(b.module, op.ty) {
                                let pb = sp.base as usize;
                                let nm = own_dst[pb] | ltaint[d];
                                if nm != own_dst[pb] {
                                    own_dst.set(pb, nm);
                                    changed = true;
                                }
                            }
                        }
                    }
                    if dst_deref {
                        continue;
                    }
                    let (m, fi) = self.rvalue_taint(b, &rv, &ltaint, &from_int, &seeded, &holds, &mut ops);
                    if m != 0 && !stat[d] {
                        let nm = ltaint[d] | m;
                        if nm != ltaint[d] {
                            ltaint.set(d, nm);
                            changed = true;
                        }
                        if fi && !from_int[d] && !seeded[d] {
                            from_int.set(d, true);
                            changed = true;
                        }
                    }
                }
                let t = bb.term;
                if t.kind == ir::TM_CALL && t.dests_len != 0 {
                    let mut m: u64 = 0;
                    for j in 0..t.args_len {
                        let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                        if op.kind == ir::OP_CONST {
                            continue;
                        }
                        let sp = b.place(op.data);
                        let pb = sp.base as usize;
                        if sp.proj_len == 0 && holds[pb] && !self.autoref(b, b.module, &t, j) {
                            continue;
                        }
                        if ltaint[pb] != 0 && (!seeded[pb] || !self.no_borrow(b.module, op.ty, 0)) {
                            m |= ltaint[pb];
                        }
                    }
                    if m != 0 {
                        for j in 0..t.dests_len {
                            let dp = b.place(b.dest_arg((t.dests_start + j) as usize));
                            let d = dp.base as usize;
                            if dp.proj_len == 0 && holds[d] {
                                continue;
                            }
                            if !self.no_borrow(b.module, dp.ty, 0) {
                                let nm = ltaint[d] | m;
                                if nm != ltaint[d] {
                                    ltaint.set(d, nm);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        // Phase 3: emit diagnostics for any tainted pointer/int escaping into a static, unrelated memory, or callee.
        for blk in 0..b.blocks_len() {
            if self.gblk[blk] {
                continue;
            }
            let bb = b.block(blk as u32);
            for k in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(k);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let dp = b.place(st.place);
                let d = dp.base as usize;
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_USE {
                    let op = b.operand(rv.a);
                    if op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 && holds[b.place(op.data).base as usize] {
                        continue;
                    }
                }
                let (m, fi) = self.rvalue_taint(b, &rv, &ltaint, &from_int, &seeded, &holds, &mut ops);
                if m == 0 {
                    continue;
                }
                if stat[d] {
                    self.report(
                        OB_TYPE_INV << 56 | INV_SUB_LAUNDER_STATIC << INV_SUB_SHIFT | st.span.start as u64,
                        dc::CANNOT_PROVE_CONTRACT,
                        st.span,
                        String::from_str("cannot store a pointer derived from an invariant-holding value in a static"),
                        String::from_str(LAUNDER_HINT),
                    );
                    continue;
                }
                if self.place_has_deref(b, &dp) && (m & ~(ltaint[d] | own_dst[d])) != 0 {
                    self.report(
                        OB_TYPE_INV << 56 | INV_SUB_LAUNDER_MEM << INV_SUB_SHIFT | st.span.start as u64,
                        dc::CANNOT_PROVE_CONTRACT,
                        st.span,
                        String::from_str(
                            "cannot store a pointer derived from an invariant-holding value in unrelated memory",
                        ),
                        String::from_str(LAUNDER_HINT),
                    );
                    continue;
                }
                if dp.base < b.returns && dp.proj_len == 0 && fi {
                    self.report(
                        OB_TYPE_INV << 56 | INV_SUB_LAUNDER_RET << INV_SUB_SHIFT | st.span.start as u64,
                        dc::CANNOT_PROVE_CONTRACT,
                        st.span,
                        String::from_str("cannot return an integer cast from a pointer of an invariant-holding value"),
                        String::from_str(LAUNDER_HINT),
                    );
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_CALL && !self.is_ghost(t.callee) && (self.may_write(b, &t) || self.may_write_static(
                b,
                &t,
            )) {
                for j in 0..t.args_len {
                    let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                    if op.kind == ir::OP_CONST {
                        continue;
                    }
                    let pb = b.place(op.data).base as usize;
                    if ltaint[pb] != 0 && from_int[pb] && self.no_borrow(b.module, op.ty, 0) {
                        self.report(
                            OB_TYPE_INV << 56 | INV_SUB_LAUNDER_CALL << INV_SUB_SHIFT | t.span.start as u64,
                            dc::CANNOT_PROVE_CONTRACT,
                            t.span,
                            String::from_str(
                                "cannot pass an integer cast from a pointer of an invariant-holding value to a writing call",
                            ),
                            String::from_str(LAUNDER_HINT),
                        );
                        break;
                    }
                }
            }
        }
    }

    fn drv_seed(self: &mut Self, b: &ir::CoreBody, l: u32, bit: u64, depth: u32) {
        if l as usize < b.locals_len() {
            let x = self.drv[l as usize];
            self.drv.set(l as usize, x | bit);
            return;
        }
        for p in b.returns..b.returns + b.args {
            if self.slot_of[p as usize] == l {
                let x = self.drv[p as usize];
                self.drv.set(p as usize, x | bit);
            }
        }
        let mut q: usize = 0;
        while q < self.fld_slots.len() {
            if self.fld_slots[q + 2] == l && depth < 2 {
                self.drv_seed(b, self.fld_slots[q], bit, depth + 1);
            }
            q += 3;
        }
    }

    fn op_drv(self: &Self, b: &ir::CoreBody, o: u32) u64 {
        let op = b.operand(o);
        if op.kind == ir::OP_CONST || self.no_borrow(b.module, op.ty, 0) {
            return 0;
        }
        return self.drv[b.place(op.data).base as usize];
    }

    const fn drv_add(self: &mut Self, flows: &Vector<bool>, l: u32, m: u64) bool {
        let x = self.drv[l as usize];
        if !flows[l as usize] || (m | x) == x {
            return false;
        }
        self.drv.set(l as usize, x | m);
        return true;
    }

    fn holder_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        let d = self.inv_method_of(m, ty);
        if d.node == NODE_NONE {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        let (dm, dn) = self.decl_of(rm, rt);
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).lifetimes_of(dn).len == 0;
    }

    fn ptr_like(self: &Self, m: ModuleId, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        let k = self.ast_of(rm).type_at(rt).kind;
        return k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_POINTER;
    }

    fn no_borrow(self: &Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 4 {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_CONST {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.no_borrow(rm, y.as_data.arr.elem, depth + 1);
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast {
            return false;
        }
        let dk = self.ast_of(dm).at_const(dn).kind;
        if dk != NodeKind::NODE_STRUCT && dk != NodeKind::NODE_ENUM {
            return false;
        }
        let ag = self.ast_of(dm).ext_agg(dn);
        for j in 0..ag.members.len {
            let mid = self.ast_of(dm).list(ag.members)[j as usize];
            let mn = *self.ast_of(dm).at_const(mid);
            if dk == NodeKind::NODE_STRUCT {
                if !self.no_borrow(dm, self.ast_of(dm).member_ty(mid), depth + 1) {
                    return false;
                }
            } else if mn.kind == NodeKind::NODE_VARIANT {
                let ps = mn.as_data.variant.payload;
                for p in 0..ps.len {
                    if !self.no_borrow(dm, self.ast_of(dm).member_ty(self.ast_of(dm).list(ps)[p as usize]), depth + 1) {
                        return false;
                    }
                }
            }
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            for j in 0..it.n as usize {
                if !self.no_borrow(rm, it.args[j], depth + 1) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) fn arg_shared(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, j: u32) bool {
        let op = b.operand(b.oper_arg((t.args_start + j) as usize));
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
            return false;
        }
        if self.shared_param(t, j) {
            return true;
        }
        let oy = *self.ast_of(b.module).type_at(op.ty);
        return !self.autoref(b, b.module, t, j) && oy.kind == TypeKind::TYPE_REFERENCE && oy.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
    }

    fn inv_push_src(self: &mut Self, b: &ir::CoreBody, path: &mut Path, ty: TypeId, v: u32, sj: u32, give: bool) {
        let mut s0: u32 = 0;
        if give {
            s0 = replace(&mut self.ov_src, sj);
        }
        let f = self.inv_of(b.module, ty, v, &path.state);
        self.src_mark(f, sj);
        if give {
            self.sh_give(f);
            self.ov_src = s0;
        }
        if f != NONE && !path.pc.contains(&f) {
            path.pc.push(f);
        }
    }

    pub(module) fn inv_lent(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        if self.ghost_fn || self.facts_only || self.is_ghost(t.callee) {
            return;
        }
        for j in 0..t.args_len {
            if !self.arg_shared(b, t, j) {
                continue;
            }
            if self.arg_foreign(b, path, t, j) {
                let f = self.inv_assume_arg(b, path, t, j);
                self.src_mark(f, 1 + j | SRC_REF);
                continue;
            }
            let lk = OB_TYPE_INV << 56 | INV_SUB_CALL_ARG << INV_SUB_SHIFT | j as u64 << 32 | t.span.start as u64;
            let (ty, v) = self.arg_target(b, path, t, j);
            if v != NONE && !self.failed.contains_key(&lk) && self.inv_here(b.module, ty) {
                self.inv_push_src(b, path, ty, v, 1 + j | SRC_REF, false);
            }
        }
    }

    pub(module) fn inv_called(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        if self.ghost_fn || self.facts_only || self.is_ghost(t.callee) {
            return;
        }
        for j in 0..t.args_len {
            let shared = self.arg_shared(b, t, j);
            if self.arg_foreign(b, path, t, j) {
                if !shared {
                    let _ = self.inv_assume_arg(b, path, t, j);
                }
                continue;
            }
            let lk = OB_TYPE_INV << 56 | INV_SUB_CALL_ARG << INV_SUB_SHIFT | j as u64 << 32 | t.span.start as u64;
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            let oy = *self.ast_of(b.module).type_at(op.ty);
            let auto = self.autoref(b, b.module, t, j);
            if shared || !auto && (op.ty == TYPE_NONE || oy.kind != TypeKind::TYPE_REFERENCE) {
                continue;
            }
            let (ty, v) = self.arg_target(b, path, t, j);
            if v != NONE && !self.failed.contains_key(&lk) && self.inv_here(b.module, ty) {
                self.inv_push_src(b, path, ty, v, 1 + j, true);
            }
        }
        let mut dest = NONE;
        if t.dests_len == 1 {
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.proj_len == 0 && self.inv_locs.contains(&dp.base) {
                dest = dp.base;
                let v = path.state[dest as usize];
                if v != NONE {
                    self.inv_push_src(b, path, self.loc_ty(b, dest as usize), v, SRC_RES, true);
                }
            }
        }
        let checked = t.intr == ir::CI_NONE && !self.unwind_free(t.callee, 0);
        let s0 = replace(&mut self.ov_src, 0);
        self.inv_resume(b, path, INV_SUB_CALL_UNWIND << INV_SUB_SHIFT | t.span.start as u64, dest, checked);
        self.ov_src = s0;
        self.uw_pre.clear_copy();
        self.uw_reach = 0;
        self.uw_far = u64::MAX;
        self.uw_took = false;
    }

    pub(module) fn inv_resume(self: &mut Self, b: &ir::CoreBody, path: &mut Path, key: u64, dead: u32, locs: bool) {
        let ov0 = replace(&mut self.ov, self.ov_pre);
        self.inv_resume_at(b, path, key, dead, locs, ov0);
        self.ov = ov0;
    }

    const fn recv_val(self: &Self, state: &Vector<u32>) u32 {
        return if self.inv_end == NONE {
            NONE
        } else {
            state[self.inv_end as usize]
        };
    }

    fn inv_resume_at(self: &mut Self, b: &ir::CoreBody, path: &mut Path, key: u64, dead: u32, locs: bool, ov_now: u32) {
        let rs = self.inv_end;
        let r1 = self.recv_val(&path.state);
        let mut reached = false;
        for j in 0..self.aesc.len() {
            reached = reached || self.ref_target(self.aesc[j]) == rs;
        }
        if r1 != NONE && self.recv_pre != NONE && !reached && !(self.uw_reach >> 63 != 0 && self.inv_raw(
            b.module,
            self.loc_ty(b, rs as usize),
        )) {
            let rty = self.loc_ty(b, rs as usize);
            let f0 = if self.recv_pre_inv != NONE {
                self.recv_pre_inv
            } else {
                self.inv_of(b.module, rty, self.recv_pre, &path.state)
            };
            let f1 = self.inv_of(b.module, rty, r1, &path.state);
            if f0 != NONE && f1 != NONE && f1 != f0 {
                let nf0 = self.tm.not(f0);
                let g = self.tm.or(nf0, f1);
                if !path.pc.contains(&g) {
                    path.pc.push(g);
                }
            }
        }
        for j in 0..self.inv_locs.len() {
            let l = self.inv_locs[j] as usize;
            let v = path.state[l];
            let lk = OB_TYPE_INV << 56 | key | l as u64 << 32;
            if v == NONE || l as u32 == dead || self.failed.contains_key(&lk) {
                continue;
            }
            let mut f0 = NONE;
            let mut k: usize = 0;
            while k < self.uw_pre.len() {
                if self.uw_pre[k] == l as u32 {
                    f0 = self.uw_pre[k + 1];
                }
                k += 2;
            }
            let ov1 = self.ov;
            let vs = pick((self.uw_far & drv_bit(j)) == 0 && self.uw_took && ov_now != ov1, 2u32, 1u32);
            for q in 0..vs {
                self.ov = pick(q == 0, ov1, ov_now);
                let s0 = replace(&mut self.ov_src, SRC_LOC | l as u32);
                let f = self.inv_of(b.module, self.loc_ty(b, l), v, &path.state);
                if (self.uw_reach & drv_bit(j)) != 0 && f != f0 && self.inv_raw(b.module, self.loc_ty(b, l)) {
                    self.ov_src = s0;
                    break;
                }
                self.src_mark(f, SRC_LOC | l as u32);
                self.ov_src = s0;
                let mut g = f;
                if !locs {
                    g = if f0 == NONE || f == NONE {
                        NONE
                    } else {
                        let nf0 = self.tm.not(f0);
                        self.tm.or(nf0, f)
                    };
                }
                if g != NONE && !path.pc.contains(&g) {
                    path.pc.push(g);
                }
            }
            self.ov = ov1;
        }
        for l in b.returns..b.returns + b.args {
            let y = *self.ast_of(b.module).type_at(b.local(l).ty);
            if y.kind != TypeKind::TYPE_REFERENCE || y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || !self.inv_here(
                b.module,
                y.as_data.elem,
            ) {
                continue;
            }
            let v = self.deref(&path.state, path.state[l as usize], b.module, y.as_data.elem);
            if v != NONE {
                let f = self.inv_of(b.module, y.as_data.elem, v, &path.state);
                if f != NONE && !path.pc.contains(&f) {
                    path.pc.push(f);
                }
            }
        }
    }

    pub(module) fn inv_enter(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, pc: &mut Vector<u32>) {
        self.ent_ref.clear_copy();
        for l in b.returns..b.returns + b.args {
            let sl = self.slot_of[l as usize];
            let (ty, v) = if sl != NONE {
                (self.slot_ty[sl as usize - b.locals_len()], state[sl as usize])
            } else {
                let lt = b.local(l).ty;
                let y = *self.ast_of(b.module).type_at(lt);
                if y.kind == TypeKind::TYPE_REFERENCE {
                    (y.as_data.elem, self.deref(state, state[l as usize], b.module, y.as_data.elem))
                } else {
                    (lt, state[l as usize])
                }
            };
            let im = self.inv_method_of(b.module, ty);
            if v != NONE && self.inv_here(b.module, ty) && !(im.node == b.owner.node && im.module == b.owner.module) {
                let lt = *self.ast_of(b.module).type_at(b.local(l).ty);
                let shared = lt.kind == TypeKind::TYPE_REFERENCE && lt.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
                self.ov_src = l + 1 | pick(shared, SRC_REF, 0u32);
                let f = self.inv_of(b.module, ty, v, state);
                let s1 = self.ov_src;
                self.src_mark(f, s1);
                self.ov_src = 0;
                if f != NONE {
                    pc.push(f);
                    if shared {
                        self.ent_ref.push(l);
                        self.ent_ref.push(s1);
                    }
                }
            }
        }
        let mut q: usize = 0;
        while q < self.fld_slots.len() {
            let sl = self.fld_slots[q + 2];
            let v = state[sl as usize];
            let ty = self.slot_ty[sl as usize - b.locals_len()];
            if v != NONE {
                self.ov_src = sl + 1;
                let f = self.inv_of(b.module, ty, v, state);
                let s1 = self.ov_src;
                self.src_mark(f, s1);
                self.ov_src = 0;
                if f != NONE {
                    pc.push(f);
                }
            }
            q += 3;
        }
    }

    pub(module) fn field_slots(self: &mut Self, b: &ir::CoreBody) {
        self.fld_slots.clear_copy();
        let mut none = Vector::<u32>::new();
        for l in b.returns..b.returns + b.args {
            let py = *self.ast_of(b.module).type_at(b.local(l).ty);
            let mref = py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
            if py.kind == TypeKind::TYPE_REFERENCE && !mref {
                continue;
            }
            let (h, ht) = if mref {
                (self.slot_of[l as usize], py.as_data.elem)
            } else {
                (l, b.local(l).ty)
            };
            for pid in 0..b.places_len() {
                let p = b.place(pid as u32);
                for at in 0..p.proj_len {
                    let pj = b.proj(p.proj_start + at);
                    if pj.kind != ir::PJ_FIELD || pj.ty == TYPE_NONE {
                        continue;
                    }
                    let fy = *self.ast_of(b.module).type_at(pj.ty);
                    if fy.kind != TypeKind::TYPE_REFERENCE || fy.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                        continue;
                    }
                    let bt = self.proj_base_ty(b, &p, at);
                    if bt != ht || !self.inv_here(b.module, fy.as_data.elem) {
                        continue;
                    }
                    let k = self.proj_key(b, b.module, &mut none, &pj, bt, false);
                    let mut seen = false;
                    let mut q: usize = 0;
                    while q < self.fld_slots.len() {
                        seen = seen || self.fld_slots[q] == h && self.fld_slots[q + 1] == k;
                        q += 3;
                    }
                    if seen {
                        continue;
                    }
                    let sl = b.locals_len() as u32 + self.slot_ty.len() as u32;
                    self.slot_ty.push(fy.as_data.elem);
                    self.tracked.push(true);
                    self.is_mem.push(true);
                    self.mem_list.push(sl);
                    self.fld_slots.push(h);
                    self.fld_slots.push(k);
                    self.fld_slots.push(sl);
                }
            }
        }
    }

    pub(module) fn inv_return(self: &mut Self, b: &ir::CoreBody, path: &Path, sp: tok::Span) {
        if self.held_all.len() == 0 && self.slot_ty.len() == 0 && self.ent_ref.len() == 0 && self.qclo.len() == 0 && self.inv_locs.len() == 0 && self.inv_end == NONE && !self.has_inv_term && self.ov == 0 && (b.returns == 0 || self.ty_of(
            b.module,
            b.local(0).ty,
        ).0 != W_OTHER) {
            return;
        }
        let mut ats = self.take_u32();
        let mut facts = self.take_u32();
        facts.extend_copy(&path.ens);
        let v0 = self.ov;
        self.ov = path.ov;
        self.hg_qs.clear_copy();
        for j in 0..path.ens.len() {
            self.claims_at(path.ens[j], SRC_RES, &mut ats);
        }
        let qs = replace(&mut self.hg_qs, Vector::<u32>::new());
        for l in 0..b.returns {
            let v = path.state[l as usize];
            let f = self.inv_need(
                b,
                &path.state,
                &path.pc,
                b.local(l).ty,
                v,
                INV_SUB_RET_LOCAL << INV_SUB_SHIFT | l as u64 << 32 | sp.start as u64,
                sp,
                "at this return",
            );
            self.claims_at(f, SRC_RES, &mut ats);
            facts.push(f);
        }
        for k in 0..self.slot_ty.len() {
            if (b.locals_len() + k) as u32 == self.inv_end {
                continue;
            }
            let v = path.state[b.locals_len() + k];
            let ty = self.slot_ty[k];
            let f = self.inv_need(
                b,
                &path.state,
                &path.pc,
                ty,
                v,
                INV_SUB_RET_SLOT << INV_SUB_SHIFT | k as u64 << 32 | sp.start as u64,
                sp,
                "at this return",
            );
            self.claims_at(f, 1 + k as u32, &mut ats);
            facts.push(f);
        }
        let mut pc = self.take_u32();
        pc.extend_copy(&path.pc);
        let mut sh = self.take_u32();
        for j in 0..facts.len() {
            self.sh_claims(facts[j], path.ov, &mut sh);
        }
        let mut lsh = self.take_u32();
        self.lent_claims_sh(b, &path.state, &mut pc, &mut ats, &mut lsh);
        self.gift_pc.clear_copy();
        self.gift_pc.extend_copy(&pc);
        let mut g0 = self.apart_all(&ats);
        for q in qs.iter() {
            let e = self.qapart(*q);
            g0 = self.tm.and(g0, e);
        }
        self.hg_qs = qs;
        self.hg_qs.clear_copy();
        self.gift_pc.clear_copy();
        let g = if sh.len() != 0 {
            let f = self.sh_fit(&sh, &lsh);
            self.tm.and(g0, f)
        } else {
            g0
        };
        if !self.tm.is_true(g) && !self.apart_holds(&pc, g) {
            self.oblige_str(
                &pc,
                g,
                OB_TYPE_INV << 56 | INV_SUB_RET_APART << INV_SUB_SHIFT | sp.start as u64,
                sp,
                "cannot prove that the blocks this return gives are distinct",
                "each block has one holder: the results, the '&mut' parameters and the 'ensures' clauses name distinct blocks",
            );
        }
        self.put_u32(lsh);
        self.put_u32(sh);
        self.put_u32(pc);
        self.put_u32(facts);
        self.put_u32(ats);
        self.ov = v0;
    }

    pub(module) fn lent_claims(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pc: &mut Vector<u32>,
        out: &mut Vector<u32>,
    ) {
        let mut sh = self.take_u32();
        self.lent_claims_sh(b, state, pc, out, &mut sh);
        self.put_u32(sh);
    }

    fn lent_claims_sh(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pc: &mut Vector<u32>,
        out: &mut Vector<u32>,
        sh: &mut Vector<u32>,
    ) {
        let mut q: usize = 0;
        while q < self.ent_ref.len() {
            let (l, src) = (self.ent_ref[q], self.ent_ref[q + 1]);
            q += 2;
            let lt = *self.ast_of(b.module).type_at(b.local(l).ty);
            let v = self.deref(state, state[l as usize], b.module, lt.as_data.elem);
            if v == NONE {
                continue;
            }
            let f = self.inv_of(b.module, lt.as_data.elem, v, state);
            if f == NONE {
                continue;
            }
            self.src_mark(f, src);
            push_uniq(pc, f);
            self.claims_at(f, src, out);
            let v0 = self.ov;
            self.sh_claims(f, v0, sh);
        }
    }

    pub(module) fn lent_take(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        pc: &mut Vector<u32>,
        tk: &Vector<u32>,
        sp: tok::Span,
    ) {
        if self.ent_ref.len() == 0 || tk.len() == 0 && self.ov_take_sh.len() == 0 || self.ghost_fn {
            return;
        }
        let mut ats = Vector::<u32>::new();
        let tsh = self.ov_take_sh.clone();
        let mut lsh = Vector::<u32>::new();
        self.lent_claims_sh(b, state, pc, &mut ats, &mut lsh);
        let mut g = if tsh.len() != 0 && lsh.len() != 0 {
            self.sh_fit(&tsh, &lsh)
        } else {
            self.tm.boolean(true)
        };
        let ex = self.ov_take_ex.len() * 2 == tk.len();
        let mut i: usize = 0;
        while i < tk.len() {
            let p = (*self.held_p.get(&tk[i]).unwrap() >> 32) as u32;
            let gi = if ex {
                self.ov_take_ex[i / 2]
            } else {
                tk[i + 1]
            };
            let mut j: usize = 0;
            while j < ats.len() {
                let p2 = (*self.held_p.get(&ats[j]).unwrap() >> 32) as u32;
                let d = self.apart_need(gi, p, ats[j + 1], p2);
                g = self.tm.and(g, d);
                j += 3;
            }
            i += 2;
        }
        if !self.tm.is_true(g) && !self.apart_holds(pc, g) {
            self.oblige(
                pc,
                g,
                OB_TYPE_INV << 56 | INV_SUB_LENT_TAKE << INV_SUB_SHIFT | sp.start as u64,
                sp,
                String::from_str("cannot prove that this takes no block a shared parameter lends"),
                String::from_str("a shared borrow's blocks are the caller's: the body frees or moves none of them"),
            );
        }
    }

    pub(module) fn claims_at(self: &mut Self, f: u32, src: u32, out: &mut Vector<u32>) {
        if f == NONE {
            return;
        }
        let v = self.ov;
        let mut hg = Vector::<u64>::new();
        let ex0 = replace(&mut self.hg_exact, true);
        self.held_g(f, v, &mut hg);
        self.hg_exact = ex0;
        for q in 0..hg.len() {
            let h = (hg[q] >> 32) as u32;
            out.push(h);
            out.push(self.guard_or(h, (hg[q] & 0xFFFFFFFFu64) as u32));
            out.push(src);
        }
    }

    pub(module) fn same_q(self: &Self, a: u32, b: u32) bool {
        return switch (self.atom_q.get(&a), self.atom_q.get(&b)) {
            (Some(x), Some(y)) => *x == *y,
            _ => false,
        };
    }

    fn apart_all(self: &mut Self, ats: &Vector<u32>) u32 {
        let mut g = self.tm.boolean(true);
        let mut done = Vector::<u64>::new();
        let mut i: usize = 0;
        while i < ats.len() {
            let mut j = i + 3;
            while j < ats.len() {
                let refs = (ats[i + 2] & SRC_REF) != 0 && (ats[j + 2] & SRC_REF) != 0 || ats[i + 2] == ats[j + 2] && self.same_q(
                    ats[i],
                    ats[j],
                );
                if (ats[i] != ats[j] || ats[i + 2] != ats[j + 2]) && !refs {
                    let e = self.claim_pair(ats[i], ats[i + 1], ats[j], ats[j + 1], ats[i + 2] == ats[j + 2], &mut done);
                    g = self.tm.and(g, e);
                }
                j += 3;
            }
            i += 3;
        }
        return g;
    }

    const fn gift_after(self: &Self, u: u32, g: u32, sg: u32) bool {
        if sg != SRC_RES || g as usize >= self.ov_kind.len() || self.ov_kind[g as usize] != OV_ADD {
            return false;
        }
        let mut w = self.ov_prev[g as usize];
        for _s in 0..64 {
            if w == u {
                return true;
            }
            if w as usize >= self.ov_kind.len() || self.ov_kind[w as usize] != OV_ADD {
                return false;
            }
            w = self.ov_prev[w as usize];
        }
        return false;
    }

    fn asm_covers(self: &mut Self, ca: u32, cb: u32) bool {
        let n = self.asm_ci.len();
        for i in 0..n {
            let e1 = self.asm_ci[i];
            if !self.claims_cover(e1, ca) {
                continue;
            }
            let (v1, s1) = (
                (*self.asm_src.get(&e1).unwrap() >> 32) as u32,
                (*self.asm_src.get(&e1).unwrap() & 0xFFFFFFFFu64) as u32
            );
            for j in 0..n {
                let e2 = self.asm_ci[j];
                if e2 == e1 {
                    continue;
                }
                let (v2, s2) = (
                    (*self.asm_src.get(&e2).unwrap() >> 32) as u32,
                    (*self.asm_src.get(&e2).unwrap() & 0xFFFFFFFFu64) as u32
                );
                let one = v2 == v1 || (s1 & SRC_MEM) == 0 && self.gift_after(v1, v2, s2) || (s2 & SRC_MEM) == 0 && self.gift_after(
                    v2,
                    v1,
                    s1,
                );
                if !one || s2 != s1 && ((s2 & SRC_REF) != 0 && (s1 & SRC_REF) != 0 || ((s2 | s1) & SRC_MEM) != 0) {
                    continue;
                }
                if self.claims_cover(e2, cb) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn claim_pair(
        self: &mut Self,
        h: u32,
        g1: u32,
        h2: u32,
        g2: u32,
        same_src: bool,
        done: &mut Vector<u64>,
    ) u32 {
        let mut ca = switch self.atom_ci.get(&h) {
            Some(c) => *c,
            None => NONE,
        };
        let mut cb = switch self.atom_ci.get(&h2) {
            Some(c) => *c,
            None => NONE,
        };
        if ca != NONE && cb != NONE && ca != cb && (self.atom_in.contains_key(&(h2 as u64 << 32 | ca as u64)) || self.quant_same(
            ca,
            cb,
        )) {
            cb = ca;
        } else if ca != NONE && cb != NONE && ca != cb && self.atom_in.contains_key(&(h as u64 << 32 | cb as u64)) {
            ca = cb;
        }
        if ca == NONE && cb == NONE {
            let p = (*self.held_p.get(&h).unwrap() >> 32) as u32;
            let p2 = (*self.held_p.get(&h2).unwrap() >> 32) as u32;
            let d = self.apart_need(g1, p, g2, p2);
            return self.held_apart(h, h2, d);
        }
        let ka = pick(ca == NONE, h | 0x80000000, ca) as u64;
        let kb = pick(cb == NONE, h2 | 0x80000000, cb) as u64;
        let key = pick(ka < kb, ka << 32 | kb, kb << 32 | ka) | pick(same_src && ca == cb, 1u64 << 63, 0);
        if done.contains(&key) {
            return self.tm.boolean(true);
        }
        done.push(key);
        if ca == cb && same_src {
            return self.qapart(ca);
        }
        if ca != NONE && cb != NONE && ca != cb && self.asm_covers(ca, cb) {
            return self.tm.boolean(true);
        }
        let mut c1 = Vector::<u32>::new();
        let mut c2 = Vector::<u32>::new();
        let hy1 = self.claim_side(ca, h, g1, &mut c1);
        let hy2 = self.claim_side(cb, h2, g2, &mut c2);
        let ga = if ca == NONE {
            NONE
        } else {
            self.qclo[ca as usize].gift
        };
        let gb = if cb == NONE {
            NONE
        } else {
            self.qclo[cb as usize].gift
        };
        let mut fresh = self.tm.boolean(true);
        let mut d = self.tm.boolean(true);
        let mut x: usize = 0;
        while x < c1.len() {
            let mut y: usize = 0;
            while y < c2.len() {
                if *self.held_k.get(&c1[x]).unwrap() == *self.held_k.get(&c2[y]).unwrap() {
                    let p1 = (*self.held_p.get(&c1[x]).unwrap() >> 32) as u32;
                    let p2 = (*self.held_p.get(&c2[y]).unwrap() >> 32) as u32;
                    let e = self.apart(c1[x + 1], p1, c2[y + 1], p2);
                    d = self.tm.and(d, e);
                    let ne = self.tm.not(self.tm.cmp(T_EQ, p1, p2));
                    let f1 = self.gift_fresh(c1[x], p1, p2);
                    let f2 = self.gift_fresh(c2[y], p2, p1);
                    fresh = self.tm.and(fresh, self.tm.and(f1, f2));
                    if ga != NONE && ga != gb && ga as usize < self.ov_prev.len() {
                        let before = self.block_live(c2[y], self.ov_prev[ga as usize]);
                        fresh = self.tm.and(fresh, self.imp(before, ne));
                    }
                    if gb != NONE && ga != gb && gb as usize < self.ov_prev.len() {
                        let before = self.block_live(c1[x], self.ov_prev[gb as usize]);
                        fresh = self.tm.and(fresh, self.imp(before, ne));
                    }
                }
                y += 3;
            }
            x += 3;
        }
        if !self.tm.is_true(fresh) {
            let rs = self.tm.and(self.side_range(ca, hy1), self.side_range(cb, hy2));
            let g = self.imp(self.tm.and(rs, fresh), d);
            let none = Vector::<u32>::new();
            if self.apart_holds(&none, g) {
                return self.tm.boolean(true);
            }
        }
        return self.imp(self.tm.and(self.tm.and(hy1, hy2), fresh), d);
    }

    fn gift_fresh(self: &mut Self, h: u32, q: u32, p: u32) u32 {
        let mut f = self.tm.boolean(true);
        if self.gift_pc.len() == 0 || q == p {
            return f;
        }
        let pcs = self.gift_pc.clone();
        let mut parts = Vector::<u32>::new();
        let mut ops = Vector::<u32>::new();
        let mut cl = Vector::<u32>::new();
        for j in 0..pcs.len() {
            parts.clear_copy();
            self.quant_parts(pcs[j], &mut parts);
            for i in 0..parts.len() {
                let ci = switch self.qof.get(&parts[i]) {
                    Some(c) => *c,
                    None => {
                        continue;
                    },
                };
                let v = self.qclo[ci as usize].gift;
                if v == NONE || !self.qclo[ci as usize].all || v as usize >= self.ov_prev.len() {
                    continue;
                }
                let k = self.qclo[ci as usize].k;
                let rk = self.quant_range(ci, k);
                let mut pck = Vector::<u32>::new();
                pck.push(rk);
                let ovk = replace(&mut self.ov, self.qclo[ci as usize].ov);
                let ek = self.body_at(ci, k, &pck);
                self.ov = ovk;
                cl.clear();
                self.claims_at(ek, 0, &mut cl);
                let mut trig = Vector::<u32>::new();
                let mut c0: usize = 0;
                while c0 < cl.len() {
                    let hp = (*self.held_p.get(&cl[c0]).unwrap() >> 32) as u32;
                    if !trig.contains(&hp) {
                        trig.push(hp);
                    }
                    c0 += 3;
                }
                for a in 0..trig.len() {
                    let t = self.trig_match(trig[a], k, p, &mut ops);
                    if t == NONE {
                        continue;
                    }
                    let r = self.quant_range(ci, t);
                    let mut pc1 = Vector::<u32>::new();
                    pc1.push(r);
                    let ov0 = replace(&mut self.ov, self.qclo[ci as usize].ov);
                    let e = self.body_at(ci, t, &pc1);
                    self.ov = ov0;
                    cl.clear();
                    self.claims_at(e, 0, &mut cl);
                    let before = self.block_live(h, self.ov_prev[v as usize]);
                    let ne = self.tm.not(self.tm.cmp(T_EQ, q, p));
                    let mut c: usize = 0;
                    while c < cl.len() {
                        let hp = (*self.held_p.get(&cl[c]).unwrap() >> 32) as u32;
                        if hp == p && *self.held_k.get(&cl[c]).unwrap() == *self.held_k.get(&h).unwrap() {
                            let g = self.tm.and(r, self.tm.and(cl[c + 1], before));
                            f = self.tm.and(f, self.imp(g, ne));
                        }
                        c += 3;
                    }
                }
            }
        }
        return f;
    }

    fn quant_parts(self: &Self, f: u32, out: &mut Vector<u32>) {
        let mut stack = Vector::<u32>::new();
        let mut ops = Vector::<u32>::new();
        stack.push(f);
        let mut n: u32 = 0;
        while stack.len() != 0 && n < LIN_MAX {
            n += 1;
            let t = stack.pop().unwrap();
            if self.qof.contains_key(&t) {
                if !out.contains(&t) {
                    out.push(t);
                }
                continue;
            }
            let op = self.tm.at(t).op;
            if op == T_AND || op == T_OR || op == T_NOT {
                self.tm.operands(t, &mut ops);
                stack.extend_copy(&ops);
            }
        }
    }

    fn trig_match(self: &Self, tr: u32, k: u32, p: u32, ops: &mut Vector<u32>) u32 {
        let (x, y) = (self.tm.at(tr), self.tm.at(p));
        if x.op != y.op || self.tm.num(&x) != self.tm.num(&y) || x.w != y.w {
            return NONE;
        }
        let mut po = Vector::<u32>::new();
        self.tm.operands(p, &mut po);
        self.tm.operands(tr, ops);
        if ops.len() != po.len() {
            return NONE;
        }
        let mut t = NONE;
        for j in 0..ops.len() {
            if ops[j] == k {
                if t != NONE && t != po[j] {
                    return NONE;
                }
                t = po[j];
            } else if ops[j] != po[j] {
                return NONE;
            }
        }
        return t;
    }

    const fn side_range(self: &Self, ci: u32, hy: u32) u32 {
        if ci == NONE {
            return hy;
        }
        let x = self.tm.at(hy);
        return if x.op == T_AND {
            x.a
        } else {
            hy
        };
    }

    fn claim_side(self: &mut Self, ci: u32, h: u32, g: u32, out: &mut Vector<u32>) u32 {
        if ci == NONE {
            out.push(h);
            out.push(g);
            out.push(0);
            return self.tm.boolean(true);
        }
        let (w, sg) = (self.qclo[ci as usize].w, self.qclo[ci as usize].sg);
        let k = self.tm.var(w, sg);
        let r = self.quant_range(ci, k);
        let mut pc1 = Vector::<u32>::new();
        pc1.push(r);
        let e = self.body_at(ci, k, &pc1);
        self.claims_at(e, 0, out);
        return self.tm.and(r, e);
    }

    fn qapart(self: &mut Self, ci: u32) u32 {
        if let Some(f) = self.qap_of.get(&ci) {
            return *f;
        }
        let (w, sg) = (self.qclo[ci as usize].w, self.qclo[ci as usize].sg);
        let k1 = self.tm.var(w, sg);
        let k2 = self.tm.var(w, sg);
        let r1 = self.quant_range(ci, k1);
        let r2 = self.quant_range(ci, k2);
        let ne = self.tm.not(self.tm.cmp(T_EQ, k1, k2));
        let mut pc1 = Vector::<u32>::new();
        pc1.push(r1);
        pc1.push(r2);
        pc1.push(ne);
        let e1 = self.body_at(ci, k1, &pc1);
        pc1.push(e1);
        let e2 = self.body_at(ci, k2, &pc1);
        let g = self.inst_apart(e1, e2);
        let mut hyp = self.tm.and(self.tm.and(r1, r2), self.tm.and(ne, self.tm.and(e1, e2)));
        for q in 0..self.asm_ci.len() {
            let cj = self.asm_ci[q];
            if cj == ci || self.qclo[cj as usize].w != w || self.qclo[cj as usize].sg != sg {
                continue;
            }
            let s1 = self.quant_range(cj, k1);
            let s2 = self.quant_range(cj, k2);
            let mut pc2 = Vector::<u32>::new();
            pc2.push(s1);
            pc2.push(s2);
            pc2.push(ne);
            let d1 = self.body_at(cj, k1, &pc2);
            pc2.push(d1);
            let d2 = self.body_at(cj, k2, &pc2);
            let a = self.inst_apart(d1, d2);
            let h = self.tm.and(self.tm.and(s1, s2), self.tm.and(d1, d2));
            hyp = self.tm.and(hyp, self.imp(h, a));
        }
        let f = self.imp(hyp, g);
        self.qap_of.insert(ci, f);
        return f;
    }

    fn inst_apart(self: &mut Self, e1: u32, e2: u32) u32 {
        let mut c1 = Vector::<u32>::new();
        let mut c2 = Vector::<u32>::new();
        self.claims_at(e1, 0, &mut c1);
        self.claims_at(e2, 0, &mut c2);
        let mut g = self.tm.boolean(true);
        let mut i: usize = 0;
        while i < c1.len() {
            let mut j: usize = 0;
            while j < c2.len() {
                let (h1, h2) = (c1[i], c2[j]);
                if *self.held_k.get(&h1).unwrap() == *self.held_k.get(&h2).unwrap() {
                    let p1 = (*self.held_p.get(&h1).unwrap() >> 32) as u32;
                    let p2 = (*self.held_p.get(&h2).unwrap() >> 32) as u32;
                    let d = self.apart(c1[i + 1], p1, c2[j + 1], p2);
                    g = self.tm.and(g, d);
                }
                j += 3;
            }
            i += 3;
        }
        return g;
    }

    pub(module) fn held_apart(self: &mut Self, h: u32, h2: u32, d: u32) u32 {
        if self.tm.is_true(d) {
            return d;
        }
        let nh = self.tm.not(h);
        let nh2 = self.tm.not(h2);
        let o = self.tm.or(nh2, d);
        return self.tm.or(nh, o);
    }

    pub(module) fn inv_body(self: &Self, b: &ir::CoreBody) bool {
        if self.is_ghost(b.owner) {
            return false;
        }
        for l in 0..b.locals_len() {
            let lt = b.local(l as u32).ty;
            if lt == TYPE_NONE {
                continue;
            }
            let y = *self.ast_of(b.module).type_at(lt);
            let ty = pick(y.kind == TypeKind::TYPE_REFERENCE, y.as_data.elem, lt);
            if self.inv_here(b.module, ty) {
                return true;
            }
        }
        for j in 0..b.projs_len() {
            let pj = b.proj(j as u32);
            if pj.kind == ir::PJ_FIELD && pj.ty != TYPE_NONE {
                let fy = *self.ast_of(b.module).type_at(pj.ty);
                if fy.kind == TypeKind::TYPE_REFERENCE && fy.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && self.inv_here(
                    b.module,
                    fy.as_data.elem,
                ) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn begin_ov_step(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>) {
        self.clear_ov_take();
        self.ov_pre = self.ov;
        self.recv_pre = self.recv_val(state);
        self.recv_pre_inv = if self.inv_end != NONE && self.recv_pre != NONE {
            self.inv_of(b.module, self.loc_ty(b, self.inv_end as usize), self.recv_pre, state)
        } else {
            NONE
        };
    }

    pub(module) fn omi_has(self: &Self, key: u64) bool {
        if self.sh != null && self.shared().omi != null {
            return unsafe (*self.shared().omi).contains_key(&key);
        }
        return self.omi.contains_key(&key);
    }

    pub(module) fn omi_nonempty(self: &Self) bool {
        if self.sh != null && self.shared().omi != null {
            return unsafe (*self.shared().omi).len() != 0;
        }
        return self.omi.len() != 0;
    }

    pub(module) fn omi_set(self: &mut Self) {
        if self.omi_done || self.sh != null && self.shared().omi != null {
            return;
        }
        self.omi_done = true;
        let rd0 = replace(&mut self.rd_on, false);
        let k = self.keep_ref();
        let mut stack = Vector::<DefId>::new();
        for j in 0..k.kept.len() {
            let d = k.kept.at(j).body.owner;
            if self.is_inv_method(d) && self.reads_raw(d) {
                stack.push(d);
            }
        }
        for _s in 0..k.kept.len() * 4 + 4 {
            if stack.len() == 0 {
                break;
            }
            let d = stack.pop().unwrap();
            let key = d.module as u64 << 32 | d.node as u64;
            if self.omi.contains_key(&key) {
                continue;
            }
            self.omi.insert(key, true);
            let cb = switch self.kept(d) {
                Some(b0) => b0,
                None => {
                    continue;
                },
            };
            for q in 0..cb.blocks_len() {
                let t = cb.block(q as u32).term;
                if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 && self.reads_raw(
                    t.callee,
                ) {
                    stack.push(t.callee);
                }
            }
        }
        self.rd_on = rd0;
    }

    pub(module) fn own_cover(self: &mut Self, r: u32, m: ModuleId, ty: TypeId) u32 {
        let sz = self.size_term(m, ty);
        return self.own_cover_sz(r, sz);
    }

    fn atom_covers(self: &mut Self, h: u32, r: u32, ra: u32, sz: u32) u32 {
        let x = self.tm.at(h);
        let (p, bn) = (self.tm.args[x.a as usize], self.tm.args[(x.a + 1) as usize]);
        let live = self.block_live(h, self.ov);
        let fits = if p == r {
            self.tm.cmp(T_LE, sz, bn)
        } else {
            let pa = self.ptr_addr(p);
            let lo = self.tm.cmp(T_LE, pa, ra);
            let end = self.tm.arith(T_ADD, ra, sz, W_INT, true);
            let top = self.tm.arith(T_ADD, pa, bn, W_INT, true);
            self.tm.and(lo, self.tm.cmp(T_LE, end, top))
        };
        return self.tm.and(live, fits);
    }

    pub(module) fn own_cover_sz(self: &mut Self, r: u32, sz: u32) u32 {
        let mut hs = self.take_u32();
        for j in 0..self.tk_src.len() {
            if (self.tk_src[j] & SRC_REF) == 0 && !hs.contains(&self.tk_atoms[2 * j]) {
                hs.push(self.tk_atoms[2 * j]);
            }
        }
        for j in 0..self.held_all.len() {
            let h = self.held_all[j];
            if self.gift.contains_key(&h) && !hs.contains(&h) {
                hs.push(h);
            }
        }
        let ra = self.ptr_addr(r);
        let mut g = self.tm.boolean(false);
        for j in 0..hs.len() {
            let c = self.atom_covers(hs[j], r, ra, sz);
            g = self.tm.or(g, c);
        }
        self.put_u32(hs);
        return g;
    }

    pub(module) fn omi_ty(self: &mut Self, m: ModuleId, ty: TypeId) bool {
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_REFERENCE || y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
            return false;
        }
        let d = self.inv_method_of(rm, y.as_data.elem);
        return d.node != NODE_NONE && self.omi_has(d.module as u64 << 32 | d.node as u64);
    }

    pub(module) fn held_cover(self: &mut Self, r: u32, m: ModuleId, ty: TypeId) u32 {
        let sz = self.size_term(m, ty);
        let ra = self.ptr_addr(r);
        let mut g = self.tm.boolean(false);
        let n = self.held_all.len();
        let mut j = n;
        while j > 0 && n - j < OMI_ATOMS {
            j -= 1;
            let c = self.atom_covers(self.held_all[j], r, ra, sz);
            g = self.tm.or(g, c);
        }
        return g;
    }
}
