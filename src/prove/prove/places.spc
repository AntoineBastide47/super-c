// Symbolic places, reads, writes, dereferences, memory events, escape handling,
// constant/operand lowering, and ownership/view state updates.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import ir::cpu_features as cf;
import ir::interp as iri;
import ir::tailcall as tcl;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::simd as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

extend Prover {
    pub(module) fn local_val(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, l: u32) u32 {
        let sr = self.static_here(cb, l);
        if sr != NONE {
            return self.static_val(cb, cm, state, l, sr);
        }
        if state[l as usize] == NONE && self.in_ghost {
            for j in 0..self.p_entry.len() {
                if (self.p_entry[j] >> 32) as u32 == l {
                    return (self.p_entry[j] & 0xFFFFFFFFu64) as u32;
                }
            }
        }
        if state[l as usize] == NONE {
            let ld = cb.local(l);
            let d = ld.item;
            let v = if d.node != NODE_NONE && (d.node & NODE_BODY) == 0 && self.ast_of(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM {
                let c = self.const_arg(d, cm, ld.ty);
                if c != NONE {
                    c
                } else {
                    self.param_var(d, cm, ld.ty)
                }
            } else if self.const_local(cb, l) {
                let (w, sg) = self.ty_of(cm, ld.ty);
                let cev = self.pkg().cir as *mut iri::Interp;
                let cv = if w != W_OTHER && cev != null {
                    let ck = d.module as u64 << 32 | d.node as u64;
                    if let Some(hit) = self.const_eval_cache.get(&ck) {
                        *hit
                    } else {
                        let ev = unsafe (*cev).eval(d.module, d.node);
                        self.const_eval_cache.insert(ck, ev);
                        ev
                    }
                } else {
                    iri::IVal { kind: iri::IV_NONE, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 }
                };
                if cv.kind == iri::IV_INT && w > W_BOOL {
                    let k = if !sg && cv.i < 0 {
                        u64_val(cv.i as u64)
                    } else {
                        wide(cv.i)
                    };
                    self.tm.int(k, w, sg)
                } else if cv.kind == iri::IV_BOOL && w == W_BOOL {
                    self.tm.boolean(cv.i != 0)
                } else {
                    let none = Vector::<u32>::new();
                    let r = self.tm.call(skey_mix(6, d.module as u64 << 32 | d.node as u64), &none, w, sg);
                    let (rm, rt) = self.resolve(cm, ld.ty);
                    if self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_ARRAY {
                        self.const_arr_def.insert(r, d.module as u64 << 32 | d.node as u64);
                    }
                    r
                }
            } else {
                self.fresh(cm, ld.ty)
            };
            state.set(l as usize, v);
        }
        return state[l as usize];
    }

    fn const_local(self: &Self, cb: &ir::CoreBody, l: u32) bool {
        let ld = cb.local(l);
        let d = ld.item;
        if ld.storage != ir::LS_STATIC_REF || d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let n = self.ast_of(d.module).at_const(d.node);
        return n.kind == NodeKind::NODE_CONST && !n.as_const_def().is_static_mut;
    }

    pub(module) fn read_place(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pl: u32,
        all: bool,
    ) u32 {
        let p = cb.place(pl);
        if !all && !self.tracked[p.base as usize] && !self.const_local(cb, p.base) && !self.generic_local(cb, p.base) && self.static_here(
            cb,
            p.base,
        ) == NONE {
            return self.fresh(cm, p.ty);
        }
        let v = self.read_prefix(cb, cm, state, &p, p.proj_len, all);
        if p.proj_len == 1 && p.base as usize < cb.locals_len() {
            let pj = cb.proj(p.proj_start);
            let bty = cb.local(p.base).ty;
            if pj.kind == ir::PJ_FIELD && self.owned_field(cm, bty, &pj) {
                let ok = self.own_key(cm, bty, &pj);
                let blk = self.sel(self.local_val(cb, cm, state, p.base), ok, W_OTHER, false);
                self.own_src.insert(v, p.base as u64 << 32 | blk as u64);
                self.own_srck.insert(v, ok);
            }
        }
        return v;
    }

    pub(module) fn own_src_block(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, v: u32) u32 {
        let src = if let Some(s) = self.own_src.get(&v) {
            *s
        } else {
            return NONE;
        };
        let ok = *self.own_srck.get(&v).unwrap();
        let l = (src >> 32) as u32;
        let blk = src as u32;
        let cur = self.sel(self.local_val(cb, cm, state, l), ok, W_OTHER, false);
        return pick(cur == blk, blk, NONE);
    }

    fn generic_local(self: &Self, cb: &ir::CoreBody, l: u32) bool {
        let d = cb.local(l).item;
        return d.node != NODE_NONE && (d.node & NODE_BODY) == 0 && self.pkg().modules.at(d.module as usize).has_ast && self.ast_of(
            d.module,
        ).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM;
    }

    // Evaluates the first `n` projections (`PJ_DEREF`, `PJ_FIELD`, `PJ_INDEX`, `PJ_DOWNCAST`) of
    // Core IR place `p` against symbolic local state `state`, tracking union overlays, slice/pointer
    // indexing (`PI_MEM`), and immutable/mutable reference dereferencing (`deref`).
    pub(module) fn read_prefix(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        n: u32,
        all: bool,
    ) u32 {
        let mut v = self.local_val(cb, cm, state, p.base);
        let mut ty = cb.local(p.base).ty;
        let mut in_union = false;
        let mut rk = RK_NONE;
        let mut rsx = NONE;
        let mut rty = TYPE_NONE;
        // Phase 1: step sequentially through `p.proj_start..p.proj_start + n`, folding each projection into `v`.
        for j in p.proj_start..p.proj_start + n {
            let pj = cb.proj(j);
            let rk0 = replace(&mut rk, RK_NONE);
            let res = (pj.kind == ir::PJ_FIELD || pj.kind == ir::PJ_DOWNCAST) && self.tflag(v, TF_RES_OF);
            let pk = self.ptr_index(cb, cm, p, j - p.proj_start);
            if pj.kind == ir::PJ_DEREF && all && j == p.proj_start && self.byval.contains(&p.base) {
                ty = pj.ty;
                continue;
            }
            if pj.kind == ir::PJ_DEREF {
                let vo = self.tm.at(v).op;
                let raw = vo != T_MREF && vo != T_PREF && vo != T_REF && self.raw_ptr_ty(cm, ty);
                let pr = if !all && raw {
                    self.ptr_read(cb, cm, state, v, NONE, pj.ty)
                } else {
                    NONE
                };
                v = if pr != NONE {
                    pr
                } else {
                    if raw && self.omi_on && !all && self.wpc != null {
                        let g = self.held_cover(v, cm, pj.ty);
                        let sp = self.wsp;
                        self.oblige(
                            self.wpc_ref(),
                            g,
                            OB_TYPE_INV << 56 | INV_SUB_OMI_READ << INV_SUB_SHIFT | sp.start as u64,
                            sp,
                            String::from_str("cannot prove that this read of an invariant lies inside a block it holds"),
                            String::from_str(
                                "an invariant reads memory through a raw pointer only inside the blocks it names with 'owns': no other write can change them",
                            ),
                        );
                    }
                    let x = self.deref(state, v, cm, pj.ty);
                    if raw && self.tm.at(x).op == T_LOAD && self.mi_type(cm, pj.ty) {
                        let fresh = self.mi_fresh.contains(&v);
                        self.mi_ld(v, cm, pj.ty, x);
                        if !fresh {
                            self.mi_close_at(cb, state, v);
                            if self.mi_dirty.len() == 0 && !self.tflag(x, TF_MI_SEEN) {
                                self.tflag_set(x, TF_MI_SEEN);
                                let ov0 = replace(&mut self.ov, OV_MEM);
                                let f = self.inv_of(cm, pj.ty, x, state);
                                self.ov = ov0;
                                if f != NONE {
                                    self.anchor(x, f);
                                }
                            }
                        }
                    }
                    x
                };
            } else if pj.kind == ir::PJ_DOWNCAST {
                let vx = self.tm.at(v);
                v = if vx.op == T_AGG && self.tm.num(&vx) == wide(pj.data as i64 + 1) {
                    let mut ms = self.take_u32();
                    self.tm.operands(v, &mut ms);
                    let r = self.tm.pool(T_AGG, &ms, Num::zero());
                    self.put_u32(ms);
                    r
                } else {
                    let dv = self.tm.make_k(T_DOWN, v, 0, W_OTHER, false, wide(pj.data));
                    if self.vleaf.contains_key(&v) {
                        self.variant_facts(v, dv, dv, pj.data, 0, NODE_NONE);
                    }
                    dv
                };
            } else if j + 1 < p.proj_start + n && self.ptr_index(cb, cm, p, j + 1 - p.proj_start) == PI_OWNED {
                let k = self.own_key(cm, ty, &pj);
                v = self.sel(v, k, W_OTHER, false);
                ty = pj.ty;
                continue;
            } else if pk == PI_OWNED {
                let key = self.proj_key(cb, cm, state, &pj, ty, all);
                let (w, sg) = self.ty_of(cm, pj.ty);
                if !all {
                    self.own_chk.push(key);
                    self.own_chk.push(v);
                    self.own_chk.push(self.size_term(cm, pj.ty));
                }
                v = self.seq_at(v, key, w, sg);
                if w == W_OTHER {
                    v = self.eta(cm, pj.ty, v, 0);
                }
            } else if pk == PI_MEM {
                let key = self.proj_key(cb, cm, state, &pj, ty, all);
                let pr = if all && self.def_walk && rk0 != RK_NONE {
                    self.view_read(cm, state, rk0, rsx, rty, key, pj.ty)
                } else if all && self.def_walk {
                    let e = switch self.ptr_slice.get(&v) {
                        Some(ep) => *ep,
                        None => 0u64,
                    };
                    if e != 0 {
                        self.view_read(
                            cm,
                            state,
                            (e & 0xFF) as u8,
                            (e >> 8 & 0xFFFFFFFFu64) as u32,
                            (e >> 40) as TypeId,
                            key,
                            pj.ty,
                        )
                    } else {
                        NONE
                    }
                } else if all {
                    NONE
                } else {
                    self.ptr_read(cb, cm, state, v, key, pj.ty)
                };
                let pr1 = if pr == NONE && !all && self.wpc != null {
                    let e = switch self.ptr_slice.get(&v) {
                        Some(ep) => *ep,
                        None => 0u64,
                    };
                    if e != 0 {
                        self.view_read_in(
                            cm,
                            state,
                            (e & 0xFF) as u8,
                            (e >> 8 & 0xFFFFFFFFu64) as u32,
                            (e >> 40) as TypeId,
                            key,
                            pj.ty,
                        )
                    } else {
                        NONE
                    }
                } else {
                    pr
                };
                if pr1 != NONE {
                    v = pr1;
                } else {
                    let addr = self.elem_addr(v, key);
                    v = self.deref(state, addr, cm, pj.ty);
                }
            } else if pj.kind == ir::PJ_FIELD && self.soft_fmt(cm, ty).0 != 0 {
                ty = pj.ty;
                continue;
            } else if pj.kind == ir::PJ_FIELD && pj.data == ir::IR_NONE && self.is_slice_ty(cm, ty) {
                let sa = self.ast_of(self.slice.mid);
                let len = self.text(self.slice.mid, sa.at_const(sa.at_const(pj.sub).as_data.field.name).span) == "len";
                let sx = v;
                v = self.slice_field(v, len);
                if !len {
                    let (dm, dd) = self.decl_of(cm, ty);
                    rk = pick(dd != NODE_NONE && dm == self.smut.mid && dd == self.smut.node, RK_SLICE_MUT, RK_SLICE);
                    rsx = sx;
                    rty = ty;
                    if (!all || self.def_walk) && !self.ptr_slice.contains_key(&v) {
                        self.ptr_slice.insert(v, ty as u64 << 40 | sx as u64 << 8 | rk as u64);
                    }
                }
                ty = pj.ty;
                continue;
            } else {
                let sd = self.decl_of(cm, ty);
                let on_str = pj.kind == ir::PJ_FIELD && pj.data == ir::IR_NONE && sd.1 != NODE_NONE && sd.0 == self.strv.mid && sd.1 == self.strv.node;
                let sx = v;
                if on_str && self.str_ptr_field(&pj) {
                    rk = RK_STR;
                    rsx = v;
                    rty = ty;
                }
                if pj.kind == ir::PJ_FIELD && pj.data == ir::PJ_UNION_FIELD {
                    self.union_coherence(cm, ty, v);
                }
                let key = self.proj_key(cb, cm, state, &pj, ty, all);
                let (w, sg) = self.ty_of(cm, pj.ty);
                v = self.sel(v, key, w, sg);
                if on_str && rk == RK_STR && (!all || self.def_walk) && !self.ptr_slice.contains_key(&v) {
                    self.ptr_slice.insert(v, ty as u64 << 40 | sx as u64 << 8 | RK_STR as u64);
                } else if on_str && rk != RK_STR && self.tm.at(sx).op != T_AGG {
                    v = self.vlen(sx, w, sg);
                }
                in_union = in_union || pj.kind == ir::PJ_FIELD && pj.data == ir::PJ_UNION_FIELD;
                if w == W_OTHER && !in_union {
                    v = self.eta(cm, pj.ty, v, 0);
                }
            }
            self.pat_fact(cm, pj.ty, v);
            if res && v != NONE {
                self.tflag_set(v, TF_RES_OF);
                if !all && self.inv_here(cm, pj.ty) {
                    let s1 = replace(&mut self.ov_src, SRC_RES);
                    let f = self.inv_of(cm, pj.ty, v, state);
                    self.src_mark(f, SRC_RES);
                    self.sh_give(f);
                    self.ov_src = s1;
                    if f != NONE {
                        self.anchor(v, f);
                    }
                }
            }
            ty = pj.ty;
        }
        return v;
    }

    // Reads element/field `key` from aggregate/array/SIMD/sequence term `v` at scalar type `(w, sg)`,
    // eagerly folding `ARR_OF`, `ARR_REP`, symbolic SIMD vectors (`simd_sym_sel`), constant arrays,
    // and emitting McCarthy read-over-write (`T_UPD`) and small-aggregate (`T_AGG`) axioms into `self.defs`.
    pub(module) fn sel(self: &mut Self, v: u32, key: u32, w: u16, sg: bool) u32 {
        // Phase 1: direct structural reductions (`ARR_OF`, `ARR_REP`, symbolic SIMD, constant arrays).
        let ao = self.tm.at(v);
        if ao.op == T_CALL && ao.b == 1 && self.tm.num(&ao) == u64_val(ARR_OF_KEY) {
            return self.seq_at(self.tm.args[ao.a as usize], key, w, sg);
        }
        if ao.op == T_CALL && ao.b == 1 && self.tm.num(&ao) == u64_val(ARR_REP_KEY) {
            let ev = self.tm.args[ao.a as usize];
            if self.tm.at(ev).w == w && self.tm.at(ev).sg == sg {
                return ev;
            }
        }
        if ao.op == T_CALL && (self.tm.k0(&ao) & SIMD_SYM_MASK) == SIMD_SYM_BASE {
            let sr = self.simd_sym_sel(v, &ao, key, w, sg);
            if sr != NONE {
                if w == W_BOOL {
                    self.mask_bits_anchor(v, key, sr);
                }
                return sr;
            }
        }
        if self.tm.at(key).op == T_INT && w > W_BOOL && !exact_w(w) && w != W_OTHER {
            if let Some(dn) = self.const_arr_def.get(&v) {
                let cf = self.const_arr_elem(*dn, self.tm.num_at(key), w, sg);
                if cf != NONE {
                    return cf;
                }
            }
        }
        if self.tm.at(key).op != T_INT && w > W_BOOL && !exact_w(w) && w != W_OTHER && !sg {
            if let Some(dn) = self.const_arr_def.get(&v) {
                let dn = *dn;
                let kt = self.tm.at(key);
                let n = self.const_arr_len(dn);
                if n > 0 && n <= 16 && kt.w > W_BOOL && !exact_w(kt.w) && kt.w != W_OTHER && (kt.w == W_INT || kt.w >= 8) {
                    let mut all_ok = true;
                    let mut elems = Vector::<u32>::with_capacity(n as usize);
                    for q in 0..n {
                        let ev = self.const_arr_elem(dn, wide(q), w, sg);
                        if ev == NONE {
                            all_ok = false;
                            break;
                        }
                        elems.push(ev);
                    }
                    if all_ok {
                        let r = self.tm.sel(v, key, w, sg);
                        if !self.tflag(r, TF_SELD) {
                            self.tflag_set(r, TF_SELD);
                            for q in 0..n {
                                let eq = self.tm.cmp(T_EQ, key, self.tm.int(wide(q), kt.w, kt.sg));
                                let imp = self.tm.or(self.tm.not(eq), self.tm.cmp(T_EQ, r, elems[q as usize]));
                                self.anchor(r, imp);
                            }
                        }
                        return r;
                    }
                }
            }
        }
        if self.tm.at(key).op != T_INT {
            if let Some(src) = self.eta_src.get(&v) {
                return self.sel(*src, key, w, sg);
            }
        }
        let r = self.tm.sel(v, key, w, sg);
        if w == W_BOOL {
            self.mask_bits_anchor(v, key, r);
        }
        // Phase 2: intern `T_SEL(v, key)` and record once-per-term (`TF_SELD`) frame/update/aggregate axioms.
        let rt = self.tm.at(r);
        if rt.op != T_SEL || self.tflag(r, TF_SELD) {
            return r;
        }
        self.tflag_set(r, TF_SELD);
        let ex = self.tm.at(v);
        if ex.op == T_CALL && ex.b == 4 && self.tm.num(&ex) == u64_val(skey_mix(19, 0)) {
            let old = self.tm.args[ex.a as usize];
            let at = self.key_int(self.tm.args[(ex.a + 1) as usize]);
            let part = self.tm.args[(ex.a + 2) as usize];
            let n = self.key_int(self.tm.args[(ex.a + 3) as usize]);
            let wk = self.key_int(key);
            if at != NONE && n != NONE && wk != NONE {
                let lo = self.tm.cmp(T_LE, at, wk);
                let end = self.tm.arith(T_ADD, at, n, W_INT, true);
                let up = self.tm.cmp(T_LT, wk, end);
                let inr = self.tm.and(lo, up);
                let d = self.tm.arith(T_SUB, wk, at, W_INT, true);
                let e1 = self.seq_at(part, d, w, sg);
                let e2 = self.sel(old, key, w, sg);
                let a1 = self.tm.and(inr, self.tm.cmp(T_EQ, r, e1));
                let ninr = self.tm.not(inr);
                let a2 = self.tm.and(ninr, self.tm.cmp(T_EQ, r, e2));
                let f = self.tm.or(a1, a2);
                self.anchor(r, f);
            }
            return r;
        }
        if self.tm.at(key).op == T_INT && ex.op == T_SEL && self.tm.at(ex.b).op != T_INT && self.tm.at(ex.a).op == T_UPD {
            let ux = self.tm.at(ex.a);
            let base = self.tm.args[ux.a as usize];
            let k2 = self.tm.args[(ux.a + 1) as usize];
            let x = self.tm.args[(ux.a + 2) as usize];
            let rx = self.sel(x, key, w, sg);
            let be = self.sel(base, ex.b, ex.w, ex.sg);
            let inner = self.sel(be, key, w, sg);
            let same = self.tm.cmp(T_EQ, ex.b, k2);
            let e1 = self.tm.cmp(T_EQ, r, rx);
            let e2 = self.tm.cmp(T_EQ, r, inner);
            let a1 = self.tm.and(same, e1);
            let nsame = self.tm.not(same);
            let a2 = self.tm.and(nsame, e2);
            let f = self.tm.or(a1, a2);
            self.anchor(r, f);
            return r;
        }
        if self.tm.at(key).op == T_INT && ex.op == T_SEL && self.tm.at(ex.b).op != T_INT && self.tm.is_int(ex.b) && self.tm.at(
            ex.a,
        ).op == T_AGG && self.tm.at(ex.a).b <= SEL_CASES {
            let ax = self.tm.at(ex.a);
            let k = ex.b;
            let (kw, ksg) = (self.tm.at(k).w, self.tm.at(k).sg);
            let z = self.tm.int(Num::zero(), kw, ksg);
            let n = self.tm.int(wide(ax.b), kw, ksg);
            let c1 = self.tm.cmp(T_LE, z, k);
            let c2 = self.tm.cmp(T_LT, k, n);
            let inr = self.tm.and(c1, c2);
            let mut f = self.tm.not(inr);
            for j in 0..ax.b {
                let kj = self.tm.int(wide(j), kw, ksg);
                let at = self.tm.cmp(T_EQ, k, kj);
                let mj = self.sel(self.tm.args[(ax.a + j) as usize], key, w, sg);
                let e = self.tm.cmp(T_EQ, r, mj);
                let one = self.tm.and(at, e);
                f = self.tm.or(f, one);
            }
            self.anchor(r, f);
            return r;
        }
        if !self.tm.is_int(key) {
            return r;
        }
        // Phase 3: McCarthy read-over-write (`T_UPD`) and finite-aggregate (`T_AGG`) case-split axioms.
        let vx = self.tm.at(rt.a);
        if vx.op == T_UPD {
            let base = self.tm.args[vx.a as usize];
            let k2 = self.tm.args[(vx.a + 1) as usize];
            let x = self.tm.args[(vx.a + 2) as usize];
            let inner = self.sel(base, key, w, sg);
            let same = self.tm.cmp(T_EQ, key, k2);
            let e1 = self.tm.cmp(T_EQ, r, x);
            let e2 = self.tm.cmp(T_EQ, r, inner);
            let a1 = self.tm.and(same, e1);
            let nsame = self.tm.not(same);
            let a2 = self.tm.and(nsame, e2);
            let f = self.tm.or(a1, a2);
            self.anchor(r, f);
            return r;
        }
        if self.tm.at(key).op == T_INT {
            return r;
        }
        let (kw, ksg) = (self.tm.at(key).w, self.tm.at(key).sg);
        if vx.op == T_AGG && vx.b > 0 && self.tm.is_int(r) {
            self.table_bounds(r, key, kw, ksg);
        }
        if vx.op == T_AGG && vx.b <= SEL_CASES {
            let z = self.tm.int(Num::zero(), kw, ksg);
            let n = self.tm.int(wide(vx.b), kw, ksg);
            let c1 = self.tm.cmp(T_LE, z, key);
            let c2 = self.tm.cmp(T_LT, key, n);
            let inr = self.tm.and(c1, c2);
            let mut f = self.tm.not(inr);
            for j in 0..vx.b {
                let kj = self.tm.int(wide(j), kw, ksg);
                let at = self.tm.cmp(T_EQ, key, kj);
                let e = self.tm.cmp(T_EQ, r, self.tm.args[(vx.a + j) as usize]);
                let one = self.tm.and(at, e);
                f = self.tm.or(f, one);
            }
            self.anchor(r, f);
        }
        return r;
    }

    pub(module) fn proj_key(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pj: &ir::Projection,
        base: TypeId,
        all: bool,
    ) u32 {
        if pj.kind == ir::PJ_INDEX_OP {
            let x = self.operand(cb, cm, state, pj.data, all);
            return self.index_key(x);
        }
        if pj.kind == ir::PJ_FIELD && (pj.data == ir::IR_NONE || pj.data == ir::PJ_UNION_FIELD) {
            let ix = self.field_index(cm, base, pj.sub);
            if ix >= 0 {
                return self.tm.int(wide(ix), 64, false);
            }
            return self.tm.int(wide(pj.sub) + Num::one().shl(GHOST_KEY_SHIFT), 64, false);
        }
        return self.tm.int(wide(pj.data), 64, false);
    }

    pub(module) fn index_key(self: &mut Self, x: u32) u32 {
        let t = self.tm.at(x);
        if t.op == T_INT && !self.tm.num(&t).is_negative() {
            return self.tm.int(self.tm.num(&t), 64, false);
        }
        if t.w <= W_BOOL || t.w <= 64 && !t.sg || exact_w(t.w) {
            return x;
        }
        let c = self.tm.unary(T_CAST, x, 64, false);
        if !self.tflag(c, TF_SELD) {
            self.tflag_set(c, TF_SELD);
            let nn = if self.known_nonneg(x, 0) {
                self.tm.boolean(true)
            } else {
                let z = self.tm.int(Num::zero(), t.w, t.sg);
                self.tm.cmp(T_LE, z, x)
            };
            let mut out = self.tm.not(nn);
            if !self.known_lt_pow2(x, 64, 0) {
                let top = self.tm.int(Num::one().shl(64), W_INT, true);
                out = self.tm.or(out, self.tm.cmp(T_LE, top, x));
            }
            let eq = self.tm.cmp(T_EQ, c, x);
            let f = self.tm.or(out, eq);
            self.anchor(c, f);
        }
        if self.inst_on && !self.inst_specd.contains(&c) {
            self.inst_specd.push(c);
        }
        return c;
    }

    pub(module) fn field_index(self: &Self, m: ModuleId, ty: TypeId, sub: NodeId) i64 {
        if ty == TYPE_NONE || sub == NODE_NONE {
            return -1;
        }
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let inst = a.instance(y.as_data.inst);
            dm = inst.module;
            dn = inst.decl;
        }
        if dn == NODE_NONE || dm as usize >= self.pkg().modules.len() || !self.pkg().modules.at(dm as usize).has_ast {
            return -1;
        }
        let da = self.ast_of(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return -1;
        }
        let ag = da.ext_agg(dn);
        if ag.is_tuple {
            return -1;
        }
        for j in 0..ag.members.len {
            if da.list(ag.members)[j as usize] == sub {
                return j;
            }
        }
        return -1;
    }

    pub(module) fn place_ref(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, p: &ir::Place) u32 {
        return self.place_ref_in(cb, cm, state, p, false);
    }

    pub(module) fn place_ref_in(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        frame: bool,
    ) u32 {
        let deref0 = p.proj_len != 0 && cb.proj(p.proj_start).kind == ir::PJ_DEREF;
        if if frame {
            !deref0
        } else {
            !self.tracked[p.base as usize]
        } {
            return NONE;
        }
        let mut tg = p.base;
        let mut tgty = cb.local(p.base).ty;
        let mut from: u32 = 0;
        let mut inner = NONE;
        if deref0 {
            let r = self.local_val(cb, cm, state, p.base);
            let x = self.tm.at(r);
            let ly = *self.ast_of(cm).type_at(tgty);
            if x.op == T_MREF && frame && ly.kind == TypeKind::TYPE_REFERENCE {
                tg = x.a;
                tgty = ly.as_data.elem;
            } else if x.op == T_MREF && !frame {
                tg = x.a;
                tgty = self.target_ty(cb, x.a);
            } else if x.op == T_PREF {
                inner = x.a;
                tg = self.pref_tg[x.a as usize];
                tgty = self.pref_tgty[x.a as usize];
            } else {
                return NONE;
            }
            from = 1;
        }
        if self.has_deref(cb, p, from) {
            return NONE;
        }
        if from == p.proj_len {
            return if inner != NONE {
                self.tm.make0(T_PREF, inner, 0, W_OTHER, false)
            } else {
                self.tm.make0(T_MREF, tg, 0, W_OTHER, false)
            };
        }
        let start = self.pref_key.len() as u32;
        if inner != NONE {
            let (a0, n0) = (self.pref_at[inner as usize], self.pref_n[inner as usize]);
            for q in a0..a0 + n0 {
                self.pref_key.push(self.pref_key[q as usize]);
                self.pref_ty.push(self.pref_ty[q as usize]);
                self.pref_km.push(self.pref_km[q as usize]);
            }
        }
        for j in from..p.proj_len {
            let pj = cb.proj(p.proj_start + j);
            if pj.kind == ir::PJ_DOWNCAST {
                self.pref_key.truncate_copy(start as usize);
                self.pref_ty.truncate(start as usize);
                self.pref_km.truncate(start as usize);
                return NONE;
            }
            if self.ptr_index(cb, cm, p, j) == PI_MEM {
                self.pref_key.truncate_copy(start as usize);
                self.pref_ty.truncate(start as usize);
                self.pref_km.truncate(start as usize);
                return NONE;
            }
            let bty = self.proj_base_ty(cb, p, j);
            let key = if self.ptr_index(cb, cm, p, j + 1) == PI_OWNED {
                self.own_key(cm, bty, &pj)
            } else {
                self.proj_key(cb, cm, state, &pj, bty, false)
            };
            self.pref_key.push(key);
            self.pref_ty.push(pj.ty);
            self.pref_km.push(cm);
        }
        return self.pref_new(start, tg, tgty, cm);
    }

    pub(module) fn pref_new(self: &mut Self, start: u32, tg: u32, tgty: TypeId, m: ModuleId) u32 {
        let n = self.pref_key.len() as u32 - start;
        let mut h = (tg as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15u64) ^ n as u64;
        for q in start..start + n {
            h = (h ^ self.pref_key[q as usize] as u64).wrapping_mul(0x100000001B3u64);
        }
        if let Some(e) = self.pref_by.get(&h) {
            let ei = (*e) as usize;
            let mut same = self.pref_tg[ei] == tg && self.pref_n[ei] == n;
            let a0 = self.pref_at[ei];
            for q in 0..n {
                same = same && self.pref_key[(a0 + q) as usize] == self.pref_key[(start + q) as usize];
            }
            if same {
                self.pref_key.truncate_copy(start as usize);
                self.pref_ty.truncate(start as usize);
                self.pref_km.truncate(start as usize);
                return self.tm.make0(T_PREF, ei as u32, 0, W_OTHER, false);
            }
        }
        let idx = self.pref_tg.len() as u32;
        self.pref_tg.push(tg);
        self.pref_tgty.push(tgty);
        self.pref_m.push(m);
        self.pref_at.push(start);
        self.pref_n.push(n);
        if !self.pref_by.contains_key(&h) {
            self.pref_by.insert(h, idx);
        }
        return self.tm.make0(T_PREF, idx, 0, W_OTHER, false);
    }

    const fn target_ty(self: &Self, cb: &ir::CoreBody, l: u32) TypeId {
        return if l as usize >= cb.locals_len() {
            self.slot_ty[l as usize - cb.locals_len()]
        } else {
            cb.local(l).ty
        };
    }

    pub(module) const fn ref_target(self: &Self, r: u32) u32 {
        let x = self.tm.at(r);
        if x.op == T_PREF {
            return self.pref_tg[x.a as usize];
        }
        return x.a;
    }

    pub(module) const fn ref_ty(self: &Self, cb: &ir::CoreBody, r: u32) (ModuleId, TypeId) {
        let x = self.tm.at(r);
        if x.op == T_PREF {
            let e = x.a as usize;
            let q = (self.pref_at[e] + self.pref_n[e] - 1) as usize;
            return self.pref_km[q], self.pref_ty[q];
        }
        return cb.module, self.target_ty(cb, x.a);
    }

    pub(module) fn ref_get(self: &mut Self, ms: &Vector<u32>, r: u32) u32 {
        let x = self.tm.at(r);
        let tg = self.ref_target(r);
        if tg as usize >= ms.len() || ms[tg as usize] == NONE {
            return NONE;
        }
        let mut v = ms[tg as usize];
        if x.op == T_PREF {
            let e = x.a as usize;
            let a0 = self.pref_at[e];
            let mut in_union = false;
            for q in a0..a0 + self.pref_n[e] {
                let (m, ty) = (self.pref_km[q as usize], self.pref_ty[q as usize]);
                let (w, sg) = self.ty_of(m, ty);
                let (cm, cty) = self.pref_cty(e, q - a0);
                self.union_coherence(cm, cty, v);
                v = self.sel(v, self.pref_key[q as usize], w, sg);
                in_union = in_union || self.is_union_ty(cm, cty);
                if w == W_OTHER && !in_union {
                    v = self.eta(m, ty, v, 0);
                }
            }
        }
        return v;
    }

    fn pref_fields(self: &Self, v: u32) bool {
        let x = self.tm.at(v);
        if x.op != T_PREF {
            return false;
        }
        let e = x.a as usize;
        let n = self.pref_n[e];
        if n == 0 {
            return false;
        }
        for q in 0..n {
            let (cm, cty) = self.pref_cty(e, q);
            let (m1, t1) = self.resolve(cm, cty);
            let k = self.ast_of(m1).type_at(t1).kind;
            if k != TypeKind::TYPE_STRUCT && k != TypeKind::TYPE_INSTANCE {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn pref_cty(self: &Self, e: usize, q: u32) (ModuleId, TypeId) {
        if q == 0 {
            return self.pref_m[e], self.pref_tgty[e];
        }
        let k = (self.pref_at[e] + q - 1) as usize;
        return self.pref_km[k], self.pref_ty[k];
    }

    pub(module) fn ref_set(self: &mut Self, cb: &ir::CoreBody, state: &mut Vector<u32>, r: u32, nv: u32) {
        let x = self.tm.at(r);
        let tg = self.ref_target(r);
        if x.op == T_PREF {
            let e = x.a as usize;
            let (a0, n) = (self.pref_at[e], self.pref_n[e]);
            if state[tg as usize] == NONE {
                let f = self.fresh(self.pref_m[e], self.pref_tgty[e]);
                state.set(tg as usize, f);
            }
            let mut vals = Vector::<u32>::with_capacity(n as usize + 1);
            vals.push(state[tg as usize]);
            for q in 0..n {
                let (w, sg) = self.ty_of(self.pref_km[(a0 + q) as usize], self.pref_ty[(a0 + q) as usize]);
                let prev = vals[q as usize];
                let (cm, cty) = self.pref_cty(e, q);
                self.union_coherence(cm, cty, prev);
                vals.push(self.sel(prev, self.pref_key[(a0 + q) as usize], w, sg));
            }
            let mut cur = nv;
            let mut blk = false;
            for q0 in 0..n {
                let q = n - 1 - q0;
                let (cm, cty) = self.pref_cty(e, q);
                let kx = self.tm.at(self.pref_key[(a0 + q) as usize]);
                blk = blk || kx.op == T_INT && self.tm.num(&kx).shr(OWN_KEY_SHIFT) == Num::one();
                if self.is_union_ty(cm, cty) && !blk {
                    let fr = self.tm.var(W_OTHER, false);
                    cur = self.tm.upd(fr, self.pref_key[(a0 + q) as usize], cur);
                    self.union_coherence(cm, cty, cur);
                } else {
                    cur = self.tm.upd(vals[q as usize], self.pref_key[(a0 + q) as usize], cur);
                }
            }
            state.set(tg as usize, cur);
        } else {
            state.set(tg as usize, nv);
        }
        let mut keys = Vector::<u32>::new();
        if x.op == T_PREF {
            let e = x.a as usize;
            for q in self.pref_at[e]..self.pref_at[e] + self.pref_n[e] {
                keys.push(self.pref_key[q as usize]);
            }
        }
        if tg as usize < self.is_mem.len() && self.is_mem[tg as usize] && self.reached_path(tg, &keys) {
            let k = state.len() - 1;
            let ep0 = state[k];
            state.set(k, self.tm.var(W_OTHER, false));
            self.keep_param_views(cb, cb.module, state, ep0, 0);
        }
    }

    fn term_no_load(self: &Self, v: u32, depth: u32) bool {
        if depth > 8 {
            return false;
        }
        let x = self.tm.at(v);
        if x.op == T_LOAD {
            return false;
        }
        let mut ops = Vector::<u32>::new();
        self.tm.operands(v, &mut ops);
        for j in 0..ops.len() {
            if !self.term_no_load(ops[j], depth + 1) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn ro_owned_param(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &Vector<u32>, v: u32) (
        u32,
        u32,
        u32
    ) {
        if cb as *const ir::CoreBody != self.b || self.sq_of(v) != SQ_AT {
            return (NONE, NONE, NONE);
        }
        let a = self.tm.at(v).a as usize;
        let blk = self.tm.args[a];
        let idx = self.tm.args[a + 1];
        if !self.term_no_load(idx, 0) {
            return (NONE, NONE, NONE);
        }
        let bx = self.tm.at(blk);
        if bx.op != T_SEL {
            return (NONE, NONE, NONE);
        }
        let kt = self.tm.at(bx.b);
        if kt.op != T_INT || self.tm.num(&kt).shr(OWN_KEY_SHIFT) == Num::zero() {
            return (NONE, NONE, NONE);
        }
        let obj = bx.a;
        for l in cb.returns..cb.returns + cb.args {
            let lt = cb.local(l).ty;
            let ly = *self.ast_of(cm).type_at(lt);
            if ly.kind == TypeKind::TYPE_REFERENCE && ly.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && l as usize < state.len() {
                let sv = state[l as usize];
                if sv != NONE && (self.tm.at(obj).op == T_LOAD && self.tm.at(obj).a == sv || self.deref(
                    state,
                    sv,
                    cm,
                    ly.as_data.elem,
                ) == obj) {
                    return (l, bx.b, idx);
                }
            }
        }
        return (NONE, NONE, NONE);
    }

    // Resolves a dereference `*r` of type `ty` against `state` and current memory epoch:
    // handles direct value refs (`T_REF`), read-only/place-backed refs (`ro_own_at`/`ro_ref`/`ref_place`),
    // sequence element refs, mutable/pointer refs (`T_MREF`/`T_PREF`), forwarded `mi` writes, and type-punned reads.
    pub(module) fn deref(self: &mut Self, state: &Vector<u32>, r: u32, cm: ModuleId, ty: TypeId) u32 {
        // Phase 1: direct `T_REF`, read-only owner/ref aliases, and place-backed references.
        let x = self.tm.at(r);
        if x.op == T_REF {
            return x.a;
        }
        if let Some(at) = self.ro_own_at.get(&r) {
            let i = (*at) as usize;
            let l = self.ro_own_par[i] as usize;
            let ok = self.ro_own_key[i];
            let idx = self.ro_own_idx[i];
            let ms = if self.mem != null {
                self.mem_ref()
            } else {
                state
            };
            if self.b != null && l < ms.len() && ms[l] != NONE {
                let br = self.body_ref();
                let bm = br.module;
                let lt = br.local(l as u32).ty;
                let ly = *self.ast_of(bm).type_at(lt);
                if ly.kind == TypeKind::TYPE_REFERENCE {
                    let mut st = self.take_u32();
                    st.extend_copy(ms);
                    st.set(ms.len() - 1, state[state.len() - 1]);
                    let sl = st[l];
                    let obj = self.deref(&st, sl, bm, ly.as_data.elem);
                    self.put_u32(st);
                    let blk = self.sel(obj, ok, W_OTHER, false);
                    let (w, sg) = self.ty_of(cm, ty);
                    let mut v = self.seq_at(blk, idx, w, sg);
                    if w == W_OTHER {
                        v = self.eta(cm, ty, v, 0);
                    }
                    self.fp_bad = self.fp_bad || self.fp_col;
                    return v;
                }
            }
        }
        if let Some(e) = self.ro_ref.get(&r) {
            let (dv, ep) = ((*e >> 32) as u32, (*e & 0xFFFFFFFFu64) as u32);
            if ep == state[state.len() - 1] && self.tm.at(dv).op == T_REF {
                self.fp_bad = self.fp_bad || self.fp_col;
                return self.tm.at(dv).a;
            }
        }
        if let Some(pl) = self.ref_place.get(&r) {
            let pl0 = (*pl >> 32) as u32;
            let at = (*pl & 0xFFFFFFFFu64) as usize;
            let mut st = self.take_u32();
            if self.mem != null {
                st.extend_copy(self.mem_ref());
            } else {
                st.extend_copy(state);
            }
            let n = self.ref_locals[at] as usize;
            let mut ok = true;
            for q in at + 1..at + 1 + n {
                let l = (self.ref_locals[q] >> 32) as usize;
                ok = ok && l < st.len();
                if ok {
                    st.set(l, (self.ref_locals[q] & 0xFFFFFFFFu64) as u32);
                }
            }
            if ok && !self.ref_reading.contains(&r) {
                self.ref_reading.push(r);
                let br = self.body_ref();
                let v = self.read_place(br, br.module, &mut st, pl0, false);
                let _ = self.ref_reading.pop();
                self.put_u32(st);
                return v;
            }
            self.put_u32(st);
        }
        let sk = self.sq_of(r);
        if sk == SQ_EREF || sk == SQ_SEREF {
            let (w, sg) = self.ty_of(cm, ty);
            let a0 = self.tm.args[x.a as usize];
            let i = self.tm.args[(x.a + 1) as usize];
            let view = if sk == SQ_EREF {
                let ms = if self.mem != null {
                    self.mem_ref()
                } else {
                    state
                };
                let cv = self.ref_get(ms, a0);
                if cv == NONE {
                    return self.tm.var(w, sg);
                }
                self.view_v(cv)
            } else {
                self.view_s(a0, state[state.len() - 1])
            };
            return self.seq_at(view, i, w, sg);
        }
        // Phase 2: mutable/pointer place references (`T_MREF`/`T_PREF`) and memory-epoch read-forwarding.
        if x.op == T_MREF || x.op == T_PREF {
            let ms = if self.mem != null && !(x.op == T_MREF && x.b == 1) {
                self.mem_ref()
            } else {
                state
            };
            let v = self.ref_get(ms, r);
            if v != NONE {
                return v;
            }
        }
        if x.op == T_CALL && !self.ma_base.is_empty() {
            let mut keys = Vector::<u32>::new();
            let mut tys = Vector::<TypeId>::new();
            let mut sub = Vector::<u64>::new();
            let (root, rt) = self.ma_path(r, cm, ty, &mut keys, &mut tys, &mut sub);
            if root != NONE {
                let rm = (rt >> 32) as ModuleId;
                let outer = replace(&mut self.subst, sub);
                let mut v = self.deref(state, root, rm, (rt & 0xFFFFFFFFu64) as TypeId);
                for q in 0..keys.len() {
                    let (w, sg) = self.ty_of(rm, tys[q]);
                    v = self.sel(v, keys[q], w, sg);
                }
                self.subst = outer;
                return v;
            }
        }
        let (w, sg) = self.ty_of(cm, ty);
        let ep = state[state.len() - 1];
        let now = self.load_of(r, ep, cm, ty);
        if self.fp_col {
            if ep == self.fp_ep {
                self.fp_buf.push(r);
                self.fp_buf.push(self.layout_key(cm, ty, 0));
                self.fp_buf.push(self.first_key(cm, ty));
                self.fp_buf.push(self.size_term(cm, ty));
                let g = self.fp_guard();
                self.fp_buf.push(g);
            } else {
                self.fp_bad = true;
            }
        }
        // Phase 3: heap-memory load at current epoch (`mi_fwd`, `pun_read`, and raw `T_LOAD` fallback).
        if let Some(fv) = self.mi_fwd.get(&now) {
            return *fv;
        }
        let col = replace(&mut self.fp_col, false);
        let pv = self.pun_read(state, r, ep, cm, ty);
        if pv != NONE {
            self.fp_col = col;
            return pv;
        }
        self.pun_link(now, r, ep, cm, ty);
        if !self.wr_ep.is_empty() {
            self.sep_read(state, now, r, ep, cm, ty);
        }
        if !self.al_ep.is_empty() {
            self.alloc_read(state, now, r, ep, cm, ty);
        }
        if self.fr_of.len() != 0 {
            self.frame_facts(state, now, r, ep, cm, ty);
        }
        self.fwd_alias(now, r, ep, cm, ty);
        self.fp_col = col;
        if !self.sref.contains(&r) {
            self.len_cap(cm, ty, now);
            return now;
        }
        let f = self.tm.boolean(false);
        let fixed = self.load_of(r, f, cm, ty);
        let v = self.cell_members(cm, ty, fixed, now);
        self.len_cap(cm, ty, v);
        return v;
    }

    pub(module) fn mem_event(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>) {
        self.mem_event_of(cb, cm, state, true);
    }

    const fn ev_spares(self: &Self, l: u32) bool {
        if self.ev_spare == 0 {
            return false;
        }
        if self.inv_end != NONE && self.inv_end == l {
            return self.ev_spare >> 63 != 0;
        }
        for j in 0..self.inv_locs.len() {
            if self.inv_locs[j] == l {
                return (self.ev_spare & drv_bit(j)) != 0;
            }
        }
        return false;
    }

    pub(module) fn mem_event_keep(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        keep: bool,
        vx: &Vector<u32>,
    ) {
        let n = state.len() - 1;
        state.set(n, self.tm.var(W_OTHER, false));
        self.mem_event_esc(cb, cm, state, state[n], keep, vx[0..vx.len()]);
    }

    fn mem_event_esc(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        ep: u32,
        keep: bool,
        vx: []u32,
    ) {
        for j in 0..self.esc.len() {
            let l = self.esc[j];
            if self.spare_frame && l as usize < cb.locals_len() || self.ev_spares(l) {
                continue;
            }
            let mut q0 = NONE;
            for q in 0..self.views.len() {
                if (self.views[q] >> 32) as u32 == l {
                    q0 = q as u32;
                    break;
                }
            }
            if keep && q0 != NONE {
                let vw = self.views[q0 as usize] as u32;
                let mut found = false;
                for vi in 0..vx.len() {
                    found = found || vx[vi] == vw;
                }
                if !found {
                    continue;
                }
            }
            if q0 != NONE {
                self.relink(cb, cm, state, l, self.views[q0 as usize] as u32, ep);
            } else {
                self.forget(cb, cm, state, l);
            }
        }
    }

    fn relink(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, l: u32, xs: u32, ep: u32) {
        let ty = if l as usize < cb.locals_len() {
            cb.local(l).ty
        } else {
            self.slot_ty[l as usize - cb.locals_len()]
        };
        let (dm, dd) = self.decl_of(cm, ty);
        if self.m != self.vecl.mid || state[l as usize] == NONE || dd == NODE_NONE || dm != self.vecl.mid || dd != self.vecl.node || !self.vec_inv() {
            self.forget(cb, cm, state, l);
            self.link_view(state, l, xs, ep);
            return;
        }
        let nv = self.own_forget(cm, ty, state[l as usize], 0, false);
        state.set(l as usize, nv);
        self.vec_fields(nv);
        if let Some(fv) = self.vdef.get(&nv) {
            let f = *fv;
            let sv = self.view_s(xs, ep);
            let e = self.tm.cmp(T_EQ, f, sv);
            self.anchor(f, e);
        }
    }

    fn link_view(self: &mut Self, state: &Vector<u32>, l: u32, xs: u32, ep: u32) {
        let v = state[l as usize];
        let sv = self.view_s(xs, ep);
        self.vdef.insert(v, sv);
        let n = self.seq_len(sv);
        let k = self.sq1(SQ_SLEN, xs, self.pw, false);
        let f = self.tm.cmp(T_EQ, n, k);
        self.anchor(n, f);
    }

    pub(module) fn mem_event_of(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, locals: bool) {
        self.pend.clear_copy();
        if locals {
            for j in 0..self.aesc.len() {
                let r = self.aesc[j];
                if self.spare_frame && self.ref_target(r) as usize < cb.locals_len() {
                    continue;
                }
                if !self.esc.contains(&self.ref_target(r)) {
                    let (am, aty) = self.ref_ty(cb, r);
                    let f = self.fresh_in(am, aty, self.pref_union(r));
                    self.ref_set(cb, state, r, f);
                }
            }
        }
        let n = state.len() - 1;
        state.set(n, self.tm.var(W_OTHER, false));
        let ep = state[n];
        for l in 0..n {
            if state[l] != NONE && !self.keep_own && cb as *const ir::CoreBody == self.b && l < self.own_exp.len() && self.own_exp[l] {
                let ty = if l < cb.locals_len() {
                    cb.local(l as u32).ty
                } else {
                    self.slot_ty[l - cb.locals_len()]
                };
                let nv = self.own_forget(cm, ty, state[l], 0, false);
                state.set(l, nv);
            }
        }
        if !locals {
            return;
        }
        let empty: [u32; 0] = [];
        self.mem_event_esc(cb, cm, state, ep, false, empty[0..0]);
    }

    pub(module) fn escape(self: &mut Self, l: u32) {
        self.escape_as(l, NONE);
    }

    pub(module) fn callee_may_keep(self: &Self, t: &ir::Terminator, j: u32) bool {
        if !self.facts_only || self.sh == null {
            return false;
        }
        if t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
            self.note_read(t.callee);
        }
        return unsafe (*self.shared().caps).may_keep(self.pkg(), t, j);
    }

    pub(module) fn elided_ref_param(self: &Self, t: &ir::Terminator, j: u32) bool {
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
        let tyn = a.at_const(a.list(ps)[j as usize]).as_data.parameter.ty;
        if tyn == NODE_NONE {
            return false;
        }
        let n = a.at_const(tyn);
        if !(n.kind == NodeKind::NODE_REFERENCE_TYPE && n.as_data.indirect_type.lifetime == NODE_NONE) {
            return false;
        }
        return n.as_indirect_type().qualifier != TypeQualifier::TYPE_QUAL_MUT || !self.callee_may_keep(t, j);
    }

    pub(module) fn chain_close(self: &mut Self, blk: u32) {
        let mut done = Vector::<u32>::new();
        let mut q: usize = 0;
        while q < self.copen.len() {
            if self.copen[q] as u32 == blk {
                done.push((self.copen[q] >> 32) as u32);
                let _ = self.copen.swap_remove(q);
            } else {
                q += 1;
            }
        }
        for j in 0..done.len() {
            let mut open = false;
            for q2 in 0..self.copen.len() {
                open = open || (self.copen[q2] >> 32) as u32 == done[j];
            }
            if !open {
                self.unescape(done[j]);
            }
        }
    }

    pub(module) const fn unescape(self: &mut Self, l: u32) {
        let mut q: usize = 0;
        while q < self.aesc.len() {
            if self.ref_target(self.aesc[q]) == l {
                let _ = self.aesc.swap_remove(q);
            } else {
                q += 1;
            }
        }
        q = 0;
        while q < self.views.len() {
            if (self.views[q] >> 32) as u32 == l {
                let _ = self.views.swap_remove(q);
            } else {
                q += 1;
            }
        }
        q = 0;
        while q < self.esc.len() {
            if self.esc[q] == l {
                let _ = self.esc.swap_remove(q);
            } else {
                q += 1;
            }
        }
    }

    fn reached_path(self: &Self, l: u32, keys: &Vector<u32>) bool {
        if self.esc.contains(&l) {
            return true;
        }
        for j in 0..self.aesc.len() {
            let r = self.aesc[j];
            if self.ref_target(r) != l {
                continue;
            }
            if !self.pref_fields(r) {
                return true;
            }
            let e = self.tm.at(r).a as usize;
            let (a0, n) = (self.pref_at[e], self.pref_n[e] as usize);
            let mut apart = false;
            for q in 0..n.min(keys.len()) {
                let (x, y) = (self.tm.at(self.pref_key[a0 as usize + q]), self.tm.at(keys[q]));
                if x.op != T_INT || y.op != T_INT || self.tm.num(&x).shr(OWN_KEY_SHIFT) != Num::zero() || self.tm.num(
                    &y,
                ).shr(OWN_KEY_SHIFT) != Num::zero() {
                    break;
                }
                if self.tm.num(&x) != self.tm.num(&y) {
                    apart = true;
                    break;
                }
            }
            if !apart {
                return true;
            }
        }
        return false;
    }

    pub(module) fn escape_as(self: &mut Self, l: u32, xs: u32) {
        if xs == NONE {
            let mut q: usize = 0;
            while q < self.views.len() {
                if (self.views[q] >> 32) as u32 == l {
                    let _ = self.views.swap_remove(q);
                } else {
                    q += 1;
                }
            }
        } else {
            let mut had = false;
            for q in 0..self.views.len() {
                if (self.views[q] >> 32) as u32 == l {
                    self.views.set(q, l as u64 << 32 | xs as u64);
                    had = true;
                    break;
                }
            }
            if !had && !self.esc.contains(&l) {
                self.views.push(l as u64 << 32 | xs as u64);
            }
        }
        if l as usize < self.slot_of.len() && self.slot_of[l as usize] != NONE {
            self.escape(self.slot_of[l as usize]);
        }
        if !self.is_mem[l as usize] {
            return;
        }
        for j in 0..self.esc.len() {
            if self.esc[j] == l {
                return;
            }
        }
        self.esc.push(l);
    }

    pub(module) fn operand(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        opid: u32,
        all: bool,
    ) u32 {
        let op = cb.operand(opid);
        if op.kind != ir::OP_CONST {
            return self.read_place(cb, cm, state, op.data, all);
        }
        return self.constant(cb, cm, op.data, op.ty);
    }

    fn float_const(self: &mut Self, cb: &ir::CoreBody, c: &ir::Constant, fw: u16) u32 {
        let sm = pick(c.item.node != NODE_NONE, c.item.module, cb.module);
        let src = self.pkg().source_of(sm as usize);
        let mut v: i64 = c.val;
        let f = if c.kind == ir::CK_FLOAT {
            float_literal_value(src, c.raw, fw == 32)
        } else if c.kind == ir::CK_INT && c.int_value(src, &mut v) {
            Some(v as f64)
        } else {
            Option::<f64>::None
        };
        let bits: u64 = if c.kind == ir::CK_FBITS {
            pick(fw == 32, c.val as u64 & 0xFFFFFFFF, c.val as u64)
        } else if let Some(x) = f {
            pick(fw == 32, (x as f32).to_bits(), x.to_bits())
        } else {
            return self.tm.var(fw, false);
        };
        return self.tm.int(u64_val(bits), fw, false);
    }

    pub(module) fn constant(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, cid: u32, ty: TypeId) u32 {
        let c = cb.constant(cid);
        if c.kind == ir::CK_ITEM {
            let r = self.fn_item(cb, cm, &c);
            if r != NONE {
                return r;
            }
        }
        let (w, sg) = self.ty_of(cm, ty);
        if c.kind == ir::CK_BOOL {
            return self.tm.boolean(c.val != 0);
        }
        let fw = self.float_w(cm, ty);
        if fw != 0 {
            return self.float_const(cb, &c, fw);
        }
        if c.kind == ir::CK_INT && c.val == 0 && self.null_const(cb, cm, &c, ty) {
            return self.null_ptr();
        }
        if c.kind == ir::CK_INT && w > W_BOOL {
            let sm = if c.item.node != NODE_NONE {
                c.item.module
            } else {
                cb.module
            };
            let mut v: i64 = 0;
            let src = self.pkg().source_of(sm as usize);
            if c.int_value(src, &mut v) {
                let spelled = c.raw.start < c.raw.end && c.raw.end as usize <= src.len() && src.byte_at(
                    c.raw.start as usize,
                ) >= 48 && src.byte_at(c.raw.start as usize) <= 57;
                let k = if (!sg || exact_w(w) && spelled) && v < 0 {
                    u64_val(v as u64)
                } else {
                    wide(v)
                };
                return self.tm.int(k, w, sg);
            }
        }
        if c.kind == ir::CK_STR && w == W_OTHER && c.raw.end >= c.raw.start && c.raw.end - c.raw.start <= 256 {
            let sm = if c.item.node != NODE_NONE {
                c.item.module
            } else {
                cb.module
            };
            let src = self.pkg().source_of(sm as usize);
            if c.raw.end as usize <= src.len() {
                let mut tmp = String::new();
                let mut bytes = String::new();
                tok::str_const_bytes(src.slice(c.raw.start as usize, c.raw.end as usize), c.val, &mut tmp, &mut bytes);
                if bytes.len() <= 64 {
                    let mut seq = self.seq_make1(SQ_EMPTY, NONE);
                    let bs = bytes.as_str();
                    let mut xs = self.take_u32();
                    for j in 0..bs.len() {
                        xs.clear_copy();
                        xs.push(seq);
                        xs.push(self.tm.int(wide(bs.byte_at(j)), 8, false));
                        seq = self.seq_make(SQ_PUSH, &xs);
                    }
                    self.put_u32(xs);
                    let v = self.sq1(SQ_STRV, seq, W_OTHER, false);
                    self.vdef.insert(v, seq);
                    return v;
                }
            }
        }
        if c.kind == ir::CK_BYTES && w == W_OTHER {
            let off = (c.val >> 32) as usize;
            let n = (c.val & 0xFFFFFFFF) as usize;
            if n <= 64 && off + n <= cb.bytes.len() {
                let mut seq = self.seq_make1(SQ_EMPTY, NONE);
                let mut xs = self.take_u32();
                for j in 0..n {
                    xs.clear_copy();
                    xs.push(seq);
                    xs.push(self.tm.int(wide(cb.bytes[off + j]), 8, false));
                    seq = self.seq_make(SQ_PUSH, &xs);
                }
                self.put_u32(xs);
                let v = self.sq1(SQ_STRV, seq, W_OTHER, false);
                self.vdef.insert(v, seq);
                return v;
            }
        }
        if c.kind == ir::CK_WIDE && w > 64 && !exact_w(w) {
            let sm = if c.item.node != NODE_NONE {
                c.item.module
            } else {
                cb.module
            };
            let lits = &self.ast_of(sm).wide_lits;
            if c.val >= 0 && c.val as usize < lits.len() {
                let wl = *lits.at(c.val as usize);
                let mut kb = BigInt::zero();
                for j in 0..(w as usize + 63) / 64 {
                    kb.set_limb(j, wl.limbs[j]);
                }
                let k = Num::from_big(wrap_w::<NUM_BITS>(kb, w, sg));
                return self.tm.int(k, w, sg);
            }
        }
        if c.kind == ir::CK_WIDE && exact_w(w) {
            let sm = if c.item.node != NODE_NONE {
                c.item.module
            } else {
                cb.module
            };
            let lits = &self.ast_of(sm).wide_lits;
            if c.val >= 0 && c.val as usize < lits.len() {
                let wl = *lits.at(c.val as usize);
                let n = NUM_LIMBS;
                let fill = if wl.limbs[n - 1] >> 63 != 0 {
                    ~0u64
                } else {
                    0u64
                };
                let mut fits = true;
                for j in n..16 {
                    fits = fits && wl.limbs[j] == fill;
                }
                if fits {
                    let mut kb = BigInt::zero();
                    for j in 0..n {
                        kb.set_limb(j, wl.limbs[j]);
                    }
                    return self.tm.int(Num::from_big(kb), w, sg);
                }
                self.sv.note_overflow();
            }
        }
        return self.tm.var(w, sg);
    }

    pub(module) fn write_place(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pl: u32,
        v: u32,
        all: bool,
    ) {
        self.mi_next.set = false;
        self.mi_ghost = false;
        let sv = self.st_save(state, all);
        if self.write_at(cb, cm, state, pl, v, all) {
            self.def_wrote = self.def_wrote || all && self.def_walk;
            let ep0 = state[state.len() - 1];
            self.mem_event(cb, cm, state);
            self.spare_frame = false;
            self.st_carry(cm, state, &sv);
            if self.mi_next.set {
                self.mi_forward(state, ep0);
            }
        } else {
            self.st_carry(cm, state, &sv);
        }
    }

    pub(module) fn st_save(self: &mut Self, state: &Vector<u32>, all: bool) Vector<u32> {
        let mut sv = Vector::<u32>::new();
        if all {
            return sv;
        }
        for q in 0..self.st_list.len() / 2 {
            sv.push(self.deref(state, self.st_list[2 * q], self.m, self.st_list[2 * q + 1]));
        }
        return sv;
    }

    pub(module) fn st_carry(self: &mut Self, cm: ModuleId, state: &Vector<u32>, sv: &Vector<u32>) {
        let ep = state[state.len() - 1];
        for q in 0..sv.len() {
            let now = self.load_of(self.st_list[2 * q], ep, cm, self.st_list[2 * q + 1]);
            if now != sv[q] {
                self.fwd_put(now, sv[q], cm, self.st_list[2 * q + 1]);
            }
        }
    }

    pub(module) fn held_atom(self: &mut Self, k: u64, p: u32, n: u32, a: u32) u32 {
        let v = self.ov;
        let vt = self.tm.int(wide(v), 32, false);
        let mut xs = Vector::<u32>::with_capacity(4);
        xs.push(p);
        xs.push(n);
        xs.push(a);
        xs.push(vt);
        if k == self.own_alloc {
            return self.tm.boolean(true);
        }
        let h = self.tm.call(skey_mix(HELD_KEY, k), &xs, W_BOOL, false);
        if !self.held_p.contains_key(&h) {
            self.held_p.insert(h, p as u64 << 32 | v as u64);
            self.held_k.insert(h, k);
            let mut l = switch self.held_by_ptr.get(&p) {
                Some(x) => x.clone(),
                None => Vector::<u32>::new(),
            };
            l.push(h);
            self.held_by_ptr.insert(p, l);
            self.held_all.push(h);
            if self.cur_q != 0 {
                self.atom_q.insert(h, self.cur_q);
            }
            if self.cur_ci != NONE {
                self.atom_ci.insert(h, self.cur_ci);
                self.ci_cl.insert(self.cur_ci, true);
            }
        }
        if self.cur_ci != NONE {
            self.atom_in.insert(h as u64 << 32 | self.cur_ci as u64, true);
        }
        if v == self.ov_col && self.ov_kind[v as usize] == OV_ADD && self.ov_psn[v as usize] == NONE {
            self.ov_seen.push(p);
            self.gift.insert(h, true);
        }
        self.held_def(h, k, p, n, a, v);
        return h;
    }

    fn fn_item(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, c: &ir::Constant) u32 {
        let d = c.item;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return NONE;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || a.ext(d.node).function.is_ghost() {
            return NONE;
        }
        let ct = a.container_of(d.node);
        let eg = if ct != NODE_NONE && a.at_const(ct).kind == NodeKind::NODE_EXTEND {
            a.ext(ct).extend_def.generics
        } else {
            NodeList { start: 0, len: 0 }
        };
        let fg = a.ext(d.node).function.generics;
        let (start, len) = ((c.val & 0xFFFFFFFF) as u32, (c.val >> 32) as u32);
        if len != eg.len + fg.len {
            return NONE;
        }
        let mut binds = Vector::<u64>::new();
        let mut key = skey_mix(21, d.module as u64 << 32 | d.node as u64);
        for j in 0..len {
            let t0 = cb.targ_pool[(start + j) as usize];
            let (m2, t2) = self.resolve(cm, t0);
            if self.subst.len() != 0 && !self.bound_generic(cm, t0) && self.mentions_generic(m2, t2, 0) {
                return NONE;
            }
            let pn = if j < eg.len {
                a.list(eg)[j as usize]
            } else {
                a.list(fg)[(j - eg.len) as usize]
            };
            binds.push(d.module as u64 << 32 | pn as u64);
            binds.push(m2 as u64 << 32 | t2 as u64);
            key = skey_mix(key, self.type_key(m2, t2, 0));
        }
        let none = Vector::<u32>::new();
        let r = self.tm.call(key, &none, W_OTHER, false);
        if !self.fn_items.contains_key(&r) {
            self.fn_items.insert(r, self.fn_defs.len() as u32);
            self.fn_defs.push(d);
            self.fn_binds.push(binds);
        }
        return r;
    }

    // Symbolically writes value `v` (or havocs when `v == NONE`) to Core IR place `pl` in `state`:
    // splits at the first `PJ_DEREF` (routing through memory/mutable-ref writes), handles union-field
    // invalidation, `PI_MEM` pointer indexing, and functional `T_UPD` aggregate field updates.
    // Returns true if the write updated heap memory (advancing the memory epoch).
    fn write_at(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, pl: u32, v: u32, all: bool) bool {
        // Phase 1: check untracked/static writes and locate the first `PJ_DEREF` projection.
        let p = cb.place(pl);
        if !all && !self.tracked[p.base as usize] {
            return self.static_write(cb, cm, state, &p, v);
        }
        let mut dr = p.proj_len;
        for j in 0..p.proj_len {
            if dr == p.proj_len && cb.proj(p.proj_start + j).kind == ir::PJ_DEREF {
                dr = j;
            }
        }
        let mut base = p.base;
        let mut from: u32 = 0;
        let own = if all && dr < p.proj_len {
            let r0 = self.read_prefix(cb, cm, state, &p, dr, all);
            pick(self.tm.at(r0).op == T_MREF && self.tm.at(r0).b == 1, self.tm.at(r0).a, NONE)
        } else {
            NONE
        };
        if all && dr == 0 && p.proj_len != 0 && self.byval.contains(&p.base) {
            from = 1;
        } else if own != NONE {
            base = own;
            from = dr + 1;
        } else if dr < p.proj_len {
            let r = self.read_prefix(cb, cm, state, &p, dr, all);
            let x = self.tm.at(r);
            let sk = self.sq_of(r);
            if !all && (sk == SQ_EREF || sk == SQ_SEREF) {
                self.leak(v);
                self.elem_write(cb, cm, state, &p, dr, r, v);
                return false;
            }
            if !all && x.op == T_PREF && !self.has_deref(cb, &p, dr + 1) && !self.mem_from(cb, &p, dr + 1) {
                let old = self.ref_get(state, r);
                let y = if v == NONE {
                    self.fresh_in(cm, p.ty, self.pref_union(r) || self.union_below(cb, &p, dr + 1))
                } else {
                    v
                };
                let nv = if old == NONE {
                    NONE
                } else {
                    self.update(cb, cm, state, &p, dr + 1, old, y, all)
                };
                if nv == NONE {
                    self.forget(cb, cm, state, self.ref_target(r));
                } else {
                    self.ref_set(cb, state, r, nv);
                }
                return false;
            }
            if !all && self.try_raw_ptr_write(cb, cm, state, &p, dr, r, v) {
                return false;
            }
            let mut chased = false;
            let mut wd = dr;
            let mut wr = r;
            if !all && self.has_deref(cb, &p, dr + 1) {
                let mut dl = dr;
                for j in dr + 1..p.proj_len {
                    if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF {
                        dl = j;
                    }
                }
                let rl = self.read_prefix(cb, cm, state, &p, dl, all);
                if rl != NONE && x.op == T_MREF && self.tm.at(rl).op == T_MREF {
                    base = self.tm.at(rl).a;
                    from = dl + 1;
                    chased = true;
                } else {
                    wd = dl;
                    wr = rl;
                }
            }
            if !chased && (all || x.op != T_MREF || self.has_deref(cb, &p, dr + 1)) {
                if !all {
                    if wd > dr && self.try_raw_ptr_write(cb, cm, state, &p, wd, wr, v) {
                        return false;
                    }
                    self.leak(v);
                    if wr != NONE {
                        let wx = self.tm.at(wr);
                        let pty = cb.proj(p.proj_start + wd).ty;
                        let rty = self.proj_base_ty(cb, &p, wd);
                        if self.raw_ptr_ty(cm, rty) && wx.op != T_MREF && wx.op != T_PREF && wx.op != T_REF && !self.has_deref(
                            cb,
                            &p,
                            wd + 1,
                        ) && !self.mem_from(cb, &p, wd + 1) {
                            let whole = wd + 1 == p.proj_len;
                            let old = self.raw_write_open(cb, state, wr, cm, pty, whole);
                            let nv = if whole {
                                v
                            } else {
                                self.update(
                                    cb,
                                    cm,
                                    state,
                                    &p,
                                    wd + 1,
                                    old,
                                    pick(v == NONE, self.fresh(cm, p.ty), v),
                                    all,
                                )
                            };
                            self.next_write(state, wr, nv, cm, pty);
                            self.mi_ghost = self.ghost_field_place(cb, &p);
                        }
                    }
                    self.spare_frame = self.vname.contains_key(&r);
                }
                return true;
            }
            if !chased {
                base = x.a;
                from = dr + 1;
            }
        }
        // Phase 2: route trailing `PI_MEM` pointer-index writes through heap memory (`mem_write`).
        for j in from..p.proj_len {
            if self.ptr_index(cb, cm, &p, j) == PI_MEM {
                if !all && j + 1 == p.proj_len {
                    let pv = self.read_prefix(cb, cm, state, &p, j, all);
                    let pj = cb.proj(p.proj_start + j);
                    let bty = self.proj_base_ty(cb, &p, j);
                    let i = self.proj_key(cb, cm, state, &pj, bty, all);
                    if self.ptr_write(cb, cm, state, pv, i, v, p.ty) {
                        return false;
                    }
                    if self.slice_ptr_write(cb, cm, state, pv, i, v, p.ty) {
                        return false;
                    }
                    let addr = self.elem_addr(pv, i);
                    let _ = self.raw_write_open(cb, state, addr, cm, p.ty, true);
                    self.next_write(state, addr, v, cm, p.ty);
                }
                if !all {
                    self.leak(v);
                }
                return true;
            }
        }
        if !all && self.is_mem[base as usize] {
            let mut keys = self.take_u32();
            for j in from..p.proj_len {
                let pj = cb.proj(p.proj_start + j);
                if pj.kind != ir::PJ_FIELD || pj.data == ir::PJ_UNION_FIELD {
                    break;
                }
                keys.push(self.proj_key(cb, cm, state, &pj, self.proj_base_ty(cb, &p, j), all));
            }
            let reached = self.reached_path(base, &keys);
            self.put_u32(keys);
            if reached {
                let n = state.len() - 1;
                let ep0 = state[n];
                state.set(n, self.tm.var(W_OTHER, false));
                if base as usize < cb.locals_len() {
                    let lt = cb.local(base).ty;
                    let q = self.tm.make0(T_MREF, base, 0, W_OTHER, false);
                    self.wr_ep.insert(state[n], self.wr_prev.len() as u32);
                    self.wr_prev.push(ep0);
                    self.wr_ptr.push(q);
                    self.wr_size.push(self.size_term(cm, lt));
                    self.wr_ghost.push(false);
                    self.wr_ov.push(self.ov);
                    self.wr_tk.push(self.layout_key(cm, lt, 0));
                    self.wr_loc.push(true);
                }
                self.keep_param_views(cb, cm, state, ep0, 0);
            }
        }
        // Phase 3: apply whole-local replacement or functional `T_UPD` projection chain update on `state[base]`.
        if from == p.proj_len {
            if v != NONE {
                state.set(base as usize, v);
            } else {
                self.forget(cb, cm, state, base);
            }
            return false;
        }
        let old = self.local_val(cb, cm, state, base);
        let x = if v == NONE {
            self.fresh_in(cm, p.ty, self.union_below(cb, &p, from))
        } else {
            v
        };
        let nv = self.update(cb, cm, state, &p, from, old, x, all);
        if nv == NONE {
            self.forget(cb, cm, state, base);
        } else {
            state.set(base as usize, nv);
        }
        return false;
    }

    fn elem_write(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        dr: u32,
        r: u32,
        v: u32,
    ) {
        let rt = self.tm.at(r);
        let a0 = self.tm.args[rt.a as usize];
        let i = self.tm.args[(rt.a + 1) as usize];
        let ety = cb.proj(p.proj_start + dr).ty;
        let (w, sg) = self.ty_of(cm, ety);
        let x = if v == NONE || dr + 1 != p.proj_len {
            self.tm.var(w, sg)
        } else {
            v
        };
        let mut xs = Vector::<u32>::new();
        if self.sq_of(r) == SQ_EREF {
            let cv = self.ref_get(state, a0);
            if cv == NONE {
                self.mem_event(cb, cm, state);
                return;
            }
            xs.push(self.view_v(cv));
            xs.push(i);
            xs.push(x);
            let nview = self.seq_make(SQ_UPD, &xs);
            let (tm0, ty) = self.ref_ty(cb, a0);
            let nv = self.fresh(tm0, ty);
            self.vdef.insert(nv, nview);
            let n0 = self.vlen(cv, self.pw, false);
            let n1 = self.vlen(nv, self.pw, false);
            let eq_len = self.tm.cmp(T_EQ, n1, n0);
            self.anchor(nv, eq_len);
            self.ref_set(cb, state, a0, nv);
            return;
        }
        let ep0 = state[state.len() - 1];
        xs.push(self.view_s(a0, ep0));
        xs.push(i);
        xs.push(x);
        let nview = self.seq_make(SQ_UPD, &xs);
        self.mem_event(cb, cm, state);
        let mut own: u64 = 0;
        for l in cb.returns..cb.returns + cb.args {
            if state[l as usize] == a0 {
                own |= param_bit(cb, l);
            }
        }
        if own != 0 {
            self.keep_param_views(cb, cm, state, ep0, own);
        }
        let ep1 = state[state.len() - 1];
        self.sdef.insert(a0 as u64 << 32 | ep1 as u64, nview);
        if self.wpc != null && self.ep_ubs.contains_key(&ep0) && self.tm.is_int(x) {
            let wx = self.widened(x, W_INT, true);
            if wx != NONE {
                let meta_w = w as u32 << 1 | pick(sg, 1u32, 0u32);
                let entries = self.ep_ubs.get(&ep0).unwrap().clone();
                for ei in 0..entries.len() {
                    let sv = (entries[ei] >> 32) as u32;
                    let ub = (entries[ei] & 0xFFFFFFFFu64) as u32;
                    let mk = ep0 as u64 << 32 | sv as u64;
                    if let Some(m0) = self.ep_ub_meta.get(&mk) {
                        if *m0 == meta_w && self.holds_within(self.wpc_ref(), self.tm.cmp(T_LE, wx, ub), SPLIT_STEPS) {
                            self.set_view_ub(sv, ep1, w, sg, ub);
                        }
                    }
                }
            }
        }
    }

    fn slice_ptr_write(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pv: u32,
        i: u32,
        v: u32,
        ty: TypeId,
    ) bool {
        if self.wpc == null || !self.tm.is_int(i) || !self.ptr_slice.contains_key(&pv) {
            return false;
        }
        let e = *self.ptr_slice.get(&pv).unwrap();
        if (e & 0xFF) as u8 != RK_SLICE_MUT {
            return false;
        }
        let sx = (e >> 8 & 0xFFFFFFFFu64) as u32;
        let n = self.slice_field(sx, true);
        let ki = self.sq_strip(self.index_key(i));
        let hi = self.tm.cmp(T_LT, ki, n);
        if !self.holds_within(self.wpc_ref(), hi, FACT_STEPS) {
            return false;
        }
        let x = pick(v == NONE, self.fresh(cm, ty), v);
        self.leak(x);
        let ep0 = state[state.len() - 1];
        let sqi = self.sq_index(i);
        let vs = self.view_s(sx, ep0);
        let nview = self.seq_make3(SQ_UPD, vs, sqi, x);
        self.mem_event(cb, cm, state);
        let mut own: u64 = 0;
        for l in cb.returns..cb.returns + cb.args {
            if state[l as usize] == sx {
                own |= param_bit(cb, l);
            }
        }
        if own != 0 {
            self.keep_param_views(cb, cm, state, ep0, own);
        }
        let ep1 = state[state.len() - 1];
        self.sdef.insert(sx as u64 << 32 | ep1 as u64, nview);
        return true;
    }

    pub(module) fn owned_field(self: &Self, m: ModuleId, bty: TypeId, pj: &ir::Projection) bool {
        if pj.kind != ir::PJ_FIELD || pj.data == ir::PJ_UNION_FIELD || pj.sub == NODE_NONE || bty == TYPE_NONE {
            return false;
        }
        let y = *self.ast_of(m).type_at(bty);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(m, bty);
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).attr_of(
            pj.sub,
            AttrKind::ATTR_OWNED,
        ) != null;
    }

    pub(module) fn const_arr_elem(self: &mut Self, dn: u64, idx: Num, w: u16, sg: bool) u32 {
        if idx.is_negative() {
            return NONE;
        }
        let iv = idx.to_i64();
        if iv < 0 {
            return NONE;
        }
        let dm = (dn >> 32) as ModuleId;
        let dnode = (dn & 0xFFFFFFFFu64) as NodeId;
        if !self.pkg().modules.at(dm as usize).has_ast {
            return NONE;
        }
        let a = self.ast_of(dm);
        let cn = a.at_const(dnode);
        if cn.kind != NodeKind::NODE_CONST {
            return NONE;
        }
        let val = cn.as_data.const_def.value;
        if val == NODE_NONE || a.at_const(val).kind != NodeKind::NODE_ARRAY_LITERAL {
            return NONE;
        }
        let al = a.at_const(val).as_array_literal();
        let en = if al.repeat {
            if al.elements.len == 0 {
                return NONE;
            }
            a.list(al.elements)[0]
        } else {
            if iv as u64 >= al.elements.len as u64 {
                return NONE;
            }
            a.list(al.elements)[iv as usize]
        };
        if en == NODE_NONE || a.at_const(en).kind != NodeKind::NODE_LITERAL {
            return NONE;
        }
        let txt = self.text(dm, a.at_const(en).span);
        if txt.len() == 0 {
            return NONE;
        }
        let mut acc: u64 = 0;
        let mut base: u64 = 10;
        let mut pos: usize = 0;
        if txt.len() >= 2 && txt.byte_at(0) == b'0' && (txt.byte_at(1) == b'x' || txt.byte_at(1) == b'X') {
            base = 16;
            pos = 2;
        }
        let mut any = false;
        while pos < txt.len() {
            let ch = txt.byte_at(pos);
            pos += 1;
            if ch == b'_' {
                continue;
            }
            if ch == b'u' || ch == b'i' {
                break;
            }
            let d: u64 = if ch >= b'0' && ch <= b'9' {
                ch - b'0'
            } else if base == 16 && ch >= b'a' && ch <= b'f' {
                ch - b'a' + 10
            } else if base == 16 && ch >= b'A' && ch <= b'F' {
                ch - b'A' + 10
            } else {
                return NONE;
            };
            acc = acc * base + d;
            any = true;
        }
        if !any {
            return NONE;
        }
        return self.tm.int(u64_val(acc), w, sg);
    }

    pub(module) fn const_arr_len(self: &Self, dn: u64) u32 {
        let dm = (dn >> 32) as ModuleId;
        let dnode = (dn & 0xFFFFFFFFu64) as NodeId;
        if !self.pkg().modules.at(dm as usize).has_ast {
            return 0;
        }
        let a = self.ast_of(dm);
        let cn = a.at_const(dnode);
        if cn.kind != NodeKind::NODE_CONST {
            return 0;
        }
        let val = cn.as_data.const_def.value;
        if val == NODE_NONE || a.at_const(val).kind != NodeKind::NODE_ARRAY_LITERAL {
            return 0;
        }
        let al = a.at_const(val).as_array_literal();
        if al.repeat {
            return 0;
        }
        return al.elements.len;
    }

    pub(module) fn shared_elem_addr(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        all: bool,
    ) u32 {
        if all {
            return NONE;
        }
        if self.const_local(cb, p.base) && p.proj_len == 1 {
            let last = cb.proj(p.proj_start);
            let aty = cb.local(p.base).ty;
            let (am, at) = self.resolve(cm, aty);
            if (last.kind == ir::PJ_INDEX_CONST || last.kind == ir::PJ_INDEX_OP) && self.ast_of(am).type_at(at).kind == TypeKind::TYPE_ARRAY {
                let av = self.local_val(cb, cm, state, p.base);
                let k = self.proj_key(cb, cm, state, &last, aty, all);
                let r = self.tm.var(W_OTHER, false);
                self.vptr_v.insert(r, av);
                self.vptr_k.insert(r, k);
                self.vptr_t.insert(r, am as u64 << 32 | at as u64);
                return r;
            }
            return NONE;
        }
        if p.proj_len < 2 || cb.proj(p.proj_start).kind != ir::PJ_DEREF || self.has_deref(cb, p, 1) || cb.local(p.base).storage != ir::LS_ARG {
            return NONE;
        }
        let ly = *self.ast_of(cm).type_at(cb.local(p.base).ty);
        if ly.kind != TypeKind::TYPE_REFERENCE || ly.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
            return NONE;
        }
        let last = cb.proj(p.proj_start + p.proj_len - 1);
        let aty = self.proj_base_ty(cb, p, p.proj_len - 1);
        let (am, at) = self.resolve(cm, aty);
        if last.kind != ir::PJ_INDEX_CONST && last.kind != ir::PJ_INDEX_OP || self.ast_of(am).type_at(at).kind != TypeKind::TYPE_ARRAY || !self.cell_free_of(
            am,
            at,
            NODE_NONE,
        ) {
            return NONE;
        }
        for j in 1..p.proj_len - 1 {
            let (dm, dn) = self.decl_of(cm, self.proj_base_ty(cb, p, j));
            if dn != NODE_NONE && dm == self.wcore.mid && dn == self.wcore.node {
                return NONE;
            }
        }
        let av = self.read_prefix(cb, cm, state, p, p.proj_len - 1, all);
        if av == NONE {
            return NONE;
        }
        let k = self.proj_key(cb, cm, state, &last, aty, all);
        let r = self.tm.var(W_OTHER, false);
        self.vptr_v.insert(r, av);
        self.vptr_k.insert(r, k);
        self.vptr_t.insert(r, am as u64 << 32 | at as u64);
        return r;
    }

    pub(module) const fn proj_base_ty(self: &Self, cb: &ir::CoreBody, p: &ir::Place, j: u32) TypeId {
        return if j == 0 {
            cb.local(p.base).ty
        } else {
            cb.proj(p.proj_start + j - 1).ty
        };
    }

    pub(module) fn mem_from(self: &Self, cb: &ir::CoreBody, p: &ir::Place, from: u32) bool {
        for j in from..p.proj_len {
            if self.ptr_index(cb, cb.module, p, j) == PI_MEM {
                return true;
            }
        }
        return false;
    }

    pub(module) fn unfresh(self: &mut Self, r: u32) {
        for q in 0..self.mi_fresh.len() {
            if self.mi_fresh[q] == r {
                let _ = self.mi_fresh.swap_remove(q);
                return;
            }
        }
    }

    pub(module) fn elem_addr(self: &mut Self, p: u32, i: u32) u32 {
        let x = self.tm.at(i);
        if x.op == T_INT && x.k_ix == 0 {
            return p;
        }
        let mut xs = Vector::<u32>::with_capacity(2);
        xs.push(p);
        xs.push(i);
        return self.tm.call(skey_mix(7, 0), &xs, W_OTHER, false);
    }

    pub(module) fn ptr_index(self: &Self, cb: &ir::CoreBody, cm: ModuleId, p: &ir::Place, j: u32) u8 {
        if j >= p.proj_len {
            return PI_NONE;
        }
        let pj = cb.proj(p.proj_start + j);
        if pj.kind != ir::PJ_INDEX_OP && pj.kind != ir::PJ_INDEX_CONST {
            return PI_NONE;
        }
        let bty = self.proj_base_ty(cb, p, j);
        if bty == TYPE_NONE || self.ast_of(cm).type_at(bty).kind != TypeKind::TYPE_POINTER {
            return PI_NONE;
        }
        if j > 0 {
            let pj = cb.proj(p.proj_start + j - 1);
            if self.owned_field(cm, self.proj_base_ty(cb, p, j - 1), &pj) {
                return PI_OWNED;
            }
        }
        return PI_MEM;
    }

    pub(module) fn own_key(self: &mut Self, cm: ModuleId, bty: TypeId, pj: &ir::Projection) u32 {
        let ix = self.field_index(cm, bty, pj.sub);
        return self.tm.int(wide(pick(ix >= 0, ix, pj.sub)) + Num::one().shl(OWN_KEY_SHIFT), 64, false);
    }

    pub(module) fn own_after(self: &mut Self, m: ModuleId, et: TypeId, v: u32) u32 {
        if v == self.null_ptr() {
            return self.seq_make0(SQ_EMPTY);
        }
        let pb = self.pend_get(v);
        if pb != NONE {
            return pb;
        }
        let s = self.tm.var(W_OTHER, false);
        let ix = switch self.alloc_of.get(&v) {
            Some(i) => (*i) as usize,
            None => {
                return self.zst_block(m, et, s);
            },
        };
        let (kind, size, old, dir, prod) = (
            self.alloc_rec[ix],
            self.alloc_rec[ix + 1],
            self.alloc_rec[ix + 2],
            self.alloc_rec[ix + 3],
            self.alloc_rec[ix + 4]
        );
        if size == NONE || et == TYPE_NONE {
            return s;
        }
        let sz = self.widened(size, W_INT, true);
        if sz == NONE {
            return s;
        }
        let k = self.widened(self.size_term(m, et), W_INT, true);
        let blk = if kind == AK_REALLOC && old != NONE && dir == 1 {
            self.seq_make2(SQ_CAT, old, s)
        } else if kind == AK_REALLOC && old != NONE && dir == 2 {
            let z = self.tm.int(Num::zero(), W_INT, true);
            let n0 = self.tm.var(W_NAT, false);
            let nb = self.tm.arith(T_MUL, n0, k, W_INT, true);
            let f0 = self.tm.cmp(T_EQ, nb, sz);
            self.anchor(n0, f0);
            self.seq_make3(SQ_SUB, old, z, n0)
        } else {
            s
        };
        let n = self.seq_len(blk);
        let st = self.tm.at(size);
        let et_size = self.size_term(m, et);
        let f = if size == et_size {
            let one = self.tm.int(Num::one(), W_INT, true);
            self.tm.cmp(T_EQ, n, one)
        } else if st.op == T_MUL && (st.b == et_size || st.a == et_size) {
            let x = self.widened(pick(st.b == et_size, st.a, st.b), W_INT, true);
            if x == NONE {
                self.tm.boolean(true)
            } else {
                self.tm.cmp(T_EQ, n, x)
            }
        } else if self.product_count(prod, k) != NONE {
            self.tm.cmp(T_EQ, n, self.product_count(prod, k))
        } else {
            let bytes = self.tm.arith(T_MUL, n, k, W_INT, true);
            self.tm.cmp(T_EQ, bytes, sz)
        };
        self.anchor(blk, f);
        if blk != s {
            self.anchor(s, f);
        }
        return blk;
    }

    pub(module) fn size_product(self: &mut Self, pc: &Vector<u32>, size: u32) u32 {
        if size == NONE {
            return NONE;
        }
        let sz = self.widened(size, W_INT, true);
        if sz == NONE {
            return NONE;
        }
        let mut parts = Vector::<u32>::new();
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            for q in 0..parts.len() {
                let e = self.tm.at(parts[q]);
                if e.op != T_EQ {
                    continue;
                }
                let o = if e.a == sz {
                    e.b
                } else if e.b == sz {
                    e.a
                } else {
                    NONE
                };
                if o != NONE && self.tm.at(o).op == T_MUL && self.tm.at(o).w == W_INT {
                    return o;
                }
            }
        }
        return NONE;
    }

    pub(module) const fn product_count(self: &Self, prod: u32, k: u32) u32 {
        if prod == NONE || k == NONE {
            return NONE;
        }
        let x = self.tm.at(prod);
        return if x.a == k {
            x.b
        } else if x.b == k {
            x.a
        } else {
            NONE
        };
    }

    fn zst_block(self: &mut Self, m: ModuleId, et: TypeId, s: u32) u32 {
        if et == TYPE_NONE {
            return s;
        }
        let es = self.size_term(m, et);
        let z = self.tm.int(Num::zero(), self.tm.at(es).w, false);
        let nz = self.tm.cmp(T_NE, es, z);
        let (_lo, hi) = Terms::range(self.pw, false);
        let mx = self.tm.int(hi, W_INT, true);
        let n = self.seq_len(s);
        let full = self.tm.cmp(T_EQ, n, mx);
        let f = self.tm.or(nz, full);
        self.anchor(s, f);
        return s;
    }

    pub(module) fn own_check(self: &mut Self, pc: &mut Vector<u32>, sp: tok::Span) {
        if self.facts_only || self.ghost_fn && !self.in_ghost {
            self.own_chk.clear_copy();
            return;
        }
        let mut j: usize = 0;
        while j + 2 < self.own_chk.len() {
            let i = self.sq_index(self.own_chk[j]);
            let n = self.seq_len(self.own_chk[j + 1]);
            let z = self.tm.int(Num::zero(), W_INT, true);
            let lo = self.tm.cmp(T_LE, z, i);
            let hi = self.tm.cmp(T_LT, i, n);
            let es = self.own_chk[j + 2];
            let zs = self.tm.int(Num::zero(), self.tm.at(es).w, false);
            let none = self.tm.cmp(T_EQ, es, zs);
            let inb = self.tm.and(lo, hi);
            let g = self.tm.or(inb, none);
            let arr = self.sq_of(self.own_chk[j + 1]) == SQ_VIEWA;
            self.oblige(
                pc,
                g,
                OB_BLOCK << 56 | (j / 3) as u64 << 32 | sp.start as u64,
                sp,
                format(
                    "{}",
                    pick(
                        arr,
                        "cannot prove that this index is inside the array the pointer points into",
                        "cannot prove that this index is inside the block of the '@owned' field",
                    ),
                ),
                String::from_str(
                    pick(
                        arr,
                        "the pointer is the address of an element of the array: the index must stay below its length",
                        "the elements of the block are 'std::spec::seq::block(ptr)': the index must be below its length",
                    ),
                ),
            );
            pc.push(g);
            j += 3;
        }
        self.own_chk.clear_copy();
    }

    pub(module) fn own_scan(self: &mut Self, b: &ir::CoreBody) {
        self.own_exp.clear_copy();
        self.own_exp.resize_default(b.locals_len() + self.slot_ty.len());
        let nb = b.blocks_len();
        let mut spec = Vector::<u64>::new();
        spec.resize_default((nb + 63) / 64);
        for j in 0..b.contracts.len() {
            ir::site_mark(b, b.contracts[j], &mut spec);
        }
        let mut ops = Vector::<u32>::new();
        for bi in 0..nb {
            if ir::in_blocks(&spec, bi as u32) {
                continue;
            }
            let bb = b.block(bi as u32);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if tcl::rv_place(&rv) {
                    self.own_mark(b, rv.a);
                }
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                    let rpl = b.place(rv.a);
                    if self.owned_elem(b, &rpl) {
                        self.own_expose(b, rv.a);
                    }
                }
                tcl::rv_operands(b, &rv, &mut ops);
                for k in 0..ops.len() {
                    self.own_mark_op(b, ops[k]);
                }
            }
            let t = bb.term;
            if (t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT) && t.a != ir::IR_NONE {
                self.own_mark_op(b, t.a);
            } else if t.kind == ir::TM_CALL {
                for k in 0..t.args_len {
                    self.own_mark_op(b, b.oper_arg((t.args_start + k) as usize));
                }
            }
        }
    }

    fn own_mark_op(self: &mut Self, b: &ir::CoreBody, o: u32) {
        if o != ir::IR_NONE && b.operand(o).kind != ir::OP_CONST {
            self.own_mark(b, b.operand(o).data);
        }
    }

    fn own_mark(self: &mut Self, b: &ir::CoreBody, pl: u32) {
        let p = b.place(pl);
        for j in 0..p.proj_len {
            let pj = b.proj(p.proj_start + j);
            if self.owned_field(b.module, self.proj_base_ty(b, &p, j), &pj) && self.ptr_index(b, b.module, &p, j + 1) != PI_OWNED {
                self.own_expose(b, pl);
                return;
            }
        }
    }

    const fn own_expose(self: &mut Self, b: &ir::CoreBody, pl: u32) {
        let p = b.place(pl);
        let deref0 = p.proj_len != 0 && b.proj(p.proj_start).kind == ir::PJ_DEREF;
        let sl = self.slot_of[p.base as usize];
        self.own_exp.set(pick(deref0 && sl != NONE, sl as usize, p.base as usize), true);
    }

    pub(module) fn struct_decl_of(self: &Self, m: ModuleId, ty: TypeId) (ModuleId, NodeId) {
        let y = *self.ast_of(m).type_at(ty);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return (0, NODE_NONE);
        }
        let (dm, dn) = self.decl_of(m, ty);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return (0, NODE_NONE);
        }
        return (dm, dn);
    }

    pub(module) fn own_forget(self: &mut Self, m: ModuleId, ty: TypeId, v: u32, depth: u32, cells: bool) u32 {
        if v == NONE || ty == TYPE_NONE || depth > 2 {
            return v;
        }
        if cells && self.cell_free_of(m, ty, NODE_NONE) {
            return v;
        }
        let (dm, dn) = self.struct_decl_of(m, ty);
        if dn == NODE_NONE {
            return v;
        }
        let ag = self.ast_of(dm).ext_agg(dn);
        if ag.is_tuple {
            return v;
        }
        let mut mts = self.take_u64();
        self.member_types(m, ty, &mut mts);
        let mut out = v;
        for j in 0..ag.members.len {
            let f = self.ast_of(dm).list(ag.members)[j as usize];
            if self.ast_of(dm).attr_of(f, AttrKind::ATTR_OWNED) != null {
                if cells && j as usize < mts.len() {
                    let (pm, pt) = ((mts[j as usize] >> 32) as ModuleId, (mts[j as usize] & 0xFFFFFFFFu64) as TypeId);
                    let py = *self.ast_of(pm).type_at(pt);
                    if py.kind == TypeKind::TYPE_POINTER {
                        let (em, et) = self.arg_of(m, ty, pm, py.as_data.elem);
                        if self.no_cell_in(em, et, 0, 0, NODE_NONE, true) {
                            continue;
                        }
                    }
                }
                let k = self.tm.int(wide(j) + Num::one().shl(OWN_KEY_SHIFT), 64, false);
                let old = self.sel(out, k, W_OTHER, false);
                out = self.tm.upd(out, k, self.same_len(old));
            } else if j as usize < mts.len() {
                let (fm, ft) = ((mts[j as usize] >> 32) as ModuleId, (mts[j as usize] & 0xFFFFFFFFu64) as TypeId);
                if cells && self.cell_free_of(fm, ft, NODE_NONE) {
                    continue;
                }
                if self.holds_owned(fm, ft, depth + 1) {
                    let fk = self.tm.int(wide(j), 64, false);
                    let sub = self.sel(out, fk, W_OTHER, false);
                    let ns = self.own_forget(fm, ft, sub, depth + 1, cells);
                    if ns != sub {
                        out = self.tm.upd(out, fk, ns);
                    }
                }
            }
        }
        self.put_u64(mts);
        return out;
    }

    pub(module) fn holds_owned(self: &Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 2 {
            return false;
        }
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let cache_ho = depth == 0 && self.subst.len() == 0;
        let ho_ck = m1 as u64 << 32 | t1 as u64;
        if cache_ho {
            let ps = unsafe &mut *self.ps.get();
            if let Some(v) = ps.holds_owned_cache.get(&ho_ck) {
                return *v != 0;
            }
        }
        let (dm, dn, inst) = if y.kind == TypeKind::TYPE_STRUCT {
            (y.module, y.as_data.decl, TyInstance { module: 0, decl: NODE_NONE, n: 0, args: [TYPE_NONE; 8], lts: 0 })
        } else {
            let it = *self.ast_of(m1).instance(y.as_data.inst);
            (it.module, it.decl, it)
        };
        let da = self.ast_of(dm);
        let mut res = false;
        if da.at_const(dn).kind == NodeKind::NODE_STRUCT {
            let ag = da.ext_agg(dn);
            for j in 0..ag.members.len {
                let f = da.list(ag.members)[j as usize];
                if da.attr_of(f, AttrKind::ATTR_OWNED) != null {
                    res = true;
                    break;
                }
                let mt = da.member_ty(f);
                let my = da.type_at(mt);
                let (fm, ft) = if my.kind != TypeKind::TYPE_GENERIC {
                    (dm, mt)
                } else {
                    let mut at = TYPE_NONE;
                    for i in 0..ag.generics.len {
                        if da.list(ag.generics)[i as usize] == my.as_data.decl && i as u8 < inst.n {
                            at = inst.args[i as usize];
                        }
                    }
                    (m1, at)
                };
                if self.holds_owned(fm, ft, depth + 1) {
                    res = true;
                    break;
                }
            }
        }
        if cache_ho {
            (unsafe &mut *self.ps.get()).holds_owned_cache.insert(ho_ck, res as u32);
        }
        return res;
    }

    pub(module) fn same_len(self: &mut Self, old: u32) u32 {
        let s = self.tm.var(W_OTHER, false);
        let n0 = self.seq_len(old);
        let n1 = self.seq_len(s);
        let f = self.tm.cmp(T_EQ, n1, n0);
        self.anchor(s, f);
        return s;
    }

    pub(module) fn same_len_vec(self: &mut Self, old: u32) u32 {
        let s = self.tm.var(W_OTHER, false);
        let n0 = self.vlen(old, self.pw, false);
        let n1 = self.vlen(s, self.pw, false);
        let f = self.tm.cmp(T_EQ, n1, n0);
        self.anchor(s, f);
        let l0 = self.seq_len(self.view_v(old));
        let l1 = self.seq_len(self.view_v(s));
        let g = self.tm.cmp(T_EQ, l1, l0);
        self.anchor(s, g);
        return s;
    }

    pub(module) const fn fixed_ref(self: &Self, r: u32) bool {
        let x = self.tm.at(r);
        if x.op == T_MREF {
            return true;
        }
        if x.op != T_PREF {
            return false;
        }
        let e = x.a as usize;
        let a0 = self.pref_at[e];
        for q in a0..a0 + self.pref_n[e] {
            if self.tm.at(self.pref_key[q as usize]).op != T_INT {
                return false;
            }
        }
        return true;
    }

    pub(module) fn havoc_vec_len(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, pl: u32) bool {
        if self.m == self.vecl.mid {
            return self.havoc_write(b, state, pl);
        }
        let p = b.place(pl);
        for j in 0..p.proj_len {
            let pk = b.proj(p.proj_start + j).kind;
            if pk == ir::PJ_INDEX_OP || pk == ir::PJ_DOWNCAST {
                return self.havoc_write(b, state, pl);
            }
        }
        let old = self.read_place(b, b.module, state, pl, false);
        if old == NONE {
            return self.havoc_write(b, state, pl);
        }
        let nv = self.same_len_vec(old);
        self.havoc_idx = true;
        let m = self.write_at(b, b.module, state, pl, nv, false);
        self.havoc_idx = false;
        self.spare_frame = false;
        return m;
    }

    pub(module) fn havoc_write(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, pl: u32) bool {
        self.havoc_idx = true;
        let m = self.write_at(b, b.module, state, pl, NONE, false);
        self.havoc_idx = false;
        self.spare_frame = false;
        return m;
    }

    pub(module) const fn has_deref(self: &Self, cb: &ir::CoreBody, p: &ir::Place, from: u32) bool {
        for j in from..p.proj_len {
            if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF {
                return true;
            }
        }
        return false;
    }

    pub(module) fn update(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        from: u32,
        old: u32,
        v: u32,
        all: bool,
    ) u32 {
        if from == p.proj_len {
            return v;
        }
        let pj = cb.proj(p.proj_start + from);
        if pj.kind == ir::PJ_DOWNCAST || pj.kind == ir::PJ_DEREF {
            return NONE;
        }
        let bty = self.proj_base_ty(cb, p, from);
        if self.havoc_idx && self.ptr_index(cb, cm, p, from) == PI_OWNED {
            return self.same_len(old);
        }
        if self.havoc_idx && pj.kind == ir::PJ_INDEX_OP {
            return self.fresh_in(cm, bty, self.union_below(cb, p, 0));
        }
        if self.ptr_index(cb, cm, p, from) == PI_OWNED {
            let i = self.proj_key(cb, cm, state, &pj, bty, all);
            let (w, sg) = self.ty_of(cm, pj.ty);
            if !all {
                self.own_chk.push(i);
                self.own_chk.push(old);
                self.own_chk.push(self.size_term(cm, pj.ty));
            }
            let e = self.seq_at(old, i, w, sg);
            let inner = self.update(cb, cm, state, p, from + 1, e, v, all);
            if inner == NONE {
                return NONE;
            }
            let sqi = self.sq_index(i);
            return self.seq_make3(SQ_UPD, old, sqi, inner);
        }
        let own = self.ptr_index(cb, cm, p, from + 1) == PI_OWNED;
        if from + 1 == p.proj_len && self.owned_field(cm, bty, &pj) {
            let fk = self.proj_key(cb, cm, state, &pj, bty, all);
            let ok = self.own_key(cm, bty, &pj);
            let et = self.ast_of(cm).type_at(pj.ty).as_data.elem;
            let sb = self.own_src_block(cb, cm, state, v);
            let no = if sb != NONE {
                sb
            } else {
                self.own_after(cm, et, v)
            };
            let nv = self.tm.upd(old, fk, v);
            return self.tm.upd(nv, ok, no);
        }
        let key = if own {
            self.own_key(cm, bty, &pj)
        } else {
            self.proj_key(cb, cm, state, &pj, bty, all)
        };
        let (w, sg) = if own {
            (W_OTHER, false)
        } else {
            self.ty_of(cm, pj.ty)
        };
        let sub = self.sel(old, key, w, sg);
        let inner = self.update(cb, cm, state, p, from + 1, sub, v, all);
        if inner == NONE {
            return NONE;
        }
        let mut blk = false;
        for j in from + 1..p.proj_len {
            blk = blk || self.ptr_index(cb, cm, p, j) == PI_OWNED;
        }
        if pj.kind == ir::PJ_FIELD && pj.data == ir::PJ_UNION_FIELD && !blk {
            let fresh = self.tm.var(W_OTHER, false);
            let nu = self.tm.upd(fresh, key, inner);
            self.union_coherence(cm, bty, nu);
            return nu;
        }
        return self.tm.upd(old, key, inner);
    }

    pub(module) fn forget_all(self: &mut Self, cb: &ir::CoreBody, state: &mut Vector<u32>, ls: &Vector<u32>) {
        for j in 0..ls.len() {
            self.forget(cb, cb.module, state, ls[j]);
        }
    }

    pub(module) fn collect_pref(self: &mut Self, v: u32, out: &mut Vector<u32>) {
        if v != NONE && self.tm.at(v).op == T_PREF && self.ref_target(v) as usize < self.is_mem.len() && !self.pref_in_block(
            v,
        ) {
            let ar = self.pref_array(v);
            let fr = ar == NONE && self.pref_fields(v);
            if ar != NONE || fr {
                push_uniq(out, pick(fr, v, ar));
            }
        } else if v != NONE && self.sq_of(v) == SQ_EREF {
            self.collect_pref(self.tm.args[self.tm.at(v).a as usize], out);
        }
    }

    pub(module) fn forget_refs(self: &mut Self, cb: &ir::CoreBody, state: &mut Vector<u32>, rs: &Vector<u32>) {
        for j in 0..rs.len() {
            let r = rs[j];
            if !self.esc.contains(&self.ref_target(r)) {
                let (am, aty) = self.ref_ty(cb, r);
                let f = self.fresh_in(am, aty, self.pref_union(r));
                self.ref_set(cb, state, r, f);
            }
        }
    }

    pub(module) fn shared_target(
        self: &Self,
        b: &ir::CoreBody,
        state: &Vector<u32>,
        t: &ir::Terminator,
        j: u32,
        v: u32,
        shg: &mut Vector<u32>,
    ) {
        if v == NONE || self.tm.at(v).op != T_MREF || self.ref_target(v) as usize < b.locals_len() || !self.shared_param(
            t,
            j,
        ) {
            return;
        }
        let l = self.ref_target(v);
        if state[l as usize] != NONE {
            shg.push(l);
            shg.push(state[l as usize]);
        }
    }

    // Restore ghost fields of targets borrowed via `&`: interior mutability cannot write ghost
    // fields, which are writable only in ghost code through `&mut`.
    pub(module) fn ghosts_back(self: &mut Self, cb: &ir::CoreBody, state: &mut Vector<u32>, shg: &Vector<u32>) {
        let mut q: usize = 0;
        while q < shg.len() {
            let l = shg[q];
            let ty = self.slot_ty[l as usize - cb.locals_len()];
            let nv = self.keep_ghosts(cb.module, ty, shg[q + 1], state[l as usize]);
            state.set(l as usize, nv);
            q += 2;
        }
    }

    fn keep_ghosts(self: &mut Self, cm: ModuleId, ty: TypeId, old: u32, nv: u32) u32 {
        let (rm, rt) = self.resolve(cm, ty);
        let y = *self.ast_of(rm).type_at(rt);
        let (dm, dn) = self.decl_of(rm, rt);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE || dn == NODE_NONE || !self.pkg().modules.at(
            dm as usize,
        ).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return nv;
        }
        let gs = self.ast_of(dm).ghosts_of(dn);
        let mut v = nv;
        for q in 0..gs.len {
            let gf = self.ast_of(dm).list(gs)[q as usize];
            let (am, mty) = self.field_ty_in(dm, dn, rm, y, gf);
            if mty == TYPE_NONE {
                continue;
            }
            let key = self.tm.int(wide(gf) + Num::one().shl(GHOST_KEY_SHIFT), 64, false);
            let (ew, esg) = self.ty_of(am, mty);
            v = self.tm.upd(v, key, self.tm.sel(old, key, ew, esg));
        }
        return v;
    }

    pub(module) fn forget(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, l: u32) {
        let ty = if l as usize >= cb.locals_len() {
            self.slot_ty[l as usize - cb.locals_len()]
        } else {
            cb.local(l).ty
        };
        let v = self.fresh(cm, ty);
        state.set(l as usize, v);
    }

    const fn pref_in_block(self: &Self, v: u32) bool {
        let x = self.tm.at(v);
        if x.op != T_PREF {
            return false;
        }
        let e = x.a as usize;
        let (a0, n) = (self.pref_at[e], self.pref_n[e]);
        let ob = Num::one().shl(OWN_KEY_SHIFT);
        for q in a0..a0 + n {
            let k = self.tm.at(self.pref_key[q as usize]);
            if k.op == T_INT && !(self.tm.num(&k) < ob) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn pref_array(self: &mut Self, v: u32) u32 {
        let x = self.tm.at(v);
        if x.op != T_PREF {
            return NONE;
        }
        let e = x.a as usize;
        let n = self.pref_n[e];
        if n < 2 {
            return NONE;
        }
        let (am, aty) = self.pref_cty(e, n - 1);
        let (m1, t1) = self.resolve(am, aty);
        if self.ast_of(m1).type_at(t1).kind != TypeKind::TYPE_ARRAY {
            return NONE;
        }
        let start = self.pref_key.len() as u32;
        let a0 = self.pref_at[e];
        for q in a0..a0 + n - 1 {
            self.pref_key.push(self.pref_key[q as usize]);
            self.pref_ty.push(self.pref_ty[q as usize]);
            self.pref_km.push(self.pref_km[q as usize]);
        }
        return self.pref_new(start, self.pref_tg[e], self.pref_tgty[e], self.pref_m[e]);
    }

    pub(module) fn borrow_reach(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
    ) {
        let pr = self.place_ref(cb, cm, state, p);
        if pr != NONE {
            self.leak(pr);
            return;
        }
        let mut j = p.proj_len;
        while j > 0 {
            j -= 1;
            if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF || self.ptr_index(cb, cm, p, j) == PI_MEM {
                let r = self.read_prefix(cb, cm, state, p, j, false);
                self.leak(r);
                return;
            }
        }
        self.escape(p.base);
    }

    pub(module) fn raw_reach(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, p: &ir::Place) bool {
        let mut j = p.proj_len;
        while j > 0 {
            j -= 1;
            let k = cb.proj(p.proj_start + j).kind;
            if k == ir::PJ_DEREF && self.raw_ptr_ty(cm, self.proj_base_ty(cb, p, j)) || self.ptr_index(cb, cm, p, j) == PI_MEM {
                let r = self.read_prefix(cb, cm, state, p, j, false);
                self.leak(r);
                return true;
            }
            if k == ir::PJ_DEREF {
                return false;
            }
        }
        return false;
    }

    pub(module) fn leak(self: &mut Self, v: u32) {
        if v != NONE && (self.tm.at(v).op == T_MREF || self.tm.at(v).op == T_PREF) && self.ref_target(v) as usize < self.is_mem.len() && !self.pref_in_block(
            v,
        ) {
            let ar = self.pref_array(v);
            let fr = ar == NONE && self.pref_fields(v);
            if ar == NONE && !fr {
                self.escape(self.ref_target(v));
            } else if self.is_mem[self.ref_target(v) as usize] {
                let r = pick(fr, v, ar);
                push_uniq(&mut self.aesc, r);
            }
        }
        if v != NONE && self.sq_of(v) == SQ_EREF {
            self.leak(self.tm.args[self.tm.at(v).a as usize]);
        }
    }

    pub(module) fn set_view_ub(self: &mut Self, sv: u32, ep: u32, w: u16, sg: bool, ub: u32) {
        let v = self.view_s(sv, ep);
        self.view_ub.insert(v, ub);
        let packed = sv as u64 << 32 | ub as u64;
        if let Some(list) = self.ep_ubs.get_mut(&ep) {
            if !list.contains(&packed) {
                list.push(packed);
            }
        } else {
            let mut list = Vector::<u64>::new();
            list.push(packed);
            self.ep_ubs.insert(ep, list);
        }
        self.ep_ub_meta.insert(ep as u64 << 32 | sv as u64, w as u32 << 1 | pick(sg, 1u32, 0u32));
    }
}
