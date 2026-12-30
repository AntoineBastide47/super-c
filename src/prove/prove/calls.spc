// Symbolic call value resolution (`call_value`, `try_spec_conf`), runtime call execution
// (`call`, `call_in`), shell framing, return refinement, mutual recursion, and borrow splitting.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import ir::inline as inl;
import utils::diag_codes as dc;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::simd as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::walk as *;
import prove::prove::driver as *;

extend Prover {
    pub(module) fn call_value(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        if !self.eager_lazy && t.callee.node != NODE_NONE && t.recv == TYPE_NONE && t.targs_len == 0 && self.subst.len() == 0 && t.args_len <= 8 {
            let ck = t.callee.module as u64 << 32 | t.callee.node as u64;
            if let Some(pc_ref) = self.pure_callee.get(&ck) {
                let pc = *pc_ref;
                if pc.arity as u32 == t.args_len {
                    self.replay_tmpl_reads(pc.rd_st as u64 << 32 | pc.rd_len as u64);
                    self.call_seq += 1;
                    let id = self.call_seq;
                    let mut xs: [u32; 8] = [0; 8];
                    let mut lit = true;
                    for j in 0..t.args_len {
                        let v = self.operand(cb, cm, state, cb.oper_arg((t.args_start + j) as usize), all);
                        xs[j as usize] = v;
                        let op = self.tm.ref_at(v).op;
                        lit = lit && (op == T_INT || op == T_BOOL);
                    }
                    if !lit {
                        let r = self.tm.call_s(pc.key, xs[0..t.args_len as usize], pc.rw, pc.rsg);
                        if pc.is_rec && !self.tflag(r, TF_DEFINED) {
                            let nested = self.unfold < NEST_MAX && !self.unfolding.contains(&ck);
                            let unfolds = self.unfold == 0 || nested;
                            if let Some(ei) = self.lazy_spec.get(&r) {
                                let idx = (*ei) as usize;
                                if unfolds && !self.lazy_specs[idx].eager_ok {
                                    let mut ls = self.lazy_specs[idx];
                                    ls.eager_ok = true;
                                    ls.unfold_at = self.unfold as u8;
                                    self.lazy_specs.set(idx, ls);
                                    self.lazy_eager_n += 1;
                                }
                            } else {
                                let ast = self.lazy_args.len() as u32;
                                for j in 0..t.args_len {
                                    self.lazy_args.push(xs[j as usize]);
                                }
                                let idx = self.lazy_specs.len() as u32;
                                self.lazy_specs.push(
                                    LazySpec {
                                        r: r,
                                        callee: t.callee,
                                        args_st: ast,
                                        args_n: t.args_len,
                                        binds_st: self.lazy_binds.len() as u32,
                                        binds_n: 0,
                                        mem: state[state.len() - 1],
                                        unfold_at: self.unfold as u8,
                                        eager_ok: unfolds,
                                    },
                                );
                                if unfolds {
                                    self.lazy_eager_n += 1;
                                }
                                self.lazy_spec.insert(r, idx);
                            }
                        }
                        self.call_outs.clear_copy();
                        self.call_outs_id = id;
                        self.call_via = DefId { module: 0, node: NODE_NONE };
                        self.call_via_binds.clear_copy();
                        self.call_wrote = false;
                        if self.unfold == 0 {
                            self.call_dom = NONE;
                        }
                        return r;
                    }
                }
            }
        }
        let mut xs = self.take_u32();
        let mut muts = self.take_u64();
        let mut binds = self.take_u64();
        let res = self.call_value_inner(cb, cm, state, t, all, &mut xs, &mut muts, &mut binds);
        self.put_u64(binds);
        self.put_u64(muts);
        self.put_u32(xs);
        return res;
    }

    // Produces the symbolic return term for a pure/const/spec/interface call terminator `t`:
    // dispatches built-in spec primitives (`sq_value`, `cell_free`, `ref_equiv`, `slice_elem`/`len`,
    // `owns`/shares), resolves interface dispatch keys, tags memory-epoch/`owns`-version dependencies,
    // and either unfolds the callee via `define`, registers a `LazySpec`, or leaves it uninterpreted.
    fn call_value_inner(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
        xs: &mut Vector<u32>,
        muts: &mut Vector<u64>,
        binds: &mut Vector<u64>,
    ) u32 {
        let rty = if t.dests_len == 1 {
            cb.place(cb.dest_arg(t.dests_start as usize)).ty
        } else {
            TYPE_NONE
        };
        let (w, sg) = self.ty_of(cm, rty);
        self.call_seq += 1;
        let id = self.call_seq;
        let sv = self.sq_value(cb, cm, state, t, all);
        if sv != NONE {
            return sv;
        }
        let eq_op = (all || self.chain_depth > 0) && self.eq_method(t.callee);
        let gb = self.ghost_blk || self.eq_unf || eq_op;
        let via_type = gb && (t.recv != TYPE_NONE || t.args_len >= 1) && t.callee.node != NODE_NONE && self.iface_fn(
            t.callee,
        );
        let soft_helper = self.soft_check_k != 0 && t.callee.node != NODE_NONE && self.wflt.node != NODE_NONE && t.callee.module == self.wflt.mid && self.ast_of(
            t.callee.module,
        ).ext(t.callee.node).function.body != NODE_NONE && !self.has_clause(t.callee, CT_ENSURES) && (self.soft_kind(
            t.callee,
        ) == 0 || soft_rank(self.soft_kind(t.callee)) < self.soft_rank_cap);
        if t.callee.node == NODE_NONE || !self.is_const_fn(t.callee) && !via_type && !soft_helper {
            return self.tm.var(w, sg);
        }
        let ghost = self.is_ghost(t.callee);
        xs.reserve(t.args_len as usize);
        let mut gen_arg = false;
        for j in t.args_start..t.args_start + t.args_len {
            let oid = cb.oper_arg(j as usize);
            if (all || self.ghost_blk || self.soft_check_k != 0) && !ghost {
                let ma = self.mut_arg(cb, cm, state, t, j - t.args_start);
                if ma == MA_UNKNOWN {
                    return self.tm.var(w, sg);
                }
                if ma != MA_NONE {
                    let id2 = (ma & 0xFFFFFFFFu64) as u32;
                    let (v, vt) = if ma >> 32 == MA_PLACE {
                        (self.read_place(cb, cm, state, id2, all), cb.place(id2).ty)
                    } else {
                        let lt = cb.local(id2).ty;
                        let ly = *self.ast_of(cm).type_at(lt);
                        (
                            self.local_val(cb, cm, state, id2),
                            pick(ly.kind == TypeKind::TYPE_REFERENCE, ly.as_data.elem, lt)
                        )
                    };
                    muts.push((j - t.args_start) as u64 << 32 | vt as u64);
                    xs.push(self.tm.unary(T_REF, v, W_OTHER, false));
                    continue;
                }
            }
            if !all && !ghost && !self.in_ghost && !soft_helper && self.autoref(cb, cm, t, j - t.args_start) && !self.shared_read(
                cb,
                t,
                j - t.args_start,
            ) && !self.reads_only(t.callee, 0) {
                return self.tm.var(w, sg);
            }
            let x0 = self.operand(cb, cm, state, oid, all);
            let oty = cb.operand(oid).ty;
            let ot = *self.ast_of(cm).type_at(oty);
            let xo = self.tm.at(x0).op;
            let lent_shared = (xo == T_MREF || xo == T_PREF) && self.shared_param(t, j - t.args_start);
            let ro_shared = !ghost && ot.kind == TypeKind::TYPE_REFERENCE && ot.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && (self.reads_only(
                t.callee,
                0,
            ) || soft_helper);
            let x = if (ghost || lent_shared || ro_shared) && oty != TYPE_NONE && ot.kind == TypeKind::TYPE_REFERENCE && xo != T_REF {
                let v = self.deref(state, x0, cm, ot.as_data.elem);
                self.tm.unary(T_REF, v, W_OTHER, false)
            } else {
                x0
            };
            if ghost && t.args_len == 1 && oty != TYPE_NONE {
                let vty = pick(ot.kind == TypeKind::TYPE_REFERENCE, ot.as_data.elem, oty);
                let id = self.inv_method_of(cm, vty);
                if id.node != NODE_NONE && id.node == t.callee.node && id.module == t.callee.module {
                    let xv = self.tm.at(x);
                    let v = pick(xv.op == T_REF, xv.a, x);
                    let f = self.inv_of(cm, vty, v, state);
                    if f != NONE {
                        return f;
                    }
                }
            }
            let xr = self.implicit_ref(cb, t, j - t.args_start, x);
            let xt = self.tm.at(xr);
            let raw = ot.kind == TypeKind::TYPE_POINTER || ot.kind == TypeKind::TYPE_FUNCTION || xr == self.null_ptr() || self.fn_items.contains_key(
                &xr,
            );
            let gen_ok = (ghost || (all || self.chain_depth > 0 || self.ghost_blk || !self.has_clause(
                t.callee,
                CT_ENSURES,
            )) && self.is_const_fn(t.callee) && muts.len() == 0) && xt.w == W_OTHER && xt.op != T_REF && xt.op != T_VIEW && self.holds_no_borrow(
                cm,
                oty,
            );
            let read_ok = ghost && !gen_ok && (xt.op == T_LOAD || xt.op == T_SEL) && self.spec_arg_value(cm, oty);
            if xt.w == W_OTHER && xt.op != T_REF && xt.op != T_VIEW && !self.frozen(cm, oty) && !(raw && (ghost || self.ghost_blk || self.def_walk)) && !gen_ok && !read_ok && !(ghost && self.ghost_arg(
                cm,
                oty,
            )) {
                return self.tm.var(w, sg);
            }
            gen_arg = gen_arg || gen_ok && !self.frozen(cm, oty) && !self.bounds_free(t.callee);
            xs.push(xr);
        }
        // Phase 1: built-in spec/memory primitives (`from_addr`, `cell_keep`, `cell_free`, `ref_equiv`, `shares`, `slice_elem`/`len`).
        if xs.len() == 1 && self.tm.is_int(xs[0]) && self.is_from_addr(t.callee) {
            return self.ptr_at(xs[0]);
        }
        let keeps = xs.len() == 2 && t.targs_len == 1 && t.callee.module == self.wckeep.mid && t.callee.node == self.wckeep.node;
        if keeps {
            let (m2, t2) = self.resolve(cm, cb.targ_pool[t.targs_start as usize]);
            let law = self.is_eq(m2, t2, 0) && self.cell_free_of(m2, t2, NODE_NONE);
            if !law {
                let own = self.clone_self != 0 && self.type_key(m2, t2, 0) == self.clone_self || self.eq_assumed.len() == 0 && self.site_kind == CT_INVARIANT && cb as *const ir::CoreBody == self.b && self.clone_target(
                    self.body_ref().owner,
                ) != TYPE_NONE;
                if !self.names_param(m2, t2, 0) || own {
                    return self.tm.boolean(true);
                }
                let mut rs = self.take_u32();
                let mut pre = self.take_u32();
                pre.extend_copy(state);
                if self.clone_pre != NONE {
                    pre.set(pre.len() - 1, self.clone_pre);
                }
                for j in 0usize..2 {
                    let x = self.tm.at(xs[j]);
                    let v = if x.op == T_REF {
                        x.a
                    } else {
                        self.deref(pick(j == 0, &pre, state), xs[j], m2, t2)
                    };
                    rs.push(self.tm.unary(T_REF, v, W_OTHER, false));
                }
                let k = skey_mix(
                    skey_mix(0, self.wckeep.mid as u64 << 32 | self.wckeep.node as u64),
                    self.type_key(m2, t2, 0),
                );
                let out = self.tm.call(k, &rs, W_BOOL, false);
                self.put_u32(rs);
                self.put_u32(pre);
                return out;
            }
            let (v0, v1) = self.deref_pair(state, xs[0], xs[1], m2, t2);
            let ba = self.equiv_term(m2, t2, v1, v0);
            let ab = self.equiv_term(m2, t2, v0, v1);
            return self.tm.and(ba, ab);
        }
        if xs.len() == 0 && t.targs_len == 1 && t.callee.module == self.wcfree.mid && t.callee.node == self.wcfree.node {
            let (m2, t2) = self.resolve(cm, cb.targ_pool[t.targs_start as usize]);
            if self.cell_free_of(m2, t2, NODE_NONE) {
                return self.tm.boolean(true);
            }
            let y = *self.ast_of(m2).type_at(t2);
            if y.kind == TypeKind::TYPE_GENERIC && self.cf_denied.contains(
                &(y.module as u64 << 32 | y.as_data.decl as u64),
            ) {
                return self.tm.boolean(false);
            }
            let k = skey_mix(
                skey_mix(0, self.wcfree.mid as u64 << 32 | self.wcfree.node as u64),
                self.type_key(m2, t2, 0),
            );
            return self.tm.call(k, xs, W_BOOL, false);
        }
        if xs.len() == 2 && t.targs_len == 1 && t.callee.module == self.wrequiv.mid && t.callee.node == self.wrequiv.node {
            let (m2, t2) = self.resolve(cm, cb.targ_pool[t.targs_start as usize]);
            let (ew, _esg) = self.ty_of(m2, t2);
            let (v0, v1) = self.deref_pair(state, xs[0], xs[1], m2, t2);
            if (self.ast_of(m2).type_at(t2).kind == TypeKind::TYPE_BUILTIN || self.ast_of(m2).type_at(t2).kind == TypeKind::TYPE_INSTANCE) && ew != W_OTHER {
                return self.tm.cmp(T_EQ, v0, v1);
            }
            let f = self.fields_equiv(m2, t2, v0, v1, 0);
            if f != NONE {
                return f;
            }
        }
        if xs.len() == 2 && t.targs_len == 1 && t.callee.module == self.wrless.mid && t.callee.node == self.wrless.node {
            let (m2, t2) = self.resolve(cm, cb.targ_pool[t.targs_start as usize]);
            let ry = *self.ast_of(m2).type_at(t2);
            let bt = if ry.kind == TypeKind::TYPE_BUILTIN && !ry.has_pat() {
                ry.builtin()
            } else {
                BuiltinType::BT_VOID
            };
            let wide = self.wide_bits(m2, t2).0 != 0;
            let (v0, v1) = self.deref_pair(state, xs[0], xs[1], m2, t2);
            if wide || bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt as u32 >= BuiltinType::BT_I8 as u32 && bt as u32 <= BuiltinType::BT_USIZE as u32 {
                if bt == BuiltinType::BT_BOOL {
                    let na = self.tm.not(v0);
                    return self.tm.and(na, v1);
                }
                return self.tm.cmp(T_LT, v0, v1);
            }
            let f = self.fields_less(m2, t2, v0, v1);
            if f != NONE {
                return f;
            }
        }
        if xs.len() == 2 && self.is_pre(t.callee, 0) {
            let r = self.pre_value(xs[0], xs[1], state);
            if r != NONE {
                return r;
            }
        }
        if xs.len() == 1 && self.is_pre(t.callee, 1) {
            let any = self.tm.var(W_OTHER, false);
            let r = self.pre_value(xs[0], any, state);
            if r != NONE {
                return r;
            }
        }
        if xs.len() == 3 && self.is_shares(t.callee, 0) {
            return self.share_atom(xs[0], xs[1], xs[2]);
        }
        if xs.len() == 2 && self.is_shares(t.callee, 1) {
            let kc = self.int_const(xs[1]);
            if kc != NONE {
                return self.nsh(xs[0], kc, self.ov);
            }
        }
        if xs.len() == 2 && self.is_slice_elem(t.callee) && self.tm.is_int(xs[1]) {
            let x = self.tm.at(xs[0]);
            let v = if x.op == T_REF {
                self.tm.at(x.a)
            } else {
                x
            };
            let rt = *self.ast_of(cm).type_at(rty);
            if v.op == T_VIEW && rt.kind == TypeKind::TYPE_REFERENCE {
                let (ew, esg) = self.ty_of(cm, rt.as_data.elem);
                let e = self.sel(v.a, xs[1], ew, esg);
                return self.tm.unary(T_REF, e, W_OTHER, false);
            }
            if rt.kind == TypeKind::TYPE_REFERENCE {
                let (ew, esg) = self.ty_of(cm, rt.as_data.elem);
                let sx = if x.op == T_REF {
                    x.a
                } else {
                    xs[0]
                };
                let ep = self.slice_ep(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty, state);
                let view = self.view_s(sx, ep);
                let e = self.seq_at(view, xs[1], ew, esg);
                return self.tm.unary(T_REF, e, W_OTHER, false);
            }
        }
        if xs.len() == 1 && w > W_BOOL && self.is_slice_len(t.callee) {
            let x = self.tm.at(xs[0]);
            let v = if x.op == T_REF {
                self.tm.at(x.a)
            } else {
                x
            };
            if v.op == T_VIEW {
                return self.tm.int(self.tm.num(&v), w, sg);
            }
            let sx = if x.op == T_REF {
                x.a
            } else {
                xs[0]
            };
            let n = self.slice_field(sx, true);
            self.len_cap(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty, sx);
            return if w == self.pw && !sg {
                n
            } else {
                self.tm.unary(T_CAST, n, w, sg)
            };
        }
        let mut key = skey_mix(0, t.callee.module as u64 << 32 | t.callee.node as u64);
        let ka = self.ast_of(t.callee.module);
        let kc = ka.container_of(t.callee.node);
        let iface_member = kc != NODE_NONE && ka.at_const(kc).kind == NodeKind::NODE_INTERFACE;
        let has_body = ka.ext(t.callee.node).function.body != NODE_NONE;
        let recv_keyed = t.recv != TYPE_NONE && iface_member && ka.ext(t.callee.node).function.generics.len == 0;
        for j in 0..pick(recv_keyed, 0u32, t.targs_len) {
            let t0 = cb.targ_pool[(t.targs_start + j) as usize];
            let (m2, t2) = self.resolve(cm, t0);
            if self.subst.len() != 0 && !self.bound_generic(cm, t0) && self.mentions_generic(m2, t2, 0) {
                return self.tm.var(w, sg);
            }
            key = skey_mix(key, self.type_key(m2, t2, 0));
        }
        let mut callee = t.callee;
        let mut cbinds = Vector::<u64>::new();
        let mut via = false;
        let mut own_default = false;
        // Phase 2: resolve interface member implementation, generic type arguments, and canonical call key.
        let mut at_param = false;
        if iface_member && ghost {
            let (m2, t2) = if t.recv != TYPE_NONE {
                self.resolve(cm, t.recv)
            } else if t.args_len >= 1 {
                let oty = cb.operand(cb.oper_arg(t.args_start as usize)).ty;
                let (m1, t1) = self.resolve(cm, oty);
                let y1 = *self.ast_of(m1).type_at(t1);
                if y1.kind == TypeKind::TYPE_REFERENCE {
                    self.resolve(m1, y1.as_data.elem)
                } else {
                    (m1, t1)
                }
            } else {
                (0 as ModuleId, TYPE_NONE)
            };
            if t2 != TYPE_NONE && self.ast_of(m2).type_at(t2).kind == TypeKind::TYPE_GENERIC {
                let y2 = *self.ast_of(m2).type_at(t2);
                own_default = self.own_iface == (y2.module as u64 << 32 | y2.as_data.decl as u64) && self.iface_within(
                    self.own_iface,
                    t.callee.module as u64 << 32 | kc as u64,
                    0,
                ) && has_body;
                at_param = !own_default;
                if t.recv == TYPE_NONE {
                    key = skey_mix(key, self.type_key(m2, t2, 0));
                    if !own_default && self.conf_unique(t.callee, m2, t2) {
                        let d2 = self.try_spec_conf(t.callee, m2, t2, true, &mut cbinds);
                        if d2.node != NODE_NONE {
                            callee = d2;
                            via = true;
                            at_param = false;
                        }
                    }
                }
                if own_default {
                    cbinds.push(t.callee.module as u64 << 32 | kc as u64);
                    cbinds.push(m2 as u64 << 32 | t2 as u64);
                }
            } else if t.recv == TYPE_NONE && t2 != TYPE_NONE && (!self.mentions_generic(m2, t2, 0) || self.conf_unique(
                t.callee,
                m2,
                t2,
            )) {
                key = skey_mix(key, self.type_key(m2, t2, 0));
                let d2 = self.try_spec_conf(t.callee, m2, t2, true, &mut cbinds);
                if d2.node != NODE_NONE {
                    callee = d2;
                    via = true;
                }
            }
        }
        if t.recv == TYPE_NONE && iface_member && gb && !ghost && t.args_len >= 1 {
            let oty = cb.operand(cb.oper_arg(t.args_start as usize)).ty;
            let (m1, t1) = self.resolve(cm, oty);
            let y1 = *self.ast_of(m1).type_at(t1);
            let (m2, t2) = if y1.kind == TypeKind::TYPE_REFERENCE {
                self.resolve(m1, y1.as_data.elem)
            } else {
                (m1, t1)
            };
            if !self.mentions_generic(m2, t2, 0) {
                let d2 = self.try_spec_conf(t.callee, m2, t2, false, &mut cbinds);
                if d2.node != NODE_NONE {
                    key = skey_mix(key, self.type_key(m2, t2, 0));
                    callee = d2;
                    via = true;
                }
            }
            if !via && !self.is_const_fn(t.callee) {
                return self.tm.var(w, sg);
            }
        }
        if t.recv != TYPE_NONE && iface_member {
            let (m2, t2) = self.resolve(cm, t.recv);
            if self.subst.len() != 0 && !self.bound_generic(cm, t.recv) && self.mentions_generic(m2, t2, 0) {
                return self.tm.var(w, sg);
            }
            key = skey_mix(key, self.type_key(m2, t2, 0));
            if (ghost || gb) && (!self.mentions_generic(m2, t2, 0) || self.conf_unique(t.callee, m2, t2)) {
                let d2 = self.try_spec_conf(t.callee, m2, t2, ghost, &mut cbinds);
                if d2.node != NODE_NONE {
                    callee = d2;
                    via = true;
                }
            }
            if !ghost && !via && !self.is_const_fn(t.callee) {
                return self.tm.var(w, sg);
            }
        }
        let mut lit = true;
        for j in 0..xs.len() {
            let op = self.tm.at(xs[j]).op;
            lit = lit && (op == T_INT || op == T_BOOL);
        }
        let mut closed = lit && !ghost && self.is_const_fn(t.callee);
        for j in 0..t.targs_len {
            let (m2, t2) = self.resolve(cm, cb.targ_pool[(t.targs_start + j) as usize]);
            closed = closed && !self.mentions_generic(m2, t2, 0);
        }
        closed = closed && self.ends(t.callee, 0);
        let in_def = all || self.chain_depth > 0;
        let rt0 = *self.ast_of(cm).type_at(rty);
        let ro = !gb && !ghost && t.dests_len == 1 && !self.has_clause(t.callee, CT_ENSURES) && self.reads_only(
            t.callee,
            0,
        );
        let ro_ptr = ro && !in_def && !self.holds_no_ref(cm, rty, 0) && (rt0.kind == TypeKind::TYPE_POINTER || rt0.kind == TypeKind::TYPE_REFERENCE);
        let unf = !ghost && !closed && (soft_helper || (gb || ro && (in_def || ro_ptr || self.holds_no_ref(cm, rty, 0))) && self.is_const_fn(
            t.callee,
        ) && self.ends_k(t.callee, 0, true));
        let vbinds = if via {
            cbinds.clone()
        } else {
            Vector::<u64>::new()
        };
        let bound = if via || own_default {
            binds.extend_copy(&cbinds);
            true
        } else {
            (ghost || closed || unf) && !(iface_member && t.recv != TYPE_NONE) && !at_param && self.call_binds(
                cb,
                cm,
                t,
                binds,
            )
        };
        let by_ref = ghost && rty != TYPE_NONE && rt0.kind == TypeKind::TYPE_REFERENCE;
        let (vw, vsg) = if by_ref {
            self.ty_of(cm, rt0.as_data.elem)
        } else {
            (w, sg)
        };
        let owns_atom = !by_ref && xs.len() == 3 && (self.is_owns(t.callee) || via && self.is_owns(callee));

        let hk = if !owns_atom {
            0u64
        } else if t.recv != TYPE_NONE {
            let (m2, t2) = self.resolve(cm, t.recv);
            self.alloc_key(m2, t2)
        } else {
            let ka2 = self.ast_of(t.callee.module);
            self.alloc_key(t.callee.module, ka2.type_of(ka2.ext(kc).extend_def.target_type))
        };
        let vkey = self.mentions_owns(callee);
        // Phase 3: mix `owns` version (`OV_KEY`) and memory epoch (`EP_KEY`) into the call key for soundness.
        let key0 = key;
        if vkey {
            key = skey_mix(key, OV_KEY | self.ov as u64);
        }
        let ep_keyed = self.reads_raw(callee) || gen_arg;
        if ep_keyed {
            key = skey_mix(key, EP_KEY | state[state.len() - 1] as u64);
        }
        if !vkey && !ep_keyed && !iface_member {
            key = (key ^ key >> 62) & 0x3FFFFFFFFFFFFFFFu64;
        } else if key != key0 && !self.key_base.contains_key(&key) {
            self.key_base.insert(key, key0);
        }
        if ep_keyed {
            self.ep_fn.insert(key, true);
        }
        let r = self.tm.call(key, xs, vw, vsg);
        if vkey {
            self.tflag_set(r, TF_OWNS_CALL);
        }
        if xs.len() == 2 && self.iface_method(t.callee, &self.weq) == "equiv" {
            self.tflag_set(r, TF_EQV);
        }
        if xs.len() == 2 && t.recv != TYPE_NONE && !self.tflag(r, TF_REFL_OF) && self.is_eq_equiv(t.callee) {
            self.tflag_set(r, TF_REFL_OF);
            let (m2, t2) = self.resolve(cm, t.recv);
            let (v0, v1) = self.deref_pair(state, xs[0], xs[1], m2, t2);
            let (pa, pb) = self.load_pair(v0, v1);
            if pa != NONE {
                let e = self.tm.cmp(T_EQ, pa, pb);
                let f = self.imp(e, r);
                self.anchor(r, f);
            }
            if self.param_ty(m2, t2) && !self.tflag(r, TF_SELD) {
                self.tflag_set(r, TF_SELD);
                let u = self.uenc(m2, t2);
                self.ueq_fact(r, u, v0, v1);
            }
        }

        let ck = callee.module as u64 << 32 | callee.node as u64;
        let nested = self.unfold < NEST_MAX && !self.unfolding.contains(&ck);
        let hidden = self.ast_of(callee.module).attr_of(callee.node, AttrKind::ATTR_OPAQUE) != null && !self.reveal.contains(
            &(callee.module as u64 << 32 | callee.node as u64),
        );
        let unfolds = (self.unfold == 0 || lit && self.unfold < UNFOLD_MAX || nested) && bound && !hidden && !(self.facts_only && ghost);
        let mut ovals = self.take_u32();
        for q in 0..muts.len() {
            let j = (muts[q] >> 32) as u32;
            let (ow, osg) = self.ty_of(cm, (muts[q] & 0xFFFFFFFFu64) as TypeId);
            ovals.push(self.tm.call(skey_mix(key, OUT_KEY | j as u64), xs, ow, osg));
        }
        let lw = replace(&mut self.last_wrote, false);
        let lk = replace(&mut self.last_walked, false);
        let fp0 = self.fp_buf.len();
        let col0 = self.fp_col;
        let gout = if col0 {
            self.fp_guard()
        } else {
            NONE
        };
        let bad0 = replace(&mut self.fp_bad, false);
        let fep0 = self.fp_ep;
        let fresh = ep_keyed && !self.tflag(r, TF_DEFINED);
        let q0 = self.qclo.len();
        if ep_keyed {
            self.fp_col = true;
            self.fp_ep = state[state.len() - 1];
        }
        let binds_fp = if hidden {
            binds.clone()
        } else {
            Vector::<u64>::new()
        };
        let mut all_int_xs = xs.len() <= 8;
        for j in 0..xs.len() {
            if !all_int_xs {
                break;
            }
            if !self.tm.is_int(xs[j]) {
                all_int_xs = false;
            }
        }
        let defer_rec = !self.eager_lazy && !lit && all_int_xs && !iface_member && t.recv == TYPE_NONE && t.targs_len == 0 && binds.len() == 0 && self.subst.len() == 0 && ghost && bound && !hidden && !by_ref && !ep_keyed && !vkey && muts.len() == 0 && !owns_atom && !ro_ptr && !eq_op && self.tm.is_int(
            r,
        ) && self.has_clause(callee, CT_DECREASES);
        // Phase 4: decide eager unfolding (`define`) vs demand-driven `LazySpec` deferral vs opaque hidden footprint.
        let mut defer_bool = false;
        if !defer_rec && !self.eager_lazy && !self.closed_def && !lit && !iface_member && ghost && bound && !hidden && !by_ref && !ep_keyed && !vkey && muts.len() == 0 && !owns_atom && !ro_ptr && !eq_op && self.tm.is_bool(
            r,
        ) && !self.has_clause(callee, CT_DECREASES) && !self.has_clause(callee, CT_REQUIRES) {
            if let Some(cbp) = self.kept(callee) {
                if cbp.quants.len() == 0 && cbp.blocks_len() >= 6 {
                    defer_bool = true;
                }
            }
        }
        let defer_any = defer_rec || defer_bool;
        if ghost && bound && !hidden && !by_ref && !ep_keyed && !vkey && muts.len() == 0 && !owns_atom && !ro_ptr && !eq_op && self.tm.is_int(
            r,
        ) && binds.len() == 0 && self.subst.len() == 0 && xs.len() <= 8 {
            if self.ast_of(callee.module).attr_of(callee.node, AttrKind::ATTR_OPAQUE) == null && !self.key_to_def.contains_key(
                &key,
            ) {
                self.key_to_def.insert(key, callee);
            }
            if defer_rec && t.callee.module == callee.module && t.callee.node == callee.node && self.ast_of(
                callee.module,
            ).attr_of(callee.node, AttrKind::ATTR_OPAQUE) == null && !self.pure_callee.contains_key(&ck) {
                if let Some(ccb) = self.kept(callee) {
                    let mut all_int_p = ccb.returns == 1 && ccb.args as usize == xs.len();
                    for j in 0..ccb.args {
                        if !all_int_p {
                            break;
                        }
                        let pty = ccb.local(ccb.returns + j).ty;
                        if self.ast_of(callee.module).type_at(pty).kind == TypeKind::TYPE_REFERENCE {
                            all_int_p = false;
                        } else {
                            let (pw, _psg) = self.ty_of(callee.module, pty);
                            if pw == W_OTHER || pw == W_BOOL {
                                all_int_p = false;
                            }
                        }
                    }
                    if all_int_p {
                        let saved = self.cap_reads_begin();
                        let _ = self.kept(callee);
                        let _ = self.mentions_owns(callee);
                        let _ = self.reads_raw(callee);
                        let span = self.cap_reads_end(saved);
                        self.pure_callee.insert(
                            ck,
                            PureCallee {
                                key: key,
                                rw: vw,
                                rsg: vsg,
                                is_rec: true,
                                arity: xs.len() as u8,
                                rd_st: (span >> 32) as u32,
                                rd_len: (span & 0xFFFFFFFFu64) as u32,
                            },
                        );
                    }
                }
            }
        }
        if unfolds && !defer_any {
            let mut nb = self.take_u64();
            nb.extend_copy(binds);
            nb.extend_copy(&self.subst);
            let outer = replace(&mut self.subst, nb);
            self.unfolding.push(ck);
            let eu = replace(&mut self.eq_unf, self.eq_unf || eq_op);
            let cd = replace(&mut self.closed_def, closed && !ghost);
            self.define(r, callee, xs.as_slice(), state, by_ref);
            if self.unfold == 0 {
                self.call_dom = (switch self.def_dom.get(&r) {
                    Some(x) => *x,
                    None => NONE,
                });
            }
            for q in 0..muts.len() {
                self.out_param = (muts[q] >> 32) as u32;
                self.define(ovals[q], callee, xs.as_slice(), state, false);
            }
            self.closed_def = cd;
            self.eq_unf = eu;
            let _ = self.unfolding.pop();
            let used = replace(&mut self.subst, outer);
            self.put_u64(used);
        } else if !self.facts_only && (defer_any || ghost && bound && !hidden && !by_ref && !ep_keyed && !vkey && muts.len() == 0 && !self.unfolding.contains(
            &ck,
        ) && !self.has_clause(callee, CT_DECREASES)) && !self.tflag(r, TF_DEFINED) {
            if let Some(ei) = self.lazy_spec.get(&r) {
                let idx = (*ei) as usize;
                if unfolds && defer_any && !self.lazy_specs[idx].eager_ok {
                    let mut ls = self.lazy_specs[idx];
                    ls.eager_ok = true;
                    ls.unfold_at = self.unfold as u8;
                    self.lazy_specs.set(idx, ls);
                    self.lazy_eager_n += 1;
                }
            } else {
                let ast = self.lazy_args.len() as u32;
                for j in 0..xs.len() {
                    self.lazy_args.push(xs[j]);
                }
                let bst = self.lazy_binds.len() as u32;
                for j in 0..binds.len() {
                    self.lazy_binds.push(binds[j]);
                }
                for j in 0..self.subst.len() {
                    self.lazy_binds.push(self.subst[j]);
                }
                let idx = self.lazy_specs.len() as u32;
                let eok = unfolds && defer_any;
                self.lazy_specs.push(
                    LazySpec {
                        r: r,
                        callee: callee,
                        args_st: ast,
                        args_n: xs.len() as u32,
                        binds_st: bst,
                        binds_n: (binds.len() + self.subst.len()) as u32,
                        mem: state[state.len() - 1],
                        unfold_at: self.unfold as u8,
                        eager_ok: eok,
                    },
                );
                if eok {
                    self.lazy_eager_n += 1;
                }
                self.lazy_spec.insert(r, idx);
            }
        }
        if self.def_walk && !unfolds && (self.panics(callee) || self.may_panic_fn(callee, 0) != 0 && !self.proves_no_panic(
            callee,
            self.contract_of(callee),
        )) {
            self.def_guard = true;
        }
        let mut fpd = false;
        if hidden && ep_keyed && fresh && bound && !gen_arg && muts.len() == 0 && (self.unfold == 0 || nested) && self.kept(
            callee,
        ).is_some() {
            let dummy = self.tm.call(skey_mix(key, FP_KEY), xs, w, sg);
            let outer = replace(&mut self.subst, binds_fp);
            self.unfolding.push(ck);
            let qt = replace(&mut self.quiet, true);
            self.define(dummy, callee, xs.as_slice(), state, by_ref);
            self.quiet = qt;
            let _ = self.unfolding.pop();
            self.subst = outer;
            fpd = self.tflag(dummy, TF_DEFINED);
        }
        if ep_keyed {
            if fresh && (unfolds && self.tflag(r, TF_DEFINED) || fpd) && !gen_arg && !self.fp_bad && self.qclo.len() == q0 && self.kept(
                callee,
            ).is_some() {
                let mut fp = Vector::<u64>::with_capacity(self.fp_buf.len() - fp0);
                for j in fp0..self.fp_buf.len() {
                    fp.push(self.fp_buf[j]);
                }
                self.fp_of.insert(r, fp);
            } else if !fresh && self.fp_of.contains_key(&r) {
                let fp = self.fp_of.get(&r).unwrap();
                self.fp_buf.extend_copy(fp);
            } else {
                self.fp_bad = true;
            }
        }
        let bad_in = self.fp_bad;
        self.fp_col = col0;
        self.fp_ep = fep0;
        self.fp_bad = bad0 || col0 && bad_in;
        if !col0 {
            self.fp_buf.truncate_copy(fp0);
        } else if !self.tm.is_true(gout) {
            let mut j = fp0;
            while j < self.fp_buf.len() {
                let g = self.tm.and(gout, self.fp_buf[j + 4] as u32);
                self.fp_buf.set(j + 4, g);
                j += 5;
            }
        }
        if ep_keyed && !gen_arg && !by_ref && muts.len() == 0 && self.fp_of.contains_key(&r) {
            let k = ep_key(key, xs);
            if !self.ep_seen.contains_key(&k) {
                self.ep_seen.insert(k, r);
                self.ep_frame(r, key0, vkey, xs, vw, vsg, state[state.len() - 1]);
            }
        }
        self.call_outs.clear_copy();
        for q in 0..muts.len() {
            let o = ovals[q];
            let v = if let Some(e) = self.exact.get(&o) {
                *e
            } else {
                self.eta(cm, (muts[q] & 0xFFFFFFFFu64) as TypeId, o, 0)
            };
            self.call_outs.push(muts[q] >> 32 << 32 | v as u64);
        }
        self.put_u32(ovals);
        self.call_outs_id = id;
        self.call_via = pick(via, callee, DefId { module: 0, node: NODE_NONE });
        self.call_via_binds = vbinds;
        self.call_wrote = !ghost && (!unfolds || self.last_wrote || !self.last_walked);
        self.last_wrote = lw;
        self.last_walked = lk;
        if vkey && vw == W_BOOL && !by_ref {
            let mut ak: u64 = 0;
            for j in 0..xs.len() {
                ak = skey_mix(ak, xs[j]);
            }
            if ep_keyed {
                ak = skey_mix(ak, EP_KEY | state[state.len() - 1] as u64);
            }
            self.ov_frame(key0, ak, r);
        }
        if !by_ref {
            let val = if let Some(v) = self.exact.get(&r) {
                *v
            } else if ro_ptr && self.ret_ref.contains_key(&r) {
                *self.ret_ref.get(&r).unwrap()
            } else {
                self.eta(cm, rty, r, 0)
            };
            if ro_ptr {
                let v = self.tm.var(w, sg);
                if self.tm.at(val).op == T_REF {
                    let va = self.tm.at(val).a;
                    if rt0.kind == TypeKind::TYPE_REFERENCE && rt0.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && self.cell_free_of(
                        cm,
                        rt0.as_data.elem,
                        NODE_NONE,
                    ) {
                        let (pl, ok, idx) = self.ro_owned_param(cb, cm, state, va);
                        if pl != NONE {
                            let at = self.ro_own_par.len() as u32;
                            self.ro_own_par.push(pl);
                            self.ro_own_key.push(ok);
                            self.ro_own_idx.push(idx);
                            self.ro_own_at.insert(v, at);
                        }
                    }
                    self.ro_ref.insert(v, val as u64 << 32 | state[state.len() - 1] as u64);
                }
                return v;
            }
            if owns_atom {
                let h = self.held_atom(hk, xs[0], xs[1], xs[2]);
                let mut hc = h;
                let mut hg = Vector::<u64>::new();
                let d = self.def_body(r);
                if d != NONE {
                    self.held_g(d, self.ov, &mut hg);
                }
                if hg.len() != 0 {
                    if !self.held_alt.contains_key(&h) {
                        self.held_alt.insert(h, Vector::<u32>::new());
                    }
                    for j in 0..hg.len() {
                        hc = self.tm.or((hg[j] >> 32) as u32, hc);
                    }
                    let alts = self.held_alt.get_mut(&h).unwrap();
                    for j in 0..hg.len() {
                        push_uniq(alts, (hg[j] >> 32) as u32);
                    }
                }
                return self.tm.and(val, hc);
            }
            return val;
        }
        return self.tm.unary(T_REF, r, W_OTHER, false);
    }

    fn deref_pair(self: &mut Self, state: &Vector<u32>, a: u32, b: u32, m: ModuleId, ty: TypeId) (u32, u32) {
        let xa = self.tm.at(a);
        let va = if xa.op == T_REF {
            xa.a
        } else {
            self.deref(state, a, m, ty)
        };
        let xb = self.tm.at(b);
        let vb = if xb.op == T_REF {
            xb.a
        } else {
            self.deref(state, b, m, ty)
        };
        return va, vb;
    }

    fn try_spec_conf(self: &mut Self, d: DefId, m2: ModuleId, t2: TypeId, ghost: bool, cbinds: &mut Vector<u64>) DefId {
        let d2 = self.spec_conf(d, m2, t2, cbinds);
        if d2.node != NODE_NONE && (ghost || self.is_const_fn(d2) && self.ends_k(d2, 0, true)) {
            return d2;
        }
        cbinds.clear_copy();
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn ghost_field_place(self: &Self, cb: &ir::CoreBody, p: &ir::Place) bool {
        if p.proj_len == 0 {
            return false;
        }
        let pj = cb.proj(p.proj_start + p.proj_len - 1);
        if pj.kind != ir::PJ_FIELD || pj.sub == NODE_NONE {
            return false;
        }
        let (dm, dn) = self.decl_of(cb.module, self.proj_base_ty(cb, p, p.proj_len - 1));
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).is_ghost_field(pj.sub);
    }

    pub(module) fn pure_chain(self: &Self, cb: &ir::CoreBody, s: ir::ContractSite, expr: tok::Span) bool {
        let mut stack = Vector::<u32>::new();
        let mut seen = Vector::<bool>::with_capacity(cb.blocks_len());
        seen.resize_default(cb.blocks_len());
        seen.set(s.chain as usize, true);
        stack.push(s.chain);
        for _k in 0..cb.blocks_len() + 1 {
            if stack.len() == 0 {
                return true;
            }
            let blk = stack.pop().unwrap();
            let bb = cb.block(blk);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = cb.stmt(sid);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let p = cb.place(st.place);
                let ld = cb.local(p.base);
                let gv = ir::is_ghost_site(s.kind) && (ld.dkind == ir::LK_GHOST || self.ghost_field_place(cb, &p));
                let own = ld.storage == ir::LS_TEMP || ld.storage == ir::LS_USER && ld.span.start >= expr.start && ld.span.end <= expr.end;
                if p.proj_len != 0 && !gv || !own && !gv {
                    return false;
                }
            }
            if blk == s.check {
                continue;
            }
            let t = bb.term;
            if t.kind == ir::TM_DROP && !(cb.place(t.a).proj_len == 0 && cb.local(cb.place(t.a).base).storage == ir::LS_TEMP) {
                return false;
            }
            if t.kind == ir::TM_CALL && !self.is_const_fn(t.callee) && !self.panics(t.callee) && !self.is_ghost(
                t.callee,
            ) && self.wide_kind(t.callee) == 0 && self.soft_kind(t.callee) == 0 {
                return false;
            }
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP {
                if t.t0 != ir::IR_NONE && !seen[t.t0 as usize] {
                    seen.set(t.t0 as usize, true);
                    stack.push(t.t0);
                }
            } else if t.kind == ir::TM_SWITCH {
                if t.t0 != ir::IR_NONE && !seen[t.t0 as usize] {
                    seen.set(t.t0 as usize, true);
                    stack.push(t.t0);
                }
                for j in t.sw_start..t.sw_start + t.sw_len {
                    let tgt = (cb.switch_pair(j as usize) & 0xFFFFFFFFu64) as u32;
                    if !seen[tgt as usize] {
                        seen.set(tgt as usize, true);
                        stack.push(tgt);
                    }
                }
            }
        }
        return true;
    }

    fn is_slice_elem(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || d.module != self.slice.mid || (d.node & NODE_BODY) != 0 {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let nm = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        return nm == "index" || nm == "get" || nm == "at" || nm == "get_unsafe";
    }

    fn is_from_addr(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || self.pkg().modules.at(d.module as usize).path.as_str() != "std::mem::ptr" {
            return false;
        }
        let a = self.ast_of(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && self.text(
            d.module,
            a.at_const(a.ext_name(d.node)).span,
        ) == "from_addr_mut";
    }

    fn is_slice_len(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || d.module != self.slice.mid || (d.node & NODE_BODY) != 0 {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let sp = a.at_const(a.ext_name(d.node)).span;
        return self.text(d.module, sp) == "len";
    }

    pub(module) fn panics(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        return self.ast_of(d.module).attr_of(d.node, AttrKind::ATTR_NORETURN) != null;
    }

    pub(module) fn exits(self: &Self, d: DefId) bool {
        if !self.panics(d) {
            return false;
        }
        let a = self.ast_of(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_extern();
    }

    pub(module) fn shell_frame(self: &mut Self, cb: &ir::CoreBody, b: &ir::CoreBody, state: &Vector<u32>, r: u32) Vector<
        u32
    > {
        let mut frame = Vector::<u32>::new();
        fill(&mut frame, cb.locals_len() + 1);
        frame.set(cb.locals_len(), state[state.len() - 1]);
        for k in 0..cb.args {
            if k < b.args {
                frame.set((cb.returns + k) as usize, state[(b.returns + k) as usize]);
            }
        }
        if cb.returns == 1 && b.returns == 1 {
            frame.set(0, r);
        }
        return frame;
    }

    fn spec_ref_call(
        self: &mut Self,
        rt: DefId,
        args: &Vector<u32>,
        ep: u32,
        rty_m: ModuleId,
        rty: TypeId,
        binds: &Vector<u64>,
        key_targs_m: ModuleId,
        key_targs: &Vector<TypeId>,
        unfold: bool,
    ) (u32, bool) {
        let rt0 = *self.ast_of(rty_m).type_at(rty);
        let by_ref = rt0.kind == TypeKind::TYPE_REFERENCE;
        let vty = pick(by_ref, rt0.as_data.elem, rty);
        let (w, sg) = self.ty_of(rty_m, vty);
        let mut key = skey_mix(0, rt.module as u64 << 32 | rt.node as u64);
        for g in 0..key_targs.len() {
            let (m2, t2) = self.resolve(key_targs_m, key_targs[g]);
            key = skey_mix(key, self.type_key(m2, t2, 0));
        }
        if self.reads_raw(rt) && ep != NONE {
            key = skey_mix(key, EP_KEY | ep as u64);
        }
        let spec_val = self.tm.call(key, args, w, sg);
        if unfold {
            let ck = rt.module as u64 << 32 | rt.node as u64;
            if !self.unfolding.contains(&ck) {
                let outer = replace(&mut self.subst, binds.clone());
                self.unfolding.push(ck);
                let mut ep_st = self.take_u32();
                ep_st.push(ep);
                self.define(spec_val, rt, args.as_slice(), &ep_st, by_ref);
                self.put_u32(ep_st);
                let _ = self.unfolding.pop();
                self.subst = outer;
            }
        }
        return spec_val, by_ref;
    }

    fn eq_for_ty(self: &mut Self, cm: ModuleId, ty: TypeId, a: u32, b: u32) u32 {
        let bv = if let Some(ev) = self.exact.get(&b) {
            *ev
        } else {
            b
        };
        let (is_simd, _sm, _st, sn, sw, ssg) = self.simd_info(cm, ty);
        let (n_lanes, lw, lsg) = if is_simd && sn > 0 {
            (sn, sw, ssg)
        } else {
            let (is_mask, mn) = self.mask_info(cm, ty);
            if is_mask && mn > 0 {
                (mn, W_BOOL, false)
            } else {
                (0u32, 0u16, false)
            }
        };
        if n_lanes > 0 {
            let mut eq = self.tm.boolean(true);
            for i in 0..n_lanes {
                let la = self.simd_lane(a, i, lw, lsg);
                let lb = self.simd_lane(bv, i, lw, lsg);
                let le = self.tm.cmp(T_EQ, la, lb);
                eq = if i == 0 {
                    le
                } else {
                    self.tm.and(eq, le)
                };
            }
            return eq;
        }
        return self.tm.cmp(T_EQ, a, bv);
    }

    fn eval_call_args_8(
        self: &mut Self,
        b: &ir::CoreBody,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        xs: &mut [u32; 8],
    ) {
        for j in 0..t.args_len {
            xs[j as usize] = self.operand(b, b.module, state, b.oper_arg((t.args_start + j) as usize), false);
        }
    }

    fn check_pure_lemma_dec(self: &mut Self, path: &mut Path, t: &ir::Terminator, dec_node: u32, xs: []u32) {
        let mem = path.state[path.state.len() - 1];
        let v = self.tmpl_eval_slice(dec_node, xs, false, mem, 0);
        if !self.syntactic_descend(&path.pc, v, path.m0) {
            let goal = self.decrease(v, path.m0);
            self.oblige_str(
                &path.pc,
                goal,
                OB_DECREASES << 56 | t.span.start as u64,
                t.span,
                "cannot prove that the 'decreases' measure decreases at this call",
                "it must stay at least 0 and be smaller than at the function's start",
            );
        }
    }

    fn finish_call_ov(self: &mut Self, b: &ir::CoreBody, path: &mut Path, sp: tok::Span) {
        self.ov_apart(&path.pc, sp);
        if self.ov_take.len() != 0 || self.ov_take_sh.len() != 0 {
            let mut tk = self.take_u32();
            tk.extend_copy(&self.ov_take);
            self.lent_take(b, &path.state, &mut path.pc, &tk, sp);
            self.put_u32(tk);
        }
        self.ov_switch();
    }

    pub(module) fn refine_return(self: &mut Self, b: &ir::CoreBody, path: &mut Path, sp: tok::Span) {
        if self.refine == null && self.refine_spec.node == NODE_NONE {
            return;
        }
        let r = if b.returns == 1 {
            self.local_val(b, b.module, &mut path.state, 0)
        } else {
            NONE
        };
        if self.refine != null {
            let ib = self.refine_ref();
            let mut frame = self.shell_frame(ib, b, &path.state, r);
            for q in 0..self.refine_olds.len() {
                frame.set((self.refine_olds[q] >> 32) as usize, (self.refine_olds[q] & 0xFFFFFFFFu64) as u32);
            }
            let none = tok::Span { start: 0, end: 0 };
            self.mem = &path.state;
            let who = pick(self.refine_from_attr, "the refined function's", "the interface's");
            for j in 0..ib.contracts.len() {
                let s = ib.contracts[j];
                if s.kind != CT_ENSURES {
                    continue;
                }
                let outer = replace(&mut self.subst, self.refine_subst.clone());
                let (f, _v) = self.chain(ib, ib.module, s, &frame, &path.pc, true, none);
                self.subst = outer;
                let csp = self.site_span(ib.module, s);
                self.oblige(
                    &path.pc,
                    f,
                    OB_REFINE << 56 | 1 << 48 | j as u64 << 32 | sp.start as u64,
                    sp,
                    format("cannot prove {} 'ensures' at this return", who),
                    format("the clause: {}", self.text(ib.module, csp)),
                );
            }
            self.mem = null;
        }
        if self.refine_spec.node != NODE_NONE && b.returns == 1 && r != NONE {
            let rt = self.refine_spec;
            let rty = b.local(0).ty;
            let mut kt = Vector::<TypeId>::new();
            let ga = self.ast_of(b.owner.module);
            let gs = ga.ext(b.owner.node).function.generics;
            for g in 0..gs.len {
                let gn = ga.list(gs)[g as usize];
                let gty = ga.type_of(gn);
                if gty != TYPE_NONE {
                    kt.push(gty);
                }
            }
            let rargs = self.refine_args.clone();
            let rsubst = self.refine_subst.clone();
            let (spec_val, by_ref) = self.spec_ref_call(
                rt,
                &rargs,
                self.refine_ep,
                b.module,
                rty,
                &rsubst,
                b.owner.module,
                &kt,
                true,
            );
            let rt0 = *self.ast_of(b.module).type_at(rty);
            let vty = pick(by_ref, rt0.as_data.elem, rty);
            let lhs = if by_ref && self.tm.at(r).op == T_REF {
                self.tm.at(r).a
            } else {
                r
            };
            let eq = self.eq_for_ty(b.module, vty, lhs, spec_val);
            let sname = self.fn_name(rt);
            self.oblige(
                &path.pc,
                eq,
                OB_REFINE << 56 | 2 << 48 | sp.start as u64,
                sp,
                format("cannot prove that the return value matches '{}'", sname.as_str()),
                format("'@refines({})' requires the return value to equal the spec function", sname.as_str()),
            );
        }
    }

    fn mutual(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator, ci: u32) {
        let cb = &self.keep_ref().kept.at(ci as usize).body;
        self.note_read(cb.owner);
        let cm = cb.module;
        let a = self.ast_of(cm);
        let name = String::from_str(self.text(cm, a.at_const(a.ext_name(cb.owner.node)).span));
        let mut site = NONE;
        for x in 0..cb.contracts.len() {
            if cb.contracts[x].kind == CT_DECREASES && !self.loop_site(cb, x as u32) {
                site = x as u32;
            }
        }
        if site == NONE {
            self.report(
                OB_DECREASES << 56 | 2 << 40 | t.span.start as u64,
                dc::CANNOT_PROVE_CONTRACT,
                t.span,
                format("'{}' calls back into this function and has no 'decreases' measure", name.as_str()),
                String::new(),
            );
            return;
        }
        let mut frame = Vector::<u32>::new();
        fill(&mut frame, cb.locals_len() + 1);
        let ne = cb.locals_len();
        frame.set(ne, path.state[path.state.len() - 1]);
        for j in 0..t.args_len {
            if cb.returns + j < cb.locals_len() as u32 {
                let x0 = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + j) as usize), false);
                let x = self.implicit_ref(b, t, j, x0);
                frame.set((cb.returns + j) as usize, x);
            }
        }
        self.mem = &path.state;
        let none = tok::Span { start: 0, end: 0 };
        let (_f, v) = self.chain(cb, cm, cb.contracts[site as usize], &frame, &path.pc, true, none);
        self.mem = null;
        if !self.syntactic_descend(&path.pc, v, path.m0) {
            let goal = self.decrease(v, path.m0);
            self.oblige(
                &path.pc,
                goal,
                OB_DECREASES << 56 | 3 << 40 | t.span.start as u64,
                t.span,
                format("cannot prove that the 'decreases' measure decreases at this call of '{}'", name.as_str()),
                String::from_str("it must stay at least 0 and be smaller than the caller's at its start"),
            );
        }
    }

    pub(module) fn call(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        for k in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + k) as usize));
            if op.kind != ir::OP_CONST {
                self.end_links(b, op.data);
            }
        }
        let taken = self.links_of(b, &mut path.state, t, false);
        let ep0 = path.state[path.state.len() - 1];
        let lk = replace(&mut self.links, Vector::<u64>::new());
        let fr0 = self.fr_base.len();
        let ovc = self.ov;
        let (framed, fr_st) = self.frame_call(b, &mut path.state, t);
        if self.omi_lend && t.args_len != 0 && self.may_write(b, t) {
            for j in 0..t.args_len {
                let oid = b.oper_arg((t.args_start + j) as usize);
                let op = b.operand(oid);
                if op.kind == ir::OP_CONST || op.ty == TYPE_NONE || !self.raw_ptr_ty(b.module, op.ty) {
                    continue;
                }
                let pv = self.operand(b, b.module, &mut path.state, oid, false);
                let (rm, rt) = self.resolve(b.module, op.ty);
                let et = self.ast_of(rm).type_at(rt).as_data.elem;
                let ey = *self.ast_of(rm).type_at(et);
                let void = ey.kind == TypeKind::TYPE_BUILTIN && !ey.has_pat() && ey.builtin() == BuiltinType::BT_VOID;
                let sz = pick(void, self.tm.int(Num::one(), self.pw, false), self.size_term(rm, et));
                let g = self.own_cover_sz(pv, sz);
                self.oblige(
                    &path.pc,
                    g,
                    OB_TYPE_INV << 56 | INV_SUB_OMI_CALL_ARG << INV_SUB_SHIFT | j as u64 << 40 | t.span.start as u64,
                    t.span,
                    String::from_str(
                        "cannot prove that this call gets no pointer into the blocks a shared parameter lends",
                    ),
                    String::from_str(
                        "a shared parameter's invariant reads the memory of its blocks, and the callee may write memory through this pointer",
                    ),
                );
            }
        }
        let w0 = self.wpc;
        let s0 = self.wsp;
        self.wpc = &mut path.pc;
        self.wsp = t.span;
        self.call_in(b, path, t);
        self.wpc = w0;
        self.wsp = s0;
        let made = replace(&mut self.links, lk);
        self.links.extend_copy(&made);
        let ep1 = path.state[path.state.len() - 1];
        if ep1 != ep0 && self.slice_alias.len() != 0 {
            for q in 0..self.slice_alias.len() {
                let av = (self.slice_alias[q] >> 32) as u32;
                let sv = (self.slice_alias[q] & 0xFFFFFFFFu64) as u32;
                let mut used = self.sdef.contains_key(&(av as u64 << 32 | ep1 as u64));
                if !used {
                    for j in 0..t.args_len {
                        let oid = b.oper_arg((t.args_start + j) as usize);
                        if b.operand(oid).kind != ir::OP_CONST && self.operand(b, b.module, &mut path.state, oid, false) == av {
                            used = true;
                            break;
                        }
                    }
                }
                if used && !self.sdef.contains_key(&(sv as u64 << 32 | ep1 as u64)) {
                    let nv = self.view_s(av, ep1);
                    self.sdef.insert(sv as u64 << 32 | ep1 as u64, nv);
                }
            }
        }
        if framed {
            self.frame_rec(ep1, ep0, ovc, fr0, fr_st);
        }
        for q in 0..self.links.len() {
            let sv = (self.links[q] & 0xFFFFFFFFu64) as u32;
            if ep1 != ep0 && !taken.contains(&self.links[q]) && !self.sdef.contains_key(&(sv as u64 << 32 | ep1 as u64)) {
                let v0 = self.view_s(sv, ep0);
                self.sdef.insert(sv as u64 << 32 | ep1 as u64, v0);
            }
        }
        let back = self.links.clone();
        self.give_back(b, &mut path.state, &back, false);
    }

    pub(module) fn copied_links(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, ops: &Vector<u32>) {
        for k in 0..ops.len() {
            let op = b.operand(ops[k]);
            if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 {
                continue;
            }
            let v = state[b.place(op.data).base as usize];
            let mut q: usize = 0;
            while q < self.links.len() {
                if (self.links[q] & 0xFFFFFFFFu64) as u32 == v {
                    let pl = (self.links[q] >> 32) as u32;
                    let _ = self.links.swap_remove(q);
                    self.write_place(b, b.module, state, pl, NONE, false);
                } else {
                    q += 1;
                }
            }
        }
    }

    pub(module) fn end_links(self: &mut Self, b: &ir::CoreBody, pl: u32) {
        let mut q: usize = 0;
        while q < self.links.len() {
            if overlaps(b, (self.links[q] >> 32) as u32, pl) {
                let _ = self.links.swap_remove(q);
            } else {
                q += 1;
            }
        }
    }

    pub(module) fn links_of(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, t: &ir::Terminator, all: bool) Vector<
        u64
    > {
        let mut back = Vector::<u64>::new();
        if self.links.len() == 0 {
            return back;
        }
        for j in 0..t.args_len {
            let oid = b.oper_arg((t.args_start + j) as usize);
            if b.operand(oid).kind == ir::OP_CONST {
                continue;
            }
            let x = self.operand(b, b.module, state, oid, all);
            let mut q: usize = 0;
            while q < self.links.len() {
                if (self.links[q] & 0xFFFFFFFFu64) as u32 == x {
                    back.push(self.links[q]);
                }
                q += 1;
            }
        }
        return back;
    }

    pub(module) fn give_back(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, back: &Vector<u64>, all: bool) {
        for q in 0..back.len() {
            let sv = (back[q] & 0xFFFFFFFFu64) as u32;
            let pl = (back[q] >> 32) as u32;
            let ep0 = state[state.len() - 1];
            let view = self.view_s(sv, ep0);
            let (dm, dd) = self.decl_of(b.module, b.place(pl).ty);
            let a = if dd != NODE_NONE && dm == self.vecl.mid && dd == self.vecl.node {
                let nv = self.tm.var(W_OTHER, false);
                self.vdef.insert(nv, view);
                nv
            } else {
                self.arr_of(view)
            };
            self.write_place(b, b.module, state, pl, a, all);
            let ep1 = state[state.len() - 1];
            if ep1 != ep0 {
                for r in 0..self.links.len() {
                    let s2 = (self.links[r] & 0xFFFFFFFFu64) as u32;
                    let k = s2 as u64 << 32 | ep1 as u64;
                    if !self.sdef.contains_key(&k) {
                        let v0 = self.view_s(s2, ep0);
                        self.sdef.insert(k, v0);
                    }
                }
            }
        }
    }

    // Symbolically executes a `TM_CALL` terminator `t` on `path`: handles `PureLemma` template replay,
    // memory/wide/soft-float/allocator/sequence intrinsics, callee `requires`/`decreases`/`no_panic`
    // obligations, footprint-scoped memory havocing, callee `ensures` assumption, and invariant re-checks.
    fn call_in(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        // Phase 1: fast `PureLemma` template instantiation (bypasses full call framing for pure lemmas).
        self.pdef.clear_copy();
        if !self.facts_only && t.intr == ir::CI_NONE && t.callee.node != NODE_NONE && t.recv == TYPE_NONE && t.targs_len == 0 && t.dests_len <= 1 && t.args_len <= 8 && self.subst.len() == 0 && (self.is_lemma(
            t.callee,
        ) || (self.ghost_fn || self.in_ghost) && !self.eager_lazy && t.dests_len == 1 && self.is_ghost(t.callee)) {
            let ck = t.callee.module as u64 << 32 | t.callee.node as u64;
            let pi = if let Some(v) = self.pure_lemmas.get(&ck) {
                if let Some(sp) = self.pure_lemma_rd.get(&ck) {
                    self.replay_tmpl_reads(*sp);
                }
                *v
            } else {
                self.compile_pure_lemma(t.callee, ck)
            };
            if pi != NONE {
                let pl = self.pure_lemma_list[pi as usize];
                let own = t.callee.module == self.owner.module && t.callee.node == self.owner.node;
                let cycle = !own && pl.scc_id != NONE && self.me != NONE && pl.scc_id == self.shared().scc[self.me as usize];
                if pl.arity as u32 == t.args_len && !cycle && (!own || pl.has_dec && path.m0 != NONE) {
                    if pl.is_spec {
                        let r = self.call_value(b, b.module, &mut path.state, t, false);
                        if r != NONE {
                            if own && pl.has_dec {
                                let mut xs: [u32; 8] = [0; 8];
                                self.eval_call_args_8(b, &mut path.state, t, &mut xs);
                                self.check_pure_lemma_dec(path, t, pl.dec_node, xs[0..t.args_len as usize]);
                            }
                            self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), r, false);
                            return;
                        }
                    } else {
                        let mut xs: [u32; 8] = [0; 8];
                        self.eval_call_args_8(b, &mut path.state, t, &mut xs);
                        let mem = path.state[path.state.len() - 1];
                        if own && pl.has_dec {
                            self.check_pure_lemma_dec(path, t, pl.dec_node, xs[0..t.args_len as usize]);
                        }
                        if !self.in_ghost || pl.ends {
                            for j in pl.ens_st..pl.ens_st + pl.ens_n {
                                let fe = self.tmpl_eval_slice(
                                    self.pure_lemma_ens[j as usize],
                                    xs[0..t.args_len as usize],
                                    true,
                                    mem,
                                    0,
                                );
                                if fe != NONE {
                                    path.pc.push(fe);
                                }
                            }
                        }
                        return;
                    }
                }
            }
        }

        // Phase 2: built-in intrinsic/stdlib call models (`mem_copy`, `mem_compare`, `wide_op`, soft-float, `alloc`/`dealloc`, `sq_effect`).
        self.pure_body = false;
        if t.intr != ir::CI_NONE && self.mem_copy(b, path, t) {
            return;
        }
        if self.mem_compare(b, path, t) {
            return;
        }
        if self.wide_kind(t.callee) != 0 {
            let key = OB_OVERFLOW << 56 | 1 << 39 | t.span.start as u64;
            let ovf = self.ovf;
            if self.wide_mut_op(b, b.module, &mut path.state, &mut path.pc, t, false, ovf, key, t.span) {
                return;
            }
            let r = self.wide_op(b, b.module, &mut path.state, &mut path.pc, t, false, ovf, key, t.span);
            if r != NONE {
                self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), r, false);
                return;
            }
        }
        if self.soft_kind(t.callee) != 0 {
            let r = self.soft_op(b, b.module, &mut path.state, t, false);
            if r != NONE {
                self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), r, false);
                return;
            }
        }
        if self.unal_kind(t.callee) != 0 {
            let r = self.unal_read(b, b.module, &mut path.state, &path.pc, t, false);
            if r != NONE {
                self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), r, false);
                return;
            }
            if self.unal_write(b, path, t) {
                return;
            }
        }
        self.begin_ov_step(b, &path.state);
        let ghost_callee = self.is_ghost(t.callee) && !(self.is_lemma(t.callee) && self.mentions_owns(t.callee));
        self.inv_call(b, path, t);
        if self.is_forget(t.callee) {
            self.clear_ov_take();
        }
        let esc0 = self.esc.len();
        let aesc0 = self.aesc.len();
        let ak = self.alloc_call(t.callee);
        let mut asize = NONE;
        let mut aold = NONE;
        let mut adir: u32 = 0;
        let mut aprod = NONE;
        if ak == AK_DEALLOC && t.args_len >= 2 && !self.ghost_fn {
            let opid = b.oper_arg((t.args_start + 1) as usize);
            let op = b.operand(opid);
            let y = *self.ast_of(b.module).type_at(op.ty);
            if op.ty != TYPE_NONE && y.kind == TypeKind::TYPE_POINTER && self.mi_type(b.module, y.as_data.elem) {
                let r = self.operand(b, b.module, &mut path.state, opid, false);
                self.mi_close_at(b, &path.state, r);
                if !self.mi_wrote.contains(&r) {
                    let old = self.deref(&path.state, r, b.module, y.as_data.elem);
                    self.mi_open(r, b.module, y.as_data.elem, old, &path.state);
                }
                let mut kept = Vector::<u32>::new();
                for q in 0..self.mi_dirty.len() / 3 {
                    if self.mi_dirty[3 * q] != r {
                        kept.extend_from_slice(self.mi_dirty[3 * q..3 * q + 3]);
                    }
                }
                self.mi_dirty = kept;
            }
        }
        if ak == AK_ALLOC && t.args_len >= 2 {
            asize = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            aprod = self.size_product(&path.pc, asize);
        } else if ak == AK_REALLOC && t.args_len >= 4 {
            asize = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 3) as usize), false);
            aprod = self.size_product(&path.pc, asize);
            let pv = self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false);
            let mut et = TYPE_NONE;
            aold = self.block_of_ptr(b, &path.state, pv, &mut et);

            if aold != NONE && et != TYPE_NONE {
                let k = self.widened(self.size_term(b.module, et), W_INT, true);
                let lo = self.seq_len(aold);
                let ob = self.tm.arith(T_MUL, lo, k, W_INT, true);
                let sz = self.widened(asize, W_INT, true);
                let st = self.tm.at(asize);
                let ek = self.size_term(b.module, et);
                let x = if st.op == T_MUL && (st.a == ek || st.b == ek) {
                    self.widened(pick(st.a == ek, st.b, st.a), W_INT, true)
                } else {
                    self.product_count(aprod, k)
                };
                if sz != NONE {
                    let up = if x != NONE {
                        self.tm.cmp(T_LE, lo, x)
                    } else {
                        self.tm.cmp(T_LE, ob, sz)
                    };
                    adir = if self.holds_within(&path.pc, up, STAGE_STEPS) {
                        1
                    } else if self.holds_within(&path.pc, self.tm.not(up), STAGE_STEPS) {
                        2
                    } else {
                        0
                    };
                }
            }
        }
        if self.in_ghost || self.no_panic || self.facts_on {
            self.bounds_check(b, path, t);
        }
        if self.sq_effect(b, path, t) {
            return;
        }
        if t.dests_len == 1 {
            let mut r = self.secret_op(b, b.module, &mut path.state, &mut path.pc, t, false);
            if r == NONE {
                r = self.float_call(b, b.module, &mut path.state, t, false);
            }
            if r == NONE {
                r = self.simd_call(b, b.module, &mut path.state, &mut path.pc, t, false, false);
            }
            if r != NONE {
                self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), r, false);
                return;
            }
        }
        let d = t.callee;
        let tv = self.trigger_value(b, b.module, &mut path.state, t, false);
        if tv != NONE {
            self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), tv, false);
            return;
        }
        let mut prb = self.take_u32();
        let mut prb_ref = self.take_u32();
        let mut shg = self.take_u32();
        if self.in_ghost && self.panics(d) {
            let f = self.tm.boolean(false);
            self.oblige(
                &path.pc,
                f,
                OB_GHOST << 56 | 2 << 53 | t.span.start as u64,
                t.span,
                format("cannot prove that ghost code does not panic here"),
                String::from_str("ghost code never runs: each of its checks is an obligation"),
            );
        } else if self.no_panic && self.panics(d) && !self.exits(d) {
            let f = self.tm.boolean(false);
            self.oblige(
                &path.pc,
                f,
                OB_PANIC << 56 | 2 << 53 | t.span.start as u64,
                t.span,
                format("cannot prove that this panic is unreachable"),
                String::from_str(NO_PANIC_NOTE),
            );
        }
        let sk = self.sq_kind(b, b.module, t);
        let ghost = self.is_ghost(d);
        let reads = ghost || sk == VK_LEN || sk == VK_SLEN || sk == VK_SPTR;
        let arecv = if t.args_len != 0 && self.autoref(b, b.module, t, 0) {
            let p0 = b.place(b.operand(b.oper_arg(t.args_start as usize)).data);
            let rp = b.operand(b.oper_arg(t.args_start as usize)).data;
            if (ak != AK_NONE || self.borrow_ends(b, t)) && self.field_path(b, &p0, p0.proj_len) {
                rp
            } else if self.elem_call(b, t) {
                rp
            } else {
                NONE
            }
        } else {
            NONE
        };
        // Phase 3: evaluate call arguments, record mut-ref/escape effects, and check `no_panic` / termination rules.
        for j in 0..t.args_len {
            let oid = b.oper_arg((t.args_start + j) as usize);
            let op = b.operand(oid);
            if j == 0 && arecv != NONE {
                continue;
            }
            if self.cell_read(b, t, j) {} else if self.autoref(b, b.module, t, j) && !reads && !self.shared_read(
                b,
                t,
                j,
            ) {
                let pl = b.place(op.data);
                if !self.raw_reach(b, b.module, &mut path.state, &pl) {
                    let pr = self.place_ref(b, b.module, &mut path.state, &pl);
                    self.shared_target(b, &path.state, t, j, pr, &mut shg);
                    if pr != NONE && self.tm.at(pr).op == T_MREF && self.param_reborrow(b, t, pr) {
                        prb.push(self.ref_target(pr));
                    } else {
                        self.borrow_reach(b, b.module, &mut path.state, &pl);
                        self.collect_pref(pr, &mut prb_ref);
                        if self.chain_only[pl.base as usize] {
                            self.copen.push(pl.base as u64 << 32 | path.blk as u64);
                        }
                    }
                }
            } else if !reads && op.kind != ir::OP_CONST && !self.shared_read(b, t, j) && !(b.place(op.data).proj_len == 0 && self.scoped[b.place(
                op.data,
            ).base as usize]) {
                let v = self.operand(b, b.module, &mut path.state, oid, false);
                self.shared_target(b, &path.state, t, j, v, &mut shg);
                if v != NONE && self.tm.at(v).op == T_MREF && self.param_reborrow(b, t, v) {
                    prb.push(self.ref_target(v));
                } else {
                    self.leak(v);
                    self.collect_pref(v, &mut prb_ref);
                }
            }
        }
        let cid = self.call_seq + 1;
        self.call_dom = NONE;
        let r0 = self.call_value(b, b.module, &mut path.state, t, false);
        let dm = self.call_dom;
        self.own_check(&mut path.pc, t.span);
        let r = if t.dests_len == 1 && self.tm.at(r0).op == T_VAR {
            self.eta(b.module, b.place(b.dest_arg(t.dests_start as usize)).ty, r0, 0)
        } else {
            r0
        };
        if t.dests_len == 1 && r != NONE && self.tm.at(r).op == T_AGG && self.tm.at(r).b == 2 {
            let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
            if self.is_str_ty(b.module, dty) {
                let rx = self.tm.at(r);
                let (ptr, len) = (self.tm.args[rx.a as usize], self.tm.args[(rx.a + 1) as usize]);
                self.str_view_from_parts(b, b.module, &path.state, r, ptr, len);
            }
        }
        let borrow_one = t.dests_len == 1 && self.ast_of(b.module).type_at(
            b.place(b.dest_arg(t.dests_start as usize)).ty,
        ).kind == TypeKind::TYPE_POINTER && self.one_borrow(b, t);
        let st_w = (self.has_st_inv || self.st_list.len() != 0) && self.may_write_static(b, t);
        let pure = self.reads_only(d, 0) || !self.may_write(b, t) && !st_w && (!ghost || self.tm.at(r).op == T_CALL || self.is_const_fn(
            d,
        ) && self.tm.at(r).op != T_VAR);
        let own = d.module == b.owner.module && d.node == b.owner.node;
        let c = if own {
            d
        } else {
            self.contract_of(d)
        };
        let cbp = if d.node == NODE_NONE {
            Option::<&ir::CoreBody>::None
        } else if own {
            Some(b)
        } else {
            self.contract_body(c)
        };
        let cdm = c.module;
        if self.no_panic && !self.in_ghost && self.chain_depth == 0 && !ghost && !self.proves_no_panic(d, c) && !self.panics(
            d,
        ) && !self.index_call(b, t) {
            let w = self.may_panic_fn(d, 0);
            if w != 0 {
                let f = if dm != NONE && (self.may_panic_calls(d) == 0 || self.soft_check_k != 0 && d.module == self.wflt.mid) {
                    dm
                } else {
                    self.tm.boolean(false)
                };
                let nm = self.fn_name(d);
                let (wm, wsp) = self.mp_why[(w - 1) as usize];
                let at = String::from_str(self.text(wm, wsp));
                self.oblige(
                    &path.pc,
                    f,
                    OB_PANIC << 56 | 5 << 53 | t.span.start as u64,
                    t.span,
                    format("cannot prove that '{}' does not panic at this call", nm.as_str()),
                    format(
                        "'{}' states no contract and may panic at '{}': give it a contract, or state a 'panics if' that holds here",
                        nm.as_str(),
                        at.as_str(),
                    ),
                );
            }
        }
        let ci = self.kept_index(d);
        let scc = &self.shared().scc;
        let cycle = !own && ci != NONE && self.me != NONE && scc[ci as usize] != NONE && scc[ci as usize] == scc[self.me as usize] && !self.exhaustive(
            d,
        );
        if self.ghost_fn && (own || cycle) && !self.has_fn_dec(b) {
            self.report(
                OB_DECREASES << 56 | 4 << 40 | t.span.start as u64,
                dc::CANNOT_PROVE_CONTRACT,
                t.span,
                format("this call recurses: a spec function or a lemma that does needs a 'decreases' measure"),
                String::from_str("ghost code must end"),
            );
        } else if self.fn_dec && cycle {
            self.mutual(b, path, t, ci);
        }
        let ref_rt = if !own && !ghost && t.dests_len == 1 {
            let rt0 = self.refines_target(d);
            if rt0.node != NODE_NONE && self.is_spec_body(rt0) && (c.module == rt0.module && c.node == rt0.node || !self.has_clause(
                rt0,
                CT_REQUIRES,
            )) {
                rt0
            } else {
                DefId { module: 0, node: NODE_NONE }
            }
        } else {
            DefId { module: 0, node: NODE_NONE }
        };
        let mut ref_xs = self.take_u32();
        let ref_ep0 = path.state[path.state.len() - 1];
        if ref_rt.node != NODE_NONE {
            for j in 0..t.args_len {
                let oid = b.oper_arg((t.args_start + j) as usize);
                let x = self.operand(b, b.module, &mut path.state, oid, false);
                ref_xs.push(self.implicit_ref(b, t, j, x));
            }
        }
        let has_req = self.has_clause(c, CT_REQUIRES) || (self.no_panic || self.in_ghost) && self.has_clause(
            c,
            CT_PANICS,
        );
        if cbp.is_none() && has_req {
            self.report(
                OB_REQUIRES << 56 | t.span.start as u64,
                dc::CANNOT_PROVE_CONTRACT,
                t.span,
                format("cannot prove the 'requires' of this call: the callee's lowering is not available"),
                String::new(),
            );
        }
        let has_cb_contracts = switch cbp {
            Some(cb0) => cb0.contracts.len() != 0,
            None => false,
        };
        // Phase 4: discharge callee `requires`/`decreases`, havoc mutated refs/memory per footprint, and assume `ensures`.
        if has_cb_contracts {
            let cb = cbp.unwrap();
            let cm = cdm;
            let mut frame = self.take_u32();
            fill(&mut frame, cb.locals_len() + 1);
            let ne = cb.locals_len();
            frame.set(ne, path.state[path.state.len() - 1]);
            let mut unnamed = self.take_u64();
            for j in 0..t.args_len {
                if cb.returns + j < cb.locals_len() as u32 {
                    let oid = b.oper_arg((t.args_start + j) as usize);
                    let x = if self.autoref(b, b.module, t, j) {
                        let pl = b.place(b.operand(oid).data);
                        if pl.proj_len == 0 && self.tracked[pl.base as usize] {
                            let _ = self.local_val(b, b.module, &mut path.state, pl.base);
                            self.tm.make0(T_MREF, pl.base, 0, W_OTHER, false)
                        } else {
                            let pr = self.place_ref(b, b.module, &mut path.state, &pl);
                            if pr != NONE {
                                pr
                            } else {
                                let pd = b.operand(oid).data;
                                unnamed.push((cb.returns + j) as u64 << 32 | pd as u64);
                                let v = self.read_place(b, b.module, &mut path.state, pd, false);
                                self.tm.unary(T_REF, v, W_OTHER, false)
                            }
                        }
                    } else {
                        let x0 = self.operand(b, b.module, &mut path.state, oid, false);
                        let x1 = self.implicit_ref(b, t, j, x0);
                        let op = b.operand(oid);
                        let aty = if op.kind == ir::OP_CONST {
                            op.ty
                        } else if b.place(op.data).proj_len == 0 {
                            b.local(b.place(op.data).base).ty
                        } else {
                            b.place(op.data).ty
                        };
                        self.share_arg(
                            b.module,
                            aty,
                            cm,
                            cb.local(cb.returns + j).ty,
                            x1,
                            &mut path.state,
                            &mut path.pc,
                        )
                    };
                    frame.set((cb.returns + j) as usize, x);
                }
            }
            if cb.returns == 1 && t.dests_len == 1 {
                frame.set(0, r);
            }
            let mut binds = self.take_u64();
            self.contract_binds(b, b.module, t, c, &mut binds);
            let outer = replace(&mut self.subst, binds);
            self.mem = &path.state;
            for j in 0..cb.contracts.len() {
                let s = cb.contracts[j];
                if (s.kind == CT_OLD || s.kind == CT_OLD_RUN) && s.value != ir::IR_NONE {
                    let (_f, v) = self.chain(cb, cm, s, &frame, &path.pc, true, t.span);
                    let o = cb.place(cb.operand(s.value).data).base;
                    if v != NONE {
                        frame.set(o as usize, v);
                    }
                }
            }
            let mut np_cond = NONE;
            let track_np = self.facts_on && !self.in_ghost && self.chain_depth == 0 && b as *const ir::CoreBody == self.b && !own && !ghost && cb.blocks_len() <= 128 && path.blk <= ir::FACT_CALL_MASK && self.has_clause(
                c,
                CT_PANICS,
            ) && inl::std_bounds_kind(self.pkg(), d, t.args_len) == ir::SBK_NONE && d.node != NODE_NONE && (d.node & NODE_BODY) == 0 && self.ast_of(
                d.module,
            ).at_const(d.node).kind == NodeKind::NODE_FUNCTION && self.ast_of(d.module).attr_of(
                d.node,
                AttrKind::ATTR_TRUSTED,
            ) == null && !self.ast_of(d.module).ext(d.node).function.is_extern() && self.kept_index(d) != NONE;
            let np_nf0 = self.failed.len();
            let np_proved = self.no_panic && (self.pan_cond == NONE || self.tm.is_false(self.pan_cond)) && self.chain_depth == 0;
            for j in 0..cb.contracts.len() {
                let s = cb.contracts[j];
                if s.kind == CT_REQUIRES {
                    let (f, _v) = self.chain(cb, cm, s, &frame, &path.pc, true, t.span);
                    self.ov_name(f, SRC_REQ | j as u32);
                    if track_np && !np_proved && f != NONE {
                        np_cond = if np_cond == NONE {
                            f
                        } else {
                            self.tm.and(np_cond, f)
                        };
                    }
                    if let Some(example) = self.oblige_core(
                        &path.pc,
                        f,
                        OB_REQUIRES << 56 | t.span.start as u64 << 16 | j as u64,
                        t.span,
                        "cannot prove the 'requires' at this call",
                    ) {
                        let name = self.text(
                            d.module,
                            self.ast_of(d.module).at_const(self.ast_of(d.module).ext_name(d.node)).span,
                        );
                        let csp = self.site_span(cm, s);
                        self.report2(
                            OB_REQUIRES << 56 | t.span.start as u64 << 16 | j as u64,
                            dc::CANNOT_PROVE_CONTRACT,
                            t.span,
                            format("cannot prove the 'requires' of '{}' at this call", name),
                            format("the clause: {}", self.text(cm, csp)),
                            example,
                        );
                    }
                } else if s.kind == CT_PANICS && (self.in_ghost || self.no_panic && self.chain_depth == 0 || track_np) {
                    let (f, _v) = self.chain(cb, cm, s, &frame, &path.pc, true, t.span);
                    let nf = self.tm.not(f);
                    if track_np && !np_proved && nf != NONE {
                        np_cond = if np_cond == NONE {
                            nf
                        } else {
                            self.tm.and(np_cond, nf)
                        };
                    }
                    if self.in_ghost || self.no_panic && self.chain_depth == 0 {
                        let pkey = pick(self.in_ghost, OB_GHOST, OB_PANIC) << 56 | 3 << 53 | t.span.start as u64 << 16 | j as u64;
                        if let Some(example) = self.oblige_core(
                            &path.pc,
                            nf,
                            pkey,
                            t.span,
                            "cannot prove that this call does not panic",
                        ) {
                            let name = self.text(
                                d.module,
                                self.ast_of(d.module).at_const(self.ast_of(d.module).ext_name(d.node)).span,
                            );
                            let csp = self.site_span(cm, s);
                            self.report2(
                                pkey,
                                dc::CANNOT_PROVE_CONTRACT,
                                t.span,
                                format("cannot prove that '{}' does not panic at this call", name),
                                format("the clause: {}", self.text(cm, csp)),
                                example,
                            );
                        }
                    }
                } else if s.kind == CT_DECREASES && own && !self.loop_site(cb, j as u32) {
                    let (_f, v) = self.chain(cb, cm, s, &frame, &path.pc, true, t.span);
                    if !self.syntactic_descend(&path.pc, v, path.m0) {
                        let goal = self.decrease(v, path.m0);
                        self.oblige_str(
                            &path.pc,
                            goal,
                            OB_DECREASES << 56 | t.span.start as u64,
                            t.span,
                            "cannot prove that the 'decreases' measure decreases at this call",
                            "it must stay at least 0 and be smaller than at the function's start",
                        );
                    }
                }
            }
            if track_np {
                let fid = ir::FACT_CALL_NOPANIC | path.blk;
                if np_proved {
                    if !self.cost_on && !self.chk_dead.contains_key(&fid) {
                        if self.failed.len() == np_nf0 && !self.over {
                            self.chk_ok.insert(fid, true);
                        } else {
                            let _ = self.chk_ok.remove(&fid);
                            self.chk_dead.insert(fid, true);
                        }
                    }
                } else if np_cond != NONE {
                    if self.body_ref().quants.len() != 0 && self.wsimd.node != NODE_NONE && d.module == self.wsimd.mid {
                        self.note_proved(true, fid, self.fact_holds(&path.pc, np_cond, FACT_STEPS, false));
                    } else {
                        self.note_check(true, fid, &path.pc, np_cond);
                    }
                }
            }
            self.mem = null;
            let ep_pre = path.state[path.state.len() - 1];
            if !pure && !ghost {
                let local_mut_base = self.local_mut_call(b, t);
                if local_mut_base != NONE {
                    self.forget(b, b.module, &mut path.state, local_mut_base);
                } else {
                    self.alloc_event(b, path, t, ak, arecv);
                }
                self.forget_all(b, &mut path.state, &prb);
                self.forget_refs(b, &mut path.state, &prb_ref);
                self.ghosts_back(b, &mut path.state, &shg);
            }
            let ne2 = cb.locals_len();
            frame.set(ne2, path.state[path.state.len() - 1]);
            for q in 0..unnamed.len() {
                let v = self.read_place(b, b.module, &mut path.state, (unnamed[q] & 0xFFFFFFFFu64) as u32, false);
                frame.set((unnamed[q] >> 32) as usize, self.tm.unary(T_REF, v, W_OTHER, false));
            }
            let wm = if self.is_ghost(d) {
                0u64
            } else {
                self.param_writes(d, cb)
            };
            for l in cb.returns..cb.returns + cb.args {
                if l - cb.returns >= 64 || (wm >> (l - cb.returns) as u64 & 1) != 0 {
                    self.forget(cb, cm, &mut frame, l);
                }
            }
            self.mem = &path.state;
            if !ghost_callee && !self.facts_only {
                self.finish_call_ov(b, path, t.span);
            }
            let co = replace(&mut self.chain_ovf, OVF_EXACT);
            let cp0 = replace(&mut self.clone_pre, pick(self.iface_method(d, &self.wclone) == "clone", ep_pre, NONE));
            for j in 0..cb.contracts.len() {
                let s = cb.contracts[j];
                if s.kind == CT_ENSURES && (!self.in_ghost || self.total(d) || self.ends(d, 0)) {
                    let (f, _v) = self.chain(cb, cm, s, &frame, &path.pc, true, t.span);
                    if self.facts_only && Prover::is_bool_calls_only(&self.tm, f, 0) {
                        continue;
                    }
                    self.ens_variants(f, self.tm.boolean(true), 0);
                    self.view_defs(f, 0);
                    self.ma_defs(f, r, 0);
                    path.pc.push(f);
                    if !ghost_callee && !self.facts_only {
                        self.src_mark(f, SRC_RES);
                        self.sh_give(f);
                    }
                    if borrow_one {
                        self.ptr_defs(b, &path.state, f, r, 0);
                    }
                }
            }
            if self.pdef.len() != 0 {
                self.pdef_esc = esc0 as u64 << 32 | aesc0 as u64;
            }
            self.chain_ovf = co;
            self.clone_pre = cp0;
            self.mem = null;
            let used_binds = replace(&mut self.subst, outer);
            self.put_u64(used_binds);
            self.put_u64(unnamed);
            self.put_u32(frame);
        } else if !pure && !ghost {
            self.alloc_event(b, path, t, ak, arecv);
            self.forget_all(b, &mut path.state, &prb);
            self.forget_refs(b, &mut path.state, &prb_ref);
            self.ghosts_back(b, &mut path.state, &shg);
        }
        self.put_u32(prb);
        self.put_u32(prb_ref);
        self.put_u32(shg);
        if self.ov_col == NONE && !ghost_callee && !self.facts_only {
            self.finish_call_ov(b, path, t.span);
        }
        if (self.ghost_blk || self.soft_check_k != 0) && self.call_outs_id == cid {
            self.write_outs(b, b.module, &mut path.state, t, false);
        }
        if ref_rt.node != NODE_NONE && r != NONE {
            self.note_read(ref_rt);
            let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
            let mut rbinds = self.take_u64();
            self.contract_binds(b, b.module, t, ref_rt, &mut rbinds);
            let mut kt = Vector::<TypeId>::new();
            for j in 0..t.targs_len {
                kt.push(b.targ_pool[(t.targs_start + j) as usize]);
            }
            let hidden = self.ast_of(ref_rt.module).attr_of(ref_rt.node, AttrKind::ATTR_OPAQUE) != null && !self.reveal.contains(
                &(ref_rt.module as u64 << 32 | ref_rt.node as u64),
            );
            let (spec_val, by_ref) = self.spec_ref_call(
                ref_rt,
                &ref_xs,
                ref_ep0,
                b.module,
                dty,
                &rbinds,
                b.module,
                &kt,
                !hidden,
            );
            self.put_u64(rbinds);
            let dt0 = *self.ast_of(b.module).type_at(dty);
            let vty = pick(by_ref, dt0.as_data.elem, dty);
            let lhs = if by_ref && self.tm.at(r).op == T_REF {
                self.tm.at(r).a
            } else {
                r
            };
            let teq = self.tm.cmp(T_EQ, lhs, spec_val);
            path.pc.push(teq);
            let feq = self.eq_for_ty(b.module, vty, lhs, spec_val);
            if feq != teq {
                path.pc.push(feq);
            }
        }
        // Phase 5: write destination local(s), track fresh allocations/counters, and invalidate consumed invariant locals.
        self.put_u32(ref_xs);
        if t.dests_len == 1 {
            self.write_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), r, false);
            if r != NONE && !ghost_callee {
                self.tflag_set(r, TF_RES_OF);
            }
        } else {
            for j in t.dests_start..t.dests_start + t.dests_len {
                self.write_place(b, b.module, &mut path.state, b.dest_arg(j as usize), NONE, false);
            }
        }
        self.st_report(&path.pc, t.span);
        if (ak == AK_ALLOC || ak == AK_REALLOC) && t.dests_len == 1 {
            let rv = self.read_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), false);
            if ak == AK_ALLOC && !self.mi_fresh.contains(&rv) {
                self.mi_fresh.push(rv);
            }
            self.fresh_apart(&mut path.pc, rv);
            self.alloc_of.insert(rv, self.alloc_rec.len() as u32);
            self.alloc_rec.push(ak);
            self.alloc_rec.push(asize);
            self.alloc_rec.push(aold);
            self.alloc_rec.push(adir);
            self.alloc_rec.push(aprod);
        }
        if t.dests_len == 1 && !self.ghost_fn {
            let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
            let y = *self.ast_of(b.module).type_at(dty);
            if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && r != NONE && (self.tm.at(
                r,
            ).op == T_VAR || self.tm.at(r).op == T_CALL) && !self.sref.contains(&r) {
                self.sref.push(r);
            }
            if y.kind == TypeKind::TYPE_REFERENCE && self.inv_here(b.module, y.as_data.elem) {
                let rv = self.read_place(b, b.module, &mut path.state, b.dest_arg(t.dests_start as usize), false);
                let v = self.deref(&path.state, rv, b.module, y.as_data.elem);
                let ov0 = replace(&mut self.ov, OV_VALUE);
                let f = self.inv_of(b.module, y.as_data.elem, v, &path.state);
                self.ov = ov0;
                if f != NONE {
                    path.pc.push(f);
                }
            }
        }
        self.inv_called(b, path, t);
        self.ov_end();
        if !self.ghost_fn && t.args_len != 0 && self.ctr_tmp.len() != 0 {
            let aop = self.atomic_op(t.callee);
            let op0 = b.operand(b.oper_arg(t.args_start as usize));
            if aop != 255 && aop != 9 && op0.kind != ir::OP_CONST && b.place(op0.data).proj_len == 0 {
                if let Some(cpl) = self.ctr_tmp.get(&b.place(op0.data).base) {
                    let cpi = *cpl;
                    let cplace = b.place(cpi);
                    let (cty, cfi) = self.counter_place(b, b.module, &cplace, false);
                    let cp = self.read_prefix(b, b.module, &mut path.state, &cplace, cplace.proj_len - 2, false);
                    let arg1 = if t.args_len > 1 {
                        self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 1) as usize), false)
                    } else {
                        NONE
                    };
                    let arg2 = if t.args_len > 2 {
                        self.operand(b, b.module, &mut path.state, b.oper_arg((t.args_start + 2) as usize), false)
                    } else {
                        NONE
                    };
                    let tr = self.tm.boolean(true);
                    let (o, n, d, g) = if aop == CS_ADD || aop == CS_SUB {
                        let (w, sg) = (self.tm.at(r).w, self.tm.at(r).sg);
                        (r, self.tm.arith(pick(aop == CS_ADD, T_ADD, T_SUB), r, arg1, w, sg), arg1, tr)
                    } else if aop == CS_CAS {
                        (arg1, arg2, NONE, r)
                    } else {
                        (NONE, arg1, NONE, tr)
                    };
                    self.count_step(
                        b,
                        b.module,
                        &mut path.state,
                        &mut path.pc,
                        cty,
                        cfi,
                        cp,
                        o,
                        n,
                        d,
                        g,
                        aop,
                        t.span,
                        1 << 38 | t.span.start as u64,
                    );
                }
            }
        }
        self.inv_lent(b, path, t);
        if self.inv_locs.len() != 0 && !ghost_callee {
            for j in 0..t.args_len {
                let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 || self.autoref(b, b.module, t, j) {
                    continue;
                }
                let l = b.place(op.data).base;
                let lt = b.local(l).ty;
                if self.inv_locs.contains(&l) && self.ast_of(b.module).type_at(lt).kind != TypeKind::TYPE_REFERENCE && self.inv_owns(
                    b.module,
                    lt,
                ) {
                    path.state.set(l as usize, NONE);
                }
            }
        }
        if self.borrow_ends(b, t) {
            self.esc.truncate_copy(esc0);
            self.aesc.truncate_copy(aesc0);
        }
    }

    fn ptr_defs(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, f: u32, r: u32, depth: u32) {
        let x = self.tm.at(f);
        if x.op == T_AND && depth < 4 {
            self.ptr_defs(b, state, x.a, r, depth + 1);
            self.ptr_defs(b, state, x.b, r, depth + 1);
            return;
        }
        let (g, e) = if x.op == T_OR && self.eq_part(x.b) != NONE {
            (self.tm.not(x.a), self.eq_part(x.b))
        } else if x.op == T_OR && self.eq_part(x.a) != NONE {
            (self.tm.not(x.b), self.eq_part(x.a))
        } else {
            (self.tm.boolean(true), f)
        };
        let ex = self.tm.at(e);
        if ex.op != T_EQ || ex.a != r && ex.b != r {
            return;
        }
        let p = pick(ex.a == r, ex.b, ex.a);
        let (tg, _i, _blk, val) = self.ptr_target(b, state, p, NONE);
        if tg != NONE && val != NONE && self.pdef.len() < 4 {
            self.pdef.push(g as u64 << 32 | p as u64);
        }
    }

    fn ma_defs(self: &mut Self, f: u32, r: u32, depth: u32) {
        let x = self.tm.at(f);
        if x.op == T_AND && depth < 4 {
            self.ma_defs(x.a, r, depth + 1);
            self.ma_defs(x.b, r, depth + 1);
            return;
        }
        if x.op == T_EQ && (x.a == r || x.b == r) {
            let p = pick(x.a == r, x.b, x.a);
            if self.ma_base.contains_key(&p) || self.member_elem(p).0 != NONE {
                self.ma_res.insert(r, p);
            }
        }
    }

    const fn eq_part(self: &Self, f: u32) u32 {
        let x = self.tm.at(f);
        if x.op == T_EQ {
            return f;
        }
        if x.op == T_AND && self.tm.at(x.b).op == T_EQ {
            return x.b;
        }
        if x.op == T_AND && self.tm.at(x.a).op == T_EQ {
            return x.a;
        }
        return NONE;
    }

    pub(module) fn ptr_split(self: &mut Self, b: &ir::CoreBody, path: Path, me: u32, t: &ir::Terminator) {
        let defs = replace(&mut self.pdef, Vector::<u64>::new());
        let (e0, a0) = ((self.pdef_esc >> 32) as usize, (self.pdef_esc & 0xFFFFFFFFu64) as usize);
        let g = (defs[0] >> 32) as u32;
        let dest = b.dest_arg(t.dests_start as usize);
        for side in 0..2 {
            if side == 1 && self.tm.is_true(g) {
                break;
            }
            let c = if side == 0 {
                g
            } else {
                self.tm.not(g)
            };
            let nc = self.tm.not(c);
            let refute = if self.tm.is_true(g) {
                false
            } else if self.facts_only {
                self.fact_holds(&path.pc, nc, SPLIT_STEPS, false)
            } else {
                self.holds_within(&path.pc, nc, SPLIT_STEPS)
            };
            if self.tm.is_false(c) || path.pc.contains(&nc) || refute {
                continue;
            }
            let mut q = self.take_path_copy(&path);
            if !self.tm.is_true(c) && !q.pc.contains(&c) {
                q.pc.push(c);
            }
            let mut p = NONE;
            for d in defs.iter() {
                let dg = (*d >> 32) as u32;
                if dg == c || self.tm.is_true(dg) {
                    p = (*d & 0xFFFFFFFFu64) as u32;
                }
            }
            if p != NONE {
                let (tg, _i, blk, _val) = self.ptr_target(b, &q.state, p, NONE);
                if tg != NONE {
                    q.esc.truncate_copy(e0);
                    q.aesc.truncate_copy(a0);
                    if blk {
                        self.own_exp.set(self.ref_target(tg) as usize, true);
                    } else if !q.aesc.contains(&tg) {
                        q.aesc.push(tg);
                    }
                    self.write_place(b, b.module, &mut q.state, dest, p, false);
                }
            }
            self.enter(b, q, me, t.t0);
        }
        self.put_path(path);
    }

    pub(module) const fn slot_lent(self: &Self, b: &ir::CoreBody, sl: u32, lmem: &Vector<u32>) bool {
        if self.esc.contains(&sl) {
            return true;
        }
        for l in b.returns..b.returns + b.args {
            if self.slot_of[l as usize] == sl && lmem.contains(&l) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn borrow_ends(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        for j in t.dests_start..t.dests_start + t.dests_len {
            if !self.frozen(b.module, b.place(b.dest_arg(j as usize)).ty) && !self.result_frees(t) {
                return false;
            }
        }
        return self.one_borrow(b, t);
    }

    pub(module) fn result_frees(self: &Self, t: &ir::Terminator) bool {
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || a.lifetimes_of(d.node).len != 0 {
            return false;
        }
        let c = a.container_of(d.node);
        if c != NODE_NONE && a.lifetimes_of(c).len != 0 {
            return false;
        }
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                if self.pkg().bc_lazy(d.module as usize) {
                    return false;
                }
                let rets = a.ext(d.node).function.returns;
                if rets.len != 1 {
                    return false;
                }
                let rt = a.type_of(a.list(rets)[0]);
                return rt != TYPE_NONE && self.frozen_d(d.module, rt, 0, FZ_NO_BORROW);
            },
        };
        return cb.returns == 1 && cb.locals_len() != 0 && self.frozen_d(cb.module, cb.local(0).ty, 0, FZ_NO_BORROW);
    }

    fn param_reborrow(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, v: u32) bool {
        if v == NONE || self.tm.at(v).op != T_MREF && self.tm.at(v).op != T_PREF || self.ref_target(v) as usize < b.locals_len() {
            return false;
        }
        for j in t.dests_start..t.dests_start + t.dests_len {
            if !self.holds_no_borrow(b.module, b.place(b.dest_arg(j as usize)).ty) {
                return false;
            }
        }
        return true;
    }

    fn one_borrow(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let mut muts: u32 = 0;
        for j in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            if op.kind == ir::OP_CONST || op.ty == TYPE_NONE || self.frozen(b.module, op.ty) {
                continue;
            }
            let y = *self.ast_of(b.module).type_at(op.ty);
            if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && self.frozen(
                b.module,
                y.as_data.elem,
            ) {
                continue;
            }
            if self.autoref(b, b.module, t, j) || y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                muts += 1;
                continue;
            }
            if self.generic_value_param(t.callee, j) {
                continue;
            }
            return false;
        }
        return muts <= 1;
    }

    fn generic_value_param(self: &Self, d: DefId, j: u32) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || a.lifetimes_of(d.node).len != 0 {
            return false;
        }
        let c = a.container_of(d.node);
        if c != NODE_NONE && a.lifetimes_of(c).len != 0 {
            return false;
        }
        let ps = a.ext(d.node).function.params;
        if j >= ps.len {
            return false;
        }
        let pt = a.type_of(a.list(ps)[j as usize]);
        return pt != TYPE_NONE && a.type_at(pt).kind == TypeKind::TYPE_GENERIC;
    }
}
