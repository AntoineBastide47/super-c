// Lazy pure/spec function unfolding, compiled spec/lemma templates (`tmpl_*`),
// memoized WHNF normalization (`wnf_one`), definitional conversion (`conv_eq`), and `chain`.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import std::simd;
import ir::layout as lay;
import prove::prove::types as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::simd as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;
import prove::prove::walk as *;
import prove::prove::driver as *;

extend Prover {
    fn unfold_lazy(self: &mut Self, r: u32) {
        if self.tflag(r, TF_DEFINED) || self.def_walk || self.unfold != 0 {
            return;
        }
        let idx = switch self.lazy_spec.get(&r) {
            Some(v) => *v,
            None => {
                return;
            },
        };
        let ls = self.lazy_specs[idx as usize];
        if self.eager_lazy && ls.unfold_at as u32 >= NEST_MAX {
            return;
        }
        let mut args = self.take_u32();
        for j in ls.args_st..ls.args_st + ls.args_n {
            args.push(self.lazy_args[j as usize]);
        }
        let mut nb = self.take_u64();
        for j in ls.binds_st..ls.binds_st + ls.binds_n {
            nb.push(self.lazy_binds[j as usize]);
        }
        let mut st = self.take_u32();
        st.push(ls.mem);
        let ck = ls.callee.module as u64 << 32 | ls.callee.node as u64;
        let outer = replace(&mut self.subst, nb);
        let old_unf = replace(&mut self.unfolding, Vector::<u64>::new());
        self.unfolding.push(ck);
        let old_u = replace(&mut self.unfold, ls.unfold_at);
        let eu = replace(&mut self.eq_unf, false);
        let cd = replace(&mut self.closed_def, false);
        let qt = replace(&mut self.quiet, true);
        self.define(r, ls.callee, &args, &st, false);
        self.pf.ensure_cap(&self.tm);
        self.quiet = qt;
        self.closed_def = cd;
        self.eq_unf = eu;
        self.unfold = old_u;
        self.unfolding = old_unf;
        let used = replace(&mut self.subst, outer);
        self.put_u64(used);
        self.put_u32(st);
        self.put_u32(args);
    }

    pub(module) fn materialize_eager_lazy(self: &mut Self) {
        if self.lazy_eager_n == 0 || self.def_walk || self.unfold != 0 {
            return;
        }
        let old_el = replace(&mut self.eager_lazy, true);
        self.lazy_eager_n = 0;
        let mut i: usize = 0;
        while i < self.lazy_specs.len() {
            let ls = self.lazy_specs[i];
            i += 1;
            if ls.eager_ok && !self.tflag(ls.r, TF_DEFINED) {
                self.unfold_lazy(ls.r);
            }
        }
        self.eager_lazy = old_el;
    }

    fn pf_path_status(self: &mut Self, path: u32, depth: u32) u8 {
        if self.tm.is_true(path) || self.pf.entails(&self.tm, path) {
            return 2;
        }
        if self.tm.is_false(path) || self.pf.refutes(&self.tm, path) {
            return 1;
        }
        if depth >= 3 {
            return 0;
        }
        let x = self.tm.at(path);
        if x.op == T_NOT {
            let s = self.pf_path_status(x.a, depth + 1);
            return if s == 2 {
                1u8
            } else if s == 1 {
                2u8
            } else {
                0u8
            };
        }
        if x.op == T_AND {
            let sa = self.pf_path_status(x.a, depth + 1);
            if sa == 1 {
                return 1;
            }
            let sb = self.pf_path_status(x.b, depth + 1);
            if sb == 1 {
                return 1;
            }
            return if sa == 2 && sb == 2 {
                2u8
            } else {
                0u8
            };
        }
        if x.op == T_OR {
            let sa = self.pf_path_status(x.a, depth + 1);
            if sa == 2 {
                return 2;
            }
            let sb = self.pf_path_status(x.b, depth + 1);
            if sb == 2 {
                return 2;
            }
            return if sa == 1 && sb == 1 {
                1u8
            } else {
                0u8
            };
        }
        if (x.op == T_EQ || x.op == T_NE || x.op == T_LT || x.op == T_LE) && self.tm.is_int(x.a) && self.tm.is_int(x.b) {
            let mut la = x.a;
            let mut lb = x.b;
            if self.tm.ref_at(la).op == T_CALL {
                let w = self.wnf_one_at(la, depth + 1);
                if w != NONE {
                    la = w;
                }
            }
            if self.tm.ref_at(lb).op == T_CALL {
                let w = self.wnf_one_at(lb, depth + 1);
                if w != NONE {
                    lb = w;
                }
            }
            if la != x.a || lb != x.b {
                let st = self.pf_cmp_status(x.op, la, lb);
                if st != 0 {
                    return st;
                }
            }
        }
        return 0;
    }

    fn pf_cmp_status(self: &mut Self, op: u8, la: u32, lb: u32) u8 {
        if op == T_EQ || op == T_NE {
            let eq_yes = self.pf.entails_lin_eq(&self.tm, la, lb);
            let eq_no = !eq_yes && (self.pf.entails_le(&self.tm, la, lb, 1) || self.pf.entails_le(&self.tm, lb, la, 1));
            if eq_yes {
                return pick(op == T_EQ, 2u8, 1u8);
            }
            if eq_no {
                return pick(op == T_EQ, 1u8, 2u8);
            }
        } else if op == T_LT {
            if self.pf.entails_le(&self.tm, la, lb, 1) {
                return 2;
            }
            if self.pf.entails_le(&self.tm, lb, la, 0) {
                return 1;
            }
        } else {
            if self.pf.entails_le(&self.tm, la, lb, 0) {
                return 2;
            }
            if self.pf.entails_le(&self.tm, lb, la, 1) {
                return 1;
            }
        }
        return 0;
    }

    pub(module) fn emit_acc_lin_bound(
        self: &mut Self,
        entry_pc: &Vector<u32>,
        path_pc: &mut Vector<u32>,
        runs: u32,
        wv0: u32,
        wlv: u32,
        wj: u32,
        wlo: u32,
        span: u32,
        step_k: u32,
        rlo: Num,
        rhi: Num,
    ) u32 {
        let ks = self.tm.arith(T_MUL, step_k, span, W_INT, true);
        let max_v = self.tm.arith(T_ADD, wv0, ks, W_INT, true);
        let k_nn = self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), step_k);
        let hi_ok = self.tm.cmp(T_LE, max_v, self.tm.int(rhi, W_INT, true));
        let lo_ok = self.tm.cmp(T_LE, self.tm.int(rlo, W_INT, true), wv0);
        let fits = self.imp(runs, self.tm.and(k_nn, self.tm.and(hi_ok, lo_ok)));
        if !self.holds_within(entry_pc, fits, FACT_STEPS) {
            return NONE;
        }
        let dj = self.tm.arith(T_SUB, wj, wlo, W_INT, true);
        let bound_j = self.tm.arith(T_ADD, wv0, self.tm.arith(T_MUL, step_k, dj, W_INT, true), W_INT, true);
        path_pc.push(self.tm.cmp(T_LE, wlv, bound_j));
        path_pc.push(self.tm.cmp(T_LE, wv0, wlv));
        return max_v;
    }

    fn tmpl_encode(self: &mut Self, t: u32, vargs: []u32, depth: u32) u32 {
        if t == NONE || depth >= 32 {
            return NONE;
        }
        let x = self.tm.at(t);
        if x.op == T_VAR {
            for j in 0..vargs.len {
                if vargs[j] == t {
                    let id = self.tmpl_nodes.len() as u32;
                    self.tmpl_nodes.push(TmplNode { op: TMPL_PARAM, sg: x.sg, w: x.w, a: j as u32, b: 0, k: 0 });
                    return id;
                }
            }
            return NONE;
        }
        if x.op == T_INT {
            let kn = self.tm.num(&x);
            if !fits_i64(&kn) {
                return NONE;
            }
            let id = self.tmpl_nodes.len() as u32;
            self.tmpl_nodes.push(TmplNode { op: TMPL_INT, sg: x.sg, w: x.w, a: 0, b: 0, k: kn.limb(0) });
            return id;
        }
        if x.op == T_BOOL {
            let id = self.tmpl_nodes.len() as u32;
            self.tmpl_nodes.push(
                TmplNode {
                    op: TMPL_BOOL,
                    sg: false,
                    w: W_BOOL,
                    a: if self.tm.is_true(t) {
                        1u32
                    } else {
                        0u32
                    },
                    b: 0,
                    k: 0,
                },
            );
            return id;
        }
        if x.op == T_NEG || x.op == T_NOT {
            let a = self.tmpl_encode(x.a, vargs, depth + 1);
            if a == NONE {
                return NONE;
            }
            let op = if x.op == T_NEG {
                TMPL_NEG
            } else {
                TMPL_NOT
            };
            let id = self.tmpl_nodes.len() as u32;
            self.tmpl_nodes.push(TmplNode { op: op, sg: x.sg, w: x.w, a: a, b: 0, k: 0 });
            return id;
        }
        if x.op == T_ADD || x.op == T_SUB || x.op == T_MUL || x.op == T_EQ || x.op == T_NE || x.op == T_LT || x.op == T_LE || x.op == T_AND || x.op == T_OR {
            let a = self.tmpl_encode(x.a, vargs, depth + 1);
            if a == NONE {
                return NONE;
            }
            let b = self.tmpl_encode(x.b, vargs, depth + 1);
            if b == NONE {
                return NONE;
            }
            let op = if x.op == T_ADD {
                TMPL_ADD
            } else if x.op == T_SUB {
                TMPL_SUB
            } else if x.op == T_MUL {
                TMPL_MUL
            } else if x.op == T_EQ {
                TMPL_EQ
            } else if x.op == T_NE {
                TMPL_NE
            } else if x.op == T_LT {
                TMPL_LT
            } else if x.op == T_LE {
                TMPL_LE
            } else if x.op == T_AND {
                TMPL_AND
            } else {
                TMPL_OR
            };
            let id = self.tmpl_nodes.len() as u32;
            self.tmpl_nodes.push(TmplNode { op: op, sg: x.sg, w: x.w, a: a, b: b, k: 0 });
            return id;
        }
        if x.op == T_CALL && x.b <= 8 {
            let kn = self.tm.num(&x);
            if !kn.is_inline() || kn.is_negative() {
                return NONE;
            }
            let k = kn.limb(0);
            if !self.key_to_def.contains_key(&k) {
                return NONE;
            }
            let mut enc: [u32; 8] = [0; 8];
            for j in 0..x.b {
                let c = self.tmpl_encode(self.tm.args[(x.a + j) as usize], vargs, depth + 1);
                if c == NONE {
                    return NONE;
                }
                enc[j as usize] = c;
            }
            let st = self.tmpl_args.len() as u32;
            for j in 0..x.b {
                self.tmpl_args.push(enc[j as usize]);
            }
            let id = self.tmpl_nodes.len() as u32;
            self.tmpl_nodes.push(TmplNode { op: TMPL_CALL, sg: x.sg, w: x.w, a: st, b: x.b, k: k });
            return id;
        }
        return NONE;
    }

    fn compile_spec_tmpl(self: &mut Self, call_key: u64) u32 {
        if let Some(v) = self.spec_tmpls.get(&call_key) {
            if let Some(sp) = self.spec_tmpl_rd.get(&call_key) {
                self.replay_tmpl_reads(*sp);
            }
            return *v;
        }
        let saved = self.cap_reads_begin();
        let out_idx = self.compile_spec_tmpl_body(call_key);
        let span = self.cap_reads_end(saved);
        self.spec_tmpls.insert(call_key, out_idx);
        self.spec_tmpl_rd.insert(call_key, span);
        return out_idx;
    }

    fn compile_spec_tmpl_body(self: &mut Self, call_key: u64) u32 {
        let callee = switch self.key_to_def.get(&call_key) {
            Some(d) => *d,
            None => {
                self.spec_tmpls.insert(call_key, NONE);
                return NONE;
            },
        };
        let cb = switch self.kept(callee) {
            Some(b) => b,
            None => {
                self.spec_tmpls.insert(call_key, NONE);
                return NONE;
            },
        };
        if self.has_clause(callee, CT_REQUIRES) {
            self.spec_tmpls.insert(call_key, NONE);
            return NONE;
        }
        if cb.returns != 1 || cb.args > 8 {
            self.spec_tmpls.insert(call_key, NONE);
            return NONE;
        }
        let (rw, rsg) = self.ty_of(callee.module, cb.local(0).ty);
        if rw == W_OTHER || rw == W_BOOL {
            self.spec_tmpls.insert(call_key, NONE);
            return NONE;
        }
        let mut vargs = self.take_u32();
        for j in 0..cb.args {
            let ty = cb.local(cb.returns + j).ty;
            if self.ast_of(callee.module).type_at(ty).kind == TypeKind::TYPE_REFERENCE {
                self.put_u32(vargs);
                self.spec_tmpls.insert(call_key, NONE);
                return NONE;
            }
            let (pw, psg) = self.ty_of(callee.module, ty);
            if pw == W_OTHER || pw == W_BOOL {
                self.put_u32(vargs);
                self.spec_tmpls.insert(call_key, NONE);
                return NONE;
            }
            vargs.push(self.tm.var(pw, psg));
        }
        let dummy = self.tm.var(rw, rsg);
        let mut st = self.take_u32();
        st.push(self.tm.int(Num::zero(), 64, false));
        let ck = callee.module as u64 << 32 | callee.node as u64;
        let outer = replace(&mut self.subst, Vector::<u64>::new());
        let old_unf = replace(&mut self.unfolding, Vector::<u64>::new());
        self.unfolding.push(ck);
        let old_el = replace(&mut self.eager_lazy, false);
        let eu = replace(&mut self.eq_unf, false);
        let cd = replace(&mut self.closed_def, false);
        let qt = replace(&mut self.quiet, true);
        self.define(dummy, callee, &vargs, &st, false);
        self.quiet = qt;
        self.closed_def = cd;
        self.eq_unf = eu;
        self.eager_lazy = old_el;
        self.unfolding = old_unf;
        self.subst = outer;
        self.put_u32(st);
        let mut out_idx = NONE;
        let nodes0 = self.tmpl_nodes.len();
        let args0 = self.tmpl_args.len();
        let leaves0 = self.tmpl_leaves.len();
        if self.tflag(dummy, TF_SPEC_TOTAL) {
            if let Some(e) = self.spec_leaves.get(&dummy) {
                let (sp, n) = (*e >> 32, *e & 0xFFFFFFFFu64);
                if n >= 1 && n <= 8 {
                    let mut ok = true;
                    for j in sp..sp + n {
                        let l = self.spec_pool[j as usize];
                        let (path, val) = ((l >> 32) as u32, (l & 0xFFFFFFFFu64) as u32);
                        let gp = self.tmpl_encode(path, &vargs, 0);
                        let gv = self.tmpl_encode(val, &vargs, 0);
                        if gp == NONE || gv == NONE {
                            ok = false;
                            break;
                        }
                        self.tmpl_leaves.push(gp as u64 << 32 | gv as u64);
                    }
                    if ok {
                        out_idx = self.spec_tmpl_list.len() as u32;
                        self.spec_tmpl_list.push(
                            SpecTmpl { arity: cb.args as u8, leaves_st: leaves0 as u32, leaves_n: n as u32 },
                        );
                    } else {
                        self.tmpl_nodes.truncate_copy(nodes0);
                        self.tmpl_args.truncate_copy(args0);
                        self.tmpl_leaves.truncate_copy(leaves0);
                    }
                }
            }
        }
        self.put_u32(vargs);
        self.spec_tmpls.insert(call_key, out_idx);
        return out_idx;
    }

    pub(module) fn tmpl_eval_slice(self: &mut Self, ni: u32, xs: []u32, record_lazy: bool, mem: u32, depth: u32) u32 {
        if depth >= 32 {
            return NONE;
        }
        let n = self.tmpl_nodes[ni as usize];
        if n.op == TMPL_PARAM {
            return xs[n.a as usize];
        }
        if n.op == TMPL_INT {
            return self.tm.int(Num::from_i64(n.k as i64), n.w, n.sg);
        }
        if n.op == TMPL_BOOL {
            return self.tm.boolean(n.a != 0);
        }
        if n.op == TMPL_NEG {
            let a = self.tmpl_eval_slice(n.a, xs, record_lazy, mem, depth + 1);
            return if a == NONE {
                NONE
            } else {
                self.tm.unary(T_NEG, a, n.w, n.sg)
            };
        }
        if n.op == TMPL_NOT {
            let a = self.tmpl_eval_slice(n.a, xs, record_lazy, mem, depth + 1);
            return if a == NONE {
                NONE
            } else {
                self.tm.not(a)
            };
        }
        if n.op == TMPL_ADD || n.op == TMPL_SUB || n.op == TMPL_MUL {
            let a = self.tmpl_eval_slice(n.a, xs, record_lazy, mem, depth + 1);
            let b = self.tmpl_eval_slice(n.b, xs, record_lazy, mem, depth + 1);
            if a == NONE || b == NONE {
                return NONE;
            }
            let op = if n.op == TMPL_ADD {
                T_ADD
            } else if n.op == TMPL_SUB {
                T_SUB
            } else {
                T_MUL
            };
            return self.tm.arith(op, a, b, n.w, n.sg);
        }
        if n.op == TMPL_EQ || n.op == TMPL_NE || n.op == TMPL_LT || n.op == TMPL_LE {
            let a = self.tmpl_eval_slice(n.a, xs, record_lazy, mem, depth + 1);
            let b = self.tmpl_eval_slice(n.b, xs, record_lazy, mem, depth + 1);
            if a == NONE || b == NONE {
                return NONE;
            }
            let op = if n.op == TMPL_EQ {
                T_EQ
            } else if n.op == TMPL_NE {
                T_NE
            } else if n.op == TMPL_LT {
                T_LT
            } else {
                T_LE
            };
            return self.tm.cmp(op, a, b);
        }
        if n.op == TMPL_AND || n.op == TMPL_OR {
            let a = self.tmpl_eval_slice(n.a, xs, record_lazy, mem, depth + 1);
            let b = self.tmpl_eval_slice(n.b, xs, record_lazy, mem, depth + 1);
            if a == NONE || b == NONE {
                return NONE;
            }
            return if n.op == TMPL_AND {
                self.tm.and(a, b)
            } else {
                self.tm.or(a, b)
            };
        }
        if n.op == TMPL_CALL {
            let mut sub: [u32; 8] = [0; 8];
            for j in 0..n.b {
                let cj = self.tmpl_args[(n.a + j) as usize];
                let v = self.tmpl_eval_slice(cj, xs, record_lazy, mem, depth + 1);
                if v == NONE {
                    return NONE;
                }
                sub[j as usize] = v;
            }
            let r = self.tm.call_s(n.k, sub[0..n.b as usize], n.w, n.sg);
            if record_lazy && !self.tflag(r, TF_DEFINED) {
                if let Some(ei) = self.lazy_spec.get(&r) {
                    let idx = (*ei) as usize;
                    if !self.lazy_specs[idx].eager_ok {
                        let mut ls = self.lazy_specs[idx];
                        ls.eager_ok = true;
                        ls.unfold_at = 0;
                        self.lazy_specs.set(idx, ls);
                        self.lazy_eager_n += 1;
                    }
                } else if let Some(dp) = self.key_to_def.get(&n.k) {
                    let ast = self.lazy_args.len() as u32;
                    for j in 0..n.b {
                        self.lazy_args.push(sub[j as usize]);
                    }
                    let idx = self.lazy_specs.len() as u32;
                    self.lazy_specs.push(
                        LazySpec {
                            r: r,
                            callee: *dp,
                            args_st: ast,
                            args_n: n.b,
                            binds_st: self.lazy_binds.len() as u32,
                            binds_n: 0,
                            mem: mem,
                            unfold_at: 0,
                            eager_ok: true,
                        },
                    );
                    self.lazy_eager_n += 1;
                    self.lazy_spec.insert(r, idx);
                }
            }
            return r;
        }
        return NONE;
    }

    pub(module) fn compile_pure_lemma(self: &mut Self, callee: DefId, ck: u64) u32 {
        if let Some(v) = self.pure_lemmas.get(&ck) {
            if let Some(sp) = self.pure_lemma_rd.get(&ck) {
                self.replay_tmpl_reads(*sp);
            }
            return *v;
        }
        let saved = self.cap_reads_begin();
        let out_idx = self.compile_pure_lemma_body(callee, ck);
        let span = self.cap_reads_end(saved);
        self.pure_lemmas.insert(ck, out_idx);
        self.pure_lemma_rd.insert(ck, span);
        return out_idx;
    }

    // Compiles a pure lemma's `ensures` and optional `decreases` clauses into reusable `TmplNode`
    // templates (`PureLemma`) cached in `self.pure_lemmas[ck]`; returns `NONE` if the body references
    // `owns`, by-ref parameters, quantifiers, or heap state that cannot be instantiated template-style.
    fn compile_pure_lemma_body(self: &mut Self, callee: DefId, ck: u64) u32 {
        let cb = switch self.kept(callee) {
            Some(b) => b,
            None => {
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            },
        };
        if self.mentions_owns(callee) {
            self.pure_lemmas.insert(ck, NONE);
            return NONE;
        }
        let lemma = self.is_lemma(callee);
        if !lemma {
            if cb.returns != 1 || cb.args > 8 || cb.contracts.len() == 0 || self.reads_raw(callee) || self.ast_of(
                callee.module,
            ).attr_of(callee.node, AttrKind::ATTR_OPAQUE) != null {
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            }
            let (rw, _rsg) = self.ty_of(callee.module, cb.local(0).ty);
            if rw == W_OTHER || rw == W_BOOL || self.ast_of(callee.module).type_at(cb.local(0).ty).kind == TypeKind::TYPE_REFERENCE {
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            }
        } else if cb.returns != 0 || cb.args > 8 || cb.contracts.len() == 0 {
            self.pure_lemmas.insert(ck, NONE);
            return NONE;
        }
        let mut n_ens: u32 = 0;
        // Phase 1: validate contract shape (pure lemma `ensures` count <= 4, no `requires`/`owns`) and locate `decreases`.
        let mut dec_si = NONE;
        for j in 0..cb.contracts.len() {
            let s = cb.contracts[j];
            if s.kind == CT_ENSURES {
                if !lemma {
                    self.pure_lemmas.insert(ck, NONE);
                    return NONE;
                }
                n_ens += 1;
            } else if s.kind == CT_DECREASES && !self.loop_site(cb, j as u32) {
                if dec_si != NONE {
                    self.pure_lemmas.insert(ck, NONE);
                    return NONE;
                }
                dec_si = j as u32;
            } else if s.kind == CT_REQUIRES || s.kind == CT_PANICS || s.kind == CT_PATTERN || s.kind == CT_STATIC {
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            }
        }
        if lemma && (n_ens == 0 || n_ens > 4) || !lemma && dec_si == NONE {
            self.pure_lemmas.insert(ck, NONE);
            return NONE;
        }
        for j in 0..cb.contracts.len() {
            let s = cb.contracts[j];
            if s.kind != CT_ENSURES && (dec_si == NONE || j as u32 != dec_si) {
                continue;
            }
            let mut blk = s.chain;
            let mut straight = false;
            for _step in 0..32 {
                if blk == s.check {
                    straight = true;
                    break;
                }
                let tm = cb.block(blk).term;
                if tm.kind == ir::TM_GOTO || tm.kind == ir::TM_CALL {
                    blk = tm.t0;
                } else {
                    break;
                }
            }
            if !straight {
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            }
        }
        let mut frame = self.take_u32();
        fill(&mut frame, cb.locals_len() + 1);
        frame.set(cb.locals_len(), self.tm.int(Num::zero(), 64, false));
        // Phase 2: synthesize symbolic parameter placeholders (rejecting reference parameters).
        let mut vargs = self.take_u32();
        for j in 0..cb.args {
            let ty = cb.local(cb.returns + j).ty;
            if self.ast_of(callee.module).type_at(ty).kind == TypeKind::TYPE_REFERENCE {
                self.put_u32(vargs);
                self.put_u32(frame);
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            }
            let (pw, psg) = self.ty_of(callee.module, ty);
            if pw == W_OTHER || pw == W_BOOL {
                self.put_u32(vargs);
                self.put_u32(frame);
                self.pure_lemmas.insert(ck, NONE);
                return NONE;
            }
            let v = self.tm.var(pw, psg);
            vargs.push(v);
            frame.set((cb.returns + j) as usize, v);
        }
        let pc0 = Vector::<u32>::new();
        let none = tok::Span { start: 0, end: 0 };
        let mut no = self.take_u64();
        let outer = replace(&mut self.subst, Vector::<u64>::new());
        let old_el = replace(&mut self.eager_lazy, false);
        let old_unfold = replace(&mut self.unfold, NEST_MAX);
        let qt = replace(&mut self.quiet, true);
        let ob0 = self.ob_count;
        let q0 = self.qclo.len();
        let h0 = self.held_all.len();
        let sw0 = self.seqwit.len();
        let nodes0 = self.tmpl_nodes.len();
        let args0 = self.tmpl_args.len();
        let ens0 = self.pure_lemma_ens.len();
        let mut ok = true;
        // Phase 3: evaluate `decreases` and `ensures` via `chain_in` and compile resulting terms into `TmplNode`s.
        let mut dec_node = NONE;
        if dec_si != NONE {
            no.clear_copy();
            let (_fd, vd) = self.chain_in(
                cb,
                callee.module,
                cb.contracts[dec_si as usize],
                &frame,
                &pc0,
                true,
                none,
                &mut no,
            );
            dec_node = self.tmpl_encode(vd, &vargs, 0);
            if dec_node == NONE {
                ok = false;
            }
        }
        if ok {
            for j in 0..cb.contracts.len() {
                if cb.contracts[j].kind != CT_ENSURES {
                    continue;
                }
                no.clear_copy();
                let (fe, _ve) = self.chain_in(cb, callee.module, cb.contracts[j], &frame, &pc0, true, none, &mut no);
                let gn = self.tmpl_encode(fe, &vargs, 0);
                if gn == NONE {
                    ok = false;
                    break;
                }
                self.pure_lemma_ens.push(gn);
            }
        }
        if self.ob_count != ob0 || self.qclo.len() != q0 || self.held_all.len() != h0 || self.seqwit.len() != sw0 {
            ok = false;
        }
        self.quiet = qt;
        self.unfold = old_unfold;
        self.eager_lazy = old_el;
        self.subst = outer;
        self.put_u64(no);
        self.put_u32(vargs);
        self.put_u32(frame);
        let mut out_idx = NONE;
        if ok {
            let ci = self.kept_index(callee);
            let scc_id = if ci != NONE {
                self.shared().scc[ci as usize]
            } else {
                NONE
            };
            let ends_ok = dec_si != NONE || self.total(callee) || self.ends(callee, 0);
            out_idx = self.pure_lemma_list.len() as u32;
            self.pure_lemma_list.push(
                PureLemma {
                    arity: cb.args as u8,
                    has_dec: dec_si != NONE,
                    ends: ends_ok,
                    is_spec: !lemma,
                    dec_node: dec_node,
                    ens_st: ens0 as u32,
                    ens_n: (self.pure_lemma_ens.len() - ens0) as u32,
                    scc_id: scc_id,
                },
            );
        } else {
            self.tmpl_nodes.truncate_copy(nodes0);
            self.tmpl_args.truncate_copy(args0);
            self.pure_lemma_ens.truncate_copy(ens0);
        }
        self.pure_lemmas.insert(ck, out_idx);
        return out_idx;
    }

    fn tmpl_eval_val(self: &mut Self, ni: u32, args_st: u32, depth: u32) u32 {
        if depth >= 32 {
            return NONE;
        }
        let n = self.tmpl_nodes[ni as usize];
        if n.op == TMPL_PARAM {
            return self.tm.args[(args_st + n.a) as usize];
        }
        if n.op == TMPL_INT {
            return self.tm.int(Num::from_i64(n.k as i64), n.w, n.sg);
        }
        if n.op == TMPL_BOOL {
            return self.tm.boolean(n.a != 0);
        }
        if n.op == TMPL_NEG {
            let a = self.tmpl_eval_val(n.a, args_st, depth + 1);
            return if a == NONE {
                NONE
            } else {
                self.tm.unary(T_NEG, a, n.w, n.sg)
            };
        }
        if n.op == TMPL_ADD || n.op == TMPL_SUB || n.op == TMPL_MUL {
            let a = self.tmpl_eval_val(n.a, args_st, depth + 1);
            let b = self.tmpl_eval_val(n.b, args_st, depth + 1);
            if a == NONE || b == NONE {
                return NONE;
            }
            let op = if n.op == TMPL_ADD {
                T_ADD
            } else if n.op == TMPL_SUB {
                T_SUB
            } else {
                T_MUL
            };
            return self.tm.arith(op, a, b, n.w, n.sg);
        }
        if n.op == TMPL_CALL {
            let mut xs: [u32; 8] = [0; 8];
            for j in 0..n.b {
                let cj = self.tmpl_args[(n.a + j) as usize];
                let v = self.tmpl_eval_val(cj, args_st, depth + 1);
                if v == NONE {
                    return NONE;
                }
                xs[j as usize] = v;
            }
            return self.tm.call_s(n.k, xs[0..n.b as usize], n.w, n.sg);
        }
        return NONE;
    }

    fn tmpl_eval_guard(self: &mut Self, ni: u32, args_st: u32, depth: u32) u8 {
        if depth >= 16 {
            return 0;
        }
        let n = self.tmpl_nodes[ni as usize];
        if n.op == TMPL_BOOL {
            return if n.a != 0 {
                2u8
            } else {
                1u8
            };
        }
        if n.op == TMPL_NOT {
            let s = self.tmpl_eval_guard(n.a, args_st, depth + 1);
            return if s == 2 {
                1u8
            } else if s == 1 {
                2u8
            } else {
                0u8
            };
        }
        if n.op == TMPL_AND {
            let sa = self.tmpl_eval_guard(n.a, args_st, depth + 1);
            if sa == 1 {
                return 1;
            }
            let sb = self.tmpl_eval_guard(n.b, args_st, depth + 1);
            if sb == 1 {
                return 1;
            }
            return if sa == 2 && sb == 2 {
                2u8
            } else {
                0u8
            };
        }
        if n.op == TMPL_OR {
            let sa = self.tmpl_eval_guard(n.a, args_st, depth + 1);
            if sa == 2 {
                return 2;
            }
            let sb = self.tmpl_eval_guard(n.b, args_st, depth + 1);
            if sb == 2 {
                return 2;
            }
            return if sa == 1 && sb == 1 {
                1u8
            } else {
                0u8
            };
        }
        if n.op == TMPL_EQ || n.op == TMPL_NE || n.op == TMPL_LT || n.op == TMPL_LE {
            let mut ea = self.tmpl_eval_val(n.a, args_st, 0);
            let mut eb = self.tmpl_eval_val(n.b, args_st, 0);
            if ea == NONE || eb == NONE {
                return 0;
            }
            let cmp_op = if n.op == TMPL_EQ {
                T_EQ
            } else if n.op == TMPL_NE {
                T_NE
            } else if n.op == TMPL_LT {
                T_LT
            } else {
                T_LE
            };
            self.pf.ensure_cap(&self.tm);
            let st0 = self.pf_cmp_status(cmp_op, ea, eb);
            if st0 != 0 {
                return st0;
            }
            if depth < 3 {
                let mut ch = false;
                if self.tm.ref_at(ea).op == T_CALL {
                    let w = self.wnf_one_at(ea, depth + 1);
                    if w != NONE {
                        ea = w;
                        ch = true;
                    }
                }
                if self.tm.ref_at(eb).op == T_CALL {
                    let w = self.wnf_one_at(eb, depth + 1);
                    if w != NONE {
                        eb = w;
                        ch = true;
                    }
                }
                if ch {
                    self.pf.ensure_cap(&self.tm);
                    return self.pf_cmp_status(cmp_op, ea, eb);
                }
            }
        }
        return 0;
    }

    pub(module) fn wnf_one(self: &mut Self, t: u32) u32 {
        return self.wnf_one_at(t, 0);
    }

    fn wnf_one_at(self: &mut Self, t: u32, depth: u32) u32 {
        if self.wnf_gen != self.pf.gen {
            self.wnf_memo.clear_keeping(4096);
            self.wnf_gen = self.pf.gen;
        }
        if let Some(v) = self.wnf_memo.get(&t) {
            return *v;
        }
        let xt = self.tm.at(t);
        if xt.op != T_CALL {
            return NONE;
        }
        if let Some(ev) = self.exact.get(&t) {
            let v = *ev;
            self.wnf_memo.insert(t, v);
            return v;
        }
        let kn = self.tm.num(&xt);
        if kn.is_inline() && !kn.is_negative() {
            let ck = kn.limb(0);
            let ti = if let Some(v) = self.spec_tmpls.get(&ck) {
                if let Some(sp) = self.spec_tmpl_rd.get(&ck) {
                    self.replay_tmpl_reads(*sp);
                }
                *v
            } else if !self.def_walk && self.unfold == 0 && self.key_to_def.contains_key(&ck) {
                self.compile_spec_tmpl(ck)
            } else {
                NONE
            };
            if ti != NONE {
                let tmpl = self.spec_tmpl_list[ti as usize];
                if tmpl.arity as u32 == xt.b {
                    let mut res = NONE;
                    if tmpl.leaves_n == 1 {
                        let l = self.tmpl_leaves[tmpl.leaves_st as usize];
                        let (gp, gv) = ((l >> 32) as u32, (l & 0xFFFFFFFFu64) as u32);
                        if self.tmpl_eval_guard(gp, xt.a, depth) == 2 {
                            res = self.tmpl_eval_val(gv, xt.a, 0);
                        }
                    } else {
                        let mut live_n: u32 = 0;
                        let mut live_gv = NONE;
                        for j in tmpl.leaves_st..tmpl.leaves_st + tmpl.leaves_n {
                            let l = self.tmpl_leaves[j as usize];
                            let (gp, gv) = ((l >> 32) as u32, (l & 0xFFFFFFFFu64) as u32);
                            let st_p = self.tmpl_eval_guard(gp, xt.a, depth);
                            if st_p == 2 {
                                live_gv = gv;
                                live_n = 1;
                                break;
                            }
                            if st_p != 1 {
                                live_n += 1;
                                live_gv = gv;
                            }
                        }
                        if live_n == 1 && live_gv != NONE {
                            res = self.tmpl_eval_val(live_gv, xt.a, 0);
                        }
                    }
                    if res != NONE {
                        self.pf.ensure_cap(&self.tm);
                    }
                    if depth == 0 || res != NONE {
                        self.wnf_memo.insert(t, res);
                    }
                    return res;
                }
            }
        }
        if !self.spec_leaves.contains_key(&t) && self.lazy_spec.contains_key(&t) && !self.tflag(t, TF_DEFINED) {
            self.unfold_lazy(t);
            if let Some(ev) = self.exact.get(&t) {
                let v = *ev;
                self.wnf_memo.insert(t, v);
                return v;
            }
        }
        let mut res = NONE;
        if self.tflag(t, TF_SPEC_TOTAL) {
            if let Some(e) = self.spec_leaves.get(&t) {
                let (st, n) = (*e >> 32, *e & 0xFFFFFFFFu64);
                if n == 1 {
                    let l = self.spec_pool[st as usize];
                    let (path, v) = ((l >> 32) as u32, (l & 0xFFFFFFFFu64) as u32);
                    if self.pf_path_status(path, depth) == 2 {
                        res = v;
                    }
                } else {
                    let mut live_n: u32 = 0;
                    let mut live_v = NONE;
                    for j in st..st + n {
                        let l = self.spec_pool[j as usize];
                        let (path, v) = ((l >> 32) as u32, (l & 0xFFFFFFFFu64) as u32);
                        let st_p = self.pf_path_status(path, depth);
                        if st_p == 2 {
                            res = v;
                            live_n = 0;
                            break;
                        }
                        if st_p != 1 {
                            live_n += 1;
                            live_v = v;
                        }
                    }
                    if res == NONE && live_n == 1 {
                        res = live_v;
                    }
                }
            }
        }
        if depth == 0 || res != NONE {
            self.wnf_memo.insert(t, res);
        }
        return res;
    }

    // Linearizes `c * t` into `k + sum(out)` while unfolding pure spec `T_CALL` terms in weak normal
    // form (`wnf_one`, bounded by `depth < 64` and `fuel`, cycle-checked via `vis`); caches per-call
    // linearizations in `lwnf_map` keyed to `self.pf.gen`.
    fn eval_lin_wnf(
        self: &mut Self,
        t: u32,
        c: Num,
        k: &mut Num,
        out: &mut Vector<LinTerm>,
        vis: &mut Vector<u32>,
        depth: u32,
        fuel: u32,
    ) bool {
        if self.lwnf_gen != self.pf.gen {
            self.lwnf_map.clear_keeping(4096);
            self.lwnf_k.clear_copy();
            self.lwnf_st.clear_copy();
            self.lwnf_len.clear_copy();
            self.lwnf_pool.clear_copy();
            self.lwnf_gen = self.pf.gen;
        }
        let x = self.tm.at(t);
        if x.op == T_INT {
            return add_product(k, c, self.tm.num(&x));
        }
        if depth >= 64 {
            out.push(LinTerm { c: c, atom: self.pf.find(t) });
            return true;
        }
        // Phase 1: structural linear decomposition over `T_ADD`, `T_SUB`, `T_NEG`, and constant `T_MUL`.
        if x.op == T_ADD {
            return self.eval_lin_wnf(x.a, c, k, out, vis, depth + 1, fuel) && self.eval_lin_wnf(
                x.b,
                c,
                k,
                out,
                vis,
                depth + 1,
                fuel,
            );
        }
        if x.op == T_SUB {
            let nb = switch ck(Num::zero().checked_sub(&c)) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            return self.eval_lin_wnf(x.a, c, k, out, vis, depth + 1, fuel) && self.eval_lin_wnf(
                x.b,
                nb,
                k,
                out,
                vis,
                depth + 1,
                fuel,
            );
        }
        if x.op == T_NEG {
            let nb = switch ck(Num::zero().checked_sub(&c)) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            return self.eval_lin_wnf(x.a, nb, k, out, vis, depth + 1, fuel);
        }
        if x.op == T_MUL {
            let xa = self.tm.ref_at(x.a);
            let xb = self.tm.ref_at(x.b);
            if xa.op == T_INT {
                let sc = switch ck(c.checked_mul(self.tm.num_ref(xa))) {
                    Some(v) => v,
                    None => {
                        return false;
                    },
                };
                return self.eval_lin_wnf(x.b, sc, k, out, vis, depth + 1, fuel);
            }
            if xb.op == T_INT {
                let sc = switch ck(c.checked_mul(self.tm.num_ref(xb))) {
                    Some(v) => v,
                    None => {
                        return false;
                    },
                };
                return self.eval_lin_wnf(x.a, sc, k, out, vis, depth + 1, fuel);
            }
        }
        // Phase 2: cache lookup (`lwnf_map`) or fuel-bounded weak-normal-form unfolding for `T_CALL`.
        if x.op == T_CALL {
            if let Some(ci) = self.lwnf_map.get(&t) {
                let ix = (*ci) as usize;
                if !add_product(k, c, self.lwnf_k[ix]) {
                    return false;
                }
                let st = self.lwnf_st[ix] as usize;
                let ln = self.lwnf_len[ix] as usize;
                for j in st..st + ln {
                    let lt = self.lwnf_pool[j];
                    let sc = switch ck(c.checked_mul(&lt.c)) {
                        Some(v) => v,
                        None => {
                            return false;
                        },
                    };
                    out.push(LinTerm { c: sc, atom: lt.atom });
                }
                return true;
            }
        }
        let r = self.pf.find(t);
        if x.op == T_CALL && fuel > 0 && !vis.contains(&r) {
            let w = self.wnf_one(t);
            if w != NONE && w != t {
                vis.push(r);
                let sub_st = out.len();
                let mut sk = Num::zero();
                let ok = self.eval_lin_wnf(w, Num::one(), &mut sk, out, vis, depth + 1, fuel - 1);
                vis.pop();
                if ok {
                    let sn = out.len();
                    if let Some(se) = merge_terms(out, sub_st, sn) {
                        out.truncate_copy(se);
                        let sub_n = se - sub_st;
                        if sub_n <= 16 && self.lwnf_k.len() < 4096 {
                            let ix = self.lwnf_k.len() as u32;
                            let pst = self.lwnf_pool.len() as u32;
                            self.lwnf_k.push(sk);
                            self.lwnf_st.push(pst);
                            self.lwnf_len.push(sub_n as u32);
                            for j in sub_st..se {
                                self.lwnf_pool.push(out[j]);
                            }
                            self.lwnf_map.insert(t, ix);
                        }
                        if !add_product(k, c, sk) {
                            out.truncate_copy(sub_st);
                            return false;
                        }
                        if c != Num::one() {
                            for j in sub_st..se {
                                let sc = switch ck(c.checked_mul(&out[j].c)) {
                                    Some(v) => v,
                                    None => {
                                        out.truncate_copy(sub_st);
                                        return false;
                                    },
                                };
                                out.set(j, LinTerm { c: sc, atom: out[j].atom });
                            }
                        }
                        return true;
                    }
                }
                out.truncate_copy(sub_st);
            }
        }
        self.pf.vis_atoms.clear_copy();
        for j in 0..vis.len() {
            self.pf.vis_atoms.push(vis[j]);
        }
        return self.pf.expand_lin_into(&self.tm, t, c, k, out, 0);
    }

    fn conv_memo_put(self: &mut Self, a: u32, b: u32) {
        if self.conv_gen != self.pf.gen {
            self.conv_memo.clear_keeping(4096);
            self.conv_gen = self.pf.gen;
        }
        let (lo, hi) = if a <= b {
            (a, b)
        } else {
            (b, a)
        };
        self.conv_memo.insert(lo as u64 << 32 | hi as u64, 1);
    }

    fn conv_memo_has(self: &mut Self, a: u32, b: u32) bool {
        if self.conv_gen != self.pf.gen {
            self.conv_memo.clear_keeping(4096);
            self.conv_gen = self.pf.gen;
            return false;
        }
        let (lo, hi) = if a <= b {
            (a, b)
        } else {
            (b, a)
        };
        return self.conv_memo.get(&(lo as u64 << 32 | hi as u64)).is_some();
    }

    fn conv_eq_struct(self: &mut Self, a: u32, b: u32, depth: u32, fuel: u32) bool {
        let xa = self.tm.at(a);
        let xb = self.tm.at(b);
        if float_op(xa.op) || float_op(xb.op) || !same_op(&self.tm, &xa, &xb) {
            return false;
        }
        if xa.op == T_INT || xa.op == T_BOOL || xa.op == T_VAR || xa.op == T_MREF || xa.op == T_PREF {
            return false;
        }
        if pooled(xa.op) {
            if xa.b != xb.b {
                return false;
            }
            for j in 0..xa.b {
                let ca = self.tm.args[(xa.a + j) as usize];
                let cb = self.tm.args[(xb.a + j) as usize];
                if !self.conv_eq(ca, cb, depth + 1, fuel) {
                    return false;
                }
            }
            return true;
        }
        if unary_op(xa.op) {
            return self.conv_eq(xa.a, xb.a, depth + 1, fuel);
        }
        return self.conv_eq(xa.a, xb.a, depth + 1, fuel) && self.conv_eq(xa.b, xb.b, depth + 1, fuel) || commutes(xa.op) && self.conv_eq(
            xa.a,
            xb.b,
            depth + 1,
            fuel,
        ) && self.conv_eq(xa.b, xb.a, depth + 1, fuel);
    }

    pub(module) fn conv_eq(self: &mut Self, a: u32, b: u32, depth: u32, fuel: u32) bool {
        self.steps = self.steps.saturating_add(1);
        if self.steps + self.sv.steps > self.budget {
            return false;
        }
        if a == b || self.pf.same(a, b) {
            return true;
        }
        if self.conv_memo_has(a, b) {
            return true;
        }
        if depth >= 24 {
            return false;
        }
        let xa = self.tm.at(a);
        let xb = self.tm.at(b);
        if float_op(xa.op) || float_op(xb.op) {
            return false;
        }
        let ca0 = if xa.op == T_CALL {
            self.pf.lookup_cong(&self.tm, a)
        } else {
            NONE
        };
        let cb0 = if xb.op == T_CALL {
            self.pf.lookup_cong(&self.tm, b)
        } else {
            NONE
        };
        let ea = if ca0 != NONE {
            ca0
        } else {
            a
        };
        let eb = if cb0 != NONE {
            cb0
        } else {
            b
        };
        if self.pf.same(ea, eb) {
            self.conv_memo_put(a, b);
            return true;
        }
        if self.tm.is_int(a) && self.tm.is_int(b) && self.pf.entails_lin_eq(&self.tm, a, b) {
            self.conv_memo_put(a, b);
            return true;
        }
        if self.conv_eq_struct(a, b, depth, fuel) {
            self.conv_memo_put(a, b);
            return true;
        }
        if depth < 8 {
            if xa.op == T_CALL {
                let mut mb = eb;
                for _k in 0..12 {
                    if mb != b && self.tm.ref_at(mb).op == T_CALL && self.conv_eq_struct(a, mb, depth, fuel) {
                        self.conv_memo_put(a, b);
                        return true;
                    }
                    mb = self.pf.class_next(mb);
                    if mb == eb {
                        break;
                    }
                }
            }
            if xb.op == T_CALL {
                let mut ma = ea;
                for _k in 0..12 {
                    if ma != a && self.tm.ref_at(ma).op == T_CALL && self.conv_eq_struct(ma, b, depth, fuel) {
                        self.conv_memo_put(a, b);
                        return true;
                    }
                    ma = self.pf.class_next(ma);
                    if ma == ea {
                        break;
                    }
                }
            }
        }
        let has_defs = self.def_of.len() != 0 || self.lazy_spec.len() != 0 || self.key_to_def.len() != 0;
        if has_defs && fuel > 0 && self.tm.is_int(a) && self.tm.is_int(b) {
            let mut out = replace(&mut self.conv_out, Vector::<LinTerm>::new());
            let mut vis = replace(&mut self.conv_vis, Vector::<u32>::new());
            out.clear_copy();
            vis.clear_copy();
            let mut k = Num::zero();
            let ok = self.eval_lin_wnf(a, Num::one(), &mut k, &mut out, &mut vis, 0, fuel) && {
                vis.clear_copy();
                self.eval_lin_wnf(b, Num::from_i64(-1), &mut k, &mut out, &mut vis, 0, fuel)
            };
            let mut matched = false;
            let mut sub_u = NONE;
            let mut sub_v = NONE;
            if ok {
                let n = out.len();
                if let Some(e) = merge_terms(&mut out, 0, n) {
                    if e == 0 && k.is_zero() {
                        matched = true;
                    } else if e == 2 && k.is_zero() {
                        let c0 = out[0].c;
                        let c1 = out[1].c;
                        if c0 == Num::one() && c1 == Num::from_i64(-1) || c0 == Num::from_i64(-1) && c1 == Num::one() {
                            sub_u = out[0].atom;
                            sub_v = out[1].atom;
                        }
                    }
                }
            }
            self.conv_out = out;
            self.conv_vis = vis;
            if matched {
                self.conv_memo_put(a, b);
                return true;
            }
            if sub_u != NONE && sub_v != NONE && self.tm.ref_at(sub_u).op == T_CALL && self.tm.ref_at(sub_v).op == T_CALL && !(sub_u == a && sub_v == b || sub_u == b && sub_v == a) && self.conv_eq(
                sub_u,
                sub_v,
                depth + 1,
                fuel - 1,
            ) {
                self.conv_memo_put(a, b);
                return true;
            }
        }
        if has_defs && fuel > 0 {
            if xa.op == T_CALL {
                let wa = self.wnf_one(a);
                if wa != NONE && wa != a && self.conv_eq(wa, b, depth + 1, fuel - 1) {
                    self.conv_memo_put(a, b);
                    return true;
                }
            }
            if xb.op == T_CALL {
                let wb = self.wnf_one(b);
                if wb != NONE && wb != b && self.conv_eq(a, wb, depth + 1, fuel - 1) {
                    self.conv_memo_put(a, b);
                    return true;
                }
            }
        }
        return false;
    }

    fn pf_proves_goal(self: &mut Self, goal: u32, depth: u32) bool {
        if self.pf.entails(&self.tm, goal) {
            return true;
        }
        if depth >= 8 {
            return false;
        }
        let x = self.tm.at(goal);
        if x.op == T_AND {
            return self.pf_proves_goal(x.a, depth + 1) && self.pf_proves_goal(x.b, depth + 1);
        }
        if x.op == T_EQ {
            return self.conv_eq(x.a, x.b, 0, 64);
        }
        if (x.op == T_LT || x.op == T_LE) && (self.def_of.len() != 0 || self.lazy_spec.len() != 0 || self.key_to_def.len() != 0) && self.tm.is_int(
            x.a,
        ) && self.tm.is_int(x.b) {
            let a = if self.tm.ref_at(x.a).op == T_CALL {
                let w = self.wnf_one(x.a);
                if w != NONE {
                    w
                } else {
                    x.a
                }
            } else {
                x.a
            };
            let b = if self.tm.ref_at(x.b).op == T_CALL {
                let w = self.wnf_one(x.b);
                if w != NONE {
                    w
                } else {
                    x.b
                }
            } else {
                x.b
            };
            if a != x.a || b != x.b {
                return self.pf.entails_le(
                    &self.tm,
                    a,
                    b,
                    if x.op == T_LT {
                        1i64
                    } else {
                        0i64
                    },
                );
            }
        }
        return false;
    }

    pub(module) fn pf_proves(self: &mut Self, pc: &Vector<u32>, goal: u32) bool {
        if self.steps + self.sv.steps >= self.budget {
            return false;
        }
        self.pf.sync(&self.tm, pc);
        self.steps = self.steps.saturating_add(1 + self.pf.last_work);
        if self.steps + self.sv.steps > self.budget {
            return false;
        }
        if self.pf.unsat {
            return true;
        }
        return self.pf_proves_goal(goal, 0);
    }

    pub(module) fn chain(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        s: ir::ContractSite,
        state: &Vector<u32>,
        pc: &Vector<u32>,
        all: bool,
        wsp: tok::Span,
    ) (u32, u32) {
        let ig = replace(&mut self.in_ghost, false);
        let sk = replace(&mut self.site_kind, s.kind);
        let mut none = Vector::<u64>::new();
        self.chain_depth += 1;
        let r = self.chain_in(cb, cm, s, state, pc, all, wsp, &mut none);
        self.chain_depth -= 1;
        self.site_kind = sk;
        self.in_ghost = ig;
        return r;
    }

    // Unfold spec function `d` one level as `!requires || (path && r == value) || ...`; inner
    // calls stay opaque so recursion terminates and induction proceeds via lemmas.
    pub(module) fn define(self: &mut Self, r: u32, d: DefId, xs: []u32, state: &Vector<u32>, by_ref: bool) {
        let outp = replace(&mut self.out_param, NONE);
        if self.tflag(r, TF_DEFINED) {
            if self.def_walk {
                if let Some(cd) = self.def_dom.get(&r) {
                    if !self.tm.is_true(*cd) {
                        self.def_guard = true;
                    }
                }
            }
            return;
        }
        self.tflag_set(r, TF_DEFINED);
        let mut cbp = self.kept(d);
        let axiom = cbp.is_none();
        if axiom && self.ast_of(d.module).ext(d.node).function.body == NODE_NONE {
            cbp = self.contract_body(d);
        }
        let mut cb_ok = false;
        if let Some(cb0) = cbp {
            cb_ok = !(cb0.returns != 1 && outp == NONE || cb0.args as usize != xs.len);
        }
        if !cb_ok {
            if self.def_walk && (self.panics(d) || self.may_panic_fn(d, 0) != 0 && !self.proves_no_panic(
                d,
                self.contract_of(d),
            )) {
                self.def_guard = true;
            }
            return;
        }
        let cb = cbp.unwrap();
        let mut frame = self.take_u32();
        fill(&mut frame, cb.locals_len() + 1);
        frame.set(cb.locals_len(), state[state.len() - 1]);
        let mut bv = self.take_u32();
        for j in 0..xs.len {
            let l = cb.returns as usize + j;
            let lt = *self.ast_of(d.module).type_at(cb.local(l as u32).ty);
            if !axiom && lt.kind == TypeKind::TYPE_REFERENCE && lt.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && self.tm.at(
                xs[j],
            ).op == T_REF {
                frame.set(l, self.tm.at(xs[j]).a);
                bv.push(l as u32);
            } else {
                frame.set(l, xs[j]);
            }
        }
        if outp != NONE && (axiom || !bv.contains(&(cb.returns + outp))) {
            self.put_u32(frame);
            self.put_u32(bv);
            return;
        }
        let vty = if outp == NONE {
            cb.local(0).ty
        } else {
            self.ast_of(d.module).type_at(cb.local(cb.returns + outp).ty).as_data.elem
        };
        let site = ir::ContractSite { chain: cb.entry, check: NONE, kind: CT_ENSURES, value: ir::IR_NONE };
        let mut leaves = self.take_u64();
        let none = tok::Span { start: 0, end: 0 };
        let pc0 = Vector::<u32>::new();
        // Phase 1: evaluate `requires` preconditions (`pre`) and walk body or `ensures` (when `axiom`) via `chain_walk`.
        let mut clauses = false;
        for j in 0..cb.contracts.len() {
            clauses = clauses || cb.contracts[j].kind != CT_PATTERN && cb.contracts[j].kind != CT_GHOST && cb.contracts[j].kind != CT_STATIC;
        }
        let safe0 = axiom || self.is_ghost(d) || clauses && !self.may_panic_clause(d);
        let db = replace(&mut self.def_blocks, 0);
        let dc = replace(&mut self.def_cut, false);
        let dw = replace(&mut self.def_walk, true);
        let tmp_rd = self.take_u32();
        let tmp_lk = self.take_u64();
        let tmp_esc = self.take_u32();
        let tmp_views = self.take_u64();
        let tmp_sof = self.take_u32();
        let ord = replace(&mut self.rd_conds, tmp_rd);
        let olk = replace(&mut self.links, tmp_lk);
        let dwr = replace(&mut self.def_wrote, false);
        let obv = replace(&mut self.byval, bv);
        let dout = replace(
            &mut self.def_out,
            if outp == NONE {
                NONE
            } else {
                cb.returns + outp
            },
        );
        let dbad = replace(&mut self.def_bad, false);
        let dgd = replace(&mut self.def_guard, false);
        let om = replace(&mut self.mem, state);
        let oesc = replace(&mut self.esc, tmp_esc);
        let oviews = replace(&mut self.views, tmp_views);
        let tmp_sty = self.take_u32();
        let osty = replace(&mut self.slot_ty, tmp_sty);
        let osof = replace(&mut self.slot_of, tmp_sof);
        let ig = replace(&mut self.in_ghost, false);
        self.unfold += 1;
        self.chain_depth += 1;
        let co = replace(&mut self.chain_ovf, pick(safe0, OVF_EXACT, OVF_PATH));
        let mut pre = self.tm.boolean(true);
        let mut no = self.take_u64();
        for j in 0..cb.contracts.len() {
            if cb.contracts[j].kind == CT_REQUIRES {
                no.clear_copy();
                let (fr, _v) = self.chain_in(cb, d.module, cb.contracts[j], &frame, &pc0, true, none, &mut no);
                pre = self.tm.and(pre, fr);
            }
        }
        let mut post = self.tm.boolean(true);
        if axiom {
            frame.set(
                0,
                if by_ref {
                    self.tm.unary(T_REF, r, W_OTHER, false)
                } else {
                    r
                },
            );
            for j in 0..cb.contracts.len() {
                if cb.contracts[j].kind == CT_ENSURES {
                    no.clear_copy();
                    let (fe, _v) = self.chain_in(cb, d.module, cb.contracts[j], &frame, &pc0, true, none, &mut no);
                    post = self.tm.and(post, fe);
                }
            }
        } else {
            let _ = self.chain_in(cb, d.module, site, &frame, &pc0, true, none, &mut leaves);
        }
        self.put_u64(no);
        self.put_u32(frame);
        self.chain_ovf = co;
        self.chain_depth -= 1;
        self.unfold -= 1;
        self.in_ghost = ig;
        let old_sof = replace(&mut self.slot_of, osof);
        self.put_u32(old_sof);
        let old_sty = replace(&mut self.slot_ty, osty);
        self.put_u32(old_sty);
        let old_views = replace(&mut self.views, oviews);
        self.put_u64(old_views);
        let old_esc = replace(&mut self.esc, oesc);
        self.put_u32(old_esc);
        self.mem = om;
        let safe = safe0 && !self.def_cut && !self.def_bad;
        let whole = !self.def_cut && !self.def_bad;
        if self.def_bad {
            leaves.clear_copy();
        }
        self.def_blocks = db;
        self.def_cut = dc;
        self.def_walk = dw;
        let old_rd = replace(&mut self.rd_conds, ord);
        self.put_u32(old_rd);
        let old_lk = replace(&mut self.links, olk);
        self.put_u64(old_lk);
        self.last_walked = true;
        let wrote = self.def_wrote;
        self.def_wrote = dwr || wrote;
        self.last_wrote = self.last_wrote || wrote;
        let old_bv = replace(&mut self.byval, obv);
        self.put_u32(old_bv);
        self.def_out = dout;
        let gd = self.def_guard;
        self.def_bad = dbad;
        let mut f = self.tm.not(pre);
        if axiom {
            f = self.tm.or(f, post);
        }
        let mut cover = self.tm.boolean(true);
        if !safe {
            if self.soft_check_k != 0 && whole && !gd && leaves.len() != 0 {
                cover = self.tm.boolean(true);
            } else {
                let mut paths = self.take_u32();
                paths.reserve(leaves.len());
                for j in 0..leaves.len() {
                    paths.push((leaves[j] >> 32) as u32);
                }
                cover = self.factor_or(&paths);
                self.put_u32(paths);
            }
            if !axiom && !self.def_bad && outp == NONE {
                self.def_dom.insert(r, cover);
            }
            let out = self.tm.not(cover);
            f = self.tm.or(f, out);
        }
        // Phase 2: derive bounding/monotonicity range facts and direct-alias shortcuts for total single-leaf specs.
        self.def_guard = dgd || !safe && !self.tm.is_true(cover);
        if self.soft_check_k != 0 && !axiom && !by_ref && whole && leaves.len() != 0 && self.tm.is_true(pre) && (safe || self.tm.is_true(
            cover,
        )) && !self.has_clause(d, CT_DECREASES) {
            let mut okb = true;
            let mut blo = Num::zero();
            let mut bhi = Num::zero();
            for j in 0..leaves.len() {
                let v = (leaves[j] & 0xFFFFFFFFu64) as u32;
                if v == NONE {
                    okb = false;
                    break;
                }
                switch self.lin_bounds(v) {
                    Some((lo, hi)) => {
                        if j == 0 || lo < blo {
                            blo = lo;
                        }
                        if j == 0 || bhi < hi {
                            bhi = hi;
                        }
                    },
                    None => {
                        okb = false;
                        break;
                    },
                }
            }
            if okb {
                self.call_bounds.insert(r, (blo, bhi));
            }
        }
        if !axiom && !by_ref && whole && leaves.len() == 1 && !self.has_clause(d, CT_DECREASES) {
            let v = (leaves[0] & 0xFFFFFFFFu64) as u32;
            if v != NONE && self.tm.at(v).op == T_REF {
                self.ret_ref.insert(r, v);
            }
        }
        if !axiom && !by_ref && leaves.len() == 1 && self.tm.is_true(pre) && !self.has_clause(d, CT_DECREASES) {
            let path = (leaves[0] >> 32) as u32;
            let v = (leaves[0] & 0xFFFFFFFFu64) as u32;
            if v != NONE && self.tm.is_true(path) && self.small(v) {
                self.exact.insert(r, v);
            } else if v != NONE && self.tm.is_true(path) && self.tm.is_bool(v) {
                self.qvalue.insert(r, v);
            }
        } else if !axiom && !by_ref && leaves.len() > 1 && leaves.len() <= 8 && self.tm.is_true(pre) && !self.has_clause(
            d,
            CT_DECREASES,
        ) {
            let mut q = self.tm.boolean(true);
            let mut any = false;
            for j in 0..leaves.len() {
                let path = (leaves[j] >> 32) as u32;
                let v = (leaves[j] & 0xFFFFFFFFu64) as u32;
                if v == NONE || !self.tm.is_bool(v) {
                    any = false;
                    break;
                }
                any = any || !self.tm.is_true(v) && !self.tm.is_false(v);
                let np = self.tm.not(path);
                let c = self.tm.or(np, v);
                q = self.tm.and(q, c);
            }
            if any {
                self.qvalue.insert(r, q);
            }
        }
        if self.closed_def {
            self.put_u64(leaves);
            return;
        }
        let st = self.alias_pool.len() as u64;
        for j in 0..leaves.len() {
            let v = (leaves[j] & 0xFFFFFFFFu64) as u32;
            if safe && !by_ref && v != NONE && self.sq_of(v) != 0 {
                self.alias_pool.push(v);
            }
        }
        if self.alias_pool.len() as u64 != st {
            self.alias.insert(r, st << 32 | self.alias_pool.len() as u64 - st);
        }
        if !axiom && !by_ref && leaves.len() != 0 && self.tm.is_true(pre) && self.is_ghost(d) && (self.seq_elem(
            d.module,
            vty,
        ) != TYPE_NONE || self.tm.is_int(r)) {
            let sp = self.spec_pool.len() as u64;
            let mut all_known = safe;
            for j in 0..leaves.len() {
                if (leaves[j] & 0xFFFFFFFFu64) as u32 != NONE {
                    self.spec_pool.push(leaves[j]);
                } else {
                    all_known = false;
                }
            }
            let cnt = self.spec_pool.len() as u64 - sp;
            self.spec_leaves.insert(r, sp << 32 | cnt);
            // Mark `TF_SPEC_TOTAL` only when no path truncated or panicked and every leaf returned a value.
            if all_known && cnt != 0 {
                self.tflag_set(r, TF_SPEC_TOTAL);
            }
        }
        // Phase 3: assemble the factored defining formula (`!pre || (path && r == val) || ...`) into `self.defs`/`def_of`.
        let mut known = !by_ref && leaves.len() > 1 && self.tm.is_bool(r);
        for j in 0..leaves.len() {
            known = known && (leaves[j] & 0xFFFFFFFFu64) as u32 != NONE;
        }
        if known {
            let mut alts = self.take_u32();
            for j in 0..leaves.len() {
                let (path, v) = ((leaves[j] >> 32) as u32, (leaves[j] & 0xFFFFFFFFu64) as u32);
                let nv = self.tm.not(v);
                if !self.conjunct(path, nv) {
                    alts.push(self.tm.and(path, v));
                }
            }
            let g = self.factor_or(&alts);
            self.put_u32(alts);
            if !axiom && self.tm.is_true(pre) && !self.has_clause(d, CT_DECREASES) && !self.qvalue.contains_key(&r) {
                let mut cs = self.take_u32();
                self.conjuncts(g, &mut cs, 0);
                let mut q = self.tm.boolean(true);
                for j in 0..cs.len() {
                    if self.tm.at(cs[j]).op != T_OR {
                        q = self.tm.and(q, cs[j]);
                    }
                }
                self.put_u32(cs);
                if !self.tm.is_true(q) {
                    self.qvalue_big.insert(r, q);
                }
            }
            let eq = self.tm.cmp(T_EQ, r, g);
            f = self.tm.or(f, eq);
            leaves.clear_copy();
        }
        for j in 0..leaves.len() {
            let path = (leaves[j] >> 32) as u32;
            let v0 = (leaves[j] & 0xFFFFFFFFu64) as u32;
            let v = if !by_ref {
                v0
            } else if v0 != NONE && self.tm.at(v0).op == T_REF {
                self.tm.at(v0).a
            } else {
                NONE
            };
            let one = if v == NONE {
                path
            } else {
                let re = pick(by_ref, r, self.eta(d.module, vty, r, 0));
                let mut eq = self.tm.cmp(T_EQ, re, v);
                if !by_ref {
                    let vp = self.variant_parts(d.module, vty, r, v);
                    if vp != NONE {
                        eq = self.tm.and(eq, vp);
                    }
                }
                if !by_ref && self.seq_elem(d.module, vty) != TYPE_NONE {
                    let nr = self.seq_len(re);
                    let nv = self.seq_len(v);
                    let le = self.tm.cmp(T_EQ, nr, nv);
                    eq = self.tm.and(eq, le);
                }
                self.tm.and(path, eq)
            };
            f = self.tm.or(f, one);
        }
        if !self.tm.is_true(f) && !self.tm.is_false(f) {
            self.anchor(r, f);
            self.tflag_set(r, TF_SPECD);
            if self.inst_on {
                self.inst_specd.push(r);
            }
        }
        if self.has_clause(d, CT_DECREASES) {
            self.tflag_set(r, TF_RECD);
        }
        let vp = self.vleaf_pool.len() as u64;
        for j in 0..leaves.len() {
            let v = (leaves[j] & 0xFFFFFFFFu64) as u32;
            if !by_ref && v != NONE && self.tm.at(v).op == T_AGG && !(self.tm.ref_at(v).k_ix == 0) {
                self.vleaf_pool.push(leaves[j]);
            }
        }
        if self.vleaf_pool.len() as u64 != vp {
            self.vleaf.insert(r, vp << 32 | self.vleaf_pool.len() as u64 - vp);
        }
        self.put_u64(leaves);
    }

    pub(module) fn ens_variants(self: &mut Self, f: u32, path: u32, depth: u32) {
        let x = self.tm.at(f);
        if depth >= 6 {
            return;
        }
        if x.op == T_AND {
            self.ens_variants(x.a, path, depth + 1);
            self.ens_variants(x.b, path, depth + 1);
        } else if x.op == T_OR {
            let na = self.tm.and(path, self.tm.not(x.a));
            self.ens_variants(x.b, na, depth + 1);
            let nb = self.tm.and(path, self.tm.not(x.b));
            self.ens_variants(x.a, nb, depth + 1);
        } else if x.op == T_EQ {
            for side in 0..2 {
                let (v, l) = pick(side == 0, (x.a, x.b), (x.b, x.a));
                let lx = self.tm.at(l);
                if lx.op == T_AGG && lx.k_ix != 0 && self.tm.at(v).op != T_AGG && self.tm.at(v).w == W_OTHER {
                    let st = self.vleaf_pool.len() as u64;
                    if let Some(e) = self.vleaf.get(&v) {
                        let e0 = *e;
                        for q in (e0 >> 32) as u32..((e0 >> 32) + (e0 & 0xFFFFFFFFu64)) as u32 {
                            self.vleaf_pool.push(self.vleaf_pool[q as usize]);
                        }
                    }
                    self.vleaf_pool.push(path as u64 << 32 | l as u64);
                    self.vleaf.insert(v, st << 32 | self.vleaf_pool.len() as u64 - st);
                    return;
                }
            }
        }
    }

    pub(module) fn variant_facts(self: &mut Self, x: u32, t: u32, d: u32, vi: i64, dm: ModuleId, dn: NodeId) {
        if !self.vleaf.contains_key(&x) || self.tflag(t, TF_SELD) {
            return;
        }
        self.tflag_set(t, TF_SELD);
        let e = *self.vleaf.get(&x).unwrap();
        let mut f = self.tm.boolean(true);
        for q in (e >> 32) as u32..((e >> 32) + (e & 0xFFFFFFFFu64)) as u32 {
            let path = (self.vleaf_pool[q as usize] >> 32) as u32;
            let v = (self.vleaf_pool[q as usize] & 0xFFFFFFFFu64) as u32;
            let k = (self.tm.num_at(v) - Num::one()).to_i64();
            let mut one = NONE;
            if d == NONE {
                let mut tag = k;
                let mut neg = false;
                if dn == NODE_NONE || self.enum_explicit_cached(dm, dn) && !lay::variant_tag(
                    self.pkg(),
                    dm,
                    dn,
                    k,
                    &mut tag,
                    &mut neg,
                ) {
                    return;
                }
                let tt = self.tm.at(t);
                one = self.tm.cmp(T_EQ, t, self.tm.int(wide(tag), tt.w, tt.sg));
            } else if k == vi {
                let mut ms = Vector::<u32>::new();
                self.tm.operands(v, &mut ms);
                one = self.tm.boolean(true);
                for j in 0..ms.len() {
                    let mx = self.tm.at(ms[j]);
                    let key = self.tm.int(wide(j as i64), 64, false);
                    let mj = self.sel(d, key, mx.w, mx.sg);
                    one = self.tm.and(one, self.tm.cmp(T_EQ, mj, ms[j]));
                }
            }
            if one != NONE {
                f = self.tm.and(f, self.imp(path, one));
            }
        }
        if !self.tm.is_true(f) {
            self.anchor(t, f);
        }
    }

    pub(module) fn chain_in(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        s: ir::ContractSite,
        state: &Vector<u32>,
        pc: &Vector<u32>,
        all: bool,
        wsp: tok::Span,
        leaves_out: &mut Vector<u64>,
    ) (u32, u32) {
        let oc = replace(
            &mut self.clause_cb,
            if s.check != NONE {
                cb as *const ir::CoreBody
            } else {
                null
            },
        );
        let fpc = self.fp_pc;
        let diff_body = cb as *const ir::CoreBody != self.b;
        let saved_esc = if diff_body {
            replace(&mut self.esc, Vector::<u32>::new())
        } else {
            Vector::<u32>::new()
        };
        let saved_aesc = if diff_body {
            replace(&mut self.aesc, Vector::<u32>::new())
        } else {
            Vector::<u32>::new()
        };
        let saved_views = if diff_body {
            replace(&mut self.views, Vector::<u64>::new())
        } else {
            Vector::<u64>::new()
        };
        let saved_pend = if diff_body {
            self.pend.clone()
        } else {
            Vector::<u64>::new()
        };
        let r = self.chain_walk(cb, cm, s, state, pc, all, wsp, leaves_out);
        if diff_body {
            self.esc = saved_esc;
            self.aesc = saved_aesc;
            self.views = saved_views;
            self.pend = saved_pend;
        }
        self.fp_pc = fpc;
        self.clause_cb = oc;
        return r;
    }

    fn merge_sub(self: &mut Self, a: &mut Sub, b: &Sub) bool {
        let n = a.state.len();
        if n != b.state.len() || n == 0 || a.state[n - 1] != b.state[n - 1] {
            return false;
        }
        let mut diff = self.take_u32();
        let m = n - 1;
        let mut i: usize = 0;
        let none4 = Simd::<u32, 4>::splat(NONE);
        if m >= 4 {
            let as_ = a.state.as_slice();
            let bs = b.state.as_slice();
            while i + 4 <= m {
                let va = simd::load::<u32, 4>(as_, i);
                let vb = simd::load::<u32, 4>(bs, i);
                let skip = va.equal(vb) | va.equal(none4) | vb.equal(none4);
                let mut dm = (!skip).to_bits() & 0xFu64;
                while dm != 0 {
                    let lane = dm.trailing_zeros();
                    dm &= dm - 1;
                    let idx = i + lane;
                    let ta = self.tm.at(as_[idx]);
                    let tb = self.tm.at(bs[idx]);
                    if ta.w == W_OTHER || ta.w != tb.w || ta.sg != tb.sg {
                        self.put_u32(diff);
                        return false;
                    }
                    diff.push(idx as u32);
                }
                i += 4;
            }
        }
        while i < m {
            let va = a.state[i];
            let vb = b.state[i];
            if va != vb && va != NONE && vb != NONE {
                let ta = self.tm.at(va);
                let tb = self.tm.at(vb);
                if ta.w == W_OTHER || ta.w != tb.w || ta.sg != tb.sg {
                    self.put_u32(diff);
                    return false;
                }
                diff.push(i as u32);
            }
            i += 1;
        }
        let min_c = a.conds.len().min(b.conds.len());
        let k = simd_prefix_eq_u32(&a.conds, &b.conds, min_c);
        let nt = self.tm.ts.len();
        let ps = unsafe &mut *self.ps.get();
        if ps.na_lits_stamp.len() < nt {
            vec_grow_zero_u16(&mut ps.na_lits_stamp, nt);
            vec_grow_zero_u32(&mut ps.na_lits_val, nt);
        }
        ps.na_lits_now = ps.na_lits_now.wrapping_add(1);
        if unlikely(ps.na_lits_now == 0) {
            zero_vec(&mut ps.na_lits_stamp);
            ps.na_lits_now = 1;
        }
        let mnow = ps.na_lits_now;
        for j in k..b.conds.len() {
            let fi = b.conds[j] as usize;
            ps.na_lits_stamp.set(fi, mnow);
            ps.na_lits_val.set(fi, 1);
        }
        let mut kept = self.take_u32();
        let mut ca = self.tm.boolean(true);
        for j in k..a.conds.len() {
            let f = a.conds[j];
            let fi = f as usize;
            if ps.na_lits_stamp[fi] != mnow {
                ca = self.tm.and(ca, f);
            } else if ps.na_lits_val[fi] != 2 {
                ps.na_lits_val.set(fi, 2);
                kept.push(f);
            }
        }
        let mut cb = self.tm.boolean(true);
        let bclen = b.conds.len();
        let bcp = b.conds.as_slice();
        let stp = ps.na_lits_stamp.as_slice();
        let vlp = ps.na_lits_val.as_slice();
        for j in k..bclen {
            let f = bcp[j];
            let fi = f as usize;
            if stp[fi] != mnow || vlp[fi] != 2 {
                cb = self.tm.and(cb, f);
            }
        }
        Prover::propagate_none_slots(&mut a.state, &b.state, m);
        for q in 0..diff.len() {
            let i = diff[q] as usize;
            let va = a.state[i];
            let vb = b.state[i];
            let ta = self.tm.at(va);
            let x = self.tm.var(ta.w, ta.sg);
            let fa = self.imp(ca, self.tm.cmp(T_EQ, x, va));
            let fb = self.imp(cb, self.tm.cmp(T_EQ, x, vb));
            self.anchor(x, self.tm.and(fa, fb));
            if ta.w > W_BOOL {
                if let (Some((la, ha)), Some((lb, hb))) = (self.lin_bounds(va), self.lin_bounds(vb)) {
                    let lo = pick(la < lb, la, lb);
                    let hi = pick(ha < hb, hb, ha);
                    self.call_bounds.insert(x, (lo, hi));
                }
            }
            a.state.set(i, x);
        }
        self.put_u32(diff);
        let mut alts = self.take_u32();
        alts.push(ca);
        alts.push(cb);
        let f = self.factor_or(&alts);
        self.put_u32(alts);
        a.conds.truncate_copy(k);
        if a.and_len > k {
            a.and_len = 0;
            a.and_val = NONE;
        }
        a.conds.extend_copy(&kept);
        self.put_u32(kept);
        if !self.tm.is_true(f) {
            a.conds.push(f);
        }
        return true;
    }

    // Exact boolean-diamond merge for `chain_walk`: collapses short-circuit `&&`/`||` diamonds
    // from O(2^N) to O(N) without fresh variables or precision loss.
    fn merge_bool_sub(self: &mut Self, a: &mut Sub, b: &Sub) bool {
        let n = a.state.len();
        if n != b.state.len() || n == 0 || a.state[n - 1] != b.state[n - 1] {
            return false;
        }
        let mut diff = self.take_u32();
        let m = n - 1;
        let mut i: usize = 0;
        let none4 = Simd::<u32, 4>::splat(NONE);
        if m >= 4 {
            let a_s = a.state.as_slice();
            let b_s = b.state.as_slice();
            let m4 = m.min(a_s.len()).min(b_s.len());
            while i <= m4 && m4 - i >= 4 {
                let va = simd::load::<u32, 4>(a_s, i);
                let vb = simd::load::<u32, 4>(b_s, i);
                let skip = va.equal(vb) | va.equal(none4) | vb.equal(none4);
                let mut dm = (!skip).to_bits() & 0xFu64;
                while dm != 0 {
                    let lane = dm.trailing_zeros();
                    dm &= dm - 1;
                    let idx = i + lane;
                    let ta = self.tm.at(a_s[idx]);
                    let tb = self.tm.at(b_s[idx]);
                    if ta.w != W_BOOL || tb.w != W_BOOL {
                        self.put_u32(diff);
                        return false;
                    }
                    diff.push(idx as u32);
                }
                i += 4;
            }
        }
        while i < m {
            let va = a.state[i];
            let vb = b.state[i];
            if va != vb && va != NONE && vb != NONE {
                let ta = self.tm.at(va);
                let tb = self.tm.at(vb);
                if ta.w != W_BOOL || tb.w != W_BOOL {
                    self.put_u32(diff);
                    return false;
                }
                diff.push(i as u32);
            }
            i += 1;
        }
        let min_c = a.conds.len().min(b.conds.len());
        let k = simd_prefix_eq_u32(&a.conds, &b.conds, min_c);
        let nt = self.tm.ts.len();
        // Phase 1: partition divergent condition suffixes beyond common prefix `k` using stamped `na_lits`.
        let ps = unsafe &mut *self.ps.get();
        if ps.na_lits_stamp.len() < nt {
            vec_grow_zero_u16(&mut ps.na_lits_stamp, nt);
            vec_grow_zero_u32(&mut ps.na_lits_val, nt);
        }
        ps.na_lits_now = ps.na_lits_now.wrapping_add(1);
        if unlikely(ps.na_lits_now == 0) {
            zero_vec(&mut ps.na_lits_stamp);
            ps.na_lits_now = 1;
        }
        let mnow = ps.na_lits_now;
        for j in k..b.conds.len() {
            let fi = b.conds[j] as usize;
            ps.na_lits_stamp.set(fi, mnow);
            ps.na_lits_val.set(fi, 1);
        }
        let mut kept = self.take_u32();
        let mut ca_lits = self.take_u32();
        let mut ca = self.tm.boolean(true);
        for j in k..a.conds.len() {
            let f = a.conds[j];
            let fi = f as usize;
            if ps.na_lits_stamp[fi] != mnow {
                if !self.tm.is_true(f) {
                    ca_lits.push(f);
                    ca = self.tm.and(ca, f);
                }
            } else if ps.na_lits_val[fi] != 2 {
                ps.na_lits_val.set(fi, 2);
                kept.push(f);
            }
        }
        let mut cb_lits = self.take_u32();
        let mut cb = self.tm.boolean(true);
        let bcs = b.conds.as_slice();
        let sts = ps.na_lits_stamp.as_slice();
        let vls = ps.na_lits_val.as_slice();
        for j in k..bcs.len() {
            let f = bcs[j];
            let fi = f as usize;
            if sts[fi] != mnow || vls[fi] != 2 {
                if !self.tm.is_true(f) {
                    cb_lits.push(f);
                    cb = self.tm.and(cb, f);
                }
            }
        }
        // Phase 2: require complementary split conditions (`ca == !cb`) and combine differing boolean locals via `or`/`and`/`ite`.
        let mut comp = false;
        if diff.len() != 0 && ca_lits.len() == 1 && cb_lits.len() == 1 && self.tm.find_not(ca) == cb {
            comp = true;
        }
        if !comp {
            self.put_u32(ca_lits);
            self.put_u32(cb_lits);
            self.put_u32(kept);
            self.put_u32(diff);
            return false;
        }
        for q in 0..diff.len() {
            let idx = diff[q] as usize;
            let va = a.state[idx];
            let vb = b.state[idx];
            let sc = self.tm.is_true(va) || self.tm.is_false(va) || va == ca || va == cb || self.tm.is_true(vb) || self.tm.is_false(
                vb,
            ) || vb == ca || vb == cb;
            if !sc {
                self.put_u32(ca_lits);
                self.put_u32(cb_lits);
                self.put_u32(kept);
                self.put_u32(diff);
                return false;
            }
        }
        Prover::propagate_none_slots(&mut a.state, &b.state, m);
        let dlen = diff.len();
        for q in 0..dlen {
            let idx = diff[q] as usize;
            let va = a.state[idx];
            let vb = b.state[idx];
            let nv = if self.tm.is_true(va) || va == ca {
                self.tm.or(ca, vb)
            } else if self.tm.is_true(vb) || vb == cb {
                self.tm.or(cb, va)
            } else if self.tm.is_false(va) || va == cb {
                self.tm.and(cb, vb)
            } else {
                self.tm.and(ca, va)
            };
            a.state.set(idx, nv);
        }
        self.put_u32(ca_lits);
        self.put_u32(cb_lits);
        self.put_u32(diff);
        a.conds.truncate_copy(k);
        if a.and_len > k {
            a.and_len = 0;
            a.and_val = NONE;
        }
        a.conds.extend_copy(&kept);
        self.put_u32(kept);
        return true;
    }

    @always_inline
    const fn propagate_none_slots(a: &mut Vector<u32>, b: &Vector<u32>, m: usize) {
        let none4 = Simd::<u32, 4>::splat(NONE);
        let mut si: usize = 0;
        if m >= 4 {
            let a_s = a.as_mut_slice();
            let b_s = b.as_slice();
            let m4 = m.min(a_s.len()).min(b_s.len());
            while si <= m4 && m4 - si >= 4 {
                let va = simd::load::<u32, 4>(a_s, si);
                let vb = simd::load::<u32, 4>(b_s, si);
                let res = simd::choose(va.equal(none4) | vb.equal(none4), none4, va);
                simd::store::<u32, 4>(a_s, si, res);
                si += 4;
            }
        }
        while si < m {
            if a[si] == NONE || b[si] == NONE {
                a.set(si, NONE);
            }
            si += 1;
        }
    }

    @always_inline
    const fn pc_bloom_has(pc: &Vector<u32>, pc_bloom: u64, t: u32) bool {
        if pc.len() == 0 {
            return false;
        }
        let h = (t as u64 * 2654435761u64) as u32;
        let bm = 1u64 << (h >> 26) as u64 | 1u64 << (h >> 20 & 63) as u64;
        return (pc_bloom & bm) == bm && pc.contains(&t);
    }

    pub(module) fn is_bool_calls_only(tm: &Terms, f: u32, depth: u32) bool {
        if depth >= 16 {
            return false;
        }
        let x = tm.ref_at(f);
        if x.op == T_BOOL || x.op == T_CALL && x.w == W_BOOL {
            return true;
        }
        if x.op == T_NOT {
            return Prover::is_bool_calls_only(tm, x.a, depth + 1);
        }
        if x.op == T_AND || x.op == T_OR {
            return Prover::is_bool_calls_only(tm, x.a, depth + 1) && Prover::is_bool_calls_only(tm, x.b, depth + 1);
        }
        return false;
    }

    const fn bool_merge_ok(cb: &ir::CoreBody, blk: u32) bool {
        let mut ct = cb.block(blk).term;
        if ct.kind == ir::TM_GOTO {
            ct = cb.block(ct.t0).term;
        }
        if ct.kind != ir::TM_SWITCH {
            return true;
        }
        if ct.sw_len == 1 {
            let st0 = (cb.switch_pair(ct.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let st1 = ct.t0;
            let b0 = cb.block(st0).term;
            let b1 = cb.block(st1).term;
            return (b0.kind == ir::TM_GOTO || b0.kind == ir::TM_CALL) && b0.t0 == st1 || (b1.kind == ir::TM_GOTO || b1.kind == ir::TM_CALL) && b1.t0 == st0;
        }
        return false;
    }

    // Symbolically walks a pure contract clause or spec-function body (`cb`, entry `s.chain`) over
    // a worklist of `Sub` states, collapsing short-circuit boolean diamonds via `merge_bool_sub` and
    // returning `(path_cond, result_term)` leaf pairs (bounded by `self.budget` and `DEF_PATHS`).
    fn chain_walk(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        s: ir::ContractSite,
        state: &Vector<u32>,
        pc: &Vector<u32>,
        all: bool,
        wsp: tok::Span,
        leaves_out: &mut Vector<u64>,
    ) (u32, u32) {
        let mut alts = self.take_u32();
        let mut value = NONE;
        let mut subs = self.take_subs();
        subs.push(self.take_sub(state, s.chain));
        let mut leaves: u32 = 0;
        let mut edges = self.take_u64();
        let pc_len = pc.len();
        let mut pc_bloom: u64 = 0;
        for pi in 0..pc_len {
            let h = (pc[pi] as u64 * 2654435761u64) as u32;
            pc_bloom |= 1u64 << (h >> 26) as u64 | 1u64 << (h >> 20 & 63) as u64;
        }
        let mut full = self.take_u32();
        full.extend_copy(pc);
        let merge_on = s.check == NONE && self.soft_check_k != 0;
        let has_quants = cb.quants.len() != 0;
        // Phase 1: detect pure boolean-returning spec bodies eligible for `merge_bool_sub` diamond folding.
        let mut def_bool = false;
        if s.check == NONE && !has_quants && self.def_out == NONE && cb.returns != 0 && self.ty_of(cm, cb.local(0).ty).0 == W_BOOL {
            if !self.is_ghost(cb.owner) {
                def_bool = true;
            } else {
                let mut nret: u32 = 0;
                for bi in 0..cb.blocks_len() {
                    if cb.block(bi as u32).term.kind == ir::TM_RETURN {
                        nret += 1;
                        if nret > 1 {
                            break;
                        }
                    }
                }
                def_bool = nret == 1;
            }
        }
        let pure_bool_def = !merge_on && s.value == ir::IR_NONE && s.check == NONE && def_bool;
        let bool_merge = !merge_on && s.value == ir::IR_NONE && (s.check != NONE || def_bool);
        let mut has_panics_ct = false;
        if s.check == NONE {
            for ci in 0..cb.contracts.len() {
                if cb.contracts[ci].kind == CT_PANICS && cb.contracts[ci].cont != ir::IR_NONE {
                    has_panics_ct = true;
                    break;
                }
            }
        }
        // Phase 2: bounded worklist execution stepping statements/terminators and collecting `(cond, value)` leaves.
        for _k in 0..self.budget {
            if subs.len() == 0 {
                break;
            }
            if !self.spend() {
                if self.over_at.len() == 0 {
                    self.over_at = String::from_str("the walk of a contract clause");
                }
                self.budget_spent();
                self.put_subs(subs);
                self.put_u32(alts);
                self.put_u64(edges);
                self.put_u32(full);
                return self.tm.boolean(false), NONE;
            }
            let mut sb = if merge_on || pure_bool_def {
                let mut bi: usize = 0;
                for j in 1..subs.len() {
                    if subs[j].blk < subs[bi].blk {
                        bi = j;
                    }
                }
                let mut cur = subs.remove(bi).unwrap();
                if merge_on {
                    let mut j: usize = 0;
                    while j < subs.len() {
                        if subs[j].blk == cur.blk && self.merge_sub(&mut cur, &subs[j]) {
                            self.put_sub(subs.remove(j).unwrap());
                        } else {
                            j += 1;
                        }
                    }
                } else {
                    let mut j: usize = 0;
                    while j < subs.len() {
                        if subs[j].blk == cur.blk && self.merge_bool_sub(&mut cur, &subs[j]) {
                            self.put_sub(subs.remove(j).unwrap());
                        } else {
                            j += 1;
                        }
                    }
                }
                cur
            } else {
                let mut cur = subs.pop().unwrap();
                if bool_merge && cur.blk != s.check && subs.len() != 0 && subs[subs.len() - 1].blk == cur.blk && Prover::bool_merge_ok(
                    cb,
                    cur.blk,
                ) {
                    while subs.len() != 0 && subs[subs.len() - 1].blk == cur.blk && self.merge_bool_sub(
                        &mut cur,
                        &subs[subs.len() - 1],
                    ) {
                        self.put_sub(subs.pop().unwrap());
                    }
                }
                cur
            };
            full.truncate_copy(pc_len);
            full.extend_copy(&sb.conds);
            self.fp_pc = &full;
            if has_quants {
                let qi = Prover::quant_at(cb, sb.blk);
                if qi != NONE {
                    let qs = cb.quants[qi as usize];
                    let q = self.quantifier(cb, cm, qi, &mut sb.state, &full, all);
                    self.write_place(cb, cm, &mut sb.state, qs.result, q, all);
                    sb.blk = qs.exit;
                    subs.push(sb);
                    continue;
                }
            }
            if s.check == NONE {
                if has_panics_ct {
                    let mut skip = NONE;
                    for ci in 0..cb.contracts.len() {
                        if cb.contracts[ci].kind == CT_PANICS && cb.contracts[ci].chain == sb.blk && cb.contracts[ci].cont != ir::IR_NONE {
                            skip = cb.contracts[ci].cont;
                            break;
                        }
                    }
                    if skip != NONE {
                        sb.blk = skip;
                        subs.push(sb);
                        continue;
                    }
                }
                self.def_blocks += 1;
                if self.def_blocks > DEF_BLOCKS {
                    self.def_cut = true;
                    self.fp_bad = true;
                    self.put_sub(sb);
                    continue;
                }
            }
            let bb = cb.block(sb.blk);
            let n0 = full.len();
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = cb.stmt(sid);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let sp = pick(wsp.end > wsp.start, wsp, st.span);
                let key = OB_OVERFLOW << 56 | (cm as u64 & 0xFFFF) << 40 | sid as u64;
                let (w0, s0) = (self.wpc, self.wsp);
                if self.omi_on && !all {
                    self.wpc = &mut full;
                    self.wsp = sp;
                }
                let v = self.rvalue(cb, cm, &mut sb.state, &mut full, st.rvalue, all, self.chain_ovf, key, sp);
                self.wpc = w0;
                self.wsp = s0;
                self.write_place(cb, cm, &mut sb.state, st.place, v, all);
            }
            for j in n0..full.len() {
                sb.conds.push(full[j]);
            }
            self.take_rd(&mut sb.conds);
            let t = bb.term;
            if s.check == NONE && t.kind == ir::TM_RETURN {
                let v = if self.def_out != NONE {
                    sb.state[self.def_out as usize]
                } else {
                    self.local_val(cb, cm, &mut sb.state, 0)
                };
                let path = self.sub_conds_and(&mut sb);
                leaves_out.push(path as u64 << 32 | v as u64);
                self.put_sub(sb);
                continue;
            }
            if sb.blk == s.check {
                let mut c = self.operand(cb, cm, &mut sb.state, t.a, all);

                if sb.conds.len() != 0 || pc_len != 0 {
                    let nc = self.tm.find_not(c);
                    if nc != NONE && (sb.conds.contains(&nc) || Prover::pc_bloom_has(pc, pc_bloom, nc)) {
                        c = self.tm.boolean(false);
                    } else if (sb.conds.contains(&c) || Prover::pc_bloom_has(pc, pc_bloom, c)) && !self.may_claim(c, 0) {
                        c = self.tm.boolean(true);
                    }
                }
                let path = self.sub_conds_and(&mut sb);
                let pc1 = self.tm.and(path, c);
                if !self.tm.is_false(pc1) {
                    alts.push(pc1);
                }
                leaves += 1;
                if s.value != ir::IR_NONE {
                    value = if leaves == 1 && (sb.conds.len() == 0 || self.holds(pc, path)) {
                        self.operand(cb, cm, &mut sb.state, s.value, all)
                    } else {
                        NONE
                    };
                }
                self.put_sub(sb);
                continue;
            }
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
                sb.blk = t.t0;
                subs.push(sb);
            } else if t.kind == ir::TM_ASSERT {
                let c = self.operand(cb, cm, &mut sb.state, t.a, all);
                if self.def_walk && !self.tm.is_true(c) {
                    self.def_guard = true;
                }
                self.take_rd(&mut sb.conds);
                sb.conds.push(c);
                sb.blk = t.t0;
                subs.push(sb);
            } else if t.kind == ir::TM_SWITCH {
                edges.clear_copy();
                self.switch_edges(cb, cm, &mut sb.state, &t, all, &mut edges);
                self.take_rd(&mut sb.conds);
                let has_conds = sb.conds.len() != 0 || pc.len() != 0;
                let mut live: usize = 0;
                for j in 0..edges.len() {
                    let c = (edges[j] & 0xFFFFFFFFu64) as u32;
                    if self.tm.is_false(c) {
                        continue;
                    }
                    if has_conds {
                        let nc = self.tm.find_not(c);
                        if nc != NONE && (sb.conds.contains(&nc) || Prover::pc_bloom_has(pc, pc_bloom, nc)) {
                            continue;
                        }
                    }
                    edges.set(live, edges[j]);
                    live += 1;
                }
                if live != 0 {
                    if bool_merge && live == 2 && t.sw_len == 1 {
                        let t0 = (edges[0] >> 32) as u32;
                        let t1 = (edges[1] >> 32) as u32;
                        let bt0 = cb.block(t0).term;
                        if t1 != s.check && (bt0.kind == ir::TM_GOTO || bt0.kind == ir::TM_CALL) && bt0.t0 == t1 && Prover::bool_merge_ok(
                            cb,
                            t1,
                        ) {
                            edges.swap(0, 1);
                        }
                    }
                    if live > 1 && sb.conds.len() > sb.and_len {
                        let _ = self.sub_conds_and(&mut sb);
                    }
                    if live > 1 {
                        subs.reserve(live - 1);
                    }
                    for j in 0..live - 1 {
                        let mut ns = self.take_sub(&sb.state, (edges[j] >> 32) as u32);
                        let ec = (edges[j] & 0xFFFFFFFFu64) as u32;
                        ns.conds.reserve(sb.conds.len() + 1);
                        ns.conds.extend_copy(&sb.conds);
                        ns.and_len = sb.and_len;
                        ns.and_val = sb.and_val;
                        if bool_merge && self.tm.at(ec).op == T_AND {
                            self.conjuncts(ec, &mut ns.conds, 0);
                        } else {
                            ns.conds.push(ec);
                        }
                        subs.push(ns);
                    }
                    let ec_last = (edges[live - 1] & 0xFFFFFFFFu64) as u32;
                    if bool_merge && self.tm.at(ec_last).op == T_AND {
                        self.conjuncts(ec_last, &mut sb.conds, 0);
                    } else {
                        sb.conds.push(ec_last);
                    }
                    sb.blk = (edges[live - 1] >> 32) as u32;
                    subs.push(sb);
                } else {
                    self.put_sub(sb);
                }
            } else if t.kind == ir::TM_CALL {
                let sp = pick(wsp.end > wsp.start, wsp, t.span);
                let key = OB_OVERFLOW << 56 | (cm as u64 & 0xFFFF) << 40 | 1 << 39 | t.span.start as u64;
                let n1 = full.len();
                self.chain_call(cb, cm, &mut sb.state, &mut full, &t, all, key, sp);
                for j in n1..full.len() {
                    sb.conds.push(full[j]);
                }
                self.take_rd(&mut sb.conds);
                sb.blk = t.t0;
                subs.push(sb);
            } else {
                if self.def_walk {
                    self.def_guard = true;
                }
                self.put_sub(sb);
            }
        }
        let factored = self.factor_or(&alts);
        self.put_subs(subs);
        self.put_u32(alts);
        self.put_u64(edges);
        self.put_u32(full);
        return factored, value;
    }

    pub(module) fn trigger_value(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        let d = t.callee;
        if d.node == NODE_NONE || d.node != self.trigd || d.module as i32 != self.trigm || t.args_len != 1 || t.dests_len != 1 {
            return NONE;
        }
        let v = self.operand(cb, cm, state, cb.oper_arg(t.args_start as usize), all);
        if self.utrig_on && !self.utrig.contains(&v) {
            self.utrig.push(v);
        }
        return v;
    }

    fn chain_call(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
        key: u64,
        sp: tok::Span,
    ) {
        let mut r = self.trigger_value(cb, cm, state, t, all);
        if r == NONE && self.wide_mut_op(cb, cm, state, pc, t, all, self.chain_ovf, key, sp) {
            return;
        }
        if r == NONE {
            r = self.wide_op(cb, cm, state, pc, t, all, self.chain_ovf, key, sp);
        }
        if r == NONE && t.dests_len == 1 {
            r = self.secret_op(cb, cm, state, pc, t, all);
        }
        if r == NONE && t.dests_len == 1 {
            r = self.float_call(cb, cm, state, t, all);
        }
        if r == NONE && t.dests_len == 1 {
            r = self.simd_call(cb, cm, state, pc, t, all, true);
        }
        if r == NONE && t.dests_len == 1 {
            r = self.soft_op(cb, cm, state, t, all);
        }
        if r == NONE && t.dests_len == 1 {
            r = self.unal_read(cb, cm, state, pc, t, all);
        }
        let back = self.links_of(cb, state, t, all);
        if r == NONE {
            let id = self.call_seq + 1;
            r = self.call_value(cb, cm, state, t, all);
            if self.call_outs_id != id {
                self.call_outs.clear_copy();
                self.call_wrote = true;
                self.call_via = DefId { module: 0, node: NODE_NONE };
            }
            let tmp_vb = self.take_u64();
            let vb = replace(&mut self.call_via_binds, tmp_vb);
            self.chain_ensures(cb, cm, state, t, r, all, sp, self.call_via, &vb);
            let old_vb = replace(&mut self.call_via_binds, vb);
            self.put_u64(old_vb);
            self.write_outs(cb, cm, state, t, all);
            if self.def_walk && self.call_wrote && self.may_write(cb, t) {
                for j in 0..t.args_len {
                    let op = cb.operand(cb.oper_arg((t.args_start + j) as usize));
                    let mv = if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
                        0u8
                    } else {
                        self.mut_view_ty(cm, op.ty)
                    };
                    if mv == 1 {
                        self.def_bad = true;
                    } else if mv == 2 {
                        let n = state.len() - 1;
                        state.set(n, self.tm.var(W_OTHER, false));
                    }
                }
            }
        }
        self.give_back(cb, state, &back, all);
        if t.dests_len == 1 {
            self.write_place(cb, cm, state, cb.dest_arg(t.dests_start as usize), r, all);
        } else {
            for j in t.dests_start..t.dests_start + t.dests_len {
                self.write_place(cb, cm, state, cb.dest_arg(j as usize), NONE, all);
            }
        }
    }

    pub(module) fn write_outs(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) {
        for j in 0..t.args_len {
            let ma = self.mut_arg(cb, cm, state, t, j);
            if ma == MA_NONE {
                continue;
            }
            let mut nv = NONE;
            for q in 0..self.call_outs.len() {
                if (self.call_outs[q] >> 32) as u32 == j {
                    nv = (self.call_outs[q] & 0xFFFFFFFFu64) as u32;
                }
            }
            if ma >> 32 == MA_PLACE {
                self.write_place(cb, cm, state, (ma & 0xFFFFFFFFu64) as u32, nv, all);
            } else if ma >> 32 == MA_SLOT {
                let l = (ma & 0xFFFFFFFFu64) as u32;
                if nv == NONE {
                    self.forget(cb, cm, state, l);
                } else {
                    state.set(l as usize, nv);
                }
            } else if self.def_walk {
                self.def_bad = true;
            }
        }
    }

    fn chain_ensures(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        r: u32,
        all: bool,
        sp: tok::Span,
        via: DefId,
        via_binds: &Vector<u64>,
    ) {
        let callee = pick(via.node != NODE_NONE, via, t.callee);
        let d = self.contract_of(callee);
        if r == NONE || d.node == NODE_NONE || self.is_ghost(callee) || !self.has_clause(d, CT_ENSURES) || self.chain_depth > 4 || !self.ends(
            callee,
            0,
        ) {
            return;
        }
        let ccb = switch self.contract_body(d) {
            Some(b) => b,
            None => {
                return;
            },
        };
        let dm = d.module;
        for j in 0..t.args_len {
            if self.def_walk && self.mut_param(t, j) {
                return;
            }
        }
        let mut frame = Vector::<u32>::new();
        fill(&mut frame, ccb.locals_len() + 1);
        frame.set(ccb.locals_len(), state[state.len() - 1]);
        for j in 0..t.args_len {
            if ccb.returns + j < ccb.locals_len() as u32 {
                let x = self.operand(cb, cm, state, cb.oper_arg((t.args_start + j) as usize), all);
                frame.set((ccb.returns + j) as usize, self.implicit_ref(cb, t, j, x));
            }
        }
        if ccb.returns == 1 {
            frame.set(0, r);
        }
        let mut binds = Vector::<u64>::new();
        if via.node != NODE_NONE {
            binds.extend_copy(via_binds);
        } else {
            self.contract_binds(cb, cm, t, d, &mut binds);
        }
        binds.extend_copy(&self.subst);
        let outer = replace(&mut self.subst, binds);
        let om = self.mem;
        if om == null {
            self.mem = state;
        }
        let co = replace(&mut self.chain_ovf, OVF_EXACT);
        let mut none = Vector::<u32>::new();
        for j in 0..ccb.contracts.len() {
            let s = ccb.contracts[j];
            if (s.kind == CT_OLD || s.kind == CT_OLD_RUN) && s.value != ir::IR_NONE {
                let (_f, v) = self.chain(ccb, dm, s, &frame, &mut none, true, sp);
                let o = ccb.place(ccb.operand(s.value).data).base;
                if v != NONE {
                    frame.set(o as usize, v);
                }
            }
        }
        for j in 0..ccb.contracts.len() {
            let s = ccb.contracts[j];
            if s.kind == CT_ENSURES {
                let (f, _v) = self.chain(ccb, dm, s, &frame, &mut none, true, sp);
                self.view_defs(f, 0);
                self.anchor(r, f);
            }
        }
        self.chain_ovf = co;
        self.mem = om;
        self.subst = outer;
    }
}
