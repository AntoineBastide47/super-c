// Callee footprints (`foot_of`, `foot_body`), call/drop/epoch framing, mutable invariant
// framing (`mi_*`), separation reads, allocator framing, and static/raw-pointer writes.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import std::collections::heap as hp;
import ir::facts as fx;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;
import prove::prove::driver as *;

extend Prover {
    pub(module) fn foot_of(self: &mut Self, d: DefId, binds: &Vector<u64>) u64 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return FP_ALL;
        }
        if self.is_ghost(d) {
            return 0;
        }
        let ic = self.ast_of(d.module).container_of(d.node);
        if ic != NODE_NONE && self.ast_of(d.module).at_const(ic).kind == NodeKind::NODE_INTERFACE {
            if self.pure_const_iface(d) {
                return 0;
            }
            return pick(self.cmp_member(d), FP_STATIC, FP_ALL);
        }
        if self.wide_kind(d) != 0 || self.soft_kind(d) != 0 {
            return 0;
        }
        let mut key = skey_mix(1, d.module as u64 << 32 | d.node as u64);
        for j in 0..binds.len() / 2 {
            let b = binds[2 * j + 1];
            key = skey_mix(
                skey_mix(key, binds[2 * j]),
                self.type_key((b >> 32) as ModuleId, (b & 0xFFFFFFFFu64) as TypeId, 0),
            );
        }
        if let Some(v) = self.fp_memo.get(&key) {
            return *v;
        }
        let d0 = self.fp_busy.len();
        let dkey = key ^ (d0 as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        if d0 != 0 {
            if let Some(v) = self.fp_tmp.get(&dkey) {
                for q in 1..self.fp_rests.len() {
                    self.fp_rests.set(q, true);
                }
                self.fp_cut = true;
                return *v;
            }
        }
        for j in 0..self.fp_busy.len() {
            if self.fp_busy[j] == key {
                self.fp_guess.set(j, true);
                for q in j + 1..self.fp_busy.len() {
                    self.fp_rests.set(q, true);
                    self.fp_cyc.set(q, true);
                }
                return 0;
            }
        }
        if d0 >= FP_DEPTH {
            for q in 1..self.fp_rests.len() {
                self.fp_rests.set(q, true);
            }
            self.fp_cut = true;
            return FP_ALL;
        }
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                self.fp_memo.insert(key, FP_ALL);
                return FP_ALL;
            },
        };
        self.fp_busy.push(key);
        self.fp_guess.push(false);
        self.fp_rests.push(false);
        self.fp_cyc.push(false);
        let n0 = self.subst.len();
        self.subst.extend_copy(binds);
        let (f0, rr) = self.foot_body(cb);
        self.subst.truncate_copy(n0);
        let _ = self.fp_busy.pop();
        let guessed = self.fp_guess.pop().unwrap();
        let rests = self.fp_rests.pop().unwrap();
        let cyc = self.fp_cyc.pop().unwrap();
        let f = pick(guessed && (f0 == FP_ALL || (f0 & FP_LEN) != 0), FP_ALL, f0);
        if d0 == 0 {
            if self.fp_tmp.len() != 0 {
                self.fp_tmp.clear();
            }
            self.fp_memo.insert(key, f);
            self.rp_memo.insert(key, rr);
            return f;
        }
        if rests {
            if f == FP_ALL || !cyc && !guessed {
                self.fp_tmp.insert(dkey, f);
            }
            return f;
        }
        self.fp_memo.insert(key, f);
        self.rp_memo.insert(key, rr);
        return f;
    }

    fn res_place(self: &mut Self, d: DefId, binds: &Vector<u64>) u32 {
        if self.foot_of(d, binds) == FP_ALL {
            return NONE;
        }
        let mut key = skey_mix(1, d.module as u64 << 32 | d.node as u64);
        for j in 0..binds.len() / 2 {
            let b = binds[2 * j + 1];
            key = skey_mix(
                skey_mix(key, binds[2 * j]),
                self.type_key((b >> 32) as ModuleId, (b & 0xFFFFFFFFu64) as TypeId, 0),
            );
        }
        return switch self.rp_memo.get(&key) {
            Some(r) => *r,
            None => NONE,
        };
    }

    fn fp_place(
        self: &Self,
        cb: &ir::CoreBody,
        p: &ir::Place,
        pdp: &Vector<u32>,
        pds_pool: &Vector<u32>,
        pds_span: &Vector<u64>,
        steps: &mut Vector<u32>,
    ) u32 {
        steps.clear_copy();
        let base = p.base as usize;
        if cb.local(base as u32).storage == ir::LS_STATIC_REF {
            for q in 0..p.proj_len {
                let pj = cb.proj(p.proj_start + q);
                if pj.kind == ir::PJ_DEREF {
                    return PD_UNKNOWN;
                }
                if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                    let (bm, bt) = self.resolve(cb.module, self.proj_base_ty(cb, p, q));
                    let bk = self.ast_of(bm).type_at(bt).kind;
                    if bk == TypeKind::TYPE_SLICE || bk == TypeKind::TYPE_POINTER {
                        return PD_UNKNOWN;
                    }
                }
            }
            return PD_STATIC;
        }
        let mut par = PD_LOCAL;
        let mut j: u32 = 0;
        if p.proj_len != 0 && cb.proj(p.proj_start).kind == ir::PJ_DEREF {
            par = pdp[base];
            if par == PD_UNKNOWN {
                return PD_UNKNOWN;
            }
            let sp = pds_span[base];
            let s = (sp >> 32) as usize;
            let l = (sp & 0xFFFFFFFFu64) as usize;
            for k in s..s + l {
                steps.push(pds_pool[k]);
            }
            j = 1;
        }
        for q in j..p.proj_len {
            let pj = cb.proj(p.proj_start + q);
            if pj.kind == ir::PJ_DEREF {
                if par == PD_LOCAL || par == PD_STATIC {
                    return PD_UNKNOWN;
                }
                steps.push(FP_DEREF);
            } else if pj.kind == ir::PJ_FIELD && pj.data != ir::PJ_UNION_FIELD {
                let ix = if pj.data == ir::IR_NONE {
                    self.field_index(cb.module, self.proj_base_ty(cb, p, q), pj.sub)
                } else {
                    pj.data as i64
                };
                if ix < 0 && pj.data == ir::IR_NONE && q + 1 == p.proj_len {
                    let (dm, dn) = self.decl_of(cb.module, self.proj_base_ty(cb, p, q));
                    if dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).is_ghost_field(
                        pj.sub,
                    ) {
                        steps.push(FP_GHOST);
                        return par;
                    }
                }
                if ix < 0 {
                    return PD_UNKNOWN;
                }
                steps.push(ix as u32);
            } else {
                let (bm, bt) = self.resolve(cb.module, self.proj_base_ty(cb, p, q));
                let bk = self.ast_of(bm).type_at(bt).kind;
                let sp = pds_span[base];
                let s = (sp >> 32) as usize;
                let l = (sp & 0xFFFFFFFFu64) as usize;
                let elems = q == 0 && bk == TypeKind::TYPE_POINTER && l != 0 && pds_pool[s + l - 1] == FP_ELEMS && pdp[base] != PD_UNKNOWN && pdp[base] != PD_LOCAL && pdp[base] != PD_STATIC;
                if (bk == TypeKind::TYPE_SLICE || bk == TypeKind::TYPE_POINTER) && !elems {
                    return PD_UNKNOWN;
                }
                for q2 in q + 1..p.proj_len {
                    if cb.proj(p.proj_start + q2).kind == ir::PJ_DEREF {
                        return PD_UNKNOWN;
                    }
                }
                if elems {
                    for k in s..s + l {
                        steps.push(pds_pool[k]);
                    }
                    return pdp[base];
                }
                if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                    steps.push(FP_ELEMS);
                }
                return par;
            }
        }
        return par;
    }

    fn fp_operand(
        self: &Self,
        cb: &ir::CoreBody,
        o: u32,
        pdp: &Vector<u32>,
        pds_pool: &Vector<u32>,
        pds_span: &Vector<u64>,
        steps: &mut Vector<u32>,
    ) u32 {
        steps.clear_copy();
        let op = cb.operand(o);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return PD_UNKNOWN;
        }
        let p = cb.place(op.data);
        let pty = if p.proj_len == 0 {
            cb.local(p.base).ty
        } else {
            cb.proj(p.proj_start + p.proj_len - 1).ty
        };
        let pk = self.ast_of(cb.module).type_at(pty).kind;
        if pty != TYPE_NONE && pk != TypeKind::TYPE_REFERENCE && pk != TypeKind::TYPE_POINTER {
            return self.fp_place(cb, &p, pdp, pds_pool, pds_span, steps);
        }
        if p.proj_len == 0 {
            let sp = pds_span[p.base as usize];
            let s = (sp >> 32) as usize;
            let l = (sp & 0xFFFFFFFFu64) as usize;
            for k in s..s + l {
                steps.push(pds_pool[k]);
            }
            return pdp[p.base as usize];
        }
        let par = self.fp_place(cb, &p, pdp, pds_pool, pds_span, steps);
        if par == PD_LOCAL || par == PD_STATIC || par == PD_UNKNOWN {
            return PD_UNKNOWN;
        }
        steps.push(FP_DEREF);
        return par;
    }

    fn local_def_counts_into(cb: &ir::CoreBody, defs: &mut Vector<u32>) {
        let n = cb.locals_len();
        defs.clear_copy();
        defs.resize_default(n);
        for bi in 0..cb.blocks_len() {
            let bk = cb.block(bi as u32);
            for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = cb.stmt(si);
                if st.kind == ir::ST_ASSIGN && cb.place(st.place).proj_len == 0 {
                    let l = cb.place(st.place).base as usize;
                    defs.set(l, defs[l] + 1);
                }
            }
            if bk.term.kind == ir::TM_CALL {
                for j in bk.term.dests_start..bk.term.dests_start + bk.term.dests_len {
                    let dp = cb.dest_arg(j as usize);
                    if dp != ir::IR_NONE && cb.place(dp).proj_len == 0 {
                        let l = cb.place(dp).base as usize;
                        defs.set(l, defs[l] + 1);
                    }
                }
            }
        }
    }

    pub(module) fn mark_cblocks(self: &mut Self, cb: &ir::CoreBody, keep_ghost: bool, cblocks: &mut Vector<u64>) {
        if cb.contracts.len() == 0 {
            return;
        }
        let mut any = false;
        for j in 0..cb.contracts.len() {
            let s = cb.contracts[j];
            if (!keep_ghost || s.kind != CT_GHOST) && s.chain != s.cont {
                any = true;
                break;
            }
        }
        if !any {
            return;
        }
        cblocks.resize_default((cb.blocks_len() + 63) / 64);
        let mut stack = self.take_u32();
        for j in 0..cb.contracts.len() {
            let s = cb.contracts[j];
            if !keep_ghost || s.kind != CT_GHOST {
                ir::site_mark_with(cb, s, cblocks, &mut stack);
            }
        }
        self.put_u32(stack);
    }

    fn foot_body(self: &mut Self, cb: &ir::CoreBody) (u64, u32) {
        let mut pdp = self.take_u32();
        let mut pds_pool = self.take_u32();
        let mut pds_span = self.take_u64();
        let mut steps = self.take_u32();
        let mut binds = self.take_u64();
        let mut defs = self.take_u32();
        let mut rpar = self.take_u32();
        let mut rst_pool = self.take_u32();
        let mut rst_span = self.take_u64();
        let mut cblocks = self.take_u64();
        let res = self.foot_body_inner(
            cb,
            &mut pdp,
            &mut pds_pool,
            &mut pds_span,
            &mut steps,
            &mut binds,
            &mut defs,
            &mut rpar,
            &mut rst_pool,
            &mut rst_span,
            &mut cblocks,
        );
        self.put_u64(cblocks);
        self.put_u64(rst_span);
        self.put_u32(rst_pool);
        self.put_u32(rpar);
        self.put_u32(defs);
        self.put_u64(binds);
        self.put_u32(steps);
        self.put_u64(pds_span);
        self.put_u32(pds_pool);
        self.put_u32(pdp);
        return res;
    }

    // Computes the conservative memory read/write footprint of a callee `cb` in terms of its formal
    // parameters (which parameter pointers/refs are read, written, or escaped, plus global/static effects),
    // so callers frame untouched heap regions across non-inlined calls without losing soundness.
    fn foot_body_inner(
        self: &mut Self,
        cb: &ir::CoreBody,
        pdp: &mut Vector<u32>,
        pds_pool: &mut Vector<u32>,
        pds_span: &mut Vector<u64>,
        steps: &mut Vector<u32>,
        binds: &mut Vector<u64>,
        defs: &mut Vector<u32>,
        rpar: &mut Vector<u32>,
        rst_pool: &mut Vector<u32>,
        rst_span: &mut Vector<u64>,
        cblocks: &mut Vector<u64>,
    ) (u64, u32) {
        self.mark_cblocks(cb, true, cblocks);
        let n = cb.locals_len();
        let a = self.ast_of(cb.module);
        pdp.reserve(n);
        pds_span.resize_default(n);
        for l in 0..n {
            let par = l >= cb.returns as usize && l < (cb.returns + cb.args) as usize;
            let k = a.type_at(cb.local(l as u32).ty).kind;
            let ptr = k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_POINTER;
            pdp.push(pick(par && ptr, (l as u32).wrapping_sub(cb.returns), pick(par, PD_LOCAL, PD_UNKNOWN)));
        }
        let first = cb.returns as usize;
        let past = (cb.returns + cb.args) as usize;
        Prover::local_def_counts_into(cb, defs);
        for l in first..past {
            if defs[l] != 0 {
                pdp.set(l, PD_UNKNOWN);
            }
        }
        // Phase 1: 2-round pointer-derivation fixpoint tracing each local back to its originating parameter/projection.
        for _round in 0..2 {
            for bi in 0..cb.blocks_len() {
                if ir::in_blocks(cblocks, bi as u32) {
                    continue;
                }
                let bk = cb.block(bi as u32);
                for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                    let st = cb.stmt(si);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let pl = cb.place(st.place);
                    if pl.proj_len != 0 || defs[pl.base as usize] != 1 || pl.base as usize >= first && pl.base as usize < past {
                        continue;
                    }
                    let rv = cb.rvalue(st.rvalue);
                    let par = if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                        let rpl = cb.place(rv.a);
                        self.fp_place(cb, &rpl, pdp, pds_pool, pds_span, steps)
                    } else if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8) {
                        let par = self.fp_operand(cb, rv.a, pdp, pds_pool, pds_span, steps);
                        if par != PD_UNKNOWN && par != PD_LOCAL && par != PD_STATIC && steps.len() != 0 && steps[steps.len() - 1] == FP_ELEMS {
                            par
                        } else {
                            PD_UNKNOWN
                        }
                    } else if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                        let par = self.fp_operand(cb, rv.a, pdp, pds_pool, pds_span, steps);
                        if rv.kind == ir::RV_CAST && self.casts_view(cb, &rv) {
                            steps.push(FP_VIEW);
                            steps.push(self.view_ix(cb, &rv));
                        }
                        par
                    } else {
                        PD_UNKNOWN
                    };
                    pdp.set(pl.base as usize, par);
                    if steps.len() == 0 {
                        pds_span.set(pl.base as usize, 0);
                    } else {
                        let at = pds_pool.len() as u64;
                        pds_pool.extend_copy(steps);
                        pds_span.set(pl.base as usize, at << 32 | steps.len() as u64);
                    }
                }
                let t = bk.term;
                if t.kind != ir::TM_CALL || t.dests_len != 1 || t.callee.node == NODE_NONE || self.is_ghost(t.callee) {
                    continue;
                }
                let dp = cb.dest_arg(t.dests_start as usize);
                if dp == ir::IR_NONE || cb.place(dp).proj_len != 0 || defs[cb.place(dp).base as usize] != 1 {
                    continue;
                }
                let l = cb.place(dp).base as usize;
                if l >= first && l < past {
                    continue;
                }
                let lty = cb.local(l as u32).ty;
                if lty != TYPE_NONE {
                    let (lm, lt) = self.resolve(cb.module, lty);
                    let lk = self.ast_of(lm).type_at(lt).kind;
                    if lk != TypeKind::TYPE_REFERENCE && lk != TypeKind::TYPE_POINTER && lk != TypeKind::TYPE_GENERIC && lk != TypeKind::TYPE_ASSOC {
                        continue;
                    }
                }
                binds.clear_copy();
                let _ = self.call_binds(cb, cb.module, &t, binds);
                let rr = self.res_place(t.callee, binds);
                if rr == NONE || self.fp_par[rr as usize] >= t.args_len {
                    continue;
                }
                let par = self.fp_operand(
                    cb,
                    cb.oper_arg((t.args_start + self.fp_par[rr as usize]) as usize),
                    pdp,
                    pds_pool,
                    pds_span,
                    steps,
                );
                if par == PD_UNKNOWN || par == PD_LOCAL || par == PD_STATIC {
                    pdp.set(l, par);
                    continue;
                }
                self.fp_append(rr, binds, steps);
                pdp.set(l, par);
                if steps.len() == 0 {
                    pds_span.set(l, 0);
                } else {
                    let at = pds_pool.len() as u64;
                    pds_pool.extend_copy(steps);
                    pds_span.set(l, at << 32 | steps.len() as u64);
                }
            }
        }
        // Phase 2: scan non-contract blocks to classify writes, static mutations, and nested callee footprints.
        let mut stat = false;
        for bi in 0..cb.blocks_len() {
            if ir::in_blocks(cblocks, bi as u32) {
                continue;
            }
            let bk = cb.block(bi as u32);
            for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = cb.stmt(si);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = cb.rvalue(st.rvalue);
                if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) {
                    return FP_ALL, NONE;
                }
                let pl = cb.place(st.place);
                let par = self.fp_place(cb, &pl, pdp, pds_pool, pds_span, steps);
                if par == PD_UNKNOWN {
                    return FP_ALL, NONE;
                }
                if par == PD_STATIC {
                    stat = true;
                } else if par != PD_LOCAL {
                    rpar.push(par);
                    let at = rst_pool.len() as u64;
                    rst_pool.extend_copy(steps);
                    rst_span.push(at << 32 | steps.len() as u64);
                }
            }
            let t = bk.term;
            if t.kind == ir::TM_CALL {
                let c = t.callee;
                if c.node == NODE_NONE || (c.node & NODE_BODY) != 0 {
                    return FP_ALL, NONE;
                }
                if !self.is_ghost(c) && !self.panics(c) {
                    if t.intr == ir::CI_MEMCPY || t.intr == ir::CI_MEMMOVE || t.intr == ir::CI_MEMSET {
                        let par = self.fp_operand(
                            cb,
                            cb.oper_arg(t.args_start as usize),
                            pdp,
                            pds_pool,
                            pds_span,
                            steps,
                        );
                        if par == PD_UNKNOWN {
                            return FP_ALL, NONE;
                        }
                        if par == PD_STATIC {
                            stat = true;
                        } else if par != PD_LOCAL {
                            rpar.push(par);
                            let at = rst_pool.len() as u64;
                            rst_pool.extend_copy(steps);
                            rst_span.push(at << 32 | steps.len() as u64);
                        }
                    } else if t.intr != ir::CI_NONE {
                        return FP_ALL, NONE;
                    } else if self.is_memcmp(c) {} else if self.cancel_item(c) {} else if self.alloc_call(c) != AK_NONE {
                        let n = pick(self.alloc_call(c) == AK_ALLOC, 1u32, 2u32);
                        if t.args_len < n {
                            return FP_ALL, NONE;
                        }
                        for q in 0..n {
                            let par = self.fp_operand(
                                cb,
                                cb.oper_arg((t.args_start + q) as usize),
                                pdp,
                                pds_pool,
                                pds_span,
                                steps,
                            );
                            if par == PD_UNKNOWN || par == PD_STATIC {
                                return FP_ALL, NONE;
                            }
                            if par != PD_LOCAL {
                                rpar.push(par);
                                let at = rst_pool.len() as u64;
                                rst_pool.extend_copy(steps);
                                rst_span.push(at << 32 | steps.len() as u64);
                            }
                        }
                    } else if !self.reads_only(c, 0) {
                        binds.clear_copy();
                        let _ = self.call_binds(cb, cb.module, &t, binds);
                        let f = self.foot_of(c, binds);
                        if f == FP_ALL {
                            return FP_ALL, NONE;
                        }
                        if (f & FP_STATIC) != 0 {
                            stat = true;
                        }
                        for i in (f >> 32) as u32..(f >> 32) as u32 + (f & FP_LEN) as u32 {
                            let q = self.fp_par[i as usize];
                            if q >= t.args_len {
                                return FP_ALL, NONE;
                            }
                            let par = self.fp_operand(
                                cb,
                                cb.oper_arg((t.args_start + q) as usize),
                                pdp,
                                pds_pool,
                                pds_span,
                                steps,
                            );
                            if par == PD_UNKNOWN {
                                return FP_ALL, NONE;
                            }
                            if par == PD_LOCAL {
                                continue;
                            }
                            if par == PD_STATIC {
                                for s in self.fp_at[i as usize]..self.fp_at[i as usize] + self.fp_n[i as usize] {
                                    if self.fp_steps[s as usize] == FP_DEREF {
                                        return FP_ALL, NONE;
                                    }
                                }
                                stat = true;
                                continue;
                            }
                            self.fp_append(i, binds, steps);
                            rpar.push(par);
                            let at = rst_pool.len() as u64;
                            rst_pool.extend_copy(steps);
                            rst_span.push(at << 32 | steps.len() as u64);
                        }
                    }
                }
                for j in t.dests_start..t.dests_start + t.dests_len {
                    let dp = cb.dest_arg(j as usize);
                    if dp == ir::IR_NONE {
                        continue;
                    }
                    let dpl = cb.place(dp);
                    let par = self.fp_place(cb, &dpl, pdp, pds_pool, pds_span, steps);
                    if par == PD_UNKNOWN {
                        return FP_ALL, NONE;
                    }
                    if par == PD_STATIC {
                        stat = true;
                    } else if par != PD_LOCAL {
                        rpar.push(par);
                        let at = rst_pool.len() as u64;
                        rst_pool.extend_copy(steps);
                        rst_span.push(at << 32 | steps.len() as u64);
                    }
                }
            } else if t.kind == ir::TM_DROP {
                let pl = cb.place(t.a);
                let f = self.drop_foot(cb.module, pl.ty);
                if f == FP_ALL {
                    return FP_ALL, NONE;
                }
                if (f & FP_STATIC) != 0 {
                    stat = true;
                }
                if (f & FP_LEN) == 0 {
                    continue;
                }
                let par = self.fp_place(cb, &pl, pdp, pds_pool, pds_span, steps);
                if par == PD_UNKNOWN {
                    return FP_ALL, NONE;
                }
                for i in (f >> 32) as u32..(f >> 32) as u32 + (f & FP_LEN) as u32 {
                    let mut far = false;
                    for s in self.fp_at[i as usize]..self.fp_at[i as usize] + self.fp_n[i as usize] {
                        far = far || self.fp_steps[s as usize] == FP_DEREF;
                    }
                    if par == PD_LOCAL || par == PD_STATIC {
                        if far {
                            return FP_ALL, NONE;
                        }
                        if par == PD_STATIC {
                            stat = true;
                        }
                        continue;
                    }
                    rpar.push(par);
                    let at = rst_pool.len() as u64;
                    rst_pool.extend_copy(steps);
                    for s in self.fp_at[i as usize]..self.fp_at[i as usize] + self.fp_n[i as usize] {
                        rst_pool.push(self.fp_steps[s as usize]);
                    }
                    rst_span.push(at << 32 | rst_pool.len() as u64 - at);
                }
            }
        }
        let rr = if cb.returns == 1 && defs[0] == 1 && pdp[0] != PD_UNKNOWN && pdp[0] != PD_LOCAL && pdp[0] != PD_STATIC {
            let sp = pds_span[0];
            self.fp_push_span(pdp[0], pds_pool, (sp >> 32) as usize, (sp & 0xFFFFFFFFu64) as usize)
        } else {
            NONE
        };
        let at = self.fp_par.len() as u64;
        for j in 0..rpar.len() {
            let sp = rst_span[j];
            let _ = self.fp_region_span(rpar[j], rst_pool, (sp >> 32) as usize, (sp & 0xFFFFFFFFu64) as usize);
        }
        return at << 32 | rpar.len() as u64 | pick(stat, FP_STATIC, 0u64), rr;
    }

    fn casts_view(self: &mut Self, cb: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let ot = cb.operand(rv.a).ty;
        if ot == TYPE_NONE || rv.target == TYPE_NONE {
            return true;
        }
        let a = self.ast_of(cb.module);
        let (y, z) = (*a.type_at(ot), *a.type_at(rv.target));
        let ptr = |k: TypeKind| k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE;
        if !ptr(y.kind) || !ptr(z.kind) {
            return true;
        }
        return self.layout_key(cb.module, y.as_data.elem, 0) != self.layout_key(cb.module, z.as_data.elem, 0);
    }

    fn view_ix(self: &mut Self, cb: &ir::CoreBody, rv: &ir::Rvalue) u32 {
        let z = *self.ast_of(cb.module).type_at(rv.target);
        if rv.target == TYPE_NONE || z.kind != TypeKind::TYPE_POINTER && z.kind != TypeKind::TYPE_REFERENCE {
            return NONE;
        }
        self.fp_vty.push(cb.module as u64 << 32 | z.as_data.elem as u64);
        self.fp_vbind.push(Vector::<u64>::new());
        return (self.fp_vty.len() - 1) as u32;
    }

    fn fp_append(self: &mut Self, i: u32, binds: &Vector<u64>, steps: &mut Vector<u32>) {
        let mut s = self.fp_at[i as usize];
        while s < self.fp_at[i as usize] + self.fp_n[i as usize] {
            let st = self.fp_steps[s as usize];
            steps.push(st);
            s += 1;
            if st == FP_VIEW && s < self.fp_at[i as usize] + self.fp_n[i as usize] {
                let ix = self.fp_steps[s as usize];
                s += 1;
                if ix == NONE {
                    steps.push(NONE);
                    continue;
                }
                let b = self.bind_compose(&self.fp_vbind[ix as usize], binds);
                self.fp_vty.push(self.fp_vty[ix as usize]);
                self.fp_vbind.push(b);
                steps.push((self.fp_vty.len() - 1) as u32);
            }
        }
    }

    fn bind_compose(self: &Self, b1: &Vector<u64>, b2: &Vector<u64>) Vector<u64> {
        let mut out = Vector::<u64>::with_capacity(b1.len() + b2.len());
        let mut j: usize = 0;
        while j + 1 < b1.len() {
            let mut v = b1[j + 1];
            let y = self.ast_of((v >> 32) as ModuleId).type_at((v & 0xFFFFFFFFu64) as TypeId);
            if y.kind == TypeKind::TYPE_GENERIC {
                let k = y.module as u64 << 32 | y.as_data.decl as u64;
                let mut q: usize = 0;
                while q + 1 < b2.len() {
                    if b2[q] == k {
                        v = b2[q + 1];
                    }
                    q += 2;
                }
            }
            out.push(b1[j]);
            out.push(v);
            j += 2;
        }
        out.extend_copy(b2);
        return out;
    }

    fn fp_region(self: &mut Self, par: u32, steps: &Vector<u32>) u32 {
        return self.fp_region_span(par, steps, 0, steps.len());
    }

    fn fp_region_span(self: &mut Self, par: u32, pool: &Vector<u32>, start: usize, len: usize) u32 {
        let i = self.fp_par.len() as u32;
        self.fp_par.push(par);
        let at = self.fp_steps.len() as u32;
        self.fp_at.push(at);
        let mut j: usize = 0;
        while j < len {
            let v = pool[start + j];
            if v == FP_VIEW {
                if j != 0 || j + 1 >= len || pool[start + j + 1] == NONE {
                    break;
                }
                self.fp_steps.push(FP_VIEW);
                self.fp_steps.push(pool[start + j + 1]);
                j += 2;
                continue;
            }
            if v != FP_ELEMS {
                self.fp_steps.push(v);
            }
            j += 1;
        }
        self.fp_n.push(self.fp_steps.len() as u32 - at);
        return i;
    }

    fn fp_push_span(self: &mut Self, par: u32, pool: &Vector<u32>, start: usize, len: usize) u32 {
        let i = self.fp_par.len() as u32;
        self.fp_par.push(par);
        self.fp_at.push(self.fp_steps.len() as u32);
        self.fp_n.push(len as u32);
        for k in start..start + len {
            self.fp_steps.push(pool[k]);
        }
        return i;
    }

    fn drop_foot(self: &mut Self, m: ModuleId, ty: TypeId) u64 {
        let (rm, rt) = self.resolve(m, ty);
        if rt == TYPE_NONE {
            return FP_ALL;
        }
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            return 0;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return FP_ALL;
        }
        let key = self.type_key(rm, rt, 0);
        if let Some(v) = self.dp_memo.get(&key) {
            return *v;
        }
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT || self.ast_of(
            dm,
        ).ext_agg(dn).is_union {
            return FP_ALL;
        }
        let cut0 = replace(&mut self.fp_cut, false);
        self.dp_memo.insert(key, FP_ALL);
        let mut rpar = Vector::<u32>::new();
        let mut rst = Vector::<Vector<u32>>::new();
        let mut stat = false;
        let mut binds = Vector::<u64>::new();
        let ag = self.ast_of(dm).ext_agg(dn);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            for i in 0..ag.generics.len {
                if i as u8 < it.n {
                    binds.push(dm as u64 << 32 | self.ast_of(dm).list(ag.generics)[i as usize] as u64);
                    binds.push(rm as u64 << 32 | it.args[i as usize] as u64);
                }
            }
        }
        let fd = self.free_impl(rm, rt);
        if fd.node != NODE_NONE {
            let mut fb = Vector::<u64>::new();
            let fa = self.ast_of(fd.module);
            let fc = fa.container_of(fd.node);
            if fc != NODE_NONE && fa.at_const(fc).kind == NodeKind::NODE_EXTEND {
                let pm = fd.module;
                let pt = fa.type_of(fa.ext(fc).extend_def.target_type);
                self.unify(pm, pt, rm, rt, &mut fb, 0);
            }
            let f = self.foot_of(fd, &fb);
            if f == FP_ALL {
                if self.fp_cut && self.fp_busy.len() != 0 {
                    let _ = self.dp_memo.remove(&key);
                }
                self.fp_cut = self.fp_cut || cut0;
                return FP_ALL;
            }
            if (f & FP_STATIC) != 0 {
                stat = true;
            }
            for i in (f >> 32) as u32..(f >> 32) as u32 + (f & FP_LEN) as u32 {
                if self.fp_par[i as usize] != 0 {
                    if self.fp_cut && self.fp_busy.len() != 0 {
                        let _ = self.dp_memo.remove(&key);
                    }
                    self.fp_cut = self.fp_cut || cut0;
                    return FP_ALL;
                }
                let mut s = Vector::<u32>::new();
                for q in self.fp_at[i as usize]..self.fp_at[i as usize] + self.fp_n[i as usize] {
                    s.push(self.fp_steps[q as usize]);
                }
                rpar.push(0);
                rst.push(s);
            }
        }
        let n0 = self.subst.len();
        self.subst.extend_copy(&binds);
        for k in 0..ag.members.len {
            let mt = self.ast_of(dm).member_ty(self.ast_of(dm).list(ag.members)[k as usize]);
            let f = self.drop_foot(dm, mt);
            if f == FP_ALL {
                self.subst.truncate_copy(n0);
                if self.fp_cut && self.fp_busy.len() != 0 {
                    let _ = self.dp_memo.remove(&key);
                }
                self.fp_cut = self.fp_cut || cut0;
                return FP_ALL;
            }
            if (f & FP_STATIC) != 0 {
                stat = true;
            }
            for i in (f >> 32) as u32..(f >> 32) as u32 + (f & FP_LEN) as u32 {
                let mut s = Vector::<u32>::new();
                s.push(k);
                for q in self.fp_at[i as usize]..self.fp_at[i as usize] + self.fp_n[i as usize] {
                    s.push(self.fp_steps[q as usize]);
                }
                rpar.push(0);
                rst.push(s);
            }
        }
        self.subst.truncate_copy(n0);
        let at = self.fp_par.len() as u64;
        for j in 0..rpar.len() {
            let _ = self.fp_region(rpar[j], &rst[j]);
        }
        let r = at << 32 | rpar.len() as u64 | pick(stat, FP_STATIC, 0u64);
        if self.fp_cut && self.fp_busy.len() != 0 {
            let _ = self.dp_memo.remove(&key);
        } else {
            self.dp_memo.insert(key, r);
        }
        self.fp_cut = self.fp_cut || cut0;
        return r;
    }

    fn free_impl(self: &mut Self, m: ModuleId, ty: TypeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let fi = DefId { module: self.freel.mid, node: self.freel.node };
        if fi.node == NODE_NONE {
            return none;
        }
        let ia = self.ast_of(fi.module);
        let items = ia.ext(fi.node).interface_def.items;
        let mut fm = NODE_NONE;
        for j in 0..items.len {
            let it = ia.list(items)[j as usize];
            if ia.at_const(it).kind == NodeKind::NODE_FUNCTION && self.text(
                fi.module,
                ia.at_const(ia.ext_name(it)).span,
            ) == "free" {
                fm = it;
            }
        }
        if fm == NODE_NONE {
            return none;
        }
        let (rm, rt) = self.resolve(m, ty);
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE {
            return none;
        }
        let d = self.find_conf(DefId { module: fi.module, node: fm }, fi.node, dm, dn, rm, rt);
        return pick(d.node == fm && d.module == fi.module, none, d);
    }

    fn fp_eval(
        self: &mut Self,
        state: &Vector<u32>,
        f: u64,
        args: &Vector<u32>,
        tys: &Vector<u64>,
        cbinds: &Vector<u64>,
    ) bool {
        for i in (f >> 32) as u32..(f >> 32) as u32 + (f & FP_LEN) as u32 {
            let q = self.fp_par[i as usize] as usize;
            if q >= args.len() || args[q] == NONE {
                return false;
            }
            let mut base = args[q];
            let mut bind = Vector::<u64>::new();
            let (mut om, mut ot) = ((tys[q] >> 32) as ModuleId, (tys[q] & 0xFFFFFFFFu64) as TypeId);
            let mut keys = Vector::<u32>::new();
            let (mut cm, mut ct) = (om, ot);
            let mut viewed = false;
            let mut s = self.fp_at[i as usize];
            while s < self.fp_at[i as usize] + self.fp_n[i as usize] {
                let st = self.fp_steps[s as usize];
                s += 1;
                if st == FP_VIEW {
                    let vi = self.fp_steps[s as usize] as usize;
                    let vt = self.fp_vty[vi];
                    s += 1;
                    let vb = self.bind_compose(&self.fp_vbind[vi], cbinds);
                    bind.extend_copy(&vb);
                    om = (vt >> 32) as ModuleId;
                    ot = (vt & 0xFFFFFFFFu64) as TypeId;
                    cm = om;
                    ct = ot;
                    viewed = true;
                    continue;
                }
                if st == FP_GHOST {
                    keys.push(st);
                    break;
                }
                if st == FP_DEREF {
                    let n0 = self.subst.len();
                    self.subst.extend_copy(&bind);
                    let mut v = self.deref(state, base, om, ot);
                    let (mut vm, mut vt) = (om, ot);
                    for k in 0..keys.len() {
                        let (nm, nt) = self.fp_member(vm, vt, keys[k], &mut bind);
                        if nt == TYPE_NONE {
                            self.subst.truncate_copy(n0);
                            return false;
                        }
                        let (ew, esg) = self.ty_of(nm, nt);
                        v = self.tm.sel(v, self.tm.int(wide(keys[k]), 64, false), ew, esg);
                        vm = nm;
                        vt = nt;
                    }
                    let (rm, rt) = self.resolve(vm, vt);
                    self.subst.truncate_copy(n0);
                    let ry = *self.ast_of(rm).type_at(rt);
                    if ry.kind != TypeKind::TYPE_REFERENCE && ry.kind != TypeKind::TYPE_POINTER {
                        return false;
                    }
                    base = v;
                    om = rm;
                    ot = ry.as_data.elem;
                    cm = om;
                    ct = ot;
                    keys.clear_copy();
                } else {
                    let n0 = self.subst.len();
                    self.subst.extend_copy(&bind);
                    let (nm, nt) = self.fp_member(cm, ct, st, &mut bind);
                    self.subst.truncate_copy(n0);
                    if nt == TYPE_NONE {
                        return false;
                    }
                    keys.push(st);
                    cm = nm;
                    ct = nt;
                }
            }
            let bx = self.tm.at(base).op;
            if bx == T_MREF || bx == T_PREF || bx == T_REF {
                continue;
            }
            let n0 = self.subst.len();
            self.subst.extend_copy(&bind);
            let tk = self.layout_key(om, ot, 0);
            let fk = if viewed {
                self.first_key(om, ot)
            } else {
                0
            };
            let ok = fk != 0 && !self.holds_key(om, ot, fk, 1, 0);
            self.subst.truncate_copy(n0);
            self.fr_fk.push(fk);
            self.fr_ok.push(ok);
            self.fr_base.push(base);
            self.fr_key.push(
                if keys.len() == 0 {
                    NONE
                } else {
                    keys[0]
                },
            );
            self.fr_ty.push(tk);
        }
        return true;
    }

    fn fp_member(self: &mut Self, m: ModuleId, ty: TypeId, k: u32, bind: &mut Vector<u64>) (ModuleId, TypeId) {
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        let (dm, dn) = self.decl_of(rm, rt);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE || dn == NODE_NONE || !self.pkg().modules.at(
            dm as usize,
        ).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return 0, TYPE_NONE;
        }
        let ag = self.ast_of(dm).ext_agg(dn);
        if ag.is_union || k >= ag.members.len {
            return 0, TYPE_NONE;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            for i in 0..ag.generics.len {
                if i as u8 < it.n {
                    bind.push(dm as u64 << 32 | self.ast_of(dm).list(ag.generics)[i as usize] as u64);
                    bind.push(rm as u64 << 32 | it.args[i as usize] as u64);
                }
            }
        }
        return dm, self.ast_of(dm).member_ty(self.ast_of(dm).list(ag.members)[k as usize]);
    }

    pub(module) fn frame_rec(self: &mut Self, ep: u32, old: u32, ov: u32, at: usize, stat: bool) {
        if ep == old || self.fr_of.contains_key(&ep) {
            self.fr_base.truncate_copy(at);
            self.fr_key.truncate_copy(at);
            self.fr_ty.truncate_copy(at);
            self.fr_fk.truncate_copy(at);
            self.fr_ok.truncate_copy(at);
            return;
        }
        self.fr_of.insert(ep, self.fr_old.len() as u32);
        self.fr_old.push(old);
        self.fr_ov.push(ov);
        self.fr_at.push(at as u32);
        self.fr_n.push((self.fr_base.len() - at) as u32);
        self.fr_static.push(stat);
    }

    pub(module) fn may_write(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if t.callee.node == NODE_NONE {
            return true;
        }
        let mut binds = self.take_u64();
        let _ = self.call_binds(b, b.module, t, &mut binds);
        let f = self.foot_of(t.callee, &binds);
        self.put_u64(binds);
        return f == FP_ALL || (f & FP_LEN) != 0;
    }

    pub(module) fn may_write_static(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if t.callee.node == NODE_NONE {
            return true;
        }
        let mut binds = self.take_u64();
        let _ = self.call_binds(b, b.module, t, &mut binds);
        let f = self.foot_of(t.callee, &binds);
        self.put_u64(binds);
        return f == FP_ALL || (f & FP_STATIC) != 0;
    }

    pub(module) fn frame_call(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, t: &ir::Terminator) (
        bool,
        bool
    ) {
        if t.callee.node == NODE_NONE || self.is_ghost(t.callee) {
            return false, false;
        }
        let mut binds = self.take_u64();
        let _ = self.call_binds(b, b.module, t, &mut binds);
        let f = self.foot_of(t.callee, &binds);
        if f == FP_ALL {
            self.put_u64(binds);
            return false, false;
        }
        let mut args = self.take_u32();
        let mut tys = self.take_u64();
        for q in 0..t.args_len {
            let oid = b.oper_arg((t.args_start + q) as usize);
            let op = b.operand(oid);
            let copy = op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE;
            let (rm, rt) = self.resolve(b.module, op.ty);
            let y = *self.ast_of(rm).type_at(rt);
            let ptr = op.ty != TYPE_NONE && (y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER);
            if copy && ptr {
                let v = if b.place(op.data).proj_len == 0 {
                    self.local_val(b, b.module, state, b.place(op.data).base)
                } else {
                    self.operand(b, b.module, state, oid, false)
                };
                args.push(v);
                tys.push(rm as u64 << 32 | y.as_data.elem as u64);
            } else if copy && op.ty != TYPE_NONE && self.autoref(b, b.module, t, q) {
                let pl = b.place(op.data);
                let r = if pl.proj_len == 0 {
                    self.tm.make0(T_MREF, pl.base, 0, W_OTHER, false)
                } else {
                    self.place_ref(b, b.module, state, &pl)
                };
                args.push(r);
                tys.push(pick(r == NONE, 0u64, b.module as u64 << 32 | op.ty as u64));
            } else {
                args.push(NONE);
                tys.push(0);
            }
        }
        let at = self.fr_base.len();
        let ok = self.fp_eval(state, f, &args, &tys, &binds);
        self.put_u64(tys);
        self.put_u32(args);
        self.put_u64(binds);
        if !ok {
            self.fr_base.truncate_copy(at);
            self.fr_key.truncate_copy(at);
            self.fr_ty.truncate_copy(at);
            self.fr_fk.truncate_copy(at);
            self.fr_ok.truncate_copy(at);
            return false, false;
        }
        return true, (f & FP_STATIC) != 0;
    }

    pub(module) fn frame_drop(self: &mut Self, b: &ir::CoreBody, state: &mut Vector<u32>, p: &ir::Place, ty: TypeId) (
        bool,
        bool
    ) {
        let f = self.drop_foot(b.module, ty);
        if f == FP_ALL {
            return false, false;
        }
        let r = if p.proj_len == 0 {
            self.tm.make0(T_MREF, p.base, 0, W_OTHER, false)
        } else {
            self.place_ref(b, b.module, state, p)
        };
        if r == NONE {
            return false, false;
        }
        let mut args = Vector::<u32>::new();
        args.push(r);
        let mut tys = Vector::<u64>::new();
        tys.push(b.module as u64 << 32 | ty as u64);
        let at = self.fr_base.len();
        let none = Vector::<u64>::new();
        if !self.fp_eval(state, f, &args, &tys, &none) {
            self.fr_base.truncate_copy(at);
            self.fr_key.truncate_copy(at);
            self.fr_ty.truncate_copy(at);
            self.fr_fk.truncate_copy(at);
            self.fr_ok.truncate_copy(at);
            return false, false;
        }
        return true, (f & FP_STATIC) != 0;
    }

    pub(module) fn fp_guard(self: &mut Self) u32 {
        let mut g = self.tm.boolean(true);
        if self.fp_pc != null {
            let pc = unsafe &*self.fp_pc;
            for j in 0..pc.len() {
                g = self.tm.and(g, pc[j]);
            }
        }
        return g;
    }

    // Frame an epoch-keyed call back across `fr_of` and `wr_ep` up to `FRAME_DEPTH` epochs when
    // every written region is disjoint from the call's recorded read footprint (`fp_of`).
    pub(module) fn ep_frame(self: &mut Self, r: u32, key0: u64, vkey: bool, xs: &Vector<u32>, w: u16, sg: bool, ep: u32) {
        let fp = self.fp_of.get(&r).unwrap().clone();
        let key = pick(vkey, skey_mix(key0, OV_KEY | self.ov as u64), key0);
        let mut e = ep;
        let mut ov_e = self.ov;
        let mut cond = self.tm.boolean(true);
        let mut moved = false;
        let mut al = false;
        for _d in 0..FRAME_DEPTH {
            if moved {
                if let Some(t) = self.ep_seen.get(&ep_key(skey_mix(key, EP_KEY | e as u64), xs)) {
                    let t = *t;
                    let fx = self.tm.cmp(T_EQ, r, t);
                    let f = self.imp(cond, fx);
                    self.anchor(r, f);
                    self.frame_cond(r, cond, fx, al);
                    return;
                }
            }
            al = al || self.al_ep.contains_key(&e);
            let (e0, ov0) = self.ep_step(&fp, e, &mut cond);
            if e0 == NONE {
                break;
            }
            e = e0;
            ov_e = ov0;
            moved = true;
            let ke = skey_mix(key, EP_KEY | e as u64);
            if (!vkey || ov_e == self.ov) && self.ep_fn.contains_key(&ke) && !self.ep_seen.contains_key(&ep_key(ke, xs)) {
                let re = self.tm.call(ke, xs, w, sg);
                let fx = self.tm.cmp(T_EQ, r, re);
                let f = self.imp(cond, fx);
                self.anchor(r, f);
                self.frame_cond(r, cond, fx, al);
            }
        }
        if !moved {
            return;
        }
        let same = !vkey || ov_e == self.ov;
        let side = if same {
            self.tm.boolean(true)
        } else {
            self.ov_side(r, ov_e)
        };
        if side == NONE {
            return;
        }
        let k = skey_mix(pick(same, key, skey_mix(key0, OV_KEY | ov_e as u64)), EP_KEY | e as u64);
        let r0 = self.tm.call(k, xs, w, sg);
        if !self.key_base.contains_key(&k) {
            self.key_base.insert(k, key0);
        }
        let (c, fx) = if same {
            self.ep_seen.insert(ep_key(k, xs), r0);
            (cond, self.tm.cmp(T_EQ, r, r0))
        } else {
            (self.tm.and(cond, side), self.imp(r0, r))
        };
        let f = self.imp(c, fx);
        self.anchor(r, f);
        self.frame_cond(r, c, fx, al);
    }

    pub(module) fn inv_no_ref(self: &Self, d: DefId) bool {
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return false;
            },
        };
        if cb.args == 0 {
            return false;
        }
        let pt = cb.local(cb.returns).ty;
        let y = *self.ast_of(cb.module).type_at(pt);
        let st = if y.kind == TypeKind::TYPE_REFERENCE {
            y.as_data.elem
        } else {
            pt
        };
        let (rm, rt) = self.resolve(cb.module, st);
        let (dm, dn) = self.decl_of(rm, rt);
        return dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).lifetimes_of(dn).len == 0;
    }

    fn frame_cond(self: &mut Self, r: u32, c: u32, fx: u32, al: bool) {
        if !al || self.tm.is_true(c) {
            return;
        }
        if !self.fcond.contains_key(&r) {
            self.fcond.insert(r, Vector::<u64>::new());
        }
        self.fcond.get_mut(&r).unwrap().push(c as u64 << 32 | fx as u64);
    }

    fn ov_side(self: &mut Self, r: u32, v: u32) u32 {
        let d = self.def_body(r);
        if d == NONE {
            return NONE;
        }
        let mut taken = Vector::<u32>::new();
        let mut x = self.ov;
        for _s in 0..64 {
            if x == v {
                let mut hg = Vector::<u64>::new();
                self.held_g(d, self.ov, &mut hg);
                if self.hg_cut {
                    return NONE;
                }
                let mut side = self.tm.boolean(true);
                for i in 0..hg.len() {
                    let h = (hg[i] >> 32) as u32;
                    let ph = (*self.held_p.get(&h).unwrap() >> 32) as u32;
                    let hx = self.tm.at(h);
                    let (hn, ha) = (self.tm.args[(hx.a + 1) as usize], self.tm.args[(hx.a + 2) as usize]);
                    let hk = *self.held_k.get(&h).unwrap();
                    let ov1 = replace(&mut self.ov, v);
                    let gh = self.held_atom(hk, ph, hn, ha);
                    self.ov = ov1;
                    let mut j: usize = 0;
                    while j < taken.len() {
                        let pc = (*self.held_p.get(&taken[j]).unwrap() >> 32) as u32;
                        side = self.tm.and(side, self.apart(gh, ph, taken[j + 1], pc));
                        j += 2;
                    }
                }
                return side;
            }
            if x as usize >= self.ov_kind.len() || self.ov_kind[x as usize] == OV_BASE {
                return NONE;
            }
            if self.ov_kind[x as usize] == OV_REMOVE {
                let st = self.ov_pst[x as usize] as usize;
                for j in st..st + self.ov_psn[x as usize] as usize {
                    taken.push(self.ov_ps[j]);
                }
            } else if self.ov_psn[x as usize] == NONE {
                return NONE;
            }
            x = self.ov_prev[x as usize];
        }
        return NONE;
    }

    fn ep_step(self: &mut Self, fp: &Vector<u64>, e: u32, cond: &mut u32) (u32, u32) {
        if let Some(ai) = self.al_ep.get(&e) {
            let ai = (*ai) as usize;
            let (k, v, q) = (self.al_kind[ai], self.al_ov[ai], self.al_take[ai]);
            if self.al_free[ai] && self.al_rm[ai] == NONE {
                return NONE, NONE;
            }
            let mut c = *cond;
            let mut j: usize = 0;
            while j < fp.len() {
                let p = fp[j] as u32;
                let g = self.live_at(p, k, v, fp[j + 3] as u32);
                let mut a = self.freed_apart(ai, p, g);
                if q != NONE {
                    let one = self.tm.int(Num::one(), self.pw, false);
                    let lq = self.live_at(q, k, v, one);
                    a = self.tm.and(a, self.tm.and(self.tm.cmp(T_NE, p, q), lq));
                }
                c = self.tm.and(c, self.tm.or(self.tm.not(fp[j + 4] as u32), a));
                if self.tm.is_false(c) {
                    return NONE, NONE;
                }
                j += 5;
            }
            *cond = c;
            return self.al_prev[ai], v;
        }
        if let Some(wi) = self.wr_ep.get(&e) {
            let wi = (*wi) as usize;
            let (q, wk) = (self.wr_ptr[wi], self.wr_tk[wi]);
            let mut c = *cond;
            let mut j: usize = 0;
            while j < fp.len() {
                let a = if fp[j + 1] != wk && fp[j + 2] != wk {
                    self.tm.boolean(false)
                } else {
                    self.tm.cmp(T_NE, fp[j] as u32, q)
                };
                c = self.tm.and(c, self.tm.or(self.tm.not(fp[j + 4] as u32), a));
                if self.tm.is_false(c) {
                    return NONE, NONE;
                }
                j += 5;
            }
            *cond = c;
            return self.wr_prev[wi], self.wr_ov[wi];
        }
        let fi = switch self.fr_of.get(&e) {
            Some(v) => (*v) as usize,
            None => {
                return NONE, NONE;
            },
        };
        let (at, n) = (self.fr_at[fi] as usize, self.fr_n[fi] as usize);
        let mut c = *cond;
        let mut j: usize = 0;
        while j < fp.len() {
            let (p, tk, ofk) = (fp[j] as u32, fp[j + 1], fp[j + 2]);
            let mut a = pick(
                self.fr_static[fi] && self.st_inv.contains_key(&p),
                self.tm.boolean(false),
                self.tm.boolean(true),
            );
            if !self.tm.is_false(a) {
                for q in at..at + n {
                    let apart = if self.fr_ty[q] == tk || ofk != 0 && self.fr_ty[q] == ofk {
                        true
                    } else if self.fr_ok[q] && self.fr_fk[q] == tk {
                        self.fr_key[q] == NONE || self.fr_key[q] == 0
                    } else {
                        a = self.tm.boolean(false);
                        break;
                    };
                    if apart {
                        a = self.tm.and(a, self.tm.cmp(T_NE, p, self.fr_base[q]));
                    }
                }
            }
            c = self.tm.and(c, self.tm.or(self.tm.not(fp[j + 4] as u32), a));
            if self.tm.is_false(c) {
                return NONE, NONE;
            }
            j += 5;
        }
        *cond = c;
        return self.fr_old[fi], self.fr_ov[fi];
    }

    // Non-overlap soundness: two distinct objects of the same type cannot overlap (no struct
    // contains its own type); writes to unrelated types stop framing.
    pub(module) fn frame_facts(
        self: &mut Self,
        state: &Vector<u32>,
        now: u32,
        r: u32,
        ep: u32,
        cm: ModuleId,
        ty: TypeId,
    ) {
        if self.sep_depth >= FRAME_DEPTH || self.tflag(now, TF_FR_DONE) {
            return;
        }
        let fi = switch self.fr_of.get(&ep) {
            Some(v) => (*v) as usize,
            None => {
                return;
            },
        };
        self.tflag_set(now, TF_FR_DONE);
        if self.fr_static[fi] && self.st_inv.contains_key(&r) {
            return;
        }
        let tk = self.layout_key(cm, ty, 0);
        let (at, n) = (self.fr_at[fi] as usize, self.fr_n[fi] as usize);
        let ofk = self.first_key(cm, ty);
        let mut rb = Vector::<u32>::with_capacity(n);
        let mut rk = Vector::<u32>::with_capacity(n);
        for j in at..at + n {
            if self.fr_ty[j] == tk {
                rb.push(self.fr_base[j]);
                rk.push(self.fr_key[j]);
            } else if self.fr_ok[j] && self.fr_fk[j] == tk {
                if self.fr_key[j] == NONE || self.fr_key[j] == 0 {
                    rb.push(self.fr_base[j]);
                    rk.push(NONE);
                }
            } else if ofk != 0 && self.fr_ty[j] == ofk {
                rb.push(self.fr_base[j]);
                rk.push(0);
            } else {
                return;
            }
        }
        let mut st = state.clone();
        st.set(st.len() - 1, self.fr_old[fi]);
        self.sep_depth += 1;
        let old = self.deref(&st, r, cm, ty);
        self.sep_depth -= 1;
        let mut apart = self.tm.boolean(true);
        let mut whole = false;
        for j in 0..rb.len() {
            let ne = self.tm.cmp(T_NE, r, rb[j]);
            apart = self.tm.and(apart, ne);
            whole = whole || rk[j] == NONE;
        }
        let same = self.tm.cmp(T_EQ, now, old);
        let mut f = self.imp(apart, same);
        let (rm, rt) = self.resolve(cm, ty);
        let y = *self.ast_of(rm).type_at(rt);
        let (dm, dn) = self.decl_of(rm, rt);
        if !whole && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE) && dn != NODE_NONE && self.pkg().modules.at(
            dm as usize,
        ).has_ast && self.ast_of(dm).at_const(dn).kind == NodeKind::NODE_STRUCT && !self.ast_of(dm).ext_agg(dn).is_union {
            let ag = self.ast_of(dm).ext_agg(dn);
            for k in 0..ag.members.len {
                let mut free = self.tm.boolean(true);
                for j in 0..rb.len() {
                    if rk[j] == k {
                        free = self.tm.and(free, self.tm.cmp(T_NE, r, rb[j]));
                    }
                }
                let (am, mty) = self.field_ty_in(dm, dn, rm, y, self.ast_of(dm).list(ag.members)[k as usize]);
                if mty == TYPE_NONE {
                    continue;
                }
                let key = self.tm.int(wide(k), 64, false);
                let (ew, esg) = self.ty_of(am, mty);
                let e = self.tm.cmp(T_EQ, self.tm.sel(now, key, ew, esg), self.tm.sel(old, key, ew, esg));
                f = self.tm.and(f, self.imp(free, e));
            }
            let gs = self.ast_of(dm).ghosts_of(dn);
            if gs.len != 0 {
                let mut free = self.tm.boolean(true);
                for j in 0..rb.len() {
                    if rk[j] == FP_GHOST {
                        free = self.tm.and(free, self.tm.cmp(T_NE, r, rb[j]));
                    }
                }
                for q in 0..gs.len {
                    let gf = self.ast_of(dm).list(gs)[q as usize];
                    let (am, mty) = self.field_ty_in(dm, dn, rm, y, gf);
                    if mty == TYPE_NONE {
                        continue;
                    }
                    let key = self.tm.int(wide(gf) + Num::one().shl(GHOST_KEY_SHIFT), 64, false);
                    let (ew, esg) = self.ty_of(am, mty);
                    let e = self.tm.cmp(T_EQ, self.tm.sel(now, key, ew, esg), self.tm.sel(old, key, ew, esg));
                    f = self.tm.and(f, self.imp(free, e));
                }
            }
        }
        self.anchor(now, f);
    }

    pub(module) fn field_ty_in(self: &Self, dm: ModuleId, dn: NodeId, rm: ModuleId, y: Ty, f: NodeId) (ModuleId, TypeId) {
        let mt = self.ast_of(dm).member_ty(f);
        let my = *self.ast_of(dm).type_at(mt);
        if my.kind != TypeKind::TYPE_GENERIC || y.kind != TypeKind::TYPE_INSTANCE {
            return dm, mt;
        }
        let ag = self.ast_of(dm).ext_agg(dn);
        let it = *self.ast_of(rm).instance(y.as_data.inst);
        let mut a = TYPE_NONE;
        for i in 0..ag.generics.len {
            if self.ast_of(dm).list(ag.generics)[i as usize] == my.as_data.decl && i as u8 < it.n {
                a = it.args[i as usize];
            }
        }
        return rm, a;
    }

    pub(module) fn cell_members(self: &mut Self, m: ModuleId, ty: TypeId, fixed: u32, now: u32) u32 {
        if self.cell_free_of(m, ty, NODE_NONE) {
            return fixed;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        let (dm, dn) = self.decl_of(rm, rt);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE || dn == NODE_NONE || !self.pkg().modules.at(
            dm as usize,
        ).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT || dm == self.wcore.mid && dn == self.wcore.node {
            return now;
        }
        let ag = self.ast_of(dm).ext_agg(dn);
        if ag.is_union {
            return now;
        }
        let mut out = fixed;
        for j in 0..ag.members.len {
            let mem = self.ast_of(dm).list(ag.members)[j as usize];
            let mt = self.ast_of(dm).member_ty(mem);
            let my_kind = self.ast_of(dm).type_at(mt).kind;
            let (am, at) = self.field_ty_in(dm, dn, rm, y, mem);
            let ay = if at == TYPE_NONE {
                TypeKind::TYPE_GENERIC
            } else {
                self.ast_of(am).type_at(at).kind
            };
            if ay == TypeKind::TYPE_POINTER || ay == TypeKind::TYPE_REFERENCE || at != TYPE_NONE && my_kind != TypeKind::TYPE_GENERIC && self.cell_free_of(
                dm,
                mt,
                dn,
            ) || at != TYPE_NONE && my_kind == TypeKind::TYPE_GENERIC && self.cell_free_of(am, at, NODE_NONE) {
                continue;
            }
            let key = self.tm.int(wide(j), 64, false);
            let (ew, esg) = self.ty_of(am, at);
            let e = self.tm.sel(now, key, ew, esg);
            if at != TYPE_NONE {
                let (cm, cd) = self.decl_of(am, at);
                if cd != NODE_NONE {
                    let is_v = cm == self.vecl.mid && cd == self.vecl.node || cm == self.strl.mid && cd == self.strl.node || cm == self.strv.mid && cd == self.strv.node;
                    let is_s = cm == self.slice.mid && cd == self.slice.node || cm == self.smut.mid && cd == self.smut.node;
                    if is_v {
                        let fe = self.tm.sel(fixed, key, ew, esg);
                        let nl = self.seq_len(self.view_v(e));
                        let fl = self.seq_len(self.view_v(fe));
                        self.anchor(nl, self.tm.cmp(T_EQ, nl, fl));
                        let vl = self.vlen(e, self.pw, false);
                        let vfl = self.vlen(fe, self.pw, false);
                        self.anchor(vl, self.tm.cmp(T_EQ, vl, vfl));
                    } else if is_s {
                        let fe = self.tm.sel(fixed, key, ew, esg);
                        let nl = self.sq1(SQ_SLEN, e, self.pw, false);
                        let fl = self.sq1(SQ_SLEN, fe, self.pw, false);
                        self.anchor(nl, self.tm.cmp(T_EQ, nl, fl));
                    }
                }
            }
            out = self.tm.upd(out, key, e);
        }
        return out;
    }

    pub(module) fn mi_type(self: &Self, m: ModuleId, ty: TypeId) bool {
        return ty != TYPE_NONE && self.inv_method_of(m, ty).node != NODE_NONE;
    }

    pub(module) fn fwd_put(self: &mut Self, now: u32, v: u32, m: ModuleId, ty: TypeId) {
        self.mi_fwd.insert(now, v);
        self.fw_ty.insert(now, m as u64 << 32 | ty as u64);
        let ep = self.tm.at(now).b;
        let e = self.layout_key(m, ty, 0) << 24 >> 24 | now as u64 << 40;
        if let Some(l) = self.fw_ep.get_mut(&ep) {
            l.push(e);
            return;
        }
        let mut l = Vector::<u64>::new();
        l.push(e);
        self.fw_ep.insert(ep, l);
    }

    pub(module) fn fwd_alias(self: &mut Self, now: u32, r: u32, ep: u32, cm: ModuleId, ty: TypeId) {
        let l = switch self.fw_ep.get(&ep) {
            Some(v) => v.clone(),
            None => {
                return;
            },
        };
        if self.tflag(now, TF_FW_DONE) {
            return;
        }
        self.tflag_set(now, TF_FW_DONE);
        let tk = self.layout_key(cm, ty, 0) << 24 >> 24;
        let mut f = self.tm.boolean(true);
        for j in 0..l.len() {
            let ld = (l[j] >> 40) as u32;
            if l[j] << 24 >> 24 != tk || ld == now || self.tm.at(ld).w != self.tm.at(now).w {
                continue;
            }
            let v = switch self.mi_fwd.get(&ld) {
                Some(x) => *x,
                None => {
                    continue;
                },
            };
            let e = self.tm.cmp(T_EQ, r, self.tm.at(ld).a);
            f = self.tm.and(f, self.imp(e, self.tm.cmp(T_EQ, now, v)));
        }
        if !self.tm.is_true(f) {
            self.anchor(now, f);
        }
    }

    fn holds_key(self: &mut Self, m: ModuleId, ty: TypeId, key: u64, from: u32, depth: u32) bool {
        if depth > 6 {
            return true;
        }
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.layout_key(rm, y.as_data.arr.elem, 0) == key || self.holds_key(
                rm,
                y.as_data.arr.elem,
                key,
                0,
                depth + 1,
            );
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_BUILTIN {
            return false;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return true;
        }
        let cnt = self.member_count(rm, rt);
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE || cnt == 0 && self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return true;
        }
        for k in from..cnt {
            let mut bind = Vector::<u64>::new();
            let (mm, mt) = self.fp_member(rm, rt, k, &mut bind);
            if mt == TYPE_NONE {
                return true;
            }
            let n0 = self.subst.len();
            self.subst.extend_copy(&bind);
            let h = self.layout_key(mm, mt, 0) == key || self.holds_key(mm, mt, key, 0, depth + 1);
            self.subst.truncate_copy(n0);
            if h {
                return true;
            }
        }
        return false;
    }

    pub(module) fn member_count(self: &Self, m: ModuleId, ty: TypeId) u32 {
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        let (dm, dn) = if y.kind == TypeKind::TYPE_STRUCT {
            (y.module, y.as_data.decl)
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(m1).instance(y.as_data.inst);
            (it.module, it.decl)
        } else {
            return 0;
        };
        let da = self.ast_of(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return 0;
        }
        return da.ext_agg(dn).members.len;
    }

    pub(module) fn first_key(self: &mut Self, m: ModuleId, ty: TypeId) u64 {
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        let (dm, dn, n, args) = if y.kind == TypeKind::TYPE_STRUCT {
            (y.module, y.as_data.decl, 0u8, [TYPE_NONE; 8])
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(m1).instance(y.as_data.inst);
            (it.module, it.decl, it.n, it.args)
        } else {
            return 0;
        };
        let da = self.ast_of(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return 0;
        }
        let ag = da.ext_agg(dn);
        if ag.members.len == 0 || ag.members.len > 1 && da.attr_of(da.list(ag.members)[0], AttrKind::ATTR_ORDERED) == null {
            return 0;
        }
        let mt = da.member_ty(da.list(ag.members)[0]);
        let mut bind = Vector::<u64>::new();
        for i in 0..ag.generics.len {
            if i as u8 < n {
                bind.push(dm as u64 << 32 | da.list(ag.generics)[i as usize] as u64);
                bind.push(m1 as u64 << 32 | args[i as usize] as u64);
            }
        }
        let n0 = self.subst.len();
        self.subst.extend_copy(&bind);
        let k = self.layout_key(dm, mt, 0);
        self.subst.truncate_copy(n0);
        return k;
    }

    pub(module) fn pun_read(self: &mut Self, state: &Vector<u32>, r: u32, ep: u32, cm: ModuleId, ty: TypeId) u32 {
        let l = switch self.fw_ep.get(&ep) {
            Some(v) => v.clone(),
            None => {
                return NONE;
            },
        };
        let tk = self.layout_key(cm, ty, 0);
        let mut own: u64 = 0;
        let mut own_done = false;
        for j in 0..l.len() {
            let ld = (l[j] >> 40) as u32;
            if self.tm.at(ld).a != r || l[j] << 24 >> 24 == tk << 24 >> 24 {
                continue;
            }
            let (v, t) = switch self.mi_fwd.get(&ld) {
                Some(x) => (*x, *self.fw_ty.get(&ld).unwrap()),
                None => {
                    continue;
                },
            };
            let (wm, wt) = ((t >> 32) as ModuleId, (t & 0xFFFFFFFFu64) as TypeId);
            let k0 = self.tm.int(Num::zero(), 64, false);
            if self.first_key(wm, wt) == tk {
                let (w, sg) = self.ty_of(cm, ty);
                return self.sel(v, k0, w, sg);
            }
            if !own_done {
                own = self.first_key(cm, ty);
                own_done = true;
            }
            if own != 0 && own == self.layout_key(wm, wt, 0) {
                if let Some(e0) = self.fw_prev.get(&ld) {
                    let mut st = state.clone();
                    st.set(st.len() - 1, *e0);
                    let old = self.deref(&st, r, cm, ty);
                    return self.tm.upd(old, k0, v);
                }
            }
        }
        return NONE;
    }

    pub(module) fn pun_link(self: &mut Self, now: u32, r: u32, ep: u32, cm: ModuleId, ty: TypeId) {
        let key = r as u64 << 32 | ep as u64;
        let tk = self.layout_key(cm, ty, 0);
        let fk = self.first_key(cm, ty);
        let mut l = switch self.ld_at.remove(&key) {
            Some(v) => v,
            None => Vector::<u64>::new(),
        };
        let k0 = self.tm.int(Num::zero(), 64, false);
        let mut seen = false;
        for q in 0..l.len() / 3 {
            let ld = l[3 * q] as u32;
            if ld == now {
                seen = true;
                break;
            }
            let (tk2, fk2) = (l[3 * q + 1], l[3 * q + 2]);
            let x = self.tm.at(ld);
            if fk2 != 0 && fk2 == tk {
                let (w, sg) = self.ty_of(cm, ty);
                let m = self.sel(ld, k0, w, sg);
                let e = self.tm.cmp(T_EQ, now, m);
                self.anchor(now, e);
            } else if fk != 0 && fk == tk2 {
                let m = self.sel(now, k0, x.w, x.sg);
                let e = self.tm.cmp(T_EQ, ld, m);
                self.anchor(now, e);
            }
        }
        if !seen {
            l.push(now);
            l.push(tk);
            l.push(fk);
        }
        self.ld_at.insert(key, l);
    }

    fn live_inst(self: &mut Self, p: u32) {
        if self.tflag(p, TF_LIVE_Q) {
            return;
        }
        self.tflag_set(p, TF_LIVE_Q);
        let mut pe = p;
        while self.tm.at(pe).op == T_CAST {
            pe = self.tm.at(pe).a;
        }
        if self.sq_of(pe) != SQ_AT {
            return;
        }
        let t = self.tm.args[(self.tm.at(pe).a + 1) as usize];
        for c in 0..self.asm_ci.len() {
            let ci = self.asm_ci[c];
            if self.tm.at(t).w != self.qclo[ci as usize].w || self.tm.at(t).sg != self.qclo[ci as usize].sg || !self.ci_claims(
                ci,
            ) {
                continue;
            }
            let ov0 = replace(&mut self.ov, self.qclo[ci as usize].ov);
            let mut pr = Vector::<u32>::new();
            pr.push(self.quant_range(ci, t));
            let e = self.body_at(ci, t, &pr);
            let mut cs = Vector::<u32>::new();
            self.claims_at(e, 0, &mut cs);
            self.ov = ov0;
        }
    }

    pub(module) fn ci_claims(self: &Self, ci: u32) bool {
        return self.ci_cl.contains_key(&ci);
    }

    fn block_cands(self: &Self, r: u32) Vector<u32> {
        let mut out = Vector::<u32>::new();
        if let Some(l) = self.held_by_ptr.get(&r) {
            for j in 0..l.len().min(4) {
                out.push(l[j]);
            }
        }
        let mut j = self.held_all.len();
        while j > 0 && out.len() < 4 {
            j -= 1;
            let h = self.held_all[j];
            if !out.contains(&h) {
                out.push(h);
            }
        }
        return out;
    }

    pub(module) fn block_live(self: &mut Self, h: u32, v: u32) u32 {
        let x = self.tm.at(h);
        let (p, n, a) = (self.tm.args[x.a as usize], self.tm.args[(x.a + 1) as usize], self.tm.args[(x.a + 2) as usize]);
        let k = *self.held_k.get(&h).unwrap();
        let ov0 = self.ov;
        self.ov = v;
        let hv = self.held_atom(k, p, n, a);
        self.ov = OV_MEM;
        let hm = self.held_atom(k, p, n, a);
        self.ov = ov0;
        let mut kept = hm;
        let mut w = v;
        for _s in 0..self.ov_kind.len() {
            if w as usize >= self.ov_kind.len() || self.ov_kind[w as usize] == OV_BASE {
                break;
            }
            if self.ov_kind[w as usize] == OV_REMOVE && self.ov_psn[w as usize] != NONE {
                let st = self.ov_pst[w as usize] as usize;
                let mut j = st;
                while j < st + self.ov_psn[w as usize] as usize {
                    let px = (*self.held_p.get(&self.ov_ps[j]).unwrap() >> 32) as u32;
                    let ng = self.tm.not(self.ov_ps[j + 1]);
                    let ne = self.tm.cmp(T_NE, p, px);
                    kept = self.tm.and(kept, self.tm.or(ng, ne));
                    j += 2;
                }
            }
            w = self.ov_prev[w as usize];
        }
        return self.tm.or(hv, kept);
    }

    // Frame a load across a raw write at another root pointer: live blocks of one allocator at
    // distinct pointers are disjoint.
    pub(module) fn sep_read(self: &mut Self, state: &Vector<u32>, now: u32, r: u32, ep: u32, cm: ModuleId, ty: TypeId) {
        let wi = switch self.wr_ep.get(&ep) {
            Some(v) => (*v) as usize,
            None => {
                return;
            },
        };
        let q = self.wr_ptr[wi];
        if self.wr_loc[wi] {
            return;
        }
        if self.wr_ghost[wi] && q != r && !self.sep_done.contains_key(&now) && self.layout_key(cm, ty, 0) == self.wr_tk[wi] {
            self.sep_done.insert(now, self.held_all.len() as u32);
            let mut st = state.clone();
            st.set(st.len() - 1, self.wr_prev[wi]);
            self.sep_depth += 1;
            let old = self.deref(&st, r, cm, ty);
            self.sep_depth -= 1;
            let f = self.imp(self.tm.cmp(T_NE, r, q), self.tm.cmp(T_EQ, now, old));
            self.anchor(now, f);
            return;
        }
        let known = self.held_all.len() as u32;
        let seen = switch self.sep_done.get(&now) {
            Some(x) => *x,
            None => NONE,
        };
        if q == r || seen == known || self.sep_depth >= FRAME_DEPTH {
            return;
        }
        self.sep_done.insert(now, known);
        if seen == NONE {
            self.sep_depth += 1;
            let at_q = self.deref(state, q, cm, ty);
            self.sep_depth -= 1;
            let f = self.imp(self.tm.cmp(T_EQ, r, q), self.tm.cmp(T_EQ, now, at_q));
            self.anchor(now, f);
        }
        let mut hq = self.block_cands(q);
        if hq.len() == 0 {
            return;
        }
        let kinds = hq.clone();
        for w in 0usize..2 {
            let p = pick(w == 0, q, r);
            if self.held_by_ptr.contains_key(&p) {
                continue;
            }
            for j in 0..kinds.len() {
                let x = self.tm.at(kinds[j]);
                let (n, a) = (self.tm.args[(x.a + 1) as usize], self.tm.args[(x.a + 2) as usize]);
                let k = *self.held_k.get(&kinds[j]).unwrap();
                let ov0 = self.ov;
                self.ov = OV_MEM;
                self.held_atom(k, p, n, a);
                self.ov = ov0;
            }
        }
        hq = self.block_cands(q);
        let hr = self.block_cands(r);
        let v = self.wr_ov[wi];
        let su = self.size_term(cm, ty);
        let sw = self.wr_size[wi];
        let mut c = self.tm.boolean(false);
        for i in 0..hr.len().min(4) {
            for j in 0..hq.len().min(4) {
                if *self.held_k.get(&hr[i]).unwrap() != *self.held_k.get(&hq[j]).unwrap() {
                    continue;
                }
                let pr = self.tm.args[self.tm.at(hr[i]).a as usize];
                let pq = self.tm.args[self.tm.at(hq[j]).a as usize];
                let lr = self.tm.and(self.block_live(hr[i], v), self.tm.cmp(T_EQ, pr, r));
                let lq = self.tm.and(self.block_live(hq[j], v), self.tm.cmp(T_EQ, pq, q));
                let nr = self.tm.args[(self.tm.at(hr[i]).a + 1) as usize];
                let nq = self.tm.args[(self.tm.at(hq[j]).a + 1) as usize];
                let fr = self.tm.cmp(T_LE, su, nr);
                let fq = self.tm.cmp(T_LE, sw, nq);
                let both = self.tm.and(self.tm.and(lr, lq), self.tm.and(fr, fq));
                c = self.tm.or(c, both);
            }
        }
        if self.tm.is_false(c) {
            return;
        }
        let mut st = state.clone();
        st.set(st.len() - 1, self.wr_prev[wi]);
        self.sep_depth += 1;
        let old = self.deref(&st, r, cm, ty);
        self.sep_depth -= 1;
        let ne = self.tm.cmp(T_NE, r, q);
        let g = self.tm.and(ne, c);
        let f = self.imp(g, self.tm.cmp(T_EQ, now, old));
        self.anchor(now, f);
    }

    pub(module) fn alloc_frame(
        self: &mut Self,
        b: &ir::CoreBody,
        path: &mut Path,
        t: &ir::Terminator,
        ak: u32,
        ep0: u32,
        ov0: u32,
    ) {
        let ep = path.state[path.state.len() - 1];
        if self.facts_only || ep == ep0 || t.args_len == 0 || self.al_ep.contains_key(&ep) {
            return;
        }
        let mut pi: u32 = 0;
        let mut free = false;
        if ak == AK_NONE {
            let mut binds = Vector::<u64>::new();
            let _ = self.call_binds(b, b.module, t, &mut binds);
            pi = self.alloc_only(t.callee, &binds, false);
            if pi == NONE {
                pi = self.alloc_only(t.callee, &binds, true);
                free = true;
            }
            if pi == NONE || pi >= t.args_len {
                return;
            }
        }
        let op = b.operand(b.oper_arg((t.args_start + pi) as usize));
        if op.ty == TYPE_NONE {
            return;
        }
        let (rm, rt) = self.resolve(b.module, op.ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
            return;
        }
        let k = self.alloc_key(rm, y.as_data.elem);
        if k == 0 {
            return;
        }
        let take = if (ak == AK_DEALLOC || ak == AK_REALLOC) && t.args_len >= 2 {
            let mut st = path.state.clone();
            st.set(st.len() - 1, ep0);
            self.operand(b, b.module, &mut st, b.oper_arg((t.args_start + 1) as usize), false)
        } else {
            NONE
        };
        self.al_ep.insert(ep, self.al_prev.len() as u32);
        if free {
            self.al_pend = self.al_prev.len() as u32;
            self.al_pend_ov = ov0;
        }
        self.al_prev.push(ep0);
        self.al_ov.push(ov0);
        self.al_free.push(free);
        self.al_rm.push(NONE);
        self.al_kind.push(k);
        self.al_take.push(take);
    }

    fn alloc_only(self: &mut Self, d: DefId, binds: &Vector<u64>, free: bool) u32 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast || self.is_ghost(
            d,
        ) {
            return NONE;
        }
        let mut key = skey_mix(pick(free, 4u64, 3u64), d.module as u64 << 32 | d.node as u64);
        for j in 0..binds.len() / 2 {
            let b = binds[2 * j + 1];
            key = skey_mix(
                skey_mix(key, binds[2 * j]),
                self.type_key((b >> 32) as ModuleId, (b & 0xFFFFFFFFu64) as TypeId, 0),
            );
        }
        if let Some(v) = self.ao_memo.get(&key) {
            return *v;
        }
        let d0 = self.ao_busy.len();
        let dkey = key ^ (d0 as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        if d0 != 0 {
            if let Some(v) = self.ao_tmp.get(&dkey) {
                self.ao_open = true;
                return *v;
            }
        }
        if self.ao_busy.contains(&key) || d0 >= FP_DEPTH {
            self.ao_open = true;
            return NONE;
        }
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                self.ao_memo.insert(key, NONE);
                return NONE;
            },
        };
        let open0 = replace(&mut self.ao_open, false);
        self.ao_busy.push(key);
        let n0 = self.subst.len();
        self.subst.extend_copy(binds);
        let r = self.alloc_only_body(cb, free);
        self.subst.truncate_copy(n0);
        let _ = self.ao_busy.pop();
        if d0 == 0 {
            if self.ao_tmp.len() != 0 {
                self.ao_tmp.clear();
            }
            self.ao_memo.insert(key, r);
            self.ao_open = open0;
            return r;
        }
        if !self.ao_open {
            self.ao_memo.insert(key, r);
        } else if r == NONE {
            self.ao_tmp.insert(dkey, NONE);
        }
        self.ao_open = self.ao_open || open0;
        return r;
    }

    fn alloc_only_body(self: &mut Self, cb: &ir::CoreBody, free: bool) u32 {
        let mut defs = self.take_u32();
        let mut apar = self.take_u32();
        let mut fresh = self.take_u32();
        let mut binds = self.take_u64();
        let mut cblocks = self.take_u64();
        let res = self.alloc_only_body_inner(cb, free, &mut defs, &mut apar, &mut fresh, &mut binds, &mut cblocks);
        self.put_u64(cblocks);
        self.put_u64(binds);
        self.put_u32(fresh);
        self.put_u32(apar);
        self.put_u32(defs);
        return res;
    }

    // Determines whether a callee body `cb` only allocates (or when `free`, only deallocates) heap
    // memory through an allocator parameter without mutating caller-visible heap state, allowing callers
    // to preserve unrelated memory facts across allocator wrapper calls.
    fn alloc_only_body_inner(
        self: &mut Self,
        cb: &ir::CoreBody,
        free: bool,
        defs: &mut Vector<u32>,
        apar: &mut Vector<u32>,
        fresh: &mut Vector<u32>,
        binds: &mut Vector<u64>,
        cblocks: &mut Vector<u64>,
    ) u32 {
        if cb.args == 0 {
            return NONE;
        }
        let n = cb.locals_len();
        let first = cb.returns as usize;
        let past = (cb.returns + cb.args) as usize;
        let mut has_apar = false;
        for l in first..past {
            let lty = cb.local(l as u32).ty;
            if lty == TYPE_NONE {
                has_apar = true;
                break;
            }
            let (lm, lt) = self.resolve(cb.module, lty);
            let ly = *self.ast_of(lm).type_at(lt);
            if ly.kind == TypeKind::TYPE_REFERENCE && ly.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || ly.kind == TypeKind::TYPE_POINTER || ly.kind == TypeKind::TYPE_GENERIC || ly.kind == TypeKind::TYPE_ASSOC {
                has_apar = true;
                break;
            }
        }
        if !has_apar {
            return NONE;
        }
        self.mark_cblocks(cb, true, cblocks);
        // Phase 1: quick pre-scan verifying `cb` contains at least one allocator/deallocator call.
        let mut has_call = false;
        for bi in 0..cb.blocks_len() {
            if ir::in_blocks(cblocks, bi as u32) {
                continue;
            }
            let bk = cb.block(bi as u32);
            for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = cb.stmt(si);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = cb.rvalue(st.rvalue);
                if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) {
                    return NONE;
                }
                let pl = cb.place(st.place);
                if !Prover::ao_place_pre(cb, &pl, first, past, free) {
                    return NONE;
                }
            }
            let t = bk.term;
            if t.kind == ir::TM_CALL {
                let c = t.callee;
                if c.node == NODE_NONE || (c.node & NODE_BODY) != 0 {
                    return NONE;
                }
                for j in t.dests_start..t.dests_start + t.dests_len {
                    let dp = cb.dest_arg(j as usize);
                    if dp != ir::IR_NONE {
                        let dpl = cb.place(dp);
                        if !Prover::ao_place_pre(cb, &dpl, first, past, free) {
                            return NONE;
                        }
                    }
                }
                if t.args_len != 0 && !self.is_ghost(c) {
                    has_call = true;
                }
            }
        }
        if !has_call {
            return NONE;
        }
        Prover::local_def_counts_into(cb, defs);
        apar.reserve(n);
        fresh.resize_default(n);
        has_apar = false;
        for l in 0..n {
            let mut ap = NONE;
            if l >= first && l < past && defs[l] == 0 {
                let lty = cb.local(l as u32).ty;
                if lty == TYPE_NONE {
                    ap = (l - first) as u32;
                } else {
                    let (lm, lt) = self.resolve(cb.module, lty);
                    let ly = *self.ast_of(lm).type_at(lt);
                    if ly.kind == TypeKind::TYPE_REFERENCE && ly.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || ly.kind == TypeKind::TYPE_POINTER || ly.kind == TypeKind::TYPE_GENERIC || ly.kind == TypeKind::TYPE_ASSOC {
                        ap = (l - first) as u32;
                    }
                }
            }
            if ap != NONE {
                has_apar = true;
            }
            apar.push(ap);
        }
        if !has_apar {
            return NONE;
        }
        // Phase 2: 3-round propagation tracking allocator-derived and freshly-allocated locals across blocks.
        let mut pa = NONE;
        for _round in 0..3 {
            let mut changed = false;
            for bi in 0..cb.blocks_len() {
                if ir::in_blocks(cblocks, bi as u32) {
                    continue;
                }
                let bk = cb.block(bi as u32);
                for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                    let st = cb.stmt(si);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let pl = cb.place(st.place);
                    if pl.proj_len != 0 || defs[pl.base as usize] != 1 || pl.base as usize >= first && pl.base as usize < past {
                        continue;
                    }
                    let rv = cb.rvalue(st.rvalue);
                    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                        let src = cb.place(rv.a);
                        let deref = src.proj_len != 0 && cb.proj(src.proj_start).kind == ir::PJ_DEREF;
                        let mut inner = false;
                        for q in 1..src.proj_len {
                            inner = inner || cb.proj(src.proj_start + q).kind == ir::PJ_DEREF;
                        }
                        if deref && !inner && fresh[src.base as usize] != 0 && fresh[pl.base as usize] == 0 {
                            fresh.set(pl.base as usize, 1);
                            changed = true;
                        }
                        if deref && src.proj_len == 1 && apar[src.base as usize] != NONE && apar[pl.base as usize] != apar[src.base as usize] {
                            apar.set(pl.base as usize, apar[src.base as usize]);
                            changed = true;
                        }
                    } else if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                        let op = cb.operand(rv.a);
                        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                            let src = cb.place(op.data);
                            if src.proj_len == 0 && fresh[src.base as usize] != 0 && fresh[pl.base as usize] == 0 {
                                fresh.set(pl.base as usize, 1);
                                changed = true;
                            }
                        }
                    }
                }
                let t = bk.term;
                if t.kind == ir::TM_CALL && t.args_len != 0 && self.alloc_call(t.callee) == AK_NONE && !self.is_ghost(
                    t.callee,
                ) {
                    let ap = self.ao_callee(cb, &t, apar, free);
                    if ap != NONE {
                        if pa != NONE && pa != ap {
                            return NONE;
                        }
                        pa = ap;
                    }
                }
                if free && t.kind == ir::TM_CALL && t.args_len != 0 && self.alloc_call(t.callee) == AK_DEALLOC {
                    let op = cb.operand(cb.oper_arg(t.args_start as usize));
                    if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && cb.place(op.data).proj_len == 0 {
                        let ap = apar[cb.place(op.data).base as usize];
                        if ap != NONE {
                            if pa != NONE && pa != ap {
                                return NONE;
                            }
                            pa = ap;
                        }
                    }
                }
                if free || t.kind != ir::TM_CALL || t.dests_len != 1 || t.args_len == 0 || self.alloc_call(t.callee) != AK_ALLOC {
                    continue;
                }
                let dp = cb.dest_arg(t.dests_start as usize);
                let op = cb.operand(cb.oper_arg(t.args_start as usize));
                if dp == ir::IR_NONE || cb.place(dp).proj_len != 0 || defs[cb.place(dp).base as usize] != 1 || op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || cb.place(
                    op.data,
                ).proj_len != 0 {
                    continue;
                }
                let ap = apar[cb.place(op.data).base as usize];
                if ap == NONE || pa != NONE && pa != ap {
                    return NONE;
                }
                pa = ap;
                if fresh[cb.place(dp).base as usize] == 0 {
                    fresh.set(cb.place(dp).base as usize, 1);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Phase 3: verify every remaining write/call touches only fresh/allocator-owned memory.
        if pa == NONE {
            return NONE;
        }
        for bi in 0..cb.blocks_len() {
            if ir::in_blocks(cblocks, bi as u32) {
                continue;
            }
            let bk = cb.block(bi as u32);
            for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = cb.stmt(si);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = cb.rvalue(st.rvalue);
                if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) {
                    return NONE;
                }
                let pl = cb.place(st.place);
                if !self.ao_place(cb, &pl, fresh) {
                    return NONE;
                }
            }
            let t = bk.term;
            if t.kind == ir::TM_DROP {
                let f = self.drop_foot(cb.module, cb.place(t.a).ty);
                if f == FP_ALL || (f & (FP_LEN | FP_STATIC)) != 0 {
                    return NONE;
                }
                continue;
            }
            if t.kind != ir::TM_CALL {
                continue;
            }
            let c = t.callee;
            if c.node == NODE_NONE || (c.node & NODE_BODY) != 0 {
                return NONE;
            }
            for j in t.dests_start..t.dests_start + t.dests_len {
                let dp = cb.dest_arg(j as usize);
                if dp != ir::IR_NONE {
                    let dpl = cb.place(dp);
                    if !self.ao_place(cb, &dpl, fresh) {
                        return NONE;
                    }
                }
            }
            let ak = self.alloc_call(c);
            if ak == pick(free, AK_DEALLOC, AK_ALLOC) || self.is_ghost(c) || self.panics(c) {
                continue;
            }
            if ak != AK_NONE {
                return NONE;
            }
            if self.ao_callee(cb, &t, apar, free) == pa {
                continue;
            }
            if t.intr == ir::CI_MEMCPY || t.intr == ir::CI_MEMMOVE || t.intr == ir::CI_MEMSET {
                if !self.ao_arg(cb, &t, 0, fresh) {
                    return NONE;
                }
                continue;
            }
            if t.intr != ir::CI_NONE {
                return NONE;
            }
            if self.reads_only(c, 0) {
                continue;
            }
            binds.clear_copy();
            let _ = self.call_binds(cb, cb.module, &t, binds);
            let f = self.foot_of(c, binds);
            if f == FP_ALL || (f & FP_STATIC) != 0 {
                return NONE;
            }
            for i in (f >> 32) as u32..(f >> 32) as u32 + (f & FP_LEN) as u32 {
                let q = self.fp_par[i as usize];
                if q >= t.args_len || !self.ao_arg(cb, &t, q, fresh) {
                    return NONE;
                }
            }
        }
        return pa;
    }

    fn ao_callee(self: &mut Self, cb: &ir::CoreBody, t: &ir::Terminator, apar: &Vector<u32>, free: bool) u32 {
        let c = t.callee;
        if c.node == NODE_NONE || (c.node & NODE_BODY) != 0 {
            return NONE;
        }
        let mut has_ap = false;
        for j in 0..t.args_len {
            let op = cb.operand(cb.oper_arg((t.args_start + j) as usize));
            if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && cb.place(op.data).proj_len == 0 && apar[cb.place(
                op.data,
            ).base as usize] != NONE {
                has_ap = true;
                break;
            }
        }
        if !has_ap {
            return NONE;
        }
        let mut binds = self.take_u64();
        let _ = self.call_binds(cb, cb.module, t, &mut binds);
        let ci = self.alloc_only(c, &binds, free);
        self.put_u64(binds);
        if ci == NONE || ci >= t.args_len {
            return NONE;
        }
        let op = cb.operand(cb.oper_arg((t.args_start + ci) as usize));
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || cb.place(op.data).proj_len != 0 {
            return NONE;
        }
        return apar[cb.place(op.data).base as usize];
    }

    const fn ao_place_pre(cb: &ir::CoreBody, p: &ir::Place, first: usize, past: usize, free: bool) bool {
        if cb.local(p.base).storage == ir::LS_STATIC_REF {
            return false;
        }
        for q in 0..p.proj_len {
            if cb.proj(p.proj_start + q).kind == ir::PJ_DEREF {
                if q != 0 || free || p.base as usize >= first && p.base as usize < past {
                    return false;
                }
            }
        }
        return true;
    }

    const fn ao_place(self: &Self, cb: &ir::CoreBody, p: &ir::Place, fresh: &Vector<u32>) bool {
        if cb.local(p.base).storage == ir::LS_STATIC_REF {
            return false;
        }
        for q in 0..p.proj_len {
            if cb.proj(p.proj_start + q).kind == ir::PJ_DEREF {
                if q != 0 || fresh[p.base as usize] == 0 {
                    return false;
                }
            }
        }
        return true;
    }

    const fn ao_arg(self: &Self, cb: &ir::CoreBody, t: &ir::Terminator, j: u32, fresh: &Vector<u32>) bool {
        let op = cb.operand(cb.oper_arg((t.args_start + j) as usize));
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = cb.place(op.data);
        return pl.proj_len == 0 && fresh[pl.base as usize] != 0;
    }

    fn live_at(self: &mut Self, p: u32, k: u64, v: u32, sz: u32) u32 {
        self.live_inst(p);
        if !self.held_by_ptr.contains_key(&p) {
            let mut ks = Vector::<u32>::new();
            let mut j = self.held_all.len();
            while j > 0 && ks.len() < 4 {
                j -= 1;
                let h = self.held_all[j];
                if *self.held_k.get(&h).unwrap() == k {
                    ks.push(h);
                }
            }
            for i in 0..ks.len() {
                let x = self.tm.at(ks[i]);
                let (n, a) = (self.tm.args[(x.a + 1) as usize], self.tm.args[(x.a + 2) as usize]);
                let ov0 = self.ov;
                self.ov = OV_MEM;
                self.held_atom(k, p, n, a);
                self.ov = ov0;
            }
        }
        let mut hs = Vector::<u32>::new();
        if let Some(l) = self.held_by_ptr.get(&p) {
            for j in 0..l.len() {
                if *self.held_k.get(&l[j]).unwrap() == k && hs.len() < 4 {
                    hs.push(l[j]);
                }
            }
        }
        let mut j = self.held_all.len();
        let mut others: usize = pick(hs.is_empty(), 0usize, 2usize);
        while j > 0 && others < 2 {
            j -= 1;
            let h = self.held_all[j];
            if *self.held_k.get(&h).unwrap() == k && !hs.contains(&h) {
                hs.push(h);
                others += 1;
            }
        }
        let mut c = self.tm.boolean(false);
        for i in 0..hs.len() {
            let x = self.tm.at(hs[i]);
            let (hp, n) = (self.tm.args[x.a as usize], self.tm.args[(x.a + 1) as usize]);
            let at = self.tm.and(self.block_live(hs[i], v), self.tm.cmp(T_EQ, hp, p));
            c = self.tm.or(c, self.tm.and(at, self.tm.cmp(T_LE, sz, n)));
        }
        return c;
    }

    fn freed_apart(self: &mut Self, ai: usize, r: u32, g: u32) u32 {
        let (v, rm) = (self.al_ov[ai], self.al_rm[ai]);
        if !self.al_free[ai] || rm == v || self.ov_kind[rm as usize] != OV_REMOVE {
            return g;
        }
        let mut c = g;
        let st = self.ov_pst[rm as usize] as usize;
        let mut j = st;
        while j < st + self.ov_psn[rm as usize] as usize {
            let px = (*self.held_p.get(&self.ov_ps[j]).unwrap() >> 32) as u32;
            let ng = self.tm.not(self.ov_ps[j + 1]);
            c = self.tm.and(c, self.tm.or(ng, self.tm.cmp(T_NE, r, px)));
            j += 2;
        }
        return c;
    }

    // Frame a load across an allocator call: an allocator modifies only blocks it takes or frees,
    // never live blocks still held at distinct pointers.
    pub(module) fn alloc_read(self: &mut Self, state: &Vector<u32>, now: u32, r: u32, ep: u32, cm: ModuleId, ty: TypeId) {
        let ai = switch self.al_ep.get(&ep) {
            Some(v) => (*v) as usize,
            None => {
                return;
            },
        };
        if self.al_done.contains_key(&now) || self.sep_depth >= FRAME_DEPTH {
            return;
        }
        self.al_done.insert(now, 1);
        let (k, v, q, rm) = (self.al_kind[ai], self.al_ov[ai], self.al_take[ai], self.al_rm[ai]);
        if self.al_free[ai] && rm == NONE {
            return;
        }
        let su = self.size_term(cm, ty);
        let mut g = self.live_at(r, k, v, su);
        if self.tm.is_false(g) {
            return;
        }
        g = self.freed_apart(ai, r, g);
        if q != NONE {
            let one = self.tm.int(Num::one(), self.pw, false);
            let lq = self.live_at(q, k, v, one);
            g = self.tm.and(g, self.tm.and(self.tm.cmp(T_NE, r, q), lq));
        }
        let mut st = state.clone();
        st.set(st.len() - 1, self.al_prev[ai]);
        self.sep_depth += 1;
        let old = self.deref(&st, r, cm, ty);
        self.sep_depth -= 1;
        let e = self.tm.cmp(T_EQ, now, old);
        let f = self.imp(g, e);
        self.anchor(now, f);
        self.frame_cond(now, g, e, true);
    }

    pub(module) fn mi_forward(self: &mut Self, state: &Vector<u32>, ep0: u32) {
        let (r, nv, m, ty) = (self.mi_next.ptr, self.mi_next.val, self.mi_next.m, self.mi_next.ty);
        self.mi_next.set = false;
        let ghost = replace(&mut self.mi_ghost, false);
        if nv != NONE {
            let ep = state[state.len() - 1];
            let sub = replace(&mut self.mi_sub, Vector::<u64>::new());
            let on = replace(&mut self.mi_sub_on, false);
            let outer = if on {
                replace(&mut self.subst, sub)
            } else {
                Vector::<u64>::new()
            };
            let now = self.load_of(r, ep, m as ModuleId, ty);
            self.fwd_put(now, nv, m as ModuleId, ty);
            let size = self.size_term(m as ModuleId, ty);
            let wtk = self.layout_key(m as ModuleId, ty, 0);
            if on {
                self.subst = outer;
            }
            self.fw_prev.insert(now, ep0);
            self.wr_ep.insert(ep, self.wr_prev.len() as u32);
            self.wr_prev.push(ep0);
            self.wr_ptr.push(r);
            self.wr_size.push(size);
            self.wr_ghost.push(ghost);
            self.wr_ov.push(self.ov);
            self.wr_tk.push(wtk);
            self.wr_loc.push(false);
        }
        let mut seen = !self.st_inv.contains_key(&r) && (!self.mi_type(m as ModuleId, ty) || self.decl_of(
            m as ModuleId,
            ty,
        ).0 != self.m);
        for q in 0..self.mi_dirty.len() / 3 {
            seen = seen || self.mi_dirty[3 * q] == r;
        }
        if !seen {
            self.mi_dirty.push(r);
            self.mi_dirty.push(m);
            self.mi_dirty.push(ty);
        }
    }

    pub(module) const fn to_header(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if self.fx.rpo_of.len() > t.t0 as usize && self.fx.is_header(t.t0) {
            return true;
        }
        if t.kind == ir::TM_SWITCH {
            for j in t.sw_start..t.sw_start + t.sw_len {
                let to = (b.switch_pair(j as usize) & 0xFFFFFFFFu64) as u32;
                if self.fx.rpo_of.len() > to as usize && self.fx.is_header(to) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn mi_ld(self: &mut Self, r: u32, m: ModuleId, ty: TypeId, x: u32) {
        for q in 0..self.mi_lds.len() / 4 {
            if self.mi_lds[4 * q + 3] == x {
                return;
            }
        }
        self.mi_lds.push(r);
        self.mi_lds.push(m);
        self.mi_lds.push(ty);
        self.mi_lds.push(x);
    }

    pub(module) fn mi_alloc_open(self: &mut Self, b: &ir::CoreBody, path: &mut Path, t: &ir::Terminator) {
        let mut args = Vector::<u32>::new();
        for j in 0..t.args_len {
            let oid = b.oper_arg((t.args_start + j) as usize);
            if b.operand(oid).kind == ir::OP_CONST {
                continue;
            }
            args.push(self.operand(b, b.module, &mut path.state, oid, false));
        }
        for q in 0..self.st_list.len() / 2 {
            let r = self.st_list[2 * q];
            let x = self.deref(&path.state, r, b.module, self.st_list[2 * q + 1]);
            let mut hit = false;
            for j in 0..args.len() {
                hit = hit || self.mentions_term(args[j], x, 6);
            }
            let mut open = false;
            for k in 0..self.mi_dirty.len() / 3 {
                open = open || self.mi_dirty[3 * k] == r;
            }
            if hit && !open {
                self.st_open(r, x, &path.state);
                self.mi_dirty.push(r);
                self.mi_dirty.push(b.module);
                self.mi_dirty.push(self.st_list[2 * q + 1]);
            }
        }
        let lds = self.mi_lds.clone();
        for q in 0..lds.len() / 4 {
            let (r, m, ty, x) = (lds[4 * q], lds[4 * q + 1] as ModuleId, lds[4 * q + 2], lds[4 * q + 3]);
            if self.deref(&path.state, r, m, ty) != x {
                continue;
            }
            let mut hit = false;
            for j in 0..args.len() {
                hit = hit || self.mentions_term(args[j], x, 6);
            }
            if hit {
                self.mi_open(r, m, ty, x, &path.state);
                let mut seen = false;
                for k in 0..self.mi_dirty.len() / 3 {
                    seen = seen || self.mi_dirty[3 * k] == r;
                }
                if !seen {
                    self.mi_dirty.push(r);
                    self.mi_dirty.push(m);
                    self.mi_dirty.push(ty);
                }
            }
        }
    }

    fn mentions_term(self: &Self, t: u32, x: u32, depth: u32) bool {
        if t == x {
            return true;
        }
        if depth == 0 {
            return false;
        }
        let mut ops = Vector::<u32>::new();
        self.tm.operands(t, &mut ops);
        for j in 0..ops.len() {
            if self.mentions_term(ops[j], x, depth - 1) {
                return true;
            }
        }
        return false;
    }

    fn open_inv(self: &mut Self, r: u32, old: u32, m: ModuleId, ty: TypeId, state: &Vector<u32>, is_static: bool) {
        for q in 0..self.mi_dirty.len() / 3 {
            if self.mi_dirty[3 * q] == r {
                return;
            }
        }
        let col = self.ov_col;
        let seen = replace(&mut self.ov_seen, Vector::<u32>::new());
        let shs = replace(&mut self.sh_seen, Vector::<u32>::new());
        let v1 = self.ov_new(OV_ADD, self.ov);
        self.ov = v1;
        self.ov_col = v1;
        let f = if is_static {
            self.st_inv_of(r, old, state)
        } else {
            self.inv_of(m, ty, old, state)
        };
        if is_static || f != NONE {
            self.anchor(old, f);
            self.src_mark(f, SRC_RES);
            self.sh_give(f);
        }
        let e = replace(&mut self.ov_seen, seen);
        self.ov_close(v1, &e);
        self.sh_seen = shs;
        self.ov_col = col;
    }

    pub(module) fn mi_open(self: &mut Self, r: u32, m: ModuleId, ty: TypeId, old: u32, state: &Vector<u32>) {
        if self.st_inv.contains_key(&r) {
            self.st_open(r, old, state);
            return;
        }
        if self.decl_of(m, ty).0 != self.m || self.mi_fresh.contains(&r) {
            return;
        }
        self.open_inv(r, old, m, ty, state, false);
    }

    pub(module) fn mi_close_at(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, r: u32) {
        if self.wpc == null || self.mi_dirty.len() == 0 {
            return;
        }
        let mut keep = Vector::<u32>::new();
        let mut other = Vector::<u32>::new();
        for q in 0..self.mi_dirty.len() / 3 {
            let e = self.mi_dirty[3 * q..3 * q + 3];
            if self.mi_dirty[3 * q] == r || self.st_inv.contains_key(&self.mi_dirty[3 * q]) {
                keep.extend_from_slice(e);
            } else {
                other.extend_from_slice(e);
            }
        }
        if other.len() == 0 {
            return;
        }
        self.mi_dirty = other;
        let sp = self.wsp;
        self.mi_close(b, state, unsafe &mut *self.wpc, sp);
        self.mi_dirty = keep;
    }

    pub(module) fn mi_close(self: &mut Self, b: &ir::CoreBody, state: &Vector<u32>, pc: &mut Vector<u32>, sp: tok::Span) {
        let ds = replace(&mut self.mi_dirty, Vector::<u32>::new());
        for q in 0..ds.len() / 3 {
            let (r, m, ty) = (ds[3 * q], ds[3 * q + 1] as ModuleId, ds[3 * q + 2]);
            let v = self.deref(state, r, m, ty);
            let f = if self.st_inv.contains_key(&r) {
                self.st_need(pc, r, v, state, INV_SUB_MI_STATIC << INV_SUB_SHIFT | sp.start as u64 << 8 | q as u64, sp)
            } else {
                self.inv_need(
                    b,
                    state,
                    pc,
                    ty,
                    v,
                    INV_SUB_MI_STRUCT << INV_SUB_SHIFT | sp.start as u64 << 8 | q as u64,
                    sp,
                    "after the writes through a pointer",
                )
            };
            self.ov_take.clear_copy();
            self.ov_take_ex.clear_copy();
            self.ov_take_sh.clear_copy();
            self.ov_name(f, 0);
            let tk0 = self.ov_take.clone();
            self.lent_take(b, state, pc, &tk0, sp);
            self.ov_remove();
            if f != NONE {
                pc.push(f);
            }
        }
    }

    pub(module) fn static_write(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        v: u32,
    ) bool {
        for j in 0..p.proj_len {
            if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF {
                return false;
            }
        }
        let r = self.static_addr(cb, p.base);
        if r == NONE {
            return false;
        }
        if (*self.st_inv.get(&r).unwrap() >> 32) as ModuleId != cb.module {
            self.st_err.push(r);
            return false;
        }
        let ty = cb.local(p.base).ty;
        let old = self.static_val(cb, cm, state, p.base, r);
        self.st_open(r, old, state);
        let nv = if p.proj_len == 0 {
            v
        } else {
            self.update(cb, cm, state, p, 0, old, pick(v == NONE, self.fresh(cm, p.ty), v), false)
        };
        self.mi_next = MiWrite { ptr: r, val: nv, m: cm, ty: ty, set: true };
        return true;
    }

    fn st_open(self: &mut Self, r: u32, old: u32, state: &Vector<u32>) {
        self.open_inv(r, old, 0, TYPE_NONE, state, true);
    }

    pub(module) fn st_report(self: &mut Self, pc: &Vector<u32>, sp: tok::Span) {
        if self.st_err.len() == 0 {
            return;
        }
        self.st_err.clear_copy();
        let f = self.tm.boolean(false);
        self.oblige(
            pc,
            f,
            OB_TYPE_INV << 56 | INV_SUB_STATIC_WRITE << INV_SUB_SHIFT | sp.start as u64,
            sp,
            String::from_str("a static with an invariant is written in its own file"),
            String::from_str("its file proves the invariant after each write, and each read there assumes it"),
        );
    }

    pub(module) fn static_ref(self: &mut Self, cb: &ir::CoreBody, pc: &Vector<u32>, p: &ir::Place, sp: tok::Span) {
        for j in 0..p.proj_len {
            if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF {
                return;
            }
        }
        if self.static_addr(cb, p.base) == NONE && !self.static_tinv(cb, p.base) {
            return;
        }
        let f = self.tm.boolean(false);
        self.oblige(
            pc,
            f,
            OB_TYPE_INV << 56 | INV_SUB_STATIC_REF << INV_SUB_SHIFT | sp.start as u64,
            sp,
            String::from_str("a static with an invariant, or of a type with one, is read and written by name"),
            String::from_str(
                "a write through a reference would skip the invariant's check, and a callee given one assumes it",
            ),
        );
    }

    fn st_need(self: &mut Self, pc: &Vector<u32>, r: u32, v: u32, state: &Vector<u32>, key: u64, sp: tok::Span) u32 {
        if self.ghost_fn || v == NONE {
            return NONE;
        }
        let f = self.st_inv_of(r, v, state);
        if pc.contains(&f) {
            return f;
        }
        let ok0 = !self.over && !(self.refining && !self.refine_all);
        let dm = (*self.st_inv.get(&r).unwrap() >> 32) as ModuleId;
        let a = self.ast_of(dm);
        let name = String::from_str(
            self.text(dm, a.at_const(a.at_const(*self.st_decl.get(&r).unwrap()).as_data.const_def.name).span),
        );
        self.inv_goal = true;
        self.oblige(
            pc,
            f,
            OB_TYPE_INV << 56 | key,
            sp,
            format("cannot prove the invariant of static '{}' here", name.as_str()),
            String::from_str(
                "a static's file proves its invariant after the code changes it (a write, an allocator's call on its blocks), at the next call, drop, return or loop header",
            ),
        );
        self.inv_goal = false;
        return pick(ok0 && !self.over && !self.failed.contains_key(&(OB_TYPE_INV << 56 | key)), f, NONE);
    }

    pub(module) fn try_raw_ptr_write(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        p: &ir::Place,
        di: u32,
        r: u32,
        v: u32,
    ) bool {
        if r == NONE || di + 1 != p.proj_len {
            return false;
        }
        let op = self.tm.at(r).op;
        return op != T_MREF && op != T_REF && self.raw_ptr_ty(cm, self.proj_base_ty(cb, p, di)) && self.ptr_write(
            cb,
            cm,
            state,
            r,
            NONE,
            v,
            p.ty,
        );
    }

    pub(module) fn raw_write_open(
        self: &mut Self,
        cb: &ir::CoreBody,
        state: &mut Vector<u32>,
        addr: u32,
        cm: ModuleId,
        pty: TypeId,
        whole: bool,
    ) u32 {
        self.mi_close_at(cb, state, addr);
        let old = self.deref(state, addr, cm, pty);
        if self.mi_type(cm, pty) {
            self.mi_open(addr, cm, pty, old, state);
            push_uniq(&mut self.mi_wrote, addr);
        }
        if whole {
            self.unfresh(addr);
        }
        return old;
    }
}
