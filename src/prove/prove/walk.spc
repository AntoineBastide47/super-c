// Per-body symbolic CFG walk (`walk_body`, `run_block`), path merging, contract sites,
// loop-cut headers (`header`), and loop invariant/slice-bound inference.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import std::simd;
import ir::facts as fx;
import ir::capture as cap;
import ir::inline as inl;
import ir::tailcall as tcl;
import utils::diag_codes as dc;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::simd as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;
import prove::prove::driver as *;

extend Prover {
    fn is_pure_math_body(self: &Self, b: &ir::CoreBody) bool {
        if b.quants.len() != 0 {
            return false;
        }
        if self.ast_of(b.owner.module).attr_of(b.owner.node, AttrKind::ATTR_OPAQUE) != null {
            return false;
        }
        for j in 0..b.contracts.len() {
            let k = b.contracts[j].kind;
            if k != CT_REQUIRES && k != CT_ENSURES && k != CT_DECREASES && k != CT_GHOST && k != CT_ASSERT && k != CT_CALC && !is_calc_step(
                k,
            ) {
                return false;
            }
        }
        let ast = self.ast_of(b.module);
        for l in 0..b.locals_len() {
            let loc = b.local(l as u32);
            if loc.storage == ir::LS_STATIC_REF {
                return false;
            }
            let y = *ast.type_at(loc.ty);
            if y.kind != TypeKind::TYPE_BUILTIN || y.has_pat() {
                return false;
            }
            let bt = y.builtin();
            if bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 || bt == BuiltinType::BT_C32 || bt == BuiltinType::BT_C64 || bt == BuiltinType::BT_VALIST || bt == BuiltinType::BT_COUNT {
                return false;
            }
        }
        let nb = b.blocks_len();
        for c in 0..nb {
            let bb = b.block(c as u32);
            let tm = bb.term;
            if tm.kind == ir::TM_DROP {
                return false;
            }
            if tm.kind == ir::TM_GOTO || tm.kind == ir::TM_ASSERT {
                if tm.t0 as usize <= c {
                    return false;
                }
            } else if tm.kind == ir::TM_CALL {
                if tm.t0 as usize <= c || tm.intr != ir::CI_NONE || tm.callee.node == NODE_NONE || tm.recv != TYPE_NONE || tm.targs_len != 0 || !self.is_ghost(
                    tm.callee,
                ) {
                    return false;
                }
                for ai in tm.args_start..tm.args_start + tm.args_len {
                    let op = b.operand(b.oper_arg(ai as usize));
                    if op.kind != ir::OP_CONST && b.place(op.data).proj_len != 0 {
                        return false;
                    }
                }
                for di in tm.dests_start..tm.dests_start + tm.dests_len {
                    if b.place(b.dest_arg(di as usize)).proj_len != 0 {
                        return false;
                    }
                }
            } else if tm.kind == ir::TM_SWITCH {
                if tm.t0 as usize <= c {
                    return false;
                }
                for ai in tm.sw_start..tm.sw_start + tm.sw_len {
                    if (b.switch_pair(ai as usize) & 0xFFFFFFFFu64) as usize <= c {
                        return false;
                    }
                }
            }
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind == ir::ST_STORAGE_LIVE || st.kind == ir::ST_STORAGE_DEAD {
                    continue;
                }
                if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    return false;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_USE {
                    if rv.b != 0 {
                        return false;
                    }
                    let op = b.operand(rv.a);
                    if op.kind != ir::OP_CONST && b.place(op.data).proj_len != 0 {
                        return false;
                    }
                } else if rv.kind == ir::RV_UNARY {
                    if rv.b == tt::TokenType::Tilde as u8 {
                        return false;
                    }
                    let op = b.operand(rv.a);
                    if op.kind != ir::OP_CONST && b.place(op.data).proj_len != 0 {
                        return false;
                    }
                } else if rv.kind == ir::RV_BINARY {
                    if rv.c == tt::TokenType::Ampersand as u8 || rv.c == tt::TokenType::Pipe as u8 || rv.c == tt::TokenType::Caret as u8 || rv.c == tt::TokenType::LeftShift as u8 || rv.c == tt::TokenType::RightShift as u8 {
                        return false;
                    }
                    let oa = b.operand(rv.a);
                    let ob = b.operand(rv.b);
                    if oa.kind != ir::OP_CONST && b.place(oa.data).proj_len != 0 || ob.kind != ir::OP_CONST && b.place(
                        ob.data,
                    ).proj_len != 0 {
                        return false;
                    }
                } else if rv.kind == ir::RV_CAST {
                    let op = b.operand(rv.a);
                    if op.kind != ir::OP_CONST && b.place(op.data).proj_len != 0 {
                        return false;
                    }
                } else {
                    return false;
                }
            }
        }
        return true;
    }

    // Main per-function symbolic execution driver for `CoreBody` `b`: runs `scan_tracked` and
    // `launder_check`, seeds entry parameter terms/invariants/`requires` (or refined interface contracts
    // when `refining`), drains the RPO path worklist (`run_block`), and records proved `facts` for codegen.
    pub(module) fn walk_body(self: &mut Self, b: &ir::CoreBody, refining: bool, cap: u32) {
        // Phase 1: reset per-body solver/invariant state, detect pure-body fast path, and check pointer laundering.
        self.m = b.module;
        self.owner = b.owner;
        self.refining = refining;
        let own = !refining || self.refine_all;
        self.ghost_fn = self.is_ghost(b.owner);
        self.ghost_blk = self.ghost_fn;
        self.bin_facts = false;
        self.reveal_scan(b);
        let needs = self.needs_proof(b) || refining || self.ghost_fn || self.soft_check_k != 0;
        let facts = own && !self.ghost_fn && (!refining || self.refine_from_attr && self.refine_all) && self.soft_check_k == 0 && self.const_subst.len() == 0 && self.cf_denied.len() == 0 && self.cf_assumed.len() == 0 && self.eq_assumed.len() == 0 && self.facts_wanted(
            b,
            needs,
        );
        if !needs && !facts {
            return;
        }
        self.facts_on = facts;
        self.facts_only = !needs;
        self.walk_cap = if cap != 0 {
            cap
        } else if needs {
            PROOF_WALK
        } else {
            FACTS_WALK_ONLY
        };
        if self.chk_ok.len() != 0 {
            self.chk_ok.clear();
        }
        if self.chk_dead.len() != 0 {
            self.chk_dead.clear();
        }
        if self.sw_seen.len() != 0 {
            self.sw_seen.clear();
        }
        if self.sw_live.len() != 0 {
            self.sw_live.clear();
        }
        self.after_req_blk = b.entry;
        self.pan_cond = NONE;
        self.refine_pan = NONE;
        self.b = b;
        let pure = own && self.ghost_fn && !refining && !self.facts_on && !self.facts_only && self.soft_check_k == 0 && !self.in_static && self.const_subst.len() == 0 && self.cf_denied.len() == 0 && self.cf_assumed.len() == 0 && self.eq_assumed.len() == 0 && self.is_pure_math_body(
            b,
        );
        if pure && self.pure_clean {
            self.clear_terms_pure();
        } else {
            self.clear_terms();
        }
        self.pure_body = pure;
        self.pure_clean = false;
        self.own_alloc = if pure {
            0
        } else {
            self.alloc_conf_key(b.owner)
        };
        for l in 0..b.locals_len() {
            let (w, _sg) = self.ty_of(b.module, b.local(l as u32).ty);
            self.exact_body = self.exact_body || exact_w(w);
        }
        self.sv.steps = 0;
        self.fact_steps = 0;
        self.steps = 0;
        self.walk_steps = 0;
        self.set_budget(b.module);
        if self.facts_only && self.budget > FACTS_BUDGET {
            self.budget = FACTS_BUDGET;
            self.sv.limit = FACTS_BUDGET;
        }
        self.over = false;
        self.over_at.clear();
        if self.failed.len() != 0 {
            self.failed.clear();
        }
        self.begin_sites(b, !own);
        if !pure && self.ghost_fn && self.ast_of(b.owner.module).attr_of(b.owner.node, AttrKind::ATTR_OPAQUE) != null && self.body_owns(
            b.owner,
            0,
        ) {
            let a = self.ast_of(b.owner.module);
            let sp = a.at_const(a.ext_name(b.owner.node)).span;
            self.report(
                OB_GHOST << 56 | 6 << 53 | sp.start as u64,
                dc::CANNOT_PROVE_CONTRACT,
                sp,
                format("an '@opaque' spec function cannot name blocks ('owns', 'shares')"),
                String::from_str(
                    "its callers count the blocks a clause names from its terms, and an opaque call shows none",
                ),
            );
        }
        self.omi_on = false;
        self.omi_lend = false;
        if !pure && !self.facts_only {
            if own {
                self.omi_set();
            }
            if own && self.ghost_fn {
                self.omi_on = self.omi_has(b.owner.module as u64 << 32 | b.owner.node as u64);
            }
            if own && !self.ghost_fn && self.omi_nonempty() {
                for l in b.returns..b.returns + b.args {
                    self.omi_lend = self.omi_lend || self.omi_ty(b.module, b.local(l).ty);
                }
            }
        }
        let mut clauses = false;
        for j in 0..b.contracts.len() {
            let k = b.contracts[j].kind;
            clauses = clauses || k != CT_PATTERN && k != CT_GHOST && k != CT_STATIC;
        }
        let ref_clauses = refining && self.refine_from_attr && self.refine_all;
        self.ovf = pick(clauses || ref_clauses || self.ghost_fn || self.soft_check_k != 0, OVF_PROVE, OVF_KEEP);
        self.no_panic = (clauses || ref_clauses || self.soft_check_k != 0) && !self.ghost_fn;
        self.fn_dec = self.has_fn_dec(b) || self.ghost_fn;
        if own && !pure && !self.facts_only {
            self.loops_end(b);
        }
        self.work_reset();
        self.slot_ty.clear();
        self.slot_of.clear_copy();
        // Phase 2: allocate entry local/parameter symbolic values, field-invariant slots, and initial memory epoch.
        fill(&mut self.slot_of, b.locals_len());
        if pure {
            self.fld_slots.clear_copy();
            self.inv_locs.clear_copy();
            self.inv_end = NONE;
            self.drv.clear_copy();
            self.drv.resize_default(b.locals_len());
            self.own_exp.clear_copy();
            self.own_exp.resize_default(b.locals_len());
            if self.ctr_tmp.len() != 0 {
                self.ctr_tmp.clear();
            }
        } else {
            for l in b.returns..b.returns + b.args {
                let py = *self.ast_of(b.module).type_at(b.local(l).ty);
                if py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    self.slot_of.set(l as usize, b.locals_len() as u32 + self.slot_ty.len() as u32);
                    self.slot_ty.push(py.as_data.elem);
                    self.tracked.push(true);
                    self.is_mem.push(true);
                    self.mem_list.push(self.slot_of[l as usize]);
                }
            }
            self.field_slots(b);
            self.inv_scan(b);
            self.drv_scan(b);
            self.launder_check(b);
            self.own_scan(b);
            self.ctr_scan(b);
        }
        let mut st = self.take_u32();
        fill(&mut st, b.locals_len() + self.slot_ty.len() + 1);
        let ne = st.len() - 1;
        st.set(ne, self.tm.var(W_OTHER, false));
        if self.vname.len() != 0 {
            self.vname.clear();
        }
        self.sref.clear_copy();
        for l in b.returns..b.returns + b.args {
            if !pure {
                let sl = self.slot_of[l as usize];
                if sl != NONE {
                    self.forget(b, b.module, &mut st, sl);
                    st.set(l as usize, self.tm.make0(T_MREF, sl, 0, W_OTHER, false));
                    continue;
                }
            }
            self.forget(b, b.module, &mut st, l);
            self.vname.insert(st[l as usize], l);
            if !pure {
                let py = *self.ast_of(b.module).type_at(b.local(l).ty);
                if py.kind == TypeKind::TYPE_REFERENCE && py.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                    self.sref.push(st[l as usize]);
                }
            }
        }
        if !pure {
            let mut q: usize = 0;
            while q < self.fld_slots.len() {
                let (h, k, sl) = (self.fld_slots[q], self.fld_slots[q + 1], self.fld_slots[q + 2]);
                self.forget(b, b.module, &mut st, sl);
                let r = self.tm.make0(T_MREF, sl, 0, W_OTHER, false);
                st.set(h as usize, self.tm.upd(st[h as usize], k, r));
                q += 3;
            }
        }
        self.p_entry.clear_copy();
        if self.hdr_none.len() != 0 {
            self.hdr_none.clear();
        }
        if !pure {
            for l in b.returns..b.returns + b.args {
                if !b.local(l).is_mutable && self.inv_locs.contains(&l) {
                    self.p_entry.push(l as u64 << 32 | st[l as usize] as u64);
                }
            }
        }
        self.soft_model = NONE;
        self.soft_model_w = 0;
        self.soft_model_fd = 0;
        self.soft_splits.clear_copy();
        if self.soft_check_k != 0 && b.returns == 1 && b.args <= 3 {
            let rty = b.local(0).ty;
            let (rw, rfd) = self.soft_fmt(b.module, rty);
            let mut xs = Vector::<u32>::with_capacity(b.args as usize);
            let mut fw: [u16; 3] = [0, 0, 0];
            let mut fds: [u64; 3] = [0, 0, 0];
            let mut ok = true;
            for j in 0..b.args {
                let l = b.returns + j;
                let mut oty = b.local(l).ty;
                let oy = *self.ast_of(b.module).type_at(oty);
                let x = if oy.kind == TypeKind::TYPE_REFERENCE {
                    oty = oy.as_data.elem;
                    self.deref(&st, st[l as usize], b.module, oty)
                } else {
                    st[l as usize]
                };
                let (w0, f0) = self.soft_fmt(b.module, oty);
                fw[j as usize] = w0;
                fds[j as usize] = f0;
                if !self.tm.is_int(x) && !self.tm.is_bool(x) {
                    ok = false;
                }
                xs.push(x);
            }
            if ok {
                for j in 0..xs.len() {
                    if fw[j] != 0 {
                        let m = (fds[j] & 0xFFFF) as usize;
                        let e = fw[j] as usize - 1 - m;
                        for bi in 0..e {
                            self.soft_splits.push(xs[j] as u64 << 16 | (m + e - 1 - bi) as u64);
                        }
                    }
                }
                for j in 0..xs.len() {
                    if fw[j] != 0 && fw[j] <= 16 {
                        self.soft_splits.push(xs[j] as u64 << 16 | (fw[j] as usize - 1) as u64);
                    }
                }
                for j in 0..xs.len() {
                    if fw[j] != 0 && fw[j] <= 16 {
                        let m = (fds[j] & 0xFFFF) as usize;
                        for bi in 0..m {
                            self.soft_splits.push(xs[j] as u64 << 16 | bi as u64);
                        }
                    }
                }
                self.soft_model = self.soft_model_of(self.soft_check_k, &xs, &fw, &fds, rw, rfd, b.module, rty);
                if rw != 0 {
                    self.soft_model_w = rw;
                    self.soft_model_fd = rfd;
                } else {
                    let hw = self.float_w(b.module, rty);
                    if hw != 0 {
                        self.soft_model_w = hw;
                        self.soft_model_fd = host_fd(hw);
                    }
                }
            }
            if self.soft_model == NONE {
                let sp = self.ast_of(b.module).at_const(b.owner.node).span;
                self.report(
                    OB_ENSURES << 56 | 7 << 53 | self.soft_inst_tag << 40 | sp.start as u64,
                    dc::CANNOT_PROVE_CONTRACT,
                    sp,
                    format("internal error: could not build IEEE model for soft-float equivalence check"),
                    String::new(),
                );
            }
        }
        // Phase 3: assume entry type/reference invariants and refinement contracts, then launch worklist at block 0.
        let mut pc0 = self.take_u32();
        if !pure {
            self.inv_enter(b, &st, &mut pc0);
            for l in 0..b.locals_len() {
                let mut lty = b.local(l as u32).ty;
                let (mut lm, mut lt, mut lsf) = self.resolve_at(b.module, lty, 0);
                let ly = *self.ast_of(lm).type_at(lt);
                if ly.kind == TypeKind::TYPE_REFERENCE {
                    lty = ly.as_data.elem;
                    let (m2, t2, s2) = self.resolve_at(lm, lty, lsf);
                    lm = m2;
                    lt = t2;
                    lsf = s2;
                }
                let sy = *self.ast_of(lm).type_at(lt);
                if (sy.kind == TypeKind::TYPE_SIMD || sy.kind == TypeKind::TYPE_MASK) && sy.arr_sym() {
                    let nt = self.const_type_term_from(lm, sy.as_data.arr.len as TypeId, lsf);
                    if nt != NONE {
                        let nw = self.tm.at(nt).w;
                        let nsg = self.tm.at(nt).sg;
                        push_uniq(&mut pc0, self.tm.cmp(T_LE, self.tm.int(wide(2), nw, nsg), nt));
                        push_uniq(&mut pc0, self.tm.cmp(T_LE, nt, self.tm.int(wide(64), nw, nsg)));
                    }
                }
            }
        } else {
            self.ent_ref.clear_copy();
        }
        self.refine_args.clear_copy();
        self.refine_ep = NONE;
        if refining && self.refine_spec.node != NODE_NONE {
            for k in 0..b.args {
                self.refine_args.push(st[(b.returns + k) as usize]);
            }
            self.refine_ep = st[st.len() - 1];
        }
        if refining && self.refine != null {
            let ib = self.refine_ref();
            let frame = self.shell_frame(ib, b, &st, NONE);
            let none = tok::Span { start: 0, end: 0 };
            self.mem = &st;
            let outer = replace(&mut self.subst, self.refine_subst.clone());
            self.refine_olds.clear_copy();
            for j in 0..ib.contracts.len() {
                let s = ib.contracts[j];
                if (s.kind == CT_OLD || s.kind == CT_OLD_RUN) && s.value != ir::IR_NONE {
                    let (_f, v) = self.chain(ib, ib.module, s, &frame, &pc0, true, none);
                    let o = ib.place(ib.operand(s.value).data).base;
                    if v != NONE {
                        self.refine_olds.push(o as u64 << 32 | v as u64);
                    }
                }
            }
            for j in 0..ib.contracts.len() {
                if ib.contracts[j].kind == CT_REQUIRES {
                    let (f, _v) = self.chain(ib, ib.module, ib.contracts[j], &frame, &pc0, true, none);
                    pc0.push(f);
                } else if ib.contracts[j].kind == CT_PANICS {
                    let (f, _v) = self.chain(ib, ib.module, ib.contracts[j], &frame, &pc0, true, none);
                    self.refine_pan = if self.refine_pan == NONE {
                        f
                    } else {
                        self.tm.or(self.refine_pan, f)
                    };
                }
            }
            if self.refine_from_attr && self.refine_all && self.refine_pan != NONE {
                self.pan_cond = self.refine_pan;
            }
            self.subst = outer;
            self.mem = null;
        }
        let first = Path { state: st, pc: pc0, blk: b.entry, from: NONE, m0: NONE };
        self.push_path(first);
        self.walk_paths(b, own);
        if self.pure_body && self.sv.steps == 0 && !self.has_inv_term && !self.has_seq_term && self.qclo.len() == 0 && self.ov_kind.len() == 1 && self.tm.ts.len() <= 512 {
            self.pure_clean = true;
        }
        self.pure_body = false;
    }

    fn walk_paths(self: &mut Self, b: &ir::CoreBody, own: bool) {
        for _k in 0..self.budget {
            if self.over {
                return;
            }
            if self.work_n == 0 {
                if self.facts_on && own && self.failed.len() == 0 {
                    let mut rs = self.take_u32();
                    for (r, _v) in self.chk_ok.iter() {
                        rs.push(*r);
                    }
                    for blk in self.sw_seen.iter() {
                        let bk = *blk;
                        let tm = b.block(bk).term;
                        if tm.kind != ir::TM_SWITCH || bk >= 0xFFFFF || tm.sw_len > 64 {
                            continue;
                        }
                        let mut nlive: u32 = 0;
                        for j in 0..tm.sw_len {
                            if self.sw_live.contains(&(bk << 8 | j)) {
                                nlive += 1;
                            }
                        }
                        if self.sw_live.contains(&(bk << 8 | ir::FACT_DFLT_ARM)) {
                            nlive += 1;
                        }
                        if nlive == 0 {
                            continue;
                        }
                        for j in 0..tm.sw_len {
                            if !self.sw_live.contains(&(bk << 8 | j)) {
                                rs.push(ir::FACT_SW_DEAD | bk << 8 | j);
                            }
                        }
                        if !self.sw_live.contains(&(bk << 8 | ir::FACT_DFLT_ARM)) {
                            rs.push(ir::FACT_SW_DEAD | bk << 8 | ir::FACT_DFLT_ARM);
                        }
                    }
                    if self.no_panic && !self.has_clause(b.owner, CT_PANICS) && self.ast_of(b.owner.module).attr_of(
                        b.owner.node,
                        AttrKind::ATTR_TRUSTED,
                    ) == null && self.body_ends_total(b) {
                        rs.push(ir::FACT_BODY_FLAGS | ir::BF_TOTAL as u32);
                    }
                    rs.sort();
                    for j in 0..rs.len() {
                        self.facts.push(self.me as u64 << 32 | rs[j] as u64);
                    }
                    self.put_u32(rs);
                }
                return;
            }
            if !self.spend_walk() {
                if self.over_at.len() == 0 {
                    self.over_at = String::from_str("the walk of the body's paths");
                }
                self.budget_spent();
                return;
            }
            let path = self.pop_path();
            self.run_block(b, path);
        }
        if self.over_at.len() == 0 {
            self.over_at = String::from_str("the walk of the body's paths");
        }
        self.budget_spent();
    }

    pub(module) fn begin_sites(self: &mut Self, b: &ir::CoreBody, refining: bool) {
        let nb = b.blocks_len();
        if self.pure_body {
            self.fx.rpo.clear_copy();
            self.fx.rpo_of.clear_copy();
            let nl = b.locals_len();
            self.pref_tg.clear_copy();
            self.pref_tgty.clear();
            self.pref_m.clear();
            self.pref_at.clear_copy();
            self.pref_n.clear_copy();
            self.pref_key.clear_copy();
            self.pref_ty.clear();
            self.pref_km.clear();
            self.pref_by.clear();
            self.tracked.clear_copy();
            self.tracked.assign_fill(nl, true);
            self.is_mem.clear_copy();
            self.is_mem.assign_fill(nl, false);
            self.mem_list.clear_copy();
            self.has_st_inv = false;
            fill(&mut self.site_of_chain, nb);
            fill(&mut self.site_of_pred, nb);
            fill(&mut self.chunk_of, nb);
        } else {
            let mut forward_dag = true;
            for c in 0..nb {
                let tm = b.block(c as u32).term;
                if tm.kind == ir::TM_GOTO || tm.kind == ir::TM_ASSERT || tm.kind == ir::TM_CALL || tm.kind == ir::TM_DROP {
                    if tm.t0 as usize <= c {
                        forward_dag = false;
                        break;
                    }
                } else if tm.kind == ir::TM_SWITCH {
                    if tm.t0 as usize <= c {
                        forward_dag = false;
                        break;
                    }
                    for ai in tm.sw_start..tm.sw_start + tm.sw_len {
                        if (b.switch_pair(ai as usize) & 0xFFFFFFFFu64) as usize <= c {
                            forward_dag = false;
                            break;
                        }
                    }
                    if !forward_dag {
                        break;
                    }
                }
            }
            if forward_dag {
                self.fx.rpo.clear_copy();
                self.fx.rpo_of.clear_copy();
            } else {
                self.fx.begin(b, self.pkg());
            }
            self.scan_tracked(b);
            fill(&mut self.site_of_chain, nb);
            fill(&mut self.site_of_pred, nb);
            fill(&mut self.chunk_of, nb);
            for c in 0..nb {
                let bb = b.block(c as u32);
                if bb.term.kind != ir::TM_GOTO || bb.stmt_len == 0 {
                    continue;
                }
                let s = b.stmt(bb.stmt_start + bb.stmt_len - 1);
                if s.kind == ir::ST_ASSIGN && b.rvalue(s.rvalue).kind == ir::RV_INTRINSIC && b.rvalue(s.rvalue).c == ir::IN_CHUNK && b.block(
                    bb.term.t0,
                ).term.kind == ir::TM_SWITCH {
                    self.chunk_of.set(bb.term.t0 as usize, c as u32);
                }
            }
        }
        self.gblk.clear_copy();
        self.gblk.resize_default(nb);
        let nwords = (nb + 63) / 64;
        self.gbits_buf.clear_copy();
        self.gbits_buf.resize_default(nwords);
        let mut has_static = false;
        for j in 0..b.contracts.len() {
            let s = b.contracts[j];
            self.site_of_chain.set(s.chain as usize, j as u32);
            self.site_of_pred.set(s.pred as usize, j as u32);
            if s.kind == CT_STATIC {
                has_static = true;
            }
            if ir::is_ghost_site(s.kind) {
                ir::site_mark(b, s, &mut self.gbits_buf);
            }
            let sp = self.site_extent(b, s);
            if !refining && !self.pure_chain(b, s, sp) {
                self.report(
                    0xFE00000000000000u64 | j as u64,
                    dc::CONTRACT_NOT_PURE,
                    sp,
                    format(
                        "{} must only compute its condition",
                        pick(ir::is_ghost_site(s.kind), "ghost code", "a contract"),
                    ),
                    String::from_str(
                        "it calls a function that is not a 'const fn', a spec function or a lemma, drops a value or writes a variable",
                    ),
                );
            }
        }
        self.sblk.clear_copy();
        if has_static {
            self.sbits_buf.clear_copy();
            self.sbits_buf.resize_default(nwords);
            for j in 0..b.contracts.len() {
                if b.contracts[j].kind == CT_STATIC {
                    ir::site_mark(b, b.contracts[j], &mut self.sbits_buf);
                }
            }
            for x in 0..nb {
                self.gblk.set(x, ir::in_blocks(&self.gbits_buf, x as u32));
                self.sblk.push(ir::in_blocks(&self.sbits_buf, x as u32));
            }
        } else {
            self.sblk.resize_default(nb);
            for x in 0..nb {
                self.gblk.set(x, ir::in_blocks(&self.gbits_buf, x as u32));
            }
        }
        let mut ar = b.entry;
        for _ in 0..b.contracts.len() + 1 {
            if ar as usize >= nb {
                break;
            }
            let si = self.site_of_pred[ar as usize];
            if si != NONE && b.contracts[si as usize].kind == CT_REQUIRES {
                ar = b.contracts[si as usize].cont;
            } else {
                break;
            }
        }
        self.after_req_blk = ar;
    }

    fn push_path(self: &mut Self, path: Path) {
        if !self.merging {
            if self.work.len() >= PATHS_MAX {
                if self.over_at.len() == 0 {
                    self.over_at = String::from_str("more paths than the walk keeps");
                }
                self.budget_spent();
                return;
            }
            self.work.push(path);
            self.work_n += 1;
            return;
        }
        let blk = path.blk;
        let mut at = NONE;
        if let Some(s) = self.work_at.get(&blk) {
            at = *s;
        }
        if at != NONE {
            let mut a = replace(self.work.index_mut(at as usize), Path::empty());
            let ok = self.merge_paths(&mut a, &path);
            self.work.set(at as usize, a);
            if ok {
                self.put_path(path);
                return;
            }
        }
        if self.work_n as usize >= PATHS_MAX {
            if self.over_at.len() == 0 {
                self.over_at = String::from_str("more paths than the walk keeps");
            }
            self.put_path(path);
            self.budget_spent();
            return;
        }
        let slot = switch self.work_free.pop() {
            Some(x) => x,
            None => {
                self.work.push(Path::empty());
                (self.work.len() - 1) as u32
            },
        };
        self.work.set(slot as usize, path);
        let rpo = if blk as usize < self.fx.rpo_of.len() {
            self.fx.rpo_of[blk as usize]
        } else {
            blk
        };
        let key = (u32::MAX - rpo) as u64 << 32 | (self.work_seq & 0xFFFFF) as u64 << 12 | slot as u64;
        self.work_q.push(key);
        self.work_seq = self.work_seq.wrapping_add(1);
        self.work_n += 1;
        self.work_at.insert(blk, slot);
    }

    fn work_reset(self: &mut Self) {
        while let Some(p) = self.work.pop() {
            if p.state.capacity() != 0 || p.pc.capacity() != 0 {
                self.put_path(p);
            }
        }
        self.work_q.clear();
        self.work_free.clear_copy();
        self.work_at.clear();
        self.work_n = 0;
        self.work_seq = 0;
    }

    fn pop_path(self: &mut Self) Path {
        if !self.merging {
            self.work_n -= 1;
            return self.work.pop().unwrap();
        }
        let key = self.work_q.pop().unwrap();
        let slot = (key & 0xFFFu64) as u32;
        let path = replace(self.work.index_mut(slot as usize), Path::empty());
        self.work_free.push(slot);
        self.work_n -= 1;
        if let Some(s) = self.work_at.get(&path.blk) {
            if *s == slot {
                let _ = self.work_at.remove(&path.blk);
            }
        }
        return path;
    }

    // Merge compatible paths at a join block: differing locals become fresh unknowns guarded by
    // a path disjunction, and escape/view sets are unioned so memory events remain sound.
    fn merge_paths(self: &mut Self, a: &mut Path, b: &Path) bool {
        if a.m0 != b.m0 || a.state.len() != b.state.len() || a.lm.as_slice() != b.lm.as_slice() {
            return false;
        }
        if !self.facts_only && (a.ov != b.ov || a.pend.as_slice() != b.pend.as_slice() || a.mi.as_slice() != b.mi.as_slice() || a.fresh.as_slice() != b.fresh.as_slice() || a.ens.as_slice() != b.ens.as_slice()) {
            return false;
        }
        if self.facts_only {
            if a.ov != b.ov {
                a.ov = self.ov_new(OV_BASE, NONE);
            }
            if a.pend.as_slice() != b.pend.as_slice() {
                a.pend.clear_copy();
            }
            a.mi.clear_copy();
            a.fresh.clear_copy();
            a.ens.clear_copy();
        }
        let mut diff = self.take_u32();
        let slen = a.state.len();
        let none4 = Simd::<u32, 4>::splat(NONE);
        // Phase 1: SIMD-scan local states `a.state` vs `b.state` to collect differing live locals (`diff`).
        let mut i: usize = 0;
        if slen >= 4 {
            let as_ = a.state.as_mut_slice();
            let bs = b.state.as_slice();
            while i + 4 <= slen {
                let va = simd::load::<u32, 4>(as_, i);
                let vb = simd::load::<u32, 4>(bs, i);
                let skip = va.equal(vb) | va.equal(none4) | vb.equal(none4);
                let mut dm = (!skip).to_bits() & 0xFu64;
                while dm != 0 {
                    let lane = dm.trailing_zeros();
                    dm &= dm - 1;
                    let idx = i + lane;
                    let (tx, ty) = (self.tm.at(as_[idx]), self.tm.at(bs[idx]));
                    if ty.w != tx.w || ty.sg != tx.sg {
                        if self.facts_only {
                            as_[idx] = NONE;
                            continue;
                        }
                        self.put_u32(diff);
                        return false;
                    }
                    diff.push(idx as u32);
                }
                i += 4;
            }
        }
        while i < slen {
            let (x, y) = (a.state[i], b.state[i]);
            if x != y && x != NONE && y != NONE {
                let (tx, ty) = (self.tm.at(x), self.tm.at(y));
                if ty.w != tx.w || ty.sg != tx.sg {
                    if self.facts_only {
                        a.state.set(i, NONE);
                        i += 1;
                        continue;
                    }
                    self.put_u32(diff);
                    return false;
                }
                diff.push(i as u32);
            }
            i += 1;
        }
        let mut si: usize = 0;
        if slen >= 4 {
            let as_ = a.state.as_mut_slice();
            let bs = b.state.as_slice();
            while si + 4 <= slen {
                let va = simd::load::<u32, 4>(as_, si);
                let vb = simd::load::<u32, 4>(bs, si);
                let res = simd::choose(vb.equal(none4), none4, va);
                simd::store::<u32, 4>(as_, si, res);
                si += 4;
            }
        }
        while si < slen {
            if b.state[si] == NONE {
                a.state.set(si, NONE);
            }
            si += 1;
        }
        // Phase 2: union escape/alias/view sets (`esc`, `aesc`, `copen`, `links`, `views`) conservatively.
        for j in 0..b.esc.len() {
            if !simd_contains_u32(&a.esc, b.esc[j]) {
                a.esc.push(b.esc[j]);
            }
        }
        for j in 0..b.aesc.len() {
            if !simd_contains_u32(&a.aesc, b.aesc[j]) {
                a.aesc.push(b.aesc[j]);
            }
        }
        for j in 0..b.copen.len() {
            if !simd_contains_u64(&a.copen, b.copen[j]) {
                a.copen.push(b.copen[j]);
            }
        }
        for j in 0..b.links.len() {
            if !simd_contains_u64(&a.links, b.links[j]) {
                a.links.push(b.links[j]);
            }
        }
        for j in 0..b.views.len() {
            if !simd_contains_u64(&a.views, b.views[j]) {
                a.views.push(b.views[j]);
            }
        }
        // Phase 3: factor shared `pc` prefix `k` + intersection, then introduce fresh join locals guarded by `(ca && x==va) || (cb && x==vb)`.
        let min_pc = a.pc.len().min(b.pc.len());
        let k = simd_prefix_eq_u32(&a.pc, &b.pc, min_pc);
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
        for j in k..b.pc.len() {
            let fi = b.pc[j] as usize;
            ps.na_lits_stamp.set(fi, mnow);
            ps.na_lits_val.set(fi, 1);
        }
        let mut kept = self.take_u32();
        let mut ca = self.tm.boolean(true);
        for j in k..a.pc.len() {
            let f = a.pc[j];
            let fi = f as usize;
            if ps.na_lits_stamp[fi] != mnow {
                ca = self.tm.and(ca, f);
            } else if ps.na_lits_val[fi] != 2 {
                ps.na_lits_val.set(fi, 2);
                kept.push(f);
            }
        }
        let mut cb = self.tm.boolean(true);
        let bplen = b.pc.len();
        let bpp = b.pc.as_slice();
        let stp = ps.na_lits_stamp.as_slice();
        let vlp = ps.na_lits_val.as_slice();
        for j in k..bplen {
            let f = bpp[j];
            let fi = f as usize;
            if stp[fi] != mnow || vlp[fi] != 2 {
                cb = self.tm.and(cb, f);
            }
        }
        let drop_or = self.facts_only && (k + kept.len() > 48 || diff.len() > 6);
        for q in 0..diff.len() {
            let i = diff[q] as usize;
            let t = self.tm.at(a.state[i]);
            let x = self.tm.var(t.w, t.sg);
            if !drop_or {
                let ea = self.tm.cmp(T_EQ, x, a.state[i]);
                let eb = self.tm.cmp(T_EQ, x, b.state[i]);
                ca = self.tm.and(ca, ea);
                cb = self.tm.and(cb, eb);
            }
            a.state.set(i, x);
        }
        self.put_u32(diff);
        a.pc.truncate_copy(k);
        a.pc.extend_copy(&kept);
        self.put_u32(kept);
        if !drop_or {
            let f = self.tm.or(ca, cb);
            if !self.tm.is_true(f) {
                a.pc.push(f);
            }
        }
        return true;
    }

    pub(module) fn enter(self: &mut Self, b: &ir::CoreBody, mut path: Path, from: u32, to: u32) {
        let qi = Prover::quant_at(b, to);
        if qi != NONE {
            let qs = b.quants[qi as usize];
            let q = self.quantifier(b, b.module, qi, &mut path.state, &path.pc, false);
            self.write_place(b, b.module, &mut path.state, qs.result, q, false);
            self.enter(b, path, to, qs.exit);
            return;
        }
        let s = self.site_of_chain[to as usize];
        if s != NONE && b.contracts[s as usize].pred == from && !ir::is_ghost_site(b.contracts[s as usize].kind) && b.contracts[s as usize].kind != CT_OLD_RUN {
            self.own_site(b, path, s);
            return;
        }
        let ck = self.chunk_of[to as usize];
        if ck != NONE && from != ck {
            self.enter(b, path, from, b.block(to).term.t0);
            return;
        }
        if ck == NONE && self.soft_check_k == 0 && self.fx.rpo_of.len() > to as usize && self.fx.is_header(to) {
            self.header(b, path, from, to);
            return;
        }
        path.blk = to;
        path.from = from;
        self.push_path(path);
    }

    // Dispatches a single contract site `si` (`CT_REQUIRES`, `CT_ENSURES`, `CT_DECREASES`, `CT_ASSERT`,
    // `CT_ASSUME`, `CT_GHOST`) on `path`: evaluates the clause via `chain` (or `PureLemma` template replay),
    // assumes preconditions/assumptions into `path.pc`, or proves obligations via `self.holds`.
    fn own_site(self: &mut Self, b: &ir::CoreBody, mut path: Path, si: u32) {
        // Phase 1: evaluate contract clause (checking `PureLemma` / `ens_memo` fast paths for `CT_ENSURES`).
        let s = b.contracts[si as usize];
        let sp = self.site_span(b.module, s);
        let none = tok::Span { start: 0, end: 0 };
        self.ov = path.ov;
        let mut es = Vector::<u32>::new();
        if s.kind == CT_ENSURES {
            for j in 0..self.p_entry.len() {
                let l = (self.p_entry[j] >> 32) as usize;
                if path.state[l] == NONE {
                    if es.is_empty() {
                        es = path.state.clone();
                    }
                    es.set(l, (self.p_entry[j] & 0xFFFFFFFFu64) as u32);
                }
            }
        }
        let est = pick(es.is_empty(), &path.state, &es);
        let mut can_memo_ens = s.kind == CT_ENSURES && b.returns == 0 && b.args <= 8 && self.slot_ty.len() == 0 && self.ov == 0 && path.views.len() == 0 && path.links.len() == 0 && path.esc.len() == 0 && !self.def_walk && self.qclo.len() == 0 && self.held_all.len() == 0 && self.seqwit.len() == 0 && self.rd_conds.len() == 0;
        if can_memo_ens {
            let mut blk = s.chain;
            let mut straight = false;
            for _step in 0..32 {
                if blk == s.check {
                    straight = true;
                    break;
                }
                let tm = b.block(blk).term;
                if tm.kind == ir::TM_GOTO || tm.kind == ir::TM_CALL {
                    blk = tm.t0;
                } else {
                    break;
                }
            }
            can_memo_ens = straight;
        }
        let mut f = NONE;
        let mut v = NONE;
        let mut memo_hit = false;
        if s.kind == CT_DECREASES && !self.refining && s.chain == s.check && b.block(s.check).stmt_len == 0 && s.value != ir::IR_NONE {
            let op = b.operand(s.value);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let pl = b.place(op.data);
                if pl.proj_len == 0 && pl.base as usize < path.state.len() && path.state[pl.base as usize] != NONE {
                    v = path.state[pl.base as usize];
                    memo_hit = true;
                }
            }
        }
        if !memo_hit && can_memo_ens && !self.refining && self.subst.len() == 0 && self.is_lemma(b.owner) {
            let ock = b.owner.module as u64 << 32 | b.owner.node as u64;
            if let Some(piv) = self.pure_lemmas.get(&ock) {
                if let Some(sp) = self.pure_lemma_rd.get(&ock) {
                    self.replay_tmpl_reads(*sp);
                }
                let pi = *piv;
                if pi != NONE {
                    let pl = self.pure_lemma_list[pi as usize];
                    if !pl.is_spec && pl.ens_n == 1 && pl.arity as u32 == b.args {
                        let mut all_ok = true;
                        let mut xs: [u32; 8] = [0; 8];
                        for aj in 0..b.args as usize {
                            if est[aj] == NONE {
                                all_ok = false;
                                break;
                            }
                            xs[aj] = est[aj];
                        }
                        if all_ok {
                            let fe = self.tmpl_eval_slice(
                                self.pure_lemma_ens[pl.ens_st as usize],
                                xs[0..b.args as usize],
                                true,
                                est[est.len() - 1],
                                0,
                            );
                            if fe != NONE {
                                f = fe;
                                memo_hit = true;
                            }
                        }
                    }
                }
            }
        }
        if !memo_hit && can_memo_ens && self.ens_memo_si.len() != 0 {
            let mem_cur = est[est.len() - 1];
            let nargs = b.args as usize;
            for mi in 0..self.ens_memo_si.len() {
                if self.ens_memo_si[mi] == si && self.ens_memo_mem[mi] == mem_cur {
                    let st0 = self.ens_memo_st[mi] as usize;
                    let mut eq_a = true;
                    for aj in 0..nargs {
                        if self.ens_memo_args[st0 + aj] != est[aj] {
                            eq_a = false;
                            break;
                        }
                    }
                    if eq_a {
                        f = self.ens_memo_f[mi];
                        memo_hit = true;
                        break;
                    }
                }
            }
        }
        if !memo_hit {
            let ob0 = self.ob_count;
            let (f1, v1) = self.chain(b, b.module, s, est, &path.pc, false, none);
            f = f1;
            v = v1;
            if can_memo_ens && self.ob_count == ob0 && self.qclo.len() == 0 && self.held_all.len() == 0 && self.seqwit.len() == 0 && self.rd_conds.len() == 0 && self.ens_memo_si.len() < 32 {
                let st0 = self.ens_memo_args.len() as u32;
                for aj in 0..b.args as usize {
                    self.ens_memo_args.push(est[aj]);
                }
                self.ens_memo_si.push(si);
                self.ens_memo_f.push(f);
                self.ens_memo_mem.push(est[est.len() - 1]);
                self.ens_memo_st.push(st0);
            }
        }
        // Phase 2: assume `CT_REQUIRES`/`CT_ASSUME` or prove `CT_ENSURES`/`CT_ASSERT`/`CT_DECREASES` and continue to `s.next`.
        if s.kind == CT_REQUIRES && !self.refining {
            self.src_mark(f, SRC_REQ | si);
        }
        if s.kind == CT_REQUIRES {
            if self.refining {
                let who = pick(self.refine_from_attr, "the refined function's", "the interface's");
                let note = pick(
                    self.refine_from_attr,
                    "a call to this function may rely on the refined function's 'requires'",
                    "a call through the interface proves only the interface's 'requires'",
                );
                self.oblige(
                    &path.pc,
                    f,
                    OB_REFINE << 56 | si as u64,
                    sp,
                    format("cannot prove this 'requires' from {} 'requires'", who),
                    String::from_str(note),
                );
            }
            path.pc.push(f);
        } else if s.kind == CT_DECREASES {
            if !self.loop_site(b, si) {
                path.m0 = v;
            }
        } else if s.kind == CT_PANICS {
            if self.refining {
                let nf = self.tm.not(f);
                let ip = pick(self.refine_pan == NONE, self.tm.boolean(false), self.refine_pan);
                let g = self.tm.or(nf, ip);
                let who = pick(self.refine_from_attr, "the refined function's", "the interface's");
                let note = pick(
                    self.refine_from_attr,
                    "a call to this function may rely on the refined function's 'panics if' being false",
                    "a call through the interface proves only that the interface's 'panics if' is false",
                );
                self.oblige(
                    &path.pc,
                    g,
                    OB_REFINE << 56 | si as u64,
                    sp,
                    format("cannot prove this 'panics if' from {} 'panics if'", who),
                    String::from_str(note),
                );
            }
            self.pan_cond = if self.pan_cond == NONE {
                f
            } else {
                self.tm.or(self.pan_cond, f)
            };
        } else if s.kind == CT_PATTERN {
            self.oblige_str(
                &path.pc,
                f,
                OB_PATTERN << 56 | si as u64,
                sp,
                "cannot prove that this value matches its pattern type",
                "a value of a pattern type is a constant that matches, an 'as?' conversion, or a value the path shows matches",
            );
            path.pc.push(f);
        } else if s.kind == CT_ENSURES {
            path.ens.push(f);
            let trusted = self.ast_of(b.owner.module).attr_of(b.owner.node, AttrKind::ATTR_TRUSTED) != null;
            let goal = pick(trusted, self.tm.boolean(true), f);
            let key = OB_ENSURES << 56 | si as u64;
            let first = sp.end >= sp.start + 9 && self.text(b.module, tok::Span::new(sp.start, sp.start + 9)) == "invariant";
            let msg = pick(
                first,
                "cannot prove the invariant of this static's first value",
                "cannot prove this 'ensures' clause",
            );
            if let Some(example) = self.oblige_core(&path.pc, goal, key, sp, msg) {
                let rs = self.return_span(b, s.cont);
                let note = if first {
                    String::from_str("a static's first value satisfies its invariant: each read assumes it")
                } else if rs.end > rs.start {
                    format("on a path to the return at line {}", self.source_line(b.module, rs.start))
                } else {
                    String::new()
                };
                self.report2(key, dc::CANNOT_PROVE_CONTRACT, sp, String::from_str(msg), note, example);
            }
        } else {
            let key = OB_INV_START << 56 | si as u64;
            self.oblige_str(&path.pc, f, key, sp, "cannot prove that this 'invariant' holds when the loop starts", "");
            path.pc.push(f);
        }
        path.blk = s.cont;
        path.from = s.check;
        self.push_path(path);
    }

    pub(module) const fn loop_site(self: &Self, b: &ir::CoreBody, x: u32) bool {
        let c = *self.ast_of(b.module).contracts.at(b.contracts[x as usize].clause as usize);
        return c.owner != b.owner.node && (c.kind == CT_INVARIANT || c.kind == CT_DECREASES);
    }

    pub(module) fn syntactic_descend(self: &mut Self, pc: &Vector<u32>, v: u32, m: u32) bool {
        if v == NONE || m == NONE || self.over || self.quiet || self.in_static && self.chain_depth == 0 || self.refining && !self.refine_all {
            return false;
        }
        if !self.tm.is_int(v) || !self.tm.is_int(m) || self.steps + self.sv.steps >= self.budget {
            return false;
        }
        self.pf.sync(&self.tm, pc);
        self.steps = self.steps.saturating_add(1 + self.pf.last_work);
        if self.steps + self.sv.steps > self.budget {
            return false;
        }
        if self.pf.unsat {
            self.ob_count = self.ob_count.wrapping_add(1);
            self.ob_proved = true;
            return true;
        }
        let nonneg = self.not_negative(v) || self.pf.entails_ge_const(&self.tm, v, 0);
        if nonneg && self.pf.entails_le(&self.tm, v, m, 1) {
            self.ob_count = self.ob_count.wrapping_add(1);
            self.ob_proved = true;
            return true;
        }
        if self.sq_of(v) == SQ_LEN {
            let sv = self.tm.args[self.tm.at(v).a as usize];
            if self.sq_of(sv) == SQ_SUB {
                let sx = self.tm.at(sv);
                let lo = self.tm.args[(sx.a + 1) as usize];
                let hi = self.tm.args[(sx.a + 2) as usize];
                let lo_nn = self.not_negative(lo) || self.pf.entails_ge_const(&self.tm, lo, 0);
                if lo_nn && self.pf.entails_le(&self.tm, lo, hi, 0) {
                    let hi_le_m = hi == m || self.pf.same(hi, m) || self.pf.entails_le(&self.tm, hi, m, 0);
                    if hi_le_m && (self.pf.entails_ge_const(&self.tm, lo, 1) || self.pf.entails_le(&self.tm, hi, m, 1)) {
                        self.ob_count = self.ob_count.wrapping_add(1);
                        self.ob_proved = true;
                        return true;
                    }
                }
            }
        }
        if (self.tm.ref_at(m).op == T_CALL || self.tm.ref_at(v).op == T_CALL) && (self.def_of.len() != 0 || self.lazy_spec.len() != 0 || self.key_to_def.len() != 0) {
            let wm = if self.tm.ref_at(m).op == T_CALL {
                let w = self.wnf_one(m);
                if w != NONE {
                    w
                } else {
                    m
                }
            } else {
                m
            };
            let wv = if self.tm.ref_at(v).op == T_CALL {
                let w = self.wnf_one(v);
                if w != NONE {
                    w
                } else {
                    v
                }
            } else {
                v
            };
            if (wm != m || wv != v) && self.tm.is_int(wv) && self.tm.is_int(wm) {
                let nn = nonneg || self.not_negative(wv) || self.pf.entails_ge_const(&self.tm, wv, 0);
                if nn && self.pf.entails_le(&self.tm, wv, wm, 1) {
                    self.ob_count = self.ob_count.wrapping_add(1);
                    self.ob_proved = true;
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn decrease(self: &mut Self, v: u32, m: u32) u32 {
        if v == NONE || m == NONE || !self.tm.is_int(v) || !self.tm.is_int(m) {
            return self.tm.boolean(false);
        }
        let vx = self.tm.at(v);
        let z = self.tm.int(Num::zero(), vx.w, vx.sg);
        let c1 = self.tm.cmp(T_LE, z, v);
        let c2 = self.tm.cmp(T_LT, v, m);
        return self.tm.and(c1, c2);
    }

    // Loop cut soundness: prove invariants on entry and back-edges; on first entry havoc all
    // loop-written locals and memory, assume invariants, and terminate paths at back-edges.
    fn header(self: &mut Self, b: &ir::CoreBody, mut path: Path, from: u32, h: u32) {
        self.ov = path.ov;
        let back = from != NONE && self.fx.rpo_of[from as usize] >= self.fx.rpo_of[h as usize];
        let mut invs = self.take_u32();
        let mut decs = self.take_u32();
        let mut x = self.site_of_pred[h as usize];
        let mut last = NONE;
        for _k in 0..b.contracts.len() {
            if x == NONE || !self.loop_site(b, x) {
                break;
            }
            last = x;
            if b.contracts[x as usize].kind == CT_INVARIANT {
                invs.push(x);
            } else {
                decs.push(x);
            }
            x = self.site_of_pred[b.contracts[x as usize].cont as usize];
        }
        // Phase 1: verify loop `decreases` measure (on back-edges) and every `invariant` clause on entry & back-edges.
        let none = tok::Span { start: 0, end: 0 };
        if back {
            for j in 0..decs.len() {
                let s = b.contracts[decs[j] as usize];
                let (_f, v) = self.chain(b, b.module, s, &path.state, &path.pc, false, none);
                let mut m = NONE;
                for q in 0..path.lm.len() {
                    if (path.lm[q] >> 32) as u32 == h {
                        m = (path.lm[q] & 0xFFFFFFFFu64) as u32;
                    }
                }
                if !self.syntactic_descend(&path.pc, v, m) {
                    let goal = self.decrease(v, m);
                    self.oblige_str(
                        &path.pc,
                        goal,
                        OB_DECREASES << 56 | 1 << 40 | decs[j] as u64,
                        self.site_span(b.module, s),
                        "cannot prove that this 'decreases' measure decreases in each iteration",
                        "it must stay at least 0 and be smaller than at the iteration's start",
                    );
                }
            }
        }
        let mut lfs = self.take_u32();
        for j in 0..invs.len() {
            let s = b.contracts[invs[j] as usize];
            let (f, _v) = self.chain(b, b.module, s, &path.state, &path.pc, false, none);
            lfs.push(f);
            let sp = self.site_span(b.module, s);
            if back {
                self.oblige_str(
                    &path.pc,
                    f,
                    OB_INV_STEP << 56 | invs[j] as u64,
                    sp,
                    "cannot prove that this 'invariant' holds after an iteration",
                    "",
                );
            } else {
                self.oblige_str(
                    &path.pc,
                    f,
                    OB_INV_START << 56 | invs[j] as u64,
                    sp,
                    "cannot prove that this 'invariant' holds when the loop starts",
                    "",
                );
            }
        }
        if invs.len() != 0 {
            let sp = self.site_span(b.module, b.contracts[invs[0] as usize]);
            self.loop_apart(&path.pc, &lfs, sp, OB_INV_STEP << 56 | 1 << 55 | invs[0] as u64);
        }
        self.put_u32(lfs);
        let rs = self.inv_end;
        if rs != NONE && path.state[rs as usize] != NONE {
            let (rk, rsp, what) = if back {
                (INV_SUB_LOOP_RECV_BACK << INV_SUB_SHIFT, b.block(from).term.span, "at the end of this iteration")
            } else {
                (INV_SUB_LOOP_RECV_START << INV_SUB_SHIFT, b.block(h).term.span, "where this loop starts")
            };
            let rty = self.loc_ty(b, rs as usize);
            let _ = self.inv_need(
                b,
                &path.state,
                &path.pc,
                rty,
                path.state[rs as usize],
                rk | rs as u64 << 32 | h as u64,
                rsp,
                what,
            );
        }
        // Phase 2: terminate execution on back-edges after checking loop-body invariants and `owns` conservation.
        if back {
            self.fx.loop_scan(h);
            for j in 0..self.fx.lblocks.len() {
                let bb = b.block(self.fx.lblocks[j]);
                for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                    let st = b.stmt(sid);
                    if st.kind == ir::ST_STORAGE_LIVE && self.inv_locs.contains(&st.a) {
                        self.inv_dead.push(st.a);
                    }
                }
            }
            let sp = b.block(from).term.span;
            let _ = self.inv_unwind(
                b,
                &path.state,
                &path.pc,
                INV_SUB_LOOP_BACK << INV_SUB_SHIFT | h as u64,
                sp,
                "at the end of this iteration",
                NONE,
            );
            if self.hdr_none.contains_key(&h) {
                let mut hn2 = self.take_u32();
                hn2.extend_copy(self.hdr_none.get(&h).unwrap());
                for j in 0..hn2.len() {
                    if path.state[hn2[j] as usize] != NONE && !self.inv_dead.contains(&hn2[j]) {
                        let f = self.tm.boolean(false);
                        self.oblige_str(
                            &path.pc,
                            f,
                            OB_TYPE_INV << 56 | INV_SUB_LOOP_HDR_NONE << INV_SUB_SHIFT | hn2[j] as u64 << 32 | h as u64,
                            sp,
                            "cannot prove that a value the loop holds no value in at its start is moved or dropped at the end of this iteration",
                            "",
                        );
                    }
                }
                self.put_u32(hn2);
            }
            self.inv_dead.clear_copy();
            self.put_u32(invs);
            self.put_u32(decs);
            return;
        }
        // Phase 3: first entry into loop `h`: scan loop body for modified locals, memory/escape events, and range bounds.
        let mut rg = NONE;
        for j in 0..b.ranges.len() {
            if b.ranges[j].head == h {
                rg = j as u32;
            }
        }
        let mut lo = NONE;
        let mut hi = NONE;
        if rg != NONE {
            let r = b.ranges[rg as usize];
            lo = self.local_val(b, b.module, &mut path.state, r.ind);
            let ity = b.local(r.ind).ty;
            if r.end_pl != ir::IR_NONE {
                hi = self.read_place(b, b.module, &mut path.state, r.end_pl, false);
            } else if r.end_k != ir::IR_NONE {
                hi = self.constant(b, b.module, r.end_k, ity);
            }
        }
        self.fx.loop_scan(h);
        let mut prefs = Vector::<u32>::new();
        let mut pskip: u64 = 0;
        let mut ldef = Map::<u32, u32>::new();
        for j in 0..self.fx.lblocks.len() {
            let bb = b.block(self.fx.lblocks[j]);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind == ir::ST_ASSIGN && b.place(st.place).proj_len == 0 {
                    ldef.insert(b.place(st.place).base, st.rvalue);
                }
            }
        }
        for j in 0..self.fx.lblocks.len() {
            let t = b.block(self.fx.lblocks[j]).term;
            if t.kind != ir::TM_CALL || t.dests_len != 1 || t.args_len == 0 || self.sq_kind(b, b.module, &t) != VK_SINDEX_MUT {
                continue;
            }
            let op = b.operand(b.oper_arg(t.args_start as usize));
            if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 {
                continue;
            }
            let pb = param_bit(b, ref_origin(b, &ldef, b.place(op.data).base));
            if pb != 0 {
                pskip |= pb;
                prefs.push(b.place(b.dest_arg(t.dests_start as usize)).base);
            }
        }
        let mut lmem = Vector::<u32>::new();
        for j in 0..self.fx.lblocks.len() {
            let bb = b.block(self.fx.lblocks[j]);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                let ends_in = switch self.chain_end.get(&sid) {
                    Some(e) => self.chain_only[b.place(rv.a).base as usize] && self.fx.lblocks.contains(e),
                    None => false,
                };
                if (rv.kind == ir::RV_ADDR || rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE) && !ends_in && !self.vec_elem_ref.contains_key(
                    &sid,
                ) && !self.slice_elem_ref.contains_key(&sid) {
                    let rpl = b.place(rv.a);
                    if !self.owned_elem(b, &rpl) && !self.has_deref(b, &rpl, 0) && !self.mem_from(b, &rpl, 0) {
                        lmem.push(rpl.base);
                    }
                } else if rv.kind == ir::RV_CLOSURE {
                    for q in rv.a..rv.a + rv.b {
                        let op = b.operand(b.oper_arg(q as usize));
                        if op.kind != ir::OP_CONST {
                            lmem.push(b.place(op.data).base);
                        }
                    }
                }
            }
            if bb.term.kind == ir::TM_CALL && self.sq_kind(b, b.module, &bb.term) == 0 && !self.borrow_ends(b, &bb.term) {
                let sbk = if bb.term.callee.node != NODE_NONE {
                    inl::std_bounds_kind(self.pkg(), bb.term.callee, bb.term.args_len)
                } else {
                    ir::SBK_NONE
                };
                for q in 0..bb.term.args_len {
                    if q == 0 && sbk == ir::SBK_ELEM_SET {
                        continue;
                    }
                    let op = b.operand(b.oper_arg((bb.term.args_start + q) as usize));
                    if op.kind != ir::OP_CONST && self.autoref(b, b.module, &bb.term, q) && !self.shared_read(
                        b,
                        &bb.term,
                        q,
                    ) && !self.cell_read(b, &bb.term, q) {
                        let opl = b.place(op.data);
                        if !self.has_deref(b, &opl, 0) {
                            lmem.push(opl.base);
                        }
                    }
                }
            }
        }
        let mut event = false;
        let mut eevent = false;
        let mut pevent = false;
        let mut lreach: u64 = 0;
        let mut none0 = Vector::<u32>::new();
        for j in 0..self.inv_locs.len() {
            if path.state[self.inv_locs[j] as usize] == NONE {
                none0.push(self.inv_locs[j]);
            }
        }
        let entry_state = path.state.clone();
        let entry_pc = path.pc.clone();
        for j in 0..self.fx.lblocks.len() {
            let bb = b.block(self.fx.lblocks[j]);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind == ir::ST_ASSIGN {
                    let _ = self.havoc_write(b, &mut path.state, st.place);
                }
            }
            if bb.term.kind == ir::TM_CALL || bb.term.kind == ir::TM_DROP {
                for q in bb.term.dests_start..bb.term.dests_start + bb.term.dests_len {
                    let _ = self.havoc_write(b, &mut path.state, b.dest_arg(q as usize));
                }
            }
        }
        for j in 0..self.fx.lblocks.len() {
            let bb = b.block(self.fx.lblocks[j]);
            let chain = ir::in_blocks(&self.cblocks, self.fx.lblocks[j]);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind != ir::ST_ASSIGN || chain {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_REF && rv.b != 0 {
                    if self.vec_elem_ref.contains_key(&sid) {
                        let _ = self.havoc_vec_len(b, &mut path.state, rv.a);
                    } else if self.slice_elem_ref.contains_key(&sid) {} else {
                        let _ = self.havoc_write(b, &mut path.state, rv.a);
                    }
                } else if rv.kind == ir::RV_ADDR {
                    let _ = self.havoc_write(b, &mut path.state, rv.a);
                }
                let pl = b.place(st.place);
                let simd_w = rv.kind == ir::RV_SIMD && (ir::simd_op(rv.c).effect == ir::SM_WRITE || ir::simd_op(rv.c).effect == ir::SM_WRITE_LANES);
                let plain = !(rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) || simd_w);
                if pl.proj_len != 0 && b.proj(pl.proj_start).kind == ir::PJ_DEREF && prefs.contains(
                    &ref_origin(b, &ldef, pl.base),
                ) && !self.has_deref(b, &pl, 1) && plain {
                    pevent = true;
                    continue;
                }
                let mem = self.havoc_write(b, &mut path.state, st.place);
                event = event || mem || !plain || self.is_mem[pl.base as usize];
                if mem && plain && self.has_deref(b, &pl, 0) {
                    let o = ref_origin(b, &ldef, pl.base);
                    lreach |= pick(param_bit(b, o) != 0 && !self.has_deref(b, &pl, 1), param_bit(b, o), ~0u64);
                } else if mem || !plain {
                    lreach = ~0u64;
                }
            }
            if bb.term.kind == ir::TM_DROP {
                let dpl = b.place(bb.term.a);
                if self.owned_elem(b, &dpl) {
                    self.forget_elems(b, &mut path.state, bb.term.a);
                }
            }
            if bb.term.kind == ir::TM_CALL || bb.term.kind == ir::TM_DROP {
                for q in bb.term.dests_start..bb.term.dests_start + bb.term.dests_len {
                    let _ = self.havoc_write(b, &mut path.state, b.dest_arg(q as usize));
                }
                if bb.term.kind == ir::TM_CALL && !self.is_ghost(bb.term.callee) && self.sq_kind(b, b.module, &bb.term) == 0 {
                    let sbk = if bb.term.callee.node != NODE_NONE {
                        inl::std_bounds_kind(self.pkg(), bb.term.callee, bb.term.args_len)
                    } else {
                        ir::SBK_NONE
                    };
                    for q in 0..bb.term.args_len {
                        let op = b.operand(b.oper_arg((bb.term.args_start + q) as usize));
                        if op.kind == ir::OP_CONST {
                            continue;
                        }
                        if q == 0 && self.elem_call(b, &bb.term) {
                            self.forget_elems(b, &mut path.state, op.data);
                            continue;
                        }
                        if self.shared_read(b, &bb.term, q) {
                            continue;
                        }
                        if self.cell_read(b, &bb.term, q) {
                            self.cell_refresh_arg(b, &mut path.state, op.data);
                            continue;
                        }
                        if self.autoref(b, b.module, &bb.term, q) {
                            if q == 0 && sbk == ir::SBK_ELEM_SET {
                                let _ = self.havoc_vec_len(b, &mut path.state, op.data);
                            } else {
                                let _ = self.havoc_write(b, &mut path.state, op.data);
                            }
                            continue;
                        }
                        let pl = b.place(op.data);
                        let v = if pl.proj_len == 0 {
                            path.state[pl.base as usize]
                        } else {
                            NONE
                        };
                        if v != NONE && (self.tm.at(v).op == T_MREF || self.tm.at(v).op == T_PREF) {
                            if q == 0 && sbk == ir::SBK_ELEM_SET && self.m != self.vecl.mid && self.fixed_ref(v) {
                                let old = self.ref_get(&path.state, v);
                                if old != NONE {
                                    let nv = self.same_len_vec(old);
                                    self.ref_set(b, &mut path.state, v, nv);
                                } else {
                                    let (rm, rty) = self.ref_ty(b, v);
                                    let f = self.fresh(rm, rty);
                                    self.ref_set(b, &mut path.state, v, f);
                                }
                            } else {
                                self.forget(b, b.module, &mut path.state, self.ref_target(v));
                            }
                        }
                    }
                }
                let k = pick(bb.term.kind == ir::TM_CALL, self.sq_kind(b, b.module, &bb.term), 0);
                let param_write = k == VK_SINDEX_MUT && bb.term.dests_len == 1 && prefs.contains(
                    &b.place(b.dest_arg(bb.term.dests_start as usize)).base,
                );
                let quiet = k == VK_LEN || k == VK_SPTR || k == VK_SLEN || k == VK_INDEX || k == VK_SINDEX || k == VK_SHARE || k == VK_RANGE || k == SQ_VIEW;
                let ghost = bb.term.kind == ir::TM_CALL && self.is_ghost(bb.term.callee);
                let drop_owned = if bb.term.kind == ir::TM_DROP {
                    let dpl = b.place(bb.term.a);
                    self.owned_elem(b, &dpl)
                } else {
                    false
                };
                let elem = drop_owned || self.elem_call(b, &bb.term);
                eevent = eevent || elem;
                let st_w = (self.has_st_inv || self.st_list.len() != 0) && self.may_write_static(b, &bb.term);
                let pure = bb.term.kind == ir::TM_CALL && !ghost && !self.may_write(b, &bb.term) && !st_w;
                let local_mut = bb.term.kind == ir::TM_CALL && !ghost && self.local_mut_call(b, &bb.term) != NONE;
                event = event || !(quiet || ghost || param_write || elem || pure || local_mut);
                if !(quiet || ghost || param_write || elem || pure || local_mut) {
                    lreach |= self.loop_reach(b, &ldef, &bb.term);
                }
                if k == VK_INDEX_MUT {
                    let rr = self.recv_ref(b, b.module, &mut path.state, &bb.term);
                    if rr != NONE && self.m != self.vecl.mid && self.fixed_ref(rr) {
                        let old = self.ref_get(&path.state, rr);
                        if old != NONE {
                            let nv = self.same_len_vec(old);
                            self.ref_set(b, &mut path.state, rr, nv);
                        } else {
                            let (rm, rty) = self.ref_ty(b, rr);
                            let f = self.fresh(rm, rty);
                            self.ref_set(b, &mut path.state, rr, f);
                        }
                    } else {
                        let tg = self.recv_target(b, b.module, &mut path.state, &bb.term);
                        if tg != NONE {
                            self.forget(b, b.module, &mut path.state, tg);
                        }
                    }
                }
            }
        }
        // Phase 4: havoc loop-written locals, `owns` version, and heap memory epoch, then infer automatic loop facts.
        if self.loop_owns(b) {
            path.ov = self.ov_new(OV_BASE, NONE);
            self.ov = path.ov;
        }
        if event {
            let ep0 = path.state[path.state.len() - 1];
            self.esc = replace(&mut path.esc, Vector::<u32>::new());
            self.aesc = replace(&mut path.aesc, Vector::<u32>::new());
            self.views = replace(&mut path.views, Vector::<u64>::new());
            for j in 0..self.mem_list.len() {
                let l = self.mem_list[j];
                if lmem.contains(&l) || l as usize >= b.locals_len() && self.slot_lent(b, l, &lmem) {
                    self.escape(l);
                    if l as usize < self.chain_only.len() && self.chain_only[l as usize] {
                        path.copen.push(l as u64 << 32 | NONE as u64);
                    }
                }
            }
            self.mem_event(b, b.module, &mut path.state);
            path.esc = replace(&mut self.esc, Vector::<u32>::new());
            path.aesc = replace(&mut self.aesc, Vector::<u32>::new());
            path.views = replace(&mut self.views, Vector::<u64>::new());
            path.links.clear_copy();
            path.pend.clear_copy();
            self.keep_param_views(b, b.module, &path.state, ep0, lreach | pskip);
        }
        if (pevent || eevent) && !event {
            let ep0 = path.state[path.state.len() - 1];
            self.keep_own = !pevent;
            self.mem_event_of(b, b.module, &mut path.state, false);
            self.keep_own = false;
            self.keep_param_views(b, b.module, &path.state, ep0, pskip);
        }
        if rg != NONE && self.tm.is_int(lo) {
            let x = self.local_val(b, b.module, &mut path.state, b.ranges[rg as usize].ind);
            path.pc.push(self.tm.cmp(T_LE, lo, x));
            if hi != NONE && self.tm.is_int(hi) {
                let first = self.tm.cmp(T_EQ, x, lo);
                let below = self.tm.cmp(T_LE, x, hi);
                path.pc.push(self.tm.or(first, below));
            }
        }
        self.infer_loop_facts(b, h, rg, lo, hi, &lmem, &entry_state, &entry_pc, &mut path, event || pevent || eevent);
        if let Some(hn) = self.hdr_none.get(&h) {
            let mut both = Vector::<u32>::new();
            for j in 0..none0.len() {
                if hn.contains(&none0[j]) {
                    both.push(none0[j]);
                }
            }
            none0 = both;
        }
        for j in 0..none0.len() {
            path.state.set(none0[j] as usize, NONE);
        }
        self.hdr_none.insert(h, none0);
        let mut ils = self.inv_locs.clone();
        if rs != NONE {
            ils.push(rs);
        }
        for j in 0..ils.len() {
            let l = ils[j];
            let v = path.state[l as usize];
            if v != NONE {
                let f = self.inv_of(b.module, self.loc_ty(b, l as usize), v, &path.state);
                self.src_mark(f, SRC_LOC | l);
                if f != NONE && !path.pc.contains(&f) {
                    path.pc.push(f);
                }
            }
        }
        let mut lc = self.take_u32();
        self.lent_claims(b, &path.state, &mut path.pc, &mut lc);
        self.put_u32(lc);
        // Phase 5: assume stated loop invariants and snapshot `decreases` entry measure into `path.lm`.
        let mut lall = self.tm.boolean(true);
        for j in 0..invs.len() {
            let s = b.contracts[invs[j] as usize];
            let (f, _v) = self.chain(b, b.module, s, &path.state, &path.pc, false, none);
            path.pc.push(f);
            lall = self.tm.and(lall, f);
        }
        self.src_mark(lall, SRC_LOOP);
        for j in 0..decs.len() {
            let s = b.contracts[decs[j] as usize];
            let (_f, v) = self.chain(b, b.module, s, &path.state, &path.pc, false, none);
            path.lm.push(h as u64 << 32 | v as u64);
        }
        self.put_u32(invs);
        self.put_u32(decs);
        if last != NONE {
            let last = b.contracts[last as usize];
            path.blk = last.cont;
            path.from = last.check;
        } else {
            path.blk = h;
            path.from = from;
        }
        self.push_path(path);
    }

    fn slice_ty_info(self: &Self, cm: ModuleId, ty: TypeId) (bool, bool, ModuleId, TypeId) {
        if ty == TYPE_NONE {
            return false, false, 0, TYPE_NONE;
        }
        let (dm, dd) = self.decl_of(cm, ty);
        if dd == NODE_NONE {
            return false, false, 0, TYPE_NONE;
        }
        let is_im = dm == self.slice.mid && dd == self.slice.node;
        let is_mut = dm == self.smut.mid && dd == self.smut.node;
        if !is_im && !is_mut {
            return false, false, 0, TYPE_NONE;
        }
        let (em, et) = self.slice_elem(cm, ty);
        return true, is_mut, em, et;
    }

    fn is_scalar_min_call(self: &Self, t: &ir::Terminator) bool {
        if t.kind != ir::TM_CALL || t.args_len != 2 || t.dests_len != 1 {
            return false;
        }
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || self.wcore.node == NODE_NONE || d.module != self.wcore.mid {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        return self.text(d.module, a.at_const(a.ext_name(d.node)).span) == "min";
    }

    const fn range_exclusive(self: &Self, b: &ir::CoreBody, rg_idx: u32) bool {
        let r = b.ranges[rg_idx as usize];
        let mut blk = r.head;
        for q in 0..b.contracts.len() {
            let s = b.contracts[q];
            if s.pred == blk && (s.kind == CT_INVARIANT || s.kind == CT_DECREASES) {
                blk = s.cont;
            }
        }
        let bb = b.block(blk);
        for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
            let st = b.stmt(sid);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::LessThan as u8 {
                let op0 = b.operand(rv.a);
                if op0.kind != ir::OP_CONST && b.place(op0.data).proj_len == 0 && b.place(op0.data).base == r.ind {
                    return true;
                }
            }
        }
        return false;
    }

    const fn small_pos_const(self: &Self, b: &ir::CoreBody, oid: u32) (bool, i64) {
        let op = b.operand(oid);
        if op.kind != ir::OP_CONST {
            return false, 0;
        }
        let c = b.constant(op.data);
        if c.kind != ir::CK_INT {
            return false, 0;
        }
        let sm = pick(c.item.node != NODE_NONE, c.item.module, b.module);
        let mut v: i64 = 0;
        if !c.int_value(&self.pkg().modules.at(sm as usize).source, &mut v) {
            return false, 0;
        }
        if v < 0 || v > 1024 {
            return false, 0;
        }
        return true, v;
    }

    fn step_bound_local(
        self: &Self,
        b: &ir::CoreBody,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        x: u32,
        target: u32,
        lw: u16,
        lsg: bool,
        depth: u32,
    ) (bool, i64) {
        if x == target {
            return true, 0;
        }
        if depth > 16 || x as usize >= wcount.len() || wcount[x as usize] != 1 {
            return false, 0;
        }
        let (xw, xsg) = self.ty_of(b.module, self.loc_ty(b, x as usize));
        if xw != lw || xsg != lsg {
            return false, 0;
        }
        return self.step_bound_def(
            b,
            wcount,
            sdef,
            cdef,
            sdef[x as usize],
            cdef[x as usize],
            target,
            lw,
            lsg,
            depth + 1,
        );
    }

    fn step_bound_op(
        self: &Self,
        b: &ir::CoreBody,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        oid: u32,
        target: u32,
        lw: u16,
        lsg: bool,
        depth: u32,
    ) (bool, i64) {
        let op = b.operand(oid);
        if op.kind == ir::OP_CONST {
            return false, 0;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return false, 0;
        }
        return self.step_bound_local(b, wcount, sdef, cdef, pl.base, target, lw, lsg, depth);
    }

    fn step_bound_def(
        self: &Self,
        b: &ir::CoreBody,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        sid: u32,
        cid: u32,
        target: u32,
        lw: u16,
        lsg: bool,
        depth: u32,
    ) (bool, i64) {
        if depth > 16 {
            return false, 0;
        }
        if sid != NONE {
            let rv = b.rvalue(b.stmt(sid).rvalue);
            if rv.kind == ir::RV_USE {
                return self.step_bound_op(b, wcount, sdef, cdef, rv.a, target, lw, lsg, depth);
            }
            if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Plus as u8 {
                let (ok_b, kb) = self.small_pos_const(b, rv.b);
                if ok_b {
                    let (ok, d) = self.step_bound_op(b, wcount, sdef, cdef, rv.a, target, lw, lsg, depth);
                    if ok && d + kb <= 1024 {
                        return true, d + kb;
                    }
                }
                let (ok_a, ka) = self.small_pos_const(b, rv.a);
                if ok_a {
                    let (ok, d) = self.step_bound_op(b, wcount, sdef, cdef, rv.b, target, lw, lsg, depth);
                    if ok && d + ka <= 1024 {
                        return true, d + ka;
                    }
                }
            }
            return false, 0;
        }
        if cid != NONE {
            let t = b.block(cid).term;
            if self.is_scalar_min_call(&t) {
                let (ok0, d0) = self.step_bound_op(
                    b,
                    wcount,
                    sdef,
                    cdef,
                    b.oper_arg(t.args_start as usize),
                    target,
                    lw,
                    lsg,
                    depth,
                );
                let (ok1, d1) = self.step_bound_op(
                    b,
                    wcount,
                    sdef,
                    cdef,
                    b.oper_arg((t.args_start + 1) as usize),
                    target,
                    lw,
                    lsg,
                    depth,
                );
                if ok0 && ok1 {
                    return true, d0.min(d1);
                }
                if ok0 {
                    return true, d0;
                }
                if ok1 {
                    return true, d1;
                }
            }
        }
        return false, 0;
    }

    fn loop_expr_ub(
        self: &mut Self,
        b: &ir::CoreBody,
        entry_state: &Vector<u32>,
        body_pc: &Vector<u32>,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        loc_ub: &Map<u32, u32>,
        oid: u32,
        depth: u32,
    ) u32 {
        if depth > 16 {
            return NONE;
        }
        let op = b.operand(oid);
        if op.kind == ir::OP_CONST {
            let c = self.constant(b, b.module, op.data, op.ty);
            if self.tm.is_int(c) {
                return self.widened(c, W_INT, true);
            }
            return NONE;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return NONE;
        }
        let l = pl.base;
        if let Some(u) = loc_ub.get(&l) {
            return *u;
        }
        if l as usize >= wcount.len() {
            return NONE;
        }
        if wcount[l as usize] == 0 {
            let v = entry_state[l as usize];
            if v != NONE && self.tm.is_int(v) {
                return self.widened(v, W_INT, true);
            }
            return NONE;
        }
        if wcount[l as usize] != 1 {
            return NONE;
        }
        return self.loop_def_ub(
            b,
            entry_state,
            body_pc,
            wcount,
            sdef,
            cdef,
            loc_ub,
            sdef[l as usize],
            cdef[l as usize],
            depth + 1,
        );
    }

    fn loop_def_ub(
        self: &mut Self,
        b: &ir::CoreBody,
        entry_state: &Vector<u32>,
        body_pc: &Vector<u32>,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        loc_ub: &Map<u32, u32>,
        sid: u32,
        cid: u32,
        depth: u32,
    ) u32 {
        if depth > 16 {
            return NONE;
        }
        if sid != NONE {
            let rv = b.rvalue(b.stmt(sid).rvalue);
            if rv.kind == ir::RV_USE {
                return self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.a, depth);
            }
            if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC as u32 {
                let (dw, dsg) = self.ty_of(b.module, rv.target);
                let (sw, ssg) = self.ty_of(b.module, b.operand(rv.a).ty);
                if dw > W_BOOL && dw <= 64 && !exact_w(dw) && sw > W_BOOL && sw <= 64 && !exact_w(sw) && !ssg {
                    let u = self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.a, depth);
                    if u != NONE {
                        let (_lo, hi) = Terms::range(dw, dsg);
                        let fit = self.tm.cmp(T_LE, u, self.tm.int(hi, W_INT, true));
                        if self.holds_within(body_pc, fit, FACT_STEPS) {
                            return u;
                        }
                    }
                }
                return NONE;
            }
            if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Plus as u8 {
                let (dw, dsg) = self.ty_of(b.module, rv.target);
                if dw > W_BOOL && dw <= 64 && !exact_w(dw) {
                    let ua = self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.a, depth);
                    let ub = self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.b, depth);
                    if ua != NONE && ub != NONE {
                        let sum = self.tm.arith(T_ADD, ua, ub, W_INT, true);
                        let (_lo, hi) = Terms::range(dw, dsg);
                        let fit = self.tm.cmp(T_LE, sum, self.tm.int(hi, W_INT, true));
                        if self.holds_within(body_pc, fit, FACT_STEPS) {
                            return sum;
                        }
                    }
                }
                return NONE;
            }
            if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Percent as u8 {
                let (dw, dsg) = self.ty_of(b.module, rv.target);
                if dw > W_BOOL && dw <= 64 && !exact_w(dw) && !dsg {
                    let ub = self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.b, depth);
                    if ub != NONE && self.holds_within(
                        body_pc,
                        self.tm.cmp(T_LE, self.tm.int(Num::one(), W_INT, true), ub),
                        FACT_STEPS,
                    ) {
                        return self.tm.arith(T_SUB, ub, self.tm.int(Num::one(), W_INT, true), W_INT, true);
                    }
                }
                return NONE;
            }
            if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Ampersand as u8 {
                let (dw, dsg) = self.ty_of(b.module, rv.target);
                if dw > W_BOOL && dw <= 64 && !exact_w(dw) && !dsg {
                    let ua = self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.a, depth);
                    let ub = self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.b, depth);
                    if ua != NONE && ub != NONE {
                        if self.holds_within(body_pc, self.tm.cmp(T_LE, ua, ub), SPLIT_STEPS) {
                            return ua;
                        }
                        if self.holds_within(body_pc, self.tm.cmp(T_LE, ub, ua), SPLIT_STEPS) {
                            return ub;
                        }
                        return ub;
                    }
                    return pick(ua != NONE, ua, ub);
                }
                return NONE;
            }
            return NONE;
        }
        if cid != NONE {
            let t = b.block(cid).term;
            if self.is_scalar_min_call(&t) {
                let u0 = self.loop_expr_ub(
                    b,
                    entry_state,
                    body_pc,
                    wcount,
                    sdef,
                    cdef,
                    loc_ub,
                    b.oper_arg(t.args_start as usize),
                    depth,
                );
                let u1 = self.loop_expr_ub(
                    b,
                    entry_state,
                    body_pc,
                    wcount,
                    sdef,
                    cdef,
                    loc_ub,
                    b.oper_arg((t.args_start + 1) as usize),
                    depth,
                );
                if u0 != NONE && u1 != NONE {
                    if self.holds_within(body_pc, self.tm.cmp(T_LE, u0, u1), SPLIT_STEPS) {
                        return u0;
                    }
                    if self.holds_within(body_pc, self.tm.cmp(T_LE, u1, u0), SPLIT_STEPS) {
                        return u1;
                    }
                    return u0;
                }
                return pick(u0 != NONE, u0, u1);
            }
        }
        return NONE;
    }

    fn slice_read_origin(
        self: &Self,
        b: &ir::CoreBody,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        l: u32,
        depth: u32,
    ) u32 {
        if depth > 12 || l as usize >= wcount.len() || wcount[l as usize] != 1 {
            return NONE;
        }
        let sid = sdef[l as usize];
        if sid != NONE {
            let rv = b.rvalue(b.stmt(sid).rvalue);
            if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if op.kind == ir::OP_CONST {
                    return NONE;
                }
                let pl = b.place(op.data);
                if pl.proj_len == 0 {
                    return self.slice_read_origin(b, wcount, sdef, cdef, pl.base, depth + 1);
                }
                if pl.proj_len == 1 && (b.proj(pl.proj_start).kind == ir::PJ_DEREF || b.proj(pl.proj_start).kind == ir::PJ_INDEX_OP || b.proj(
                    pl.proj_start,
                ).kind == ir::PJ_INDEX_CONST) {
                    if b.proj(pl.proj_start).kind != ir::PJ_DEREF {
                        let (is_sl, _is_m, _em, _et) = self.slice_ty_info(b.module, self.loc_ty(b, pl.base as usize));
                        if is_sl {
                            return pl.base;
                        }
                    }
                    return self.slice_read_origin(b, wcount, sdef, cdef, pl.base, depth + 1);
                }
            }
            return NONE;
        }
        let cid = cdef[l as usize];
        if cid != NONE {
            let t = b.block(cid).term;
            let k = self.sq_kind(b, b.module, &t);
            if (k == VK_SINDEX || k == VK_SINDEX_MUT) && t.args_len >= 1 {
                let op0 = b.operand(b.oper_arg(t.args_start as usize));
                if op0.kind != ir::OP_CONST && b.place(op0.data).proj_len == 0 {
                    let mut s0 = b.place(op0.data).base;
                    if s0 as usize < sdef.len() && sdef[s0 as usize] != NONE {
                        let r0 = b.rvalue(b.stmt(sdef[s0 as usize]).rvalue);
                        if r0.kind == ir::RV_REF && b.place(r0.a).proj_len == 0 {
                            s0 = b.place(r0.a).base;
                        }
                    }
                    let mut hop: u32 = 0;
                    while hop < 8 && s0 as usize < sdef.len() && sdef[s0 as usize] != NONE {
                        let r1 = b.rvalue(b.stmt(sdef[s0 as usize]).rvalue);
                        if r1.kind == ir::RV_USE {
                            let op1 = b.operand(r1.a);
                            if op1.kind != ir::OP_CONST && b.place(op1.data).proj_len == 0 {
                                s0 = b.place(op1.data).base;
                                hop += 1;
                                continue;
                            }
                        }
                        break;
                    }
                    return s0;
                }
            }
        }
        return NONE;
    }

    const fn resolve_copy_loc(self: &Self, b: &ir::CoreBody, wcount: &Vector<u32>, sdef: &Vector<u32>, mut l: u32) u32 {
        for _ in 0..8 {
            if l as usize >= wcount.len() || wcount[l as usize] != 1 || sdef[l as usize] == NONE {
                break;
            }
            let rv = b.rvalue(b.stmt(sdef[l as usize]).rvalue);
            if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 {
                    l = b.place(op.data).base;
                    continue;
                }
            }
            if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_BOUNDS && rv.b >= 1 {
                let op = b.operand(b.oper_arg(rv.a as usize));
                if op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 {
                    l = b.place(op.data).base;
                    continue;
                }
            }
            break;
        }
        return l;
    }

    fn op_is_acc_base(
        self: &Self,
        b: &ir::CoreBody,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        oid: u32,
        target_sc: u32,
        target_arr: u32,
        idx_is_const: bool,
        idx_val: u32,
        depth: u32,
    ) bool {
        if depth > 12 {
            return false;
        }
        let op = b.operand(oid);
        if op.kind == ir::OP_CONST {
            return false;
        }
        let pl = b.place(op.data);
        if target_sc != NONE {
            if pl.proj_len != 0 {
                return false;
            }
            if pl.base == target_sc {
                return true;
            }
            if pl.base as usize < wcount.len() && wcount[pl.base as usize] == 1 && sdef[pl.base as usize] != NONE {
                let rv = b.rvalue(b.stmt(sdef[pl.base as usize]).rvalue);
                if rv.kind == ir::RV_USE {
                    return self.op_is_acc_base(
                        b,
                        wcount,
                        sdef,
                        rv.a,
                        target_sc,
                        target_arr,
                        idx_is_const,
                        idx_val,
                        depth + 1,
                    );
                }
            }
            return false;
        }
        if target_arr != NONE {
            if pl.proj_len == 1 && pl.base == target_arr {
                let pj0 = b.proj(pl.proj_start);
                if idx_is_const {
                    return pj0.kind == ir::PJ_INDEX_CONST && pj0.data == idx_val;
                }
                if pj0.kind == ir::PJ_INDEX_OP {
                    let iop = b.operand(pj0.data);
                    if iop.kind != ir::OP_CONST && b.place(iop.data).proj_len == 0 {
                        let il = self.resolve_copy_loc(b, wcount, sdef, b.place(iop.data).base);
                        return il == idx_val;
                    }
                }
                return false;
            }
            if pl.proj_len == 0 && pl.base as usize < wcount.len() && wcount[pl.base as usize] == 1 && sdef[pl.base as usize] != NONE {
                let rv = b.rvalue(b.stmt(sdef[pl.base as usize]).rvalue);
                if rv.kind == ir::RV_USE {
                    return self.op_is_acc_base(
                        b,
                        wcount,
                        sdef,
                        rv.a,
                        target_sc,
                        target_arr,
                        idx_is_const,
                        idx_val,
                        depth + 1,
                    );
                }
            }
        }
        return false;
    }

    fn loop_expr_nonneg(
        self: &mut Self,
        b: &ir::CoreBody,
        entry_state: &Vector<u32>,
        body_pc: &Vector<u32>,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        oid: u32,
        depth: u32,
    ) bool {
        if depth > 12 {
            return false;
        }
        let op = b.operand(oid);
        let (ow, osg) = self.ty_of(b.module, op.ty);
        if ow > W_BOOL && ow <= 64 && !exact_w(ow) && !osg {
            return true;
        }
        if op.kind == ir::OP_CONST {
            let c = self.constant(b, b.module, op.data, op.ty);
            if self.tm.is_int(c) {
                let wc = self.widened(c, W_INT, true);
                return wc != NONE && self.holds_within(
                    body_pc,
                    self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wc),
                    FACT_STEPS,
                );
            }
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || pl.base as usize >= wcount.len() {
            return false;
        }
        if wcount[pl.base as usize] == 0 {
            let v = entry_state[pl.base as usize];
            if v != NONE && self.tm.is_int(v) {
                let wv = self.widened(v, W_INT, true);
                return wv != NONE && self.holds_within(
                    body_pc,
                    self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wv),
                    FACT_STEPS,
                );
            }
            return false;
        }
        if wcount[pl.base as usize] == 1 && sdef[pl.base as usize] != NONE {
            let rv = b.rvalue(b.stmt(sdef[pl.base as usize]).rvalue);
            if rv.kind == ir::RV_USE {
                return self.loop_expr_nonneg(b, entry_state, body_pc, wcount, sdef, rv.a, depth + 1);
            }
            if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC as u32 {
                let (sw, ssg) = self.ty_of(b.module, b.operand(rv.a).ty);
                if sw > W_BOOL && sw <= 64 && !exact_w(sw) && !ssg {
                    return true;
                }
            }
        }
        return false;
    }

    fn acc_step_ub(
        self: &mut Self,
        b: &ir::CoreBody,
        entry_state: &Vector<u32>,
        body_pc: &Vector<u32>,
        wcount: &Vector<u32>,
        sdef: &Vector<u32>,
        cdef: &Vector<u32>,
        loc_ub: &Map<u32, u32>,
        sid: u32,
        target_sc: u32,
        target_arr: u32,
        idx_is_const: bool,
        idx_val: u32,
        depth: u32,
    ) u32 {
        if depth > 12 || sid == NONE {
            return NONE;
        }
        let rv = b.rvalue(b.stmt(sid).rvalue);
        if rv.kind == ir::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == ir::OP_CONST {
                return NONE;
            }
            let pl = b.place(op.data);
            if pl.proj_len == 0 && pl.base as usize < wcount.len() && wcount[pl.base as usize] == 1 && sdef[pl.base as usize] != NONE {
                return self.acc_step_ub(
                    b,
                    entry_state,
                    body_pc,
                    wcount,
                    sdef,
                    cdef,
                    loc_ub,
                    sdef[pl.base as usize],
                    target_sc,
                    target_arr,
                    idx_is_const,
                    idx_val,
                    depth + 1,
                );
            }
            return NONE;
        }
        if rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Plus as u8 {
            if self.op_is_acc_base(b, wcount, sdef, rv.a, target_sc, target_arr, idx_is_const, idx_val, 0) {
                if self.loop_expr_nonneg(b, entry_state, body_pc, wcount, sdef, rv.b, 0) {
                    return self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.b, 0);
                }
            }
            if self.op_is_acc_base(b, wcount, sdef, rv.b, target_sc, target_arr, idx_is_const, idx_val, 0) {
                if self.loop_expr_nonneg(b, entry_state, body_pc, wcount, sdef, rv.a, 0) {
                    return self.loop_expr_ub(b, entry_state, body_pc, wcount, sdef, cdef, loc_ub, rv.a, 0);
                }
            }
        }
        return NONE;
    }

    // Soundly infers implicit loop invariants after havocing loop-written state at header `h`:
    // derives induction-variable monotonicity/stride bounds, slice/vector length preservation,
    // accumulator linear bounds from `for` ranges, and slice-write memory framing facts (`ep1` vs `ep0`).
    fn infer_loop_facts(
        self: &mut Self,
        b: &ir::CoreBody,
        h: u32,
        rg: u32,
        lo: u32,
        hi: u32,
        lmem: &Vector<u32>,
        entry_state: &Vector<u32>,
        entry_pc: &Vector<u32>,
        path: &mut Path,
        event: bool,
    ) {
        let mut lblocks = self.take_u32();
        lblocks.extend_copy(&self.fx.lblocks);
        let nl = b.locals_len();
        let mut st_live = Vector::<bool>::with_capacity(nl);
        st_live.resize_default(nl);
        let mut slice_bad = Vector::<bool>::with_capacity(nl);
        slice_bad.resize_default(nl);
        let mut bad_sc = Vector::<bool>::with_capacity(nl);
        bad_sc.resize_default(nl);
        let mut arr_bad = Vector::<bool>::with_capacity(nl);
        arr_bad.resize_default(nl);
        let mut arr_wcount = self.take_u32();
        arr_wcount.assign_fill(nl, 0);
        let mut arr_wsid = self.take_u32();
        arr_wsid.assign_fill(nl, NONE);
        let mut arr_widx_kind = Vector::<u8>::with_capacity(nl);
        arr_widx_kind.resize_default(nl);
        let mut arr_widx_val = self.take_u32();
        arr_widx_val.assign_fill(nl, NONE);
        let mut wcount = self.take_u32();
        wcount.assign_fill(nl, 0);
        let mut sdef = self.take_u32();
        sdef.assign_fill(nl, NONE);
        let mut cdef = self.take_u32();
        cdef.assign_fill(nl, NONE);
        let mut slice_srcs = Map::<u32, Vector<u32>>::new();
        for l in 0..nl {
            if self.is_mem[l] || lmem.contains(&(l as u32)) {
                slice_bad.set(l, true);
                bad_sc.set(l, true);
                arr_bad.set(l, true);
            }
        }
        // Phase 1: inspect loop blocks to classify single-write scalars, step updates, and slice-length provenance.
        let mut has_nested = false;
        for j in 0..lblocks.len() {
            let bi = lblocks[j];
            if bi != h && self.fx.is_header(bi) {
                has_nested = true;
            }
            if ir::in_blocks(&self.cblocks, bi) {
                continue;
            }
            let bb = b.block(bi);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind == ir::ST_STORAGE_LIVE && st.a as usize < nl {
                    st_live.set(st.a as usize, true);
                    continue;
                }
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let pl = b.place(st.place);
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_REF && rv.b != 0 && !self.slice_elem_ref.contains_key(&sid) || rv.kind == ir::RV_ADDR {
                    let rb = b.place(rv.a).base as usize;
                    if rb < nl {
                        slice_bad.set(rb, true);
                        bad_sc.set(rb, true);
                        arr_bad.set(rb, true);
                    }
                }
                if pl.proj_len != 0 {
                    if pl.base as usize < nl {
                        let pb = pl.base as usize;
                        let pj0 = b.proj(pl.proj_start);
                        let (is_sl, is_mut, _em, _et) = self.slice_ty_info(b.module, self.loc_ty(b, pb));
                        let sl_elem_w = pl.proj_len == 1 && is_sl && is_mut && (pj0.kind == ir::PJ_INDEX_OP || pj0.kind == ir::PJ_INDEX_CONST);
                        if !sl_elem_w {
                            slice_bad.set(pb, true);
                        }
                        bad_sc.set(pb, true);
                        if pl.proj_len == 1 && (pj0.kind == ir::PJ_INDEX_OP || pj0.kind == ir::PJ_INDEX_CONST) && !arr_bad[pb] {
                            let (am, at) = self.resolve(b.module, self.loc_ty(b, pb));
                            if self.ast_of(am).type_at(at).kind == TypeKind::TYPE_ARRAY {
                                arr_wcount.set(pb, arr_wcount[pb] + 1);
                                if arr_wcount[pb] == 1 {
                                    arr_wsid.set(pb, sid);
                                } else {
                                    arr_wsid.set(pb, NONE);
                                }
                                let (ik, iv) = if pj0.kind == ir::PJ_INDEX_CONST {
                                    (2u8, pj0.data)
                                } else {
                                    let iop = b.operand(pj0.data);
                                    if iop.kind != ir::OP_CONST && b.place(iop.data).proj_len == 0 {
                                        (1u8, b.place(iop.data).base)
                                    } else {
                                        (3u8, NONE)
                                    }
                                };
                                if ik == 3 {
                                    arr_bad.set(pb, true);
                                } else if arr_widx_kind[pb] == 0 {
                                    arr_widx_kind.set(pb, ik);
                                    arr_widx_val.set(pb, iv);
                                } else if arr_widx_kind[pb] != ik || arr_widx_val[pb] != iv {
                                    arr_widx_kind.set(pb, 3);
                                    arr_widx_val.set(pb, NONE);
                                }
                            } else {
                                arr_bad.set(pb, true);
                            }
                        } else {
                            arr_bad.set(pb, true);
                        }
                    }
                    continue;
                }
                let lb = pl.base as usize;
                if lb >= nl {
                    continue;
                }
                arr_bad.set(lb, true);
                wcount.set(lb, wcount[lb] + 1);
                if wcount[lb] == 1 {
                    sdef.set(lb, sid);
                } else {
                    sdef.set(lb, NONE);
                    cdef.set(lb, NONE);
                }
                let (is_sl, _is_m, _em, _et) = self.slice_ty_info(b.module, self.loc_ty(b, lb));
                if is_sl {
                    if rv.kind == ir::RV_USE {
                        let op = b.operand(rv.a);
                        if op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 {
                            let src = b.place(op.data).base;
                            if let Some(vs) = slice_srcs.get_mut(&pl.base) {
                                if !vs.contains(&src) {
                                    vs.push(src);
                                }
                            } else {
                                let mut vs = Vector::<u32>::new();
                                vs.push(src);
                                slice_srcs.insert(pl.base, vs);
                            }
                        } else {
                            slice_bad.set(lb, true);
                        }
                    } else {
                        slice_bad.set(lb, true);
                    }
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_CALL || t.kind == ir::TM_DROP {
                for q in t.dests_start..t.dests_start + t.dests_len {
                    let dpl = b.place(b.dest_arg(q as usize));
                    let db = dpl.base as usize;
                    if db < nl {
                        slice_bad.set(db, true);
                        arr_bad.set(db, true);
                        if dpl.proj_len != 0 {
                            bad_sc.set(db, true);
                        } else {
                            wcount.set(db, wcount[db] + 1);
                            if wcount[db] == 1 && t.kind == ir::TM_CALL && t.dests_len == 1 {
                                cdef.set(db, bi);
                            } else {
                                sdef.set(db, NONE);
                                cdef.set(db, NONE);
                            }
                        }
                    }
                }
                if t.kind == ir::TM_CALL && !self.is_ghost(t.callee) && self.sq_kind(b, b.module, &t) == 0 {
                    for q in 0..t.args_len {
                        let op = b.operand(b.oper_arg((t.args_start + q) as usize));
                        if op.kind != ir::OP_CONST && self.autoref(b, b.module, &t, q) && !self.shared_read(b, &t, q) && !self.cell_read(
                            b,
                            &t,
                            q,
                        ) {
                            let ab = b.place(op.data).base as usize;
                            if ab < nl {
                                slice_bad.set(ab, true);
                                bad_sc.set(ab, true);
                                arr_bad.set(ab, true);
                            }
                        }
                    }
                }
            }
        }
        // Phase 2: prove inductive slice-origin length preservation for sub-sliced loop locals.
        let mut slice_origins = Map::<u32, Vector<u32>>::new();
        for l in 0..nl {
            let lu = l as u32;
            let (is_sl, _is_m, _em, _et) = self.slice_ty_info(b.module, self.loc_ty(b, l));
            if !is_sl || slice_bad[l] || path.state[l] == NONE {
                continue;
            }
            if !slice_srcs.contains_key(&lu) {
                if entry_state[l] != NONE && !st_live[l] {
                    let mut orig = Vector::<u32>::new();
                    orig.push(lu);
                    slice_origins.insert(lu, orig);
                }
                continue;
            }
            let mut group = Vector::<u32>::new();
            group.push(lu);
            let mut gi: usize = 0;
            let mut ok = true;
            while gi < group.len() {
                let u = group[gi];
                gi += 1;
                let (usl, _um, _uem, _uet) = self.slice_ty_info(b.module, self.loc_ty(b, u as usize));
                if !usl || slice_bad[u as usize] {
                    ok = false;
                    break;
                }
                if let Some(srcs) = slice_srcs.get(&u) {
                    for q in 0..srcs.len() {
                        if !group.contains(&srcs[q]) {
                            group.push(srcs[q]);
                        }
                    }
                }
            }
            if !ok {
                continue;
            }
            let mut orig = Vector::<u32>::new();
            for q in 0..group.len() {
                let u = group[q];
                if st_live[u as usize] {
                    if !slice_srcs.contains_key(&u) {
                        ok = false;
                        break;
                    }
                } else if entry_state[u as usize] == NONE {
                    ok = false;
                    break;
                } else {
                    orig.push(u);
                }
            }
            if !ok || orig.len() == 0 {
                continue;
            }
            let l0 = self.sq1(SQ_SLEN, entry_state[orig[0] as usize], self.pw, false);
            for q in 1..orig.len() {
                let lq = self.sq1(SQ_SLEN, entry_state[orig[q] as usize], self.pw, false);
                if lq != l0 && !self.holds_within(entry_pc, self.tm.cmp(T_EQ, lq, l0), SPLIT_STEPS) {
                    ok = false;
                    break;
                }
            }
            if ok {
                let ln = self.sq1(SQ_SLEN, path.state[l], self.pw, false);
                path.pc.push(self.tm.cmp(T_EQ, ln, l0));
                slice_origins.insert(lu, orig);
            }
        }
        let mut loc_ub = Map::<u32, u32>::new();
        let mut body_pc = entry_pc.clone();
        // Phase 3: for bounded `for` ranges `[lo, hi)`, derive induction-variable range and linear accumulator bounds.
        let mut excl = false;
        if rg != NONE && self.tm.is_int(lo) && hi != NONE && self.tm.is_int(hi) {
            excl = self.range_exclusive(b, rg);
            let r = b.ranges[rg as usize];
            let j_new = self.local_val(b, b.module, &mut path.state, r.ind);
            let wlo = self.widened(lo, W_INT, true);
            let whi = self.widened(hi, W_INT, true);
            let wj = self.widened(j_new, W_INT, true);
            if wlo != NONE && whi != NONE && wj != NONE {
                body_pc.push(self.tm.cmp(pick(excl, T_LT, T_LE), wlo, whi));
                let ind_ub = if excl {
                    self.tm.arith(T_SUB, whi, self.tm.int(Num::one(), W_INT, true), W_INT, true)
                } else {
                    whi
                };
                loc_ub.insert(r.ind, ind_ub);
                let diff_hi = self.tm.arith(T_SUB, whi, wlo, W_INT, true);
                let span = if excl {
                    diff_hi
                } else {
                    self.tm.arith(T_ADD, diff_hi, self.tm.int(Num::one(), W_INT, true), W_INT, true)
                };
                let runs = self.tm.cmp(pick(excl, T_LT, T_LE), wlo, whi);
                for l in 0..nl {
                    let lu = l as u32;
                    if lu == r.ind || bad_sc[l] || wcount[l] != 1 || entry_state[l] == NONE || path.state[l] == NONE {
                        continue;
                    }
                    let (lw, lsg) = self.ty_of(b.module, self.loc_ty(b, l));
                    if lw <= W_BOOL || lw > 64 || exact_w(lw) {
                        continue;
                    }
                    let (ok, c) = self.step_bound_def(b, &wcount, &sdef, &cdef, sdef[l], cdef[l], lu, lw, lsg, 0);
                    let v0 = entry_state[l];
                    let lv = path.state[l];
                    if !self.tm.is_int(v0) || !self.tm.is_int(lv) {
                        continue;
                    }
                    let wv0 = self.widened(v0, W_INT, true);
                    let wlv = self.widened(lv, W_INT, true);
                    if wv0 == NONE || wlv == NONE {
                        continue;
                    }
                    let (rlo, rhi) = Terms::range(lw, lsg);
                    if ok && c >= 0 && c <= 1024 {
                        let max_v = if c == 0 {
                            wv0
                        } else if c == 1 {
                            self.tm.arith(T_ADD, wv0, span, W_INT, true)
                        } else {
                            let cs = self.tm.arith(T_MUL, self.tm.int(wide(c), W_INT, true), span, W_INT, true);
                            self.tm.arith(T_ADD, wv0, cs, W_INT, true)
                        };
                        let fits = self.imp(runs, self.tm.cmp(T_LE, max_v, self.tm.int(rhi, W_INT, true)));
                        if !self.holds_within(entry_pc, fits, FACT_STEPS) {
                            continue;
                        }
                        let bound_j = if c == 0 {
                            wv0
                        } else {
                            let dj = self.tm.arith(T_SUB, wj, wlo, W_INT, true);
                            if c == 1 {
                                self.tm.arith(T_ADD, wv0, dj, W_INT, true)
                            } else {
                                let cj = self.tm.arith(T_MUL, self.tm.int(wide(c), W_INT, true), dj, W_INT, true);
                                self.tm.arith(T_ADD, wv0, cj, W_INT, true)
                            }
                        };
                        path.pc.push(self.tm.cmp(T_LE, wlv, bound_j));
                        loc_ub.insert(lu, max_v);
                        if sdef[l] != NONE {
                            let srv = b.rvalue(b.stmt(sdef[l]).rvalue);
                            if srv.kind == ir::RV_USE {
                                let sop = b.operand(srv.a);
                                if sop.kind != ir::OP_CONST && b.place(sop.data).proj_len == 0 {
                                    let rhs_l = b.place(sop.data).base;
                                    if !loc_ub.contains_key(&rhs_l) {
                                        loc_ub.insert(rhs_l, max_v);
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    if !has_nested && sdef[l] != NONE {
                        let step_k = self.acc_step_ub(
                            b,
                            entry_state,
                            &body_pc,
                            &wcount,
                            &sdef,
                            &cdef,
                            &loc_ub,
                            sdef[l],
                            lu,
                            NONE,
                            false,
                            NONE,
                            0,
                        );
                        if step_k != NONE {
                            let max_v = self.emit_acc_lin_bound(
                                entry_pc,
                                &mut path.pc,
                                runs,
                                wv0,
                                wlv,
                                wj,
                                wlo,
                                span,
                                step_k,
                                rlo,
                                rhi,
                            );
                            if max_v != NONE {
                                loc_ub.insert(lu, max_v);
                            }
                        }
                    }
                }
                for l in 0..nl {
                    let lu = l as u32;
                    if arr_bad[l] || arr_wcount[l] == 0 || entry_state[l] == NONE || path.state[l] == NONE {
                        continue;
                    }
                    let (am, at) = self.resolve(b.module, self.loc_ty(b, l));
                    let ay = *self.ast_of(am).type_at(at);
                    if ay.kind != TypeKind::TYPE_ARRAY {
                        continue;
                    }
                    let (ew, esg) = self.ty_of(am, ay.as_data.arr.elem);
                    if ew <= W_BOOL || ew > 64 || exact_w(ew) {
                        continue;
                    }
                    let mut all_ind = arr_widx_kind[l] == 1 && self.resolve_copy_loc(b, &wcount, &sdef, arr_widx_val[l]) == r.ind;
                    if !all_ind && arr_widx_kind[l] == 3 {
                        all_ind = true;
                        for j in 0..lblocks.len() {
                            let bi = lblocks[j];
                            if ir::in_blocks(&self.cblocks, bi) {
                                continue;
                            }
                            let bb = b.block(bi);
                            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                                let st = b.stmt(sid);
                                if st.kind != ir::ST_ASSIGN {
                                    continue;
                                }
                                let pl = b.place(st.place);
                                if pl.base != lu || pl.proj_len != 1 {
                                    continue;
                                }
                                let pj0 = b.proj(pl.proj_start);
                                if pj0.kind != ir::PJ_INDEX_OP {
                                    all_ind = false;
                                    break;
                                }
                                let iop = b.operand(pj0.data);
                                if iop.kind == ir::OP_CONST || b.place(iop.data).proj_len != 0 || self.resolve_copy_loc(
                                    b,
                                    &wcount,
                                    &sdef,
                                    b.place(iop.data).base,
                                ) != r.ind {
                                    all_ind = false;
                                    break;
                                }
                            }
                            if !all_ind {
                                break;
                            }
                        }
                    }
                    if all_ind {
                        let key_i = self.index_key(j_new);
                        let v_ent = self.sel(entry_state[l], key_i, ew, esg);
                        let v_hdr = self.sel(path.state[l], key_i, ew, esg);
                        path.pc.push(self.tm.cmp(T_EQ, v_hdr, v_ent));
                    }
                    if !has_nested && arr_wcount[l] == 1 && arr_wsid[l] != NONE && (arr_widx_kind[l] == 1 || arr_widx_kind[l] == 2) {
                        let is_c = arr_widx_kind[l] == 2;
                        let mut iv = arr_widx_val[l];
                        let mut key_idx = NONE;
                        if is_c {
                            key_idx = self.tm.int(wide(iv), 64, false);
                        } else {
                            iv = self.resolve_copy_loc(b, &wcount, &sdef, iv);
                            if iv as usize < nl && wcount[iv as usize] == 0 && !bad_sc[iv as usize] && entry_state[iv as usize] != NONE {
                                key_idx = self.index_key(entry_state[iv as usize]);
                            }
                        }
                        if key_idx != NONE {
                            let step_k = self.acc_step_ub(
                                b,
                                entry_state,
                                &body_pc,
                                &wcount,
                                &sdef,
                                &cdef,
                                &loc_ub,
                                arr_wsid[l],
                                NONE,
                                lu,
                                is_c,
                                iv,
                                0,
                            );
                            if step_k != NONE {
                                let v0 = self.sel(entry_state[l], key_idx, ew, esg);
                                let lv = self.sel(path.state[l], key_idx, ew, esg);
                                if self.tm.is_int(v0) && self.tm.is_int(lv) {
                                    let wv0 = self.widened(v0, W_INT, true);
                                    let wlv = self.widened(lv, W_INT, true);
                                    if wv0 != NONE && wlv != NONE {
                                        let (rlo, rhi) = Terms::range(ew, esg);
                                        let _ = self.emit_acc_lin_bound(
                                            entry_pc,
                                            &mut path.pc,
                                            runs,
                                            wv0,
                                            wlv,
                                            wj,
                                            wlo,
                                            span,
                                            step_k,
                                            rlo,
                                            rhi,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Phase 4: when the loop writes memory (`event`), infer slice-only store framing and element preservation.
        let ep1 = path.state[path.state.len() - 1];
        if event {
            let mut only_slice_writes = true;
            let mut elem_w: u16 = 0;
            let mut elem_sg = false;
            let mut ref_slice = Map::<u32, u32>::new();
            let mut stores = Vector::<u32>::new();
            for j in 0..lblocks.len() {
                let bi = lblocks[j];
                if ir::in_blocks(&self.cblocks, bi) {
                    continue;
                }
                let bb = b.block(bi);
                let t = bb.term;
                if t.kind == ir::TM_DROP {
                    only_slice_writes = false;
                    break;
                }
                if t.kind == ir::TM_CALL {
                    let k = self.sq_kind(b, b.module, &t);
                    let quiet = k == VK_LEN || k == VK_SPTR || k == VK_SLEN || k == VK_INDEX || k == VK_SINDEX || k == VK_SHARE || k == VK_RANGE || k == SQ_VIEW;
                    let ghost = self.is_ghost(t.callee);
                    let st_w = (self.has_st_inv || self.st_list.len() != 0) && self.may_write_static(b, &t);
                    let pure = !ghost && !self.may_write(b, &t) && !st_w;
                    if k == VK_SINDEX_MUT {
                        if t.dests_len != 1 || t.args_len < 2 {
                            only_slice_writes = false;
                            break;
                        }
                        let dpl = b.place(b.dest_arg(t.dests_start as usize));
                        let op0 = b.operand(b.oper_arg(t.args_start as usize));
                        if dpl.proj_len != 0 || op0.kind == ir::OP_CONST || b.place(op0.data).proj_len != 0 {
                            only_slice_writes = false;
                            break;
                        }
                        let mut sl = b.place(op0.data).base;
                        if sl as usize < sdef.len() && sdef[sl as usize] != NONE {
                            let r0 = b.rvalue(b.stmt(sdef[sl as usize]).rvalue);
                            if r0.kind == ir::RV_REF && b.place(r0.a).proj_len == 0 {
                                sl = b.place(r0.a).base;
                            }
                        }
                        let (is_sl, is_mut, em, et) = self.slice_ty_info(b.module, self.loc_ty(b, sl as usize));
                        if !is_sl || !is_mut || et == TYPE_NONE {
                            only_slice_writes = false;
                            break;
                        }
                        let (ew, esg) = self.ty_of(em, et);
                        if ew <= W_BOOL || ew > 64 || exact_w(ew) {
                            only_slice_writes = false;
                            break;
                        }
                        if elem_w == 0 {
                            elem_w = ew;
                            elem_sg = esg;
                        } else if elem_w != ew || elem_sg != esg {
                            only_slice_writes = false;
                            break;
                        }
                        ref_slice.insert(dpl.base, sl);
                    } else if !(quiet || ghost || pure) {
                        only_slice_writes = false;
                        break;
                    }
                }
            }
            if only_slice_writes {
                for j in 0..lblocks.len() {
                    let bi = lblocks[j];
                    if ir::in_blocks(&self.cblocks, bi) {
                        continue;
                    }
                    let bb = b.block(bi);
                    for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                        let st = b.stmt(sid);
                        if st.kind != ir::ST_ASSIGN {
                            continue;
                        }
                        let rv = b.rvalue(st.rvalue);
                        let simd_w = rv.kind == ir::RV_SIMD && (ir::simd_op(rv.c).effect == ir::SM_WRITE || ir::simd_op(
                            rv.c,
                        ).effect == ir::SM_WRITE_LANES);
                        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) || simd_w {
                            only_slice_writes = false;
                            break;
                        }
                        let pl = b.place(st.place);
                        if self.has_deref(b, &pl, 0) {
                            if pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF {
                                let mut rb = pl.base;
                                let mut hop: u32 = 0;
                                while hop < 8 && !ref_slice.contains_key(&rb) && rb as usize < sdef.len() && sdef[rb as usize] != NONE {
                                    let rr = b.rvalue(b.stmt(sdef[rb as usize]).rvalue);
                                    if rr.kind == ir::RV_USE {
                                        let rop = b.operand(rr.a);
                                        if rop.kind != ir::OP_CONST && b.place(rop.data).proj_len == 0 {
                                            rb = b.place(rop.data).base;
                                            hop += 1;
                                            continue;
                                        }
                                    }
                                    break;
                                }
                                if ref_slice.contains_key(&rb) {
                                    stores.push(sid);
                                } else {
                                    only_slice_writes = false;
                                    break;
                                }
                            } else {
                                only_slice_writes = false;
                                break;
                            }
                        } else if pl.proj_len == 1 && (b.proj(pl.proj_start).kind == ir::PJ_INDEX_OP || b.proj(
                            pl.proj_start,
                        ).kind == ir::PJ_INDEX_CONST) {
                            let (is_sl, is_mut, em, et) = self.slice_ty_info(b.module, self.loc_ty(b, pl.base as usize));
                            if is_sl && is_mut && et != TYPE_NONE {
                                let (ew, esg) = self.ty_of(em, et);
                                if ew <= W_BOOL || ew > 64 || exact_w(ew) {
                                    only_slice_writes = false;
                                    break;
                                }
                                if elem_w == 0 {
                                    elem_w = ew;
                                    elem_sg = esg;
                                } else if elem_w != ew || elem_sg != esg {
                                    only_slice_writes = false;
                                    break;
                                }
                                stores.push(sid);
                            }
                        }
                    }
                    if !only_slice_writes {
                        break;
                    }
                }
            }
            if only_slice_writes && elem_w != 0 && stores.len() > 0 {
                for r2 in 0..b.ranges.len() {
                    let rg2 = b.ranges[r2];
                    if rg2.head == h || !lblocks.contains(&rg2.head) {
                        continue;
                    }
                    self.fx.loop_scan(rg2.head);
                    let in_blks = self.fx.lblocks.clone();
                    let excl2 = self.range_exclusive(b, r2 as u32);
                    let mut hi2 = NONE;
                    let ity2 = b.local(rg2.ind).ty;
                    if rg2.end_pl != ir::IR_NONE {
                        let epl = b.place(rg2.end_pl);
                        if epl.proj_len == 0 {
                            let el = epl.base as usize;
                            if el < wcount.len() && wcount[el] == 0 && entry_state[el] != NONE && self.tm.is_int(
                                entry_state[el],
                            ) {
                                hi2 = self.widened(entry_state[el], W_INT, true);
                            } else if el < wcount.len() && wcount[el] == 1 {
                                hi2 = self.loop_def_ub(
                                    b,
                                    entry_state,
                                    &body_pc,
                                    &wcount,
                                    &sdef,
                                    &cdef,
                                    &loc_ub,
                                    sdef[el],
                                    cdef[el],
                                    0,
                                );
                            }
                        }
                    } else if rg2.end_k != ir::IR_NONE {
                        let c = self.constant(b, b.module, rg2.end_k, ity2);
                        if self.tm.is_int(c) {
                            hi2 = self.widened(c, W_INT, true);
                        }
                    }
                    if hi2 == NONE {
                        continue;
                    }
                    let mut lo2 = NONE;
                    let mut lo2_n: u32 = 0;
                    for q in 0..lblocks.len() {
                        let bi = lblocks[q];
                        if ir::in_blocks(&self.cblocks, bi) || in_blks.contains(&bi) {
                            continue;
                        }
                        let bb = b.block(bi);
                        for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                            let st = b.stmt(sid);
                            if st.kind == ir::ST_ASSIGN && b.place(st.place).proj_len == 0 && b.place(st.place).base == rg2.ind {
                                lo2_n += 1;
                                let rv = b.rvalue(st.rvalue);
                                if rv.kind == ir::RV_USE {
                                    let op = b.operand(rv.a);
                                    if op.kind == ir::OP_CONST {
                                        let c = self.constant(b, b.module, op.data, op.ty);
                                        if self.tm.is_int(c) {
                                            lo2 = self.widened(c, W_INT, true);
                                        }
                                    } else if b.place(op.data).proj_len == 0 {
                                        let lb = b.place(op.data).base as usize;
                                        if lb < wcount.len() && wcount[lb] == 0 && entry_state[lb] != NONE && self.tm.is_int(
                                            entry_state[lb],
                                        ) {
                                            lo2 = self.widened(entry_state[lb], W_INT, true);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if lo2_n != 1 || lo2 == NONE {
                        continue;
                    }
                    if !loc_ub.contains_key(&rg2.ind) {
                        let ind2_ub = if excl2 {
                            self.tm.arith(T_SUB, hi2, self.tm.int(Num::one(), W_INT, true), W_INT, true)
                        } else {
                            hi2
                        };
                        loc_ub.insert(rg2.ind, ind2_ub);
                    }
                    let mut in_wc = Vector::<u32>::with_capacity(nl);
                    in_wc.resize_default(nl);
                    let mut in_sd = Vector::<u32>::with_capacity(nl);
                    in_sd.assign_fill(nl, NONE);
                    let mut in_cd = Vector::<u32>::with_capacity(nl);
                    in_cd.assign_fill(nl, NONE);
                    let mut out_wc = Vector::<u32>::with_capacity(nl);
                    out_wc.resize_default(nl);
                    let mut out_sd = Vector::<u32>::with_capacity(nl);
                    out_sd.assign_fill(nl, NONE);
                    let mut out_cd = Vector::<u32>::with_capacity(nl);
                    out_cd.assign_fill(nl, NONE);
                    for q in 0..lblocks.len() {
                        let bi = lblocks[q];
                        if ir::in_blocks(&self.cblocks, bi) {
                            continue;
                        }
                        let inside = in_blks.contains(&bi);
                        let bb = b.block(bi);
                        for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                            let st = b.stmt(sid);
                            if st.kind == ir::ST_ASSIGN && b.place(st.place).proj_len == 0 {
                                let lb = b.place(st.place).base as usize;
                                if lb < nl {
                                    if inside {
                                        in_wc.set(lb, in_wc[lb] + 1);
                                        in_sd.set(lb, pick(in_wc[lb] == 1, sid, NONE));
                                    } else {
                                        out_wc.set(lb, out_wc[lb] + 1);
                                        out_sd.set(lb, pick(out_wc[lb] == 1, sid, NONE));
                                    }
                                }
                            }
                        }
                        let t = bb.term;
                        if t.kind == ir::TM_CALL && t.dests_len == 1 {
                            let dpl = b.place(b.dest_arg(t.dests_start as usize));
                            if dpl.proj_len == 0 && dpl.base as usize < nl {
                                let db = dpl.base as usize;
                                if inside {
                                    in_wc.set(db, in_wc[db] + 1);
                                    in_cd.set(db, pick(in_wc[db] == 1, bi, NONE));
                                } else {
                                    out_wc.set(db, out_wc[db] + 1);
                                    out_cd.set(db, pick(out_wc[db] == 1, bi, NONE));
                                }
                            }
                        }
                    }
                    let diff2 = self.tm.arith(T_SUB, hi2, lo2, W_INT, true);
                    let span2 = if excl2 {
                        diff2
                    } else {
                        self.tm.arith(T_ADD, diff2, self.tm.int(Num::one(), W_INT, true), W_INT, true)
                    };
                    for l in 0..nl {
                        let lu = l as u32;
                        if lu == rg2.ind || bad_sc[l] || in_wc[l] != 1 || out_wc[l] != 1 || loc_ub.contains_key(&lu) {
                            continue;
                        }
                        let (lw, lsg) = self.ty_of(b.module, self.loc_ty(b, l));
                        if lw <= W_BOOL || lw > 64 || exact_w(lw) {
                            continue;
                        }
                        let (ok_step, c) = self.step_bound_def(
                            b,
                            &in_wc,
                            &in_sd,
                            &in_cd,
                            in_sd[l],
                            in_cd[l],
                            lu,
                            lw,
                            lsg,
                            0,
                        );
                        if !ok_step || c < 0 || c > 1024 {
                            continue;
                        }
                        let u_init = self.loop_def_ub(
                            b,
                            entry_state,
                            &body_pc,
                            &wcount,
                            &sdef,
                            &cdef,
                            &loc_ub,
                            out_sd[l],
                            out_cd[l],
                            0,
                        );
                        if u_init == NONE {
                            continue;
                        }
                        let max_v = if c == 0 {
                            u_init
                        } else if c == 1 {
                            self.tm.arith(T_ADD, u_init, span2, W_INT, true)
                        } else {
                            let cs = self.tm.arith(T_MUL, self.tm.int(wide(c), W_INT, true), span2, W_INT, true);
                            self.tm.arith(T_ADD, u_init, cs, W_INT, true)
                        };
                        let (_rlo, rhi) = Terms::range(lw, lsg);
                        let runs2 = self.tm.cmp(pick(excl2, T_LT, T_LE), lo2, hi2);
                        let fits = self.imp(runs2, self.tm.cmp(T_LE, max_v, self.tm.int(rhi, W_INT, true)));
                        if self.holds_within(&body_pc, fits, FACT_STEPS) {
                            loc_ub.insert(lu, max_v);
                            if in_sd[l] != NONE {
                                let srv = b.rvalue(b.stmt(in_sd[l]).rvalue);
                                if srv.kind == ir::RV_USE {
                                    let sop = b.operand(srv.a);
                                    if sop.kind != ir::OP_CONST && b.place(sop.data).proj_len == 0 {
                                        let rhs_l = b.place(sop.data).base;
                                        if !loc_ub.contains_key(&rhs_l) {
                                            loc_ub.insert(rhs_l, max_v);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                self.fx.lblocks = lblocks.clone();
                let mut cands = Vector::<u32>::new();
                let mut all_stores_ok = true;
                for q in 0..stores.len() {
                    let u = self.loop_def_ub(
                        b,
                        entry_state,
                        &body_pc,
                        &wcount,
                        &sdef,
                        &cdef,
                        &loc_ub,
                        stores[q],
                        NONE,
                        0,
                    );
                    if u == NONE {
                        all_stores_ok = false;
                        break;
                    }
                    if !cands.contains(&u) {
                        cands.push(u);
                    }
                }
                if all_stores_ok && cands.len() > 0 {
                    let ep0 = entry_state[entry_state.len() - 1];
                    let mut cands_sl = Vector::<u32>::new();
                    for l in 0..nl {
                        let lu = l as u32;
                        let (is_sl, is_mut, em, et) = self.slice_ty_info(b.module, self.loc_ty(b, l));
                        if !is_sl || !is_mut || et == TYPE_NONE || !slice_origins.contains_key(&lu) || path.state[l] == NONE {
                            continue;
                        }
                        let (ew, esg) = self.ty_of(em, et);
                        if ew != elem_w || esg != elem_sg {
                            continue;
                        }
                        cands_sl.push(lu);
                        if let Some(orig) = slice_origins.get(&lu) {
                            for q in 0..orig.len() {
                                let v0 = self.view_s(entry_state[orig[q] as usize], ep0);
                                if let Some(ub0) = self.view_ub.get(&v0) {
                                    if !cands.contains(ub0) {
                                        cands.push(*ub0);
                                    }
                                }
                            }
                        }
                    }
                    if cands_sl.len() > 0 {
                        let mut dom_b = NONE;
                        for ci in 0..cands.len() {
                            let cand = cands[ci];
                            let mut dom = true;
                            for cj in 0..cands.len() {
                                if ci != cj && !self.holds_within(
                                    entry_pc,
                                    self.tm.cmp(T_LE, cands[cj], cand),
                                    SPLIT_STEPS,
                                ) {
                                    dom = false;
                                    break;
                                }
                            }
                            if dom {
                                dom_b = cand;
                                break;
                            }
                        }
                        if dom_b == NONE {
                            let mut cur = cands[0];
                            for ci in 1..cands.len() {
                                cur = self.simd_minmax_lane(&mut path.pc, false, cur, cands[ci], W_INT, true);
                            }
                            dom_b = cur;
                        }
                        for si in 0..cands_sl.len() {
                            let sl = cands_sl[si];
                            let orig = slice_origins.get(&sl).unwrap().clone();
                            let mut entry_ok = true;
                            for q in 0..orig.len() {
                                let sv0 = entry_state[orig[q] as usize];
                                let v0 = self.view_s(sv0, ep0);
                                if let Some(ub0) = self.view_ub.get(&v0) {
                                    if *ub0 != dom_b && !self.holds_within(
                                        entry_pc,
                                        self.tm.cmp(T_LE, *ub0, dom_b),
                                        FACT_STEPS,
                                    ) {
                                        entry_ok = false;
                                        break;
                                    }
                                } else {
                                    let z0 = self.tm.int(Num::zero(), W_INT, true);
                                    let mut sk_ok = false;
                                    for pass in 0..2 {
                                        let sk = if pass == 0 {
                                            self.tm.var(W_INT, true)
                                        } else {
                                            self.tm.var(self.pw, false)
                                        };
                                        let g0 = self.tm.cmp(T_LE, z0, sk);
                                        let g1 = self.tm.cmp(T_LT, sk, self.seq_len(v0));
                                        let el = self.seq_at(v0, sk, elem_w, elem_sg);
                                        let wel = self.widened(el, W_INT, true);
                                        if wel == NONE {
                                            continue;
                                        }
                                        let mut pc2 = entry_pc.clone();
                                        pc2.push(g0);
                                        pc2.push(g1);
                                        if self.holds_within(&pc2, self.tm.cmp(T_LE, wel, dom_b), FACT_STEPS) {
                                            sk_ok = true;
                                            break;
                                        }
                                    }
                                    if !sk_ok {
                                        entry_ok = false;
                                        break;
                                    }
                                }
                            }
                            if entry_ok {
                                self.set_view_ub(path.state[sl as usize], ep1, elem_w, elem_sg, dom_b);
                            }
                        }
                    }
                }
            }
        }
        self.fx.lblocks.clear_copy();
        self.fx.lblocks.extend_copy(&lblocks);
        // Phase 5: emit monotone non-decreasing/non-increasing bounds for un-ranged single-step scalar counters.
        self.put_u32(lblocks);
        for l in 0..nl {
            let lu = l as u32;
            if bad_sc[l] || wcount[l] != 1 || loc_ub.contains_key(&lu) || entry_state[l] == NONE || path.state[l] == NONE {
                continue;
            }
            let (lw, lsg) = self.ty_of(b.module, self.loc_ty(b, l));
            if lw <= W_BOOL || lw > 64 || exact_w(lw) {
                continue;
            }
            let src_sl = self.slice_read_origin(b, &wcount, &sdef, &cdef, lu, 0);
            if src_sl == NONE || src_sl as usize >= nl || path.state[src_sl as usize] == NONE {
                continue;
            }
            let v1 = self.view_s(path.state[src_sl as usize], ep1);
            if let Some(ub) = self.view_ub.get(&v1) {
                let ub_t = *ub;
                let v0 = entry_state[l];
                let lv = path.state[l];
                if self.tm.is_int(v0) && self.tm.is_int(lv) {
                    let wv0 = self.widened(v0, W_INT, true);
                    let wlv = self.widened(lv, W_INT, true);
                    if wv0 != NONE && wlv != NONE && self.holds_within(
                        entry_pc,
                        self.tm.cmp(T_LE, wv0, ub_t),
                        FACT_STEPS,
                    ) {
                        path.pc.push(self.tm.cmp(T_LE, wlv, ub_t));
                    }
                }
            }
        }
        self.put_u32(arr_wcount);
        self.put_u32(arr_wsid);
        self.put_u32(arr_widx_val);
        self.put_u32(wcount);
        self.put_u32(sdef);
        self.put_u32(cdef);
    }

    // Executes one CFG basic block (`path.blk`) on `path`: installs per-path escape/view/link state,
    // steps every statement (`statement_in`), handles `TM_CALL`/`TM_DROP` effects, flushes dirty mutable
    // invariants, and forks or enqueues successor paths on the block terminator (`GOTO`/`ASSERT`/`SWITCH`/`RETURN`).
    fn run_block(self: &mut Self, b: &ir::CoreBody, mut path: Path) {
        self.links = replace(&mut path.links, Vector::<u64>::new());
        self.esc = replace(&mut path.esc, Vector::<u32>::new());
        self.aesc = replace(&mut path.aesc, Vector::<u32>::new());
        self.pend = replace(&mut path.pend, Vector::<u64>::new());
        self.views = replace(&mut path.views, Vector::<u64>::new());
        self.copen = replace(&mut path.copen, Vector::<u64>::new());
        self.ov = path.ov;
        self.in_ghost = self.ghost_fn || self.gblk[path.blk as usize];
        self.in_static = path.blk as usize < self.sblk.len() && self.sblk[path.blk as usize];
        self.ghost_blk = self.in_ghost;
        let bb = b.block(path.blk);
        let ovf = self.ovf;
        self.mi_dirty = replace(&mut path.mi, Vector::<u32>::new());
        self.mi_fresh = replace(&mut path.fresh, Vector::<u32>::new());
        self.mi_wrote = replace(&mut path.wrote, Vector::<u32>::new());
        self.mi_lds.clear_copy();
        if self.facts_on && !self.refining && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && path.blk == self.after_req_blk {
            for l in b.returns..b.returns + b.args {
                let fw = self.float_w(b.module, b.local(l).ty);
                if fw != 0 && l < 0x00FFFFFF && path.state[l as usize] != NONE {
                    self.note_float_facts(ir::FACT_FLOAT_LOCAL, l, &path.pc, path.state[l as usize], fw);
                } else if l < 0x00FFFFFF && path.state[l as usize] != NONE {
                    self.note_simd_float_facts(
                        b.module,
                        b.local(l).ty,
                        ir::FACT_FLOAT_LOCAL,
                        l,
                        &path.pc,
                        path.state[l as usize],
                    );
                }
            }
        }
        // Phase 1: execute all statements in `bb`, invalidating broken aliasing links along assignments.
        for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
            if self.links.len() != 0 {
                let st = b.stmt(sid);
                if st.kind == ir::ST_ASSIGN {
                    self.end_links(b, st.place);
                    let rv = b.rvalue(st.rvalue);
                    if tcl::rv_place(&rv) {
                        self.end_links(b, rv.a);
                    }
                    let mut ops = self.take_u32();
                    tcl::rv_operands(b, &rv, &mut ops);
                    for k in 0..ops.len() {
                        let op = b.operand(ops[k]);
                        if op.kind != ir::OP_CONST {
                            self.end_links(b, op.data);
                        }
                    }
                    self.copied_links(b, &mut path.state, &ops);
                    self.put_u32(ops);
                }
            }
            self.statement(b, b.module, &mut path.state, &mut path.pc, sid, false, ovf);
            self.payload_moved(b, &mut path.state, sid);
        }
        let t = bb.term;
        let me = path.blk;
        let acall = t.kind == ir::TM_CALL && self.alloc_call(t.callee) != AK_NONE;
        if acall {
            self.mi_alloc_open(b, &mut path, &t);
        }
        let carry = acall || (t.kind == ir::TM_GOTO || t.kind == ir::TM_SWITCH) && !self.to_header(b, &t);
        if self.mi_dirty.len() != 0 && !carry {
            let sp = if t.span.end > t.span.start {
                t.span
            } else {
                self.ast_of(b.module).at_const(b.owner.node).span
            };
            self.mi_close(b, &path.state, &mut path.pc, sp);
        }
        // Phase 2: apply call/drop terminator side effects and check pending mutable-invariant writes.
        if t.kind == ir::TM_CALL {
            self.call(b, &mut path, &t);
            if self.copen.len() != 0 {
                self.chain_close(path.blk);
            }
        } else if t.kind == ir::TM_DROP {
            self.begin_ov_step(b, &path.state);
            let dty = b.place(t.a).ty;
            let pl = b.place(t.a);
            let dead = pick(pl.proj_len == 0, pl.base, NONE);
            if !self.ghost_fn && self.inv_here(b.module, dty) {
                let dv = self.read_place(b, b.module, &mut path.state, t.a, false);
                self.own_check(&mut path.pc, t.span);
                let f = self.inv_need(
                    b,
                    &path.state,
                    &path.pc,
                    dty,
                    dv,
                    INV_SUB_DROP_VAL << INV_SUB_SHIFT | t.span.start as u64,
                    t.span,
                    "at this drop",
                );
                self.clear_ov_take();
                self.ov_name(f, 0);
                if self.ov_take.len() != 0 || self.ov_take_sh.len() != 0 {
                    let mut tk0 = self.take_u32();
                    tk0.extend_copy(&self.ov_take);
                    self.lent_take(b, &path.state, &mut path.pc, &tk0, t.span);
                    self.put_u32(tk0);
                }
                self.ov_remove();
            }
            if self.inv_locs.len() != 0 {
                let (ust, uskip) = self.overwrite_state(b, &path.state, &t, dead);
                let fs = self.inv_unwind(
                    b,
                    &ust,
                    &path.pc,
                    INV_SUB_DROP_UNWIND << INV_SUB_SHIFT | t.span.start as u64,
                    t.span,
                    "where this drop may panic",
                    uskip,
                );
                Self::inv_proved(&mut path.pc, &fs);
            }
            let ep0 = path.state[path.state.len() - 1];
            let elem = self.owned_elem(b, &pl);
            let skip = pick(pl.proj_len == 0 && self.owns(b.module, b.local(pl.base).ty) || elem, 0u64, ~0u64);
            let fr0 = self.fr_base.len();
            let ovd = self.ov;
            let (framed, fr_st) = self.frame_drop(b, &mut path.state, &pl, dty);
            self.keep_own = elem;
            self.ev_spare = ~self.drv[pl.base as usize];
            self.mem_event(b, b.module, &mut path.state);
            self.ev_spare = 0;
            self.keep_own = false;
            if framed {
                self.frame_rec(path.state[path.state.len() - 1], ep0, ovd, fr0, fr_st);
            }
            self.keep_param_views(b, b.module, &path.state, ep0, skip);
            if elem {
                let ev = self.fresh(b.module, pl.ty);
                self.write_place(b, b.module, &mut path.state, t.a, ev, false);
            }
            if !self.ghost_fn {
                self.uw_reach = self.drv[pl.base as usize];
                self.inv_resume(b, &mut path, INV_SUB_DROP_UNWIND << INV_SUB_SHIFT | t.span.start as u64, dead, true);
                self.uw_reach = 0;
            }
            if dead != NONE && self.inv_locs.contains(&dead) {
                path.state.set(dead as usize, NONE);
            }
        }
        path.views = replace(&mut self.views, Vector::<u64>::new());
        path.links = replace(&mut self.links, Vector::<u64>::new());
        path.esc = replace(&mut self.esc, Vector::<u32>::new());
        path.aesc = replace(&mut self.aesc, Vector::<u32>::new());
        path.pend = replace(&mut self.pend, Vector::<u64>::new());
        path.copen = replace(&mut self.copen, Vector::<u64>::new());
        path.ov = self.ov;
        path.mi = replace(&mut self.mi_dirty, Vector::<u32>::new());
        path.fresh = replace(&mut self.mi_fresh, Vector::<u32>::new());
        // Phase 3: restore path vectors and dispatch control transfer (`TM_GOTO`/`TM_ASSERT`/`TM_SWITCH`/`TM_RETURN`/`TM_UNREACHABLE`).
        path.wrote = replace(&mut self.mi_wrote, Vector::<u32>::new());
        if t.kind == ir::TM_GOTO {
            self.enter(b, path, me, t.t0);
        } else if t.kind == ir::TM_DROP {
            self.enter(b, path, me, t.t0);
        } else if t.kind == ir::TM_ASSERT {
            let c = self.operand(b, b.module, &mut path.state, t.a, false);
            self.own_check(&mut path.pc, t.span);
            if !self.in_ghost && (!self.no_panic || self.pan_cond != NONE) {
                let fs = self.inv_unwind(
                    b,
                    &path.state,
                    &path.pc,
                    INV_SUB_ASSERT_UNWIND << INV_SUB_SHIFT | t.span.start as u64,
                    t.span,
                    "where this check may panic",
                    NONE,
                );
                Self::inv_proved(&mut path.pc, &fs);
            }
            let calc_step = t.sw_len == ir::ASSERT_CALC_STEP && t.args_len == 0;
            let mut assert_by = calc_step;
            if !assert_by {
                for j in 0..b.contracts.len() {
                    assert_by = assert_by || b.contracts[j].check == me && b.contracts[j].kind == CT_ASSERT;
                }
            }
            if calc_step {
                self.prove_calc_step(&path.pc, c, t.callee, t.span, me);
            } else if self.in_ghost {
                self.oblige_str(
                    &path.pc,
                    c,
                    OB_GHOST << 56 | me as u64,
                    t.span,
                    pick(assert_by, "cannot prove this 'assert'", "cannot prove that this check of ghost code holds"),
                    pick(assert_by, "", "ghost code never runs: each of its checks is an obligation"),
                );
            } else if self.no_panic && !assert_by {
                self.oblige_str(
                    &path.pc,
                    c,
                    OB_PANIC << 56 | 1 << 55 | me as u64,
                    t.span,
                    "cannot prove that this check holds",
                    NO_PANIC_NOTE,
                );
            }
            if !assert_by && !self.facts_only && !self.in_ghost && !self.refining && me < 0xFFFFF {
                self.note_check(true, ir::FACT_SW_DEAD | me << 8 | ir::FACT_ASSERT_ARM, &path.pc, c);
            }
            let nc = self.tm.not(c);
            if self.tm.is_false(c) || path.pc.contains(&nc) {
                self.put_path(path);
                return;
            }
            path.pc.push(c);
            self.enter(b, path, me, t.t0);
        } else if t.kind == ir::TM_SWITCH {
            let mut edges = self.take_u64();
            self.switch_edges(b, b.module, &mut path.state, &t, false, &mut edges);
            self.own_check(&mut path.pc, t.span);
            let mut live = self.take_u64();
            self.prop_prune(&path.pc, &edges, &mut live);
            let in_cut_loop = self.chunk_of[me as usize] != NONE || self.fx.rpo_of.len() > me as usize && self.fx.is_header(
                me,
            );
            let bb_me = b.block(me);
            let is_sp_c = bb_me.stmt_len != 0 && {
                let ls = b.stmt(bb_me.stmt_start + bb_me.stmt_len - 1);
                ls.kind == ir::ST_ASSIGN && b.rvalue(ls.rvalue).kind == ir::RV_INTRINSIC && b.rvalue(ls.rvalue).c == ir::IN_SAFEPOINT_C
            };
            if self.facts_on && !self.facts_only && !self.refining && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && !in_cut_loop && !is_sp_c && b.quants.len() == 0 && me < 0xFFFFF && t.sw_len <= 64 {
                self.sw_seen.insert(me);
                for ej in 0..edges.len() {
                    let arm_id = if ej < t.sw_len as usize {
                        ej as u32
                    } else {
                        ir::FACT_DFLT_ARM
                    };
                    let key = me << 8 | arm_id;
                    if self.sw_live.contains(&key) {
                        continue;
                    }
                    let mut in_live = false;
                    for lk in 0..live.len() {
                        if live[lk] == edges[ej] {
                            in_live = true;
                            break;
                        }
                    }
                    if !in_live {
                        continue;
                    }
                    let cond = (edges[ej] & 0xFFFFFFFFu64) as u32;
                    let ncond = self.tm.not(cond);
                    if !self.fact_holds(&path.pc, ncond, FACT_STEPS_ONLY, false) {
                        self.sw_live.insert(key);
                    }
                }
            }
            self.put_u64(edges);
            if live.len() == 0 {
                self.put_u64(live);
                self.put_path(path);
                return;
            }
            for j in 0..live.len() - 1 {
                let mut q = self.take_path_copy(&path);
                q.pc.push((live[j] & 0xFFFFFFFFu64) as u32);
                self.enter(b, q, me, (live[j] >> 32) as u32);
            }
            let e = live[live.len() - 1];
            self.put_u64(live);
            path.pc.push((e & 0xFFFFFFFFu64) as u32);
            self.enter(b, path, me, (e >> 32) as u32);
        } else if t.kind == ir::TM_CALL {
            if self.pdef.len() != 0 {
                self.ptr_split(b, path, me, &t);
            } else {
                self.enter(b, path, me, t.t0);
            }
        } else if t.kind == ir::TM_RETURN {
            let sp = if t.span.end > t.span.start {
                t.span
            } else {
                self.ast_of(b.module).at_const(b.owner.node).span
            };
            if self.refining {
                self.refine_return(b, &mut path, sp);
            }
            if !self.refining || self.refine_all {
                self.inv_return(b, &path, sp);
            }
            if self.facts_on && !self.refining && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && b.returns == 1 {
                let rfw = self.float_w(b.module, b.local(0).ty);
                if rfw != 0 {
                    let rv = self.local_val(b, b.module, &mut path.state, 0);
                    if rv != NONE {
                        self.note_float_facts(ir::FACT_FLOAT_LOCAL, 0, &path.pc, rv, rfw);
                    }
                } else {
                    let rv = self.local_val(b, b.module, &mut path.state, 0);
                    if rv != NONE {
                        self.note_simd_float_facts(b.module, b.local(0).ty, ir::FACT_FLOAT_LOCAL, 0, &path.pc, rv);
                    }
                }
            }
            if self.soft_check_k != 0 && self.soft_model != NONE {
                let ret = self.local_val(b, b.module, &mut path.state, 0);
                let eq0 = self.tm.cmp(T_EQ, ret, self.soft_model);
                let eq = if self.soft_exact || self.soft_model_w == 0 {
                    eq0
                } else {
                    let nr = self.float_class(FC_NAN, ret, self.soft_model_w, self.soft_model_fd);
                    let nm = self.float_class(FC_NAN, self.soft_model, self.soft_model_w, self.soft_model_fd);
                    self.tm.or(eq0, self.tm.and(nr, nm))
                };
                self.oblige(
                    &path.pc,
                    eq,
                    OB_ENSURES << 56 | self.soft_inst_tag << 32 | sp.start as u64,
                    sp,
                    String::from_str("cannot prove that this soft-float body matches the IEEE model"),
                    String::from_str("the body must agree with the trusted IEEE-754 SAT model on every encoding"),
                );
            }
            self.put_path(path);
        } else {
            self.put_path(path);
        }
    }

    fn bool_norm(self: &mut Self, t: u32) u32 {
        let x = self.tm.at(t);
        if x.op == T_EQ {
            if self.tm.is_true(x.a) {
                return x.b;
            }
            if self.tm.is_true(x.b) {
                return x.a;
            }
            if self.tm.is_false(x.a) {
                return self.tm.not(x.b);
            }
            if self.tm.is_false(x.b) {
                return self.tm.not(x.a);
            }
        } else if x.op == T_NE {
            if self.tm.is_true(x.a) {
                return self.tm.not(x.b);
            }
            if self.tm.is_true(x.b) {
                return self.tm.not(x.a);
            }
            if self.tm.is_false(x.a) {
                return x.b;
            }
            if self.tm.is_false(x.b) {
                return x.a;
            }
        }
        return NONE;
    }

    fn prop_add(self: &mut Self, known: &mut HashU32Set, list: &mut Vector<u32>, t: u32, depth: u32) {
        if depth > 8 || list.len() >= 512 || self.tm.is_true(t) {
            return;
        }
        let x = self.tm.at(t);
        if x.op == T_AND {
            self.prop_add(known, list, x.a, depth + 1);
            self.prop_add(known, list, x.b, depth + 1);
            return;
        }
        if !known.contains_key(&t) {
            known.insert(t, true);
            list.push(t);
        }
        let n = self.bool_norm(t);
        if n != NONE && !known.contains_key(&n) {
            known.insert(n, true);
            list.push(n);
        }
    }

    fn prop_false(self: &mut Self, known: &HashU32Set, t: u32, depth: u32) bool {
        if depth > 6 {
            return false;
        }
        if self.tm.is_false(t) {
            return true;
        }
        let nt = self.tm.not(t);
        if known.contains_key(&nt) {
            return true;
        }
        let n = self.bool_norm(t);
        if n != NONE {
            return self.prop_false(known, n, depth + 1);
        }
        let x = self.tm.at(t);
        if x.op == T_AND {
            return self.prop_false(known, x.a, depth + 1) || self.prop_false(known, x.b, depth + 1);
        }
        if x.op == T_OR {
            return self.prop_false(known, x.a, depth + 1) && self.prop_false(known, x.b, depth + 1);
        }
        return false;
    }

    fn prop_prune(self: &mut Self, pc: &Vector<u32>, edges: &Vector<u64>, live: &mut Vector<u64>) {
        let mut known = replace(&mut self.pp_known, HashU32Set::new());
        let mut list = replace(&mut self.pp_list, Vector::<u32>::new());
        let mut def_seen = replace(&mut self.pp_def_seen, HashU32Set::new());
        known.clear();
        list.clear_copy();
        def_seen.clear();
        for j in 0..pc.len() {
            self.prop_add(&mut known, &mut list, pc[j], 0);
        }
        for j in 0..edges.len() {
            let mut c = (edges[j] & 0xFFFFFFFFu64) as u32;
            if self.tm.at(c).op == T_NOT {
                c = self.tm.at(c).a;
            }
            if !self.tflag(c, TF_INV_TERM) && !def_seen.contains_key(&c) {
                def_seen.insert(c, true);
                if let Some(d) = self.def_of.get(&c) {
                    let df = self.defs[(*d) as usize];
                    self.prop_add(&mut known, &mut list, df, 0);
                }
            }
        }
        for _r in 0..6 {
            let n0 = list.len();
            for j in 0..n0 {
                let f = list[j];
                let fx = self.tm.at(f);
                if fx.op == T_CALL || fx.op == T_NOT && self.tm.at(fx.a).op == T_CALL {
                    let call = pick(fx.op == T_CALL, f, fx.a);
                    if !self.tflag(call, TF_INV_TERM) && !def_seen.contains_key(&call) {
                        def_seen.insert(call, true);
                        if let Some(d) = self.def_of.get(&call) {
                            let df = self.defs[(*d) as usize];
                            self.prop_add(&mut known, &mut list, df, 0);
                        }
                    }
                } else if fx.op == T_OR {
                    if self.prop_false(&known, fx.a, 0) {
                        self.prop_add(&mut known, &mut list, fx.b, 0);
                    } else if self.prop_false(&known, fx.b, 0) {
                        self.prop_add(&mut known, &mut list, fx.a, 0);
                    }
                } else if fx.op == T_EQ && self.tm.is_bool(fx.a) {
                    if known.contains_key(&fx.a) {
                        self.prop_add(&mut known, &mut list, fx.b, 0);
                    } else if known.contains_key(&fx.b) {
                        self.prop_add(&mut known, &mut list, fx.a, 0);
                    } else if self.prop_false(&known, fx.a, 0) {
                        let nb = self.tm.not(fx.b);
                        self.prop_add(&mut known, &mut list, nb, 0);
                    } else if self.prop_false(&known, fx.b, 0) {
                        let na = self.tm.not(fx.a);
                        self.prop_add(&mut known, &mut list, na, 0);
                    }
                }
            }
            if list.len() == n0 {
                break;
            }
        }
        for j in 0..edges.len() {
            let c = (edges[j] & 0xFFFFFFFFu64) as u32;
            if !self.prop_false(&known, c, 0) {
                live.push(edges[j]);
            }
        }
        self.pp_known = known;
        self.pp_list = list;
        self.pp_def_seen = def_seen;
    }
}
