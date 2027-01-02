// Core-to-LIR statements, terminators, drops, intrinsics, atomics, and function finish.
import lir::lower::types as *;
import lir::lower::body as *;
import lir::lower::expr as *;
import lir::lower::unit as *;
import lir::lower::wrappers as *;
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import ir::core as irc;
import ir::inline as inl;
import lexer::token as tok;
import lexer::token_type as tt;
import target::table as tgt;
import target::intrin as intrin;
import utils::opt_report as optr;
import lir::verify as lv;

extend Lower {
    pub(module) fn lower_block(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, blk: u32) bool {
        let bb = b.block_ref(blk);
        for k in 0..bb.stmt_len {
            let s = b.stmt_ref(bb.stmt_start + k);
            self.loc = self.loc_at(c, s.span.start);
            if !self.stmt(c, b, *s) {
                if self.dbg {
                    eprint("lir-debug at bb{} statement {}\n", blk, k);
                }
                return false;
            }
        }
        self.loc = self.loc_at(c, bb.term.span.start);
        self.fresh = NONE;
        if bb.stmt_len != 0 {
            let s = b.stmt_ref(bb.stmt_start + bb.stmt_len - 1);
            if s.kind == irc::ST_STORAGE_LIVE {
                self.fresh = s.a;
            }
        }
        let ok = self.term(c, b, blk, bb.term);
        if !ok && self.dbg {
            eprint("lir-debug at bb{} terminator\n", blk);
        }
        return ok;
    }

    pub(module) fn stmt(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, s: irc::Statement) bool {
        if s.kind == irc::ST_STORAGE_DEAD && s.a as usize < self.li.len() && self.li[s.a as usize].kind == LK_MEM && !self.dropped[s.a as usize] {
            self.dead_stores(self.li[s.a as usize].addr, self.escaped[s.a as usize]);
        }
        if s.kind != irc::ST_ASSIGN {
            return true;
        }
        let dbase = b.place(s.place).base as usize;
        if dbase < self.ti_pure.len() && (self.ti_pure[dbase] != NONE || self.ti_ref[dbase] != NONE) {
            return true;
        }
        let rv = b.rvalue(s.rvalue);
        if rv.kind == irc::RV_INTRINSIC {
            if rv.c == irc::IN_SAFEPOINT {
                self.tick(false);
                return true;
            }
            if rv.c == irc::IN_SAFEPOINT_C {
                let r = self.tick(true);
                let mut p = PlaceRef { kind: 0 };
                return self.place(c, b, s.place, &mut p) && self.write(c, p, r);
            }
            if rv.c == irc::IN_VOLATILE_STORE {
                return self.volatile_store(c, b, rv);
            }
            if rv.c == irc::IN_NT_STORE || rv.c == irc::IN_SIMD_STORE_NT {
                return self.nt_store(c, b, rv);
            }
            if rv.c == irc::IN_SIMD_STORE_INTERLEAVED {
                return self.simd_interleaved(c, b, rv, VNONE, false);
            }
            if rv.c == irc::IN_PREFETCH_READ || rv.c == irc::IN_PREFETCH_WRITE {
                let a = self.operand(c, b, b.oper_arg(rv.a as usize));
                if a == VNONE {
                    return false;
                }
                let mut loc: i64 = 3;
                if rv.b >= 2 {
                    let lop = b.operand(b.oper_arg((rv.a + 1) as usize));
                    if lop.kind == irc::OP_CONST && b.constant(lop.data).kind == irc::CK_INT {
                        loc = b.constant(lop.data).val;
                    }
                }
                let op = if rv.c == irc::IN_PREFETCH_READ {
                    switch loc {
                        0 => SYS_PREFETCH_RNTA,
                        1 => SYS_PREFETCH_R2,
                        2 => SYS_PREFETCH_R1,
                        _ => SYS_PREFETCH_R0,
                    }
                } else {
                    switch loc {
                        0 => SYS_PREFETCH_WNTA,
                        1 => SYS_PREFETCH_W2,
                        2 => SYS_PREFETCH_W1,
                        _ => SYS_PREFETCH_W0,
                    }
                };
                let _ = self.inst(O_SYS, T_NONE, op, a, VNONE, VNONE);
                return true;
            }
            if rv.c == irc::IN_SFENCE {
                let _ = self.inst(O_SYS, T_NONE, SYS_SFENCE, VNONE, VNONE, VNONE);
                return true;
            }
            if rv.c == irc::IN_ASM {
                return self.asm_stmt(c, b, rv);
            }
            if rv.c == irc::IN_VA_START || rv.c == irc::IN_VA_END {
                let a = self.place_addr(c, b, s.place);
                if a == VNONE {
                    return false;
                }
                let _ = self.inst(ast::pick(rv.c == irc::IN_VA_START, O_VASTART, O_VAEND), T_NONE, 0, a, VNONE, VNONE);
                return true;
            }
        }
        let pty = b.place(s.place).ty;
        let mut ti = TyI { cls: 0 };
        if pty == TYPE_NONE {
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, s.place, &mut p) || b.local(b.place(s.place).base).ty != TYPE_NONE {
                return self.fail("untyped-place");
            }
            ti = p.ti;
        } else if !self.ty(c, b.module, pty, &mut ti) {
            return false;
        }
        if ti.cls == VC_ZST {
            if rv.kind == irc::RV_SIMD && irc::simd_op(rv.c).effect != irc::SM_NONE {
                return self.simd(c, b, rv, ti, VNONE) != VNONE || self.err.len() == 0;
            }
            return true;
        }
        if rv.kind == irc::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == irc::OP_CONST && b.constant(op.data).kind == irc::CK_UNIT {
                return true;
            }
            if op.kind != irc::OP_CONST && op.ty != TYPE_NONE {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                if Lower::resolved(c, b.module, op.ty, &mut rm, &mut rt).kind == TypeKind::TYPE_NEVER {
                    return true;
                }
            }
        }
        if ti.cls == VC_SCALAR {
            self.hint = ti;
            let mut v = self.rvalue(c, b, s.rvalue, ti);
            if v == VNONE {
                return self.fail("rvalue-value");
            }
            let st = if rv.kind == irc::RV_USE {
                Lower::op_ty(b, rv.a)
            } else {
                rv.target
            };
            v = self.fit(v, ti.mty, st != TYPE_NONE && Lower::signed(c, b.module, st));
            let mut p = PlaceRef { kind: 0 };
            return self.place(c, b, s.place, &mut p) && self.write(c, p, v);
        }
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, s.place, &mut p) {
            return false;
        }
        if p.kind != PR_MEM {
            return self.fail("memory-place");
        }
        if self.direct(b, s.place, s.rvalue) {
            return self.rvalue_into(c, b, s.rvalue, p.addr, ti, pty);
        }
        let t = self.new_slot(ti);
        if !self.rvalue_into(c, b, s.rvalue, t, ti, pty) {
            return false;
        }
        if !self.copy_small_agg(c, b.module, pty, p.addr, t, ti, false, p.packed, false) {
            self.memcpy(p.addr, t, ti.size);
        }
        return true;
    }

    const fn direct(self: &Self, b: &irc::CoreBody, pid: u32, rid: u32) bool {
        let pl = b.place(pid);
        if pl.proj_len != 0 || self.escaped[pl.base as usize] || self.li[pl.base as usize].kind != LK_MEM {
            return false;
        }
        let rv = b.rvalue(rid);
        if rv.kind == irc::RV_USE {
            return true;
        }
        let mut lo: u32 = 0;
        let mut n: u32 = 0;
        if rv.kind == irc::RV_AGGREGATE || rv.kind == irc::RV_CLOSURE {
            lo = rv.a;
            n = rv.b;
        } else if rv.kind == irc::RV_REPEAT || rv.kind == irc::RV_CAST || rv.kind == irc::RV_DYN {
            return !Lower::reads(b, rv.a, pl.base);
        } else if rv.kind == irc::RV_SLICE {
            return b.place(rv.a).base != pl.base;
        } else if rv.kind == irc::RV_BINARY {
            return !Lower::reads(b, rv.a, pl.base) && !Lower::reads(b, rv.b, pl.base);
        }
        for i in 0..n {
            let opid = b.oper_arg((lo + i) as usize);
            if opid != irc::IR_NONE && Lower::reads(b, opid, pl.base) {
                return false;
            }
        }
        return true;
    }

    const fn reads(b: &irc::CoreBody, opid: u32, l: u32) bool {
        let op = b.operand(opid);
        return op.kind != irc::OP_CONST && b.place(op.data).base == l;
    }

    fn tick(self: &mut Self, cancel: bool) Value {
        if self.spc == NONE {
            return self.iconst(T_I32, 0);
        }
        let n = self.read_var(self.spc, self.cur);
        let step = self.iconst(T_I32, TICK_STEP);
        let m = self.arith(O_SUB, n, step);
        self.write_var(self.spc, m);
        let z = self.zero(T_I32);
        let r = if cancel {
            let t = self.new_slot(TyI { cls: VC_SCALAR, mty: T_I32, size: 4, align: 4 });
            self.store(z, t, 0, false);
            t
        } else {
            VNONE
        };
        let hit = self.icmp(C_EQ, m, z);
        let cold = self.block();
        self.b.blocks.index_mut(cold as usize).flags = BLOCK_UNLIKELY;
        let join = self.block();
        self.br(hit, cold, join);
        self.b.begin(cold);
        let none: []Value = [];
        let nt: []u32 = [];
        let _ = self.call_sym("__sc_preempt_check", none, nt, T_I32);
        if cancel {
            let cr = self.call_sym("__sc_cancel_tick", none, nt, T_I32);
            self.store(cr, r, 0, false);
        }
        self.jmp(join);
        self.b.begin(join);
        if !cancel {
            return z;
        }
        let rv = self.load(T_I32, r, 0, false);
        self.tick_val = rv;
        return rv;
    }
}

extend Lower {
    fn goto(self: &mut Self, to: u32) {
        let e = self.edge(self.lblk[to as usize], self.cur, to);
        let _ = self.inst(O_JMP, T_NONE, 0, e, VNONE, VNONE);
    }

    pub(module) fn term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, blk: u32, t: irc::Terminator) bool {
        let k = t.kind;
        if k == irc::TM_GOTO {
            self.goto(t.t0);
            return true;
        }
        if k == irc::TM_SWITCH {
            return self.switch_term(c, b, t);
        }
        if k == irc::TM_CALL {
            return self.call_term(c, b, t);
        }
        if k == irc::TM_RETURN {
            return self.ret(c, b, t);
        }
        if k == irc::TM_DROP {
            if !self.drop_term(c, b, t) {
                return false;
            }
            self.goto(t.t0);
            return true;
        }
        if k == irc::TM_ASSERT {
            return self.assert_term(c, b, t);
        }
        if k == irc::TM_UNREACHABLE {
            self.abort();
            return true;
        }
        let _ = blk;
        return self.fail("terminator");
    }

    fn abort(self: &mut Self) {
        let none: []Value = [];
        let nt: []u32 = [];
        let _ = self.call_sym("abort", none, nt, T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
    }

    fn returns_past(self: &mut Self, b: &irc::CoreBody, from: u32, not: u32) bool {
        if self.ls.rp_seen.len() < b.blocks_len() {
            fill(&mut self.ls.rp_seen, b.blocks_len(), false);
        }
        self.ls.rp_work.truncate(0);
        self.ls.rp_work.push(from);
        self.ls.rp_seen[from as usize] = true;
        let mut found = false;
        let mut at: usize = 0;
        while at < self.ls.rp_work.len() && !found {
            let k = self.ls.rp_work[at];
            at += 1;
            found = b.block(k).term.kind == irc::TM_RETURN;
            for e in self.sat[k as usize]..self.sat[k as usize + 1] {
                let x = self.sl[e as usize];
                if !self.ls.rp_seen[x as usize] && (k != self.cur || x != not) {
                    self.ls.rp_seen[x as usize] = true;
                    self.ls.rp_work.push(x);
                }
            }
        }
        for q in 0..self.ls.rp_work.len() {
            self.ls.rp_seen[self.ls.rp_work[q] as usize] = false;
        }
        return found;
    }

    fn switch_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let mut v = self.operand(c, b, t.a);
        if v == VNONE {
            return self.fail("switch-operand");
        }
        if self.vty(v) == T_PTR {
            v = self.int_to(v, self.ptr_int(), false);
        }
        let ty = b.operand(t.a).ty;
        if t.sw_len == 1 && ty != TYPE_NONE && Lower::builtin(c, b.module, ty) == BuiltinType::BT_BOOL {
            let pr = b.switch_pair(t.sw_start as usize);
            let to = pr as u32;
            let ec = self.edge(self.lblk[to as usize], self.cur, to);
            let ed = self.edge(self.lblk[t.t0 as usize], self.cur, t.t0);
            let (yes, no) = if pr >> 32 == 0 {
                (t.t0, to)
            } else {
                (to, t.t0)
            };
            let mut rare = NONE;
            for q in 0..self.hints.len() {
                if (self.hints[q] >> 1) as u32 == v {
                    let (r, warm) = if (self.hints[q] & 1) != 0 {
                        (no, yes)
                    } else {
                        (yes, no)
                    };
                    if yes != no && self.lblk[r as usize] != NONE && self.returns_past(b, warm, r) {
                        rare = r;
                    }
                    break;
                }
            }
            let mut own = NONE;
            if rare != NONE && self.npred[rare as usize + 1] - self.npred[rare as usize] == 1 {
                self.b.blocks.index_mut(self.lblk[rare as usize] as usize).flags |= BLOCK_UNLIKELY;
            } else if rare != NONE {
                own = self.block();
                self.b.blocks.index_mut(own as usize).flags = BLOCK_UNLIKELY;
            }
            let (bc, bd) = if own == NONE {
                (ec, ed)
            } else if rare == to {
                (self.edge(own, NONE, NONE), ed)
            } else {
                (ec, self.edge(own, NONE, NONE))
            };
            if pr >> 32 == 0 {
                let _ = self.inst(O_BR, T_NONE, 0, v, bd, bc);
            } else {
                let _ = self.inst(O_BR, T_NONE, 0, v, bc, bd);
            }
            if own != NONE {
                self.b.begin(own);
                let _ = self.inst(O_JMP, T_NONE, 0, ast::pick(rare == to, ec, ed), VNONE, VNONE);
            }
            return true;
        }
        let signed = ty != TYPE_NONE && Lower::signed(c, b.module, ty);
        if t.sw_len == 1 {
            let pr = b.switch_pair(t.sw_start as usize);
            let mut cv = (pr >> 32) as i64;
            if cv >= 2147483648 && signed {
                cv -= 4294967296;
            }
            let to = pr as u32;
            let ec = self.edge(self.lblk[to as usize], self.cur, to);
            let ed = self.edge(self.lblk[t.t0 as usize], self.cur, t.t0);
            let eq = if cv == 1 && v == self.tick_val {
                self.icmp(C_NE, v, self.iconst(self.vty(v), 0))
            } else {
                self.icmp(C_EQ, v, self.iconst(self.vty(v), cv as u64))
            };
            let _ = self.inst(O_BR, T_NONE, 0, eq, ec, ed);
            return true;
        }
        let w0 = self.b.words.len() as u32;
        let mut es = Vector::<u32>::new();
        for k in 0..t.sw_len {
            let pr = b.switch_pair((t.sw_start + k) as usize);
            let mut cv = (pr >> 32) as i64;
            if cv >= 2147483648 && signed {
                cv -= 4294967296;
            }
            self.b.words.push(cv as u64);
            let to = pr as u32;
            es.push(self.edge(self.lblk[to as usize], self.cur, to));
        }
        if t.proved == irc::CP_SW_COVERED {
            let ub = self.block();
            self.b.blocks.index_mut(ub as usize).flags = BLOCK_COLD;
            es.push(self.edge(ub, NONE, NONE));
            let el = self.b.pool_list(es[0..es.len()]);
            let _ = self.inst(O_SWITCH, T_NONE, t.sw_len as u16, v, w0, el);
            self.b.begin(ub);
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        es.push(self.edge(self.lblk[t.t0 as usize], self.cur, t.t0));
        let el = self.b.pool_list(es[0..es.len()]);
        let _ = self.inst(O_SWITCH, T_NONE, t.sw_len as u16, v, w0, el);
        return true;
    }

    // Bit 31 set encodes a named field declaration `NodeId` (`FieldAt.node`); clear encodes positional `FieldAt.idx`.
    fn resolve_field_fact_at(self: &mut Self, c: &mut cbe::CEmit, flds: &Vector<FieldAt>, f_idx: u32, sub_idx: u32) (
        bool,
        FieldAt
    ) {
        let mut f_ix = flds.len();
        let f_by_node = (f_idx & 0x80000000u32) != 0;
        let f_key = f_idx & 0x7FFFFFFFu32;
        for q in 0..flds.len() {
            if f_by_node && flds[q].node == f_key || !f_by_node && flds[q].idx == f_idx {
                f_ix = q;
                break;
            }
        }
        if f_ix >= flds.len() {
            return false, FIELD_NONE;
        }
        let mut fa = flds[f_ix];
        if sub_idx == irc::IR_NONE {
            if fa.mty == T_NONE && fa.t != TYPE_NONE {
                let err0 = self.err;
                let mut ti = TyI { cls: 0 };
                if self.ty(c, fa.m, fa.t, &mut ti) && ti.cls == VC_SCALAR {
                    fa.mty = ti.mty;
                }
                self.err = err0;
            }
            return true, fa;
        }
        let mut sub_flds = self.take_fields();
        let ok = self.fields_of(c, fa.m, fa.t, &mut sub_flds);
        let mut res = FIELD_NONE;
        let mut found = false;
        if ok {
            let s_by_node = (sub_idx & 0x80000000u32) != 0;
            let s_key = sub_idx & 0x7FFFFFFFu32;
            for q in 0..sub_flds.len() {
                if s_by_node && sub_flds[q].node == s_key || !s_by_node && sub_flds[q].idx == sub_idx {
                    res = sub_flds[q];
                    res.off += fa.off;
                    res.packed = res.packed || fa.packed;
                    if res.mty == T_NONE && res.t != TYPE_NONE {
                        let err0 = self.err;
                        let mut ti = TyI { cls: 0 };
                        if self.ty(c, res.m, res.t, &mut ti) && ti.cls == VC_SCALAR {
                            res.mty = ti.mty;
                        }
                        self.err = err0;
                    }
                    found = true;
                    break;
                }
            }
        }
        self.give_fields(sub_flds);
        return found, res;
    }

    // Lowers Core IR struct-field invariants (`b.field_facts`) into LIR `field_ranges`, `field_rels`,
    // and entry `O_ASSUME` instructions. Deduplicates entries and tightens intersecting integer bounds.
    pub(module) fn emit_field_facts(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, b0: u32, pl: &Vector<u32>) {
        let mut flds = self.take_fields();
        let mut last_param: u32 = NONE;
        let mut last_pk: usize = pl.len();
        let mut last_rm: ModuleId = 0;
        let mut last_rt: TypeId = TYPE_NONE;
        let mut last_ok = false;
        for fi in 0..b.field_facts.len() {
            let ff = b.field_facts[fi];
            if ff.param != last_param {
                last_param = ff.param;
                last_pk = pl.len();
                last_rm = 0;
                last_rt = TYPE_NONE;
                last_ok = false;
                for k in 0..pl.len() {
                    if pl[k] == ff.param {
                        last_pk = k;
                        break;
                    }
                }
                if last_pk < pl.len() && last_pk as u64 < FREL_K_MASK {
                    let base = self.b.param(b0, last_pk as u32);
                    if self.vty(base) == T_PTR {
                        let mut sty = b.local(ff.param).ty;
                        let (mut rm, mut rt) = (b.module, TYPE_NONE);
                        let y0 = Lower::resolved(c, b.module, sty, &mut rm, &mut rt);
                        if y0.kind == TypeKind::TYPE_REFERENCE {
                            sty = y0.as_data.elem;
                            let _ = Lower::resolved(c, rm, sty, &mut rm, &mut rt);
                        }
                        flds.truncate(0);
                        last_rm = rm;
                        last_rt = rt;
                        last_ok = self.fields_of(c, rm, rt, &mut flds);
                    }
                }
            }
            if !last_ok {
                continue;
            }
            let pk = last_pk as u32;
            let (ok1, fa1) = self.resolve_field_fact_at(c, &flds, ff.f1, ff.sub1);
            if !ok1 {
                continue;
            }
            if fa1.mty == T_NONE || fa1.mty == T_I128 || is_vec(fa1.mty) || is_float(fa1.mty) {
                continue;
            }
            if ff.kind == irc::FFK_FIELD_NONNULL && fa1.mty == T_PTR {
                let nhead = pk as u64 << 40 | fa1.off as u64 << 8 | T_PTR as u64 << 1;
                let mut found = false;
                for x in 0..self.b.field_ranges.len() / 3 {
                    if self.b.field_ranges[3 * x] == nhead {
                        found = true;
                        break;
                    }
                }
                if !found {
                    self.b.field_ranges.push(nhead);
                    self.b.field_ranges.push(1);
                    self.b.field_ranges.push(u64::MAX);
                }
            } else if ff.kind == irc::FFK_FIELD_CMP_FIELD && is_int(fa1.mty) {
                let (ok2, fa2) = self.resolve_field_fact_at(c, &flds, ff.f2, ff.sub2);
                if ok2 && fa2.mty == fa1.mty && fa1.off as u64 <= FREL_OFF_MASK && fa2.off as u64 <= FREL_OFF_MASK {
                    let sg1 = Lower::signed(c, fa1.m, fa1.t);
                    let sg2 = Lower::signed(c, fa2.m, fa2.t);
                    let op = ff.op as tt::TokenType;
                    let eq_op = op == tt::TokenType::EqualEqual || op == tt::TokenType::BangEqual;
                    if sg1 == sg2 || eq_op {
                        let (mut off1, mut off2, mut rop) = (fa1.off, fa2.off, 255u64);
                        if op == tt::TokenType::EqualEqual {
                            rop = REL_EQ;
                        } else if op == tt::TokenType::BangEqual {
                            rop = REL_NE;
                        } else if op == tt::TokenType::LessThan {
                            rop = REL_LT;
                        } else if op == tt::TokenType::LessThanEqual {
                            rop = REL_LE;
                        } else if op == tt::TokenType::GreaterThan {
                            off1 = fa2.off;
                            off2 = fa1.off;
                            rop = REL_LT;
                        } else if op == tt::TokenType::GreaterThanEqual {
                            off1 = fa2.off;
                            off2 = fa1.off;
                            rop = REL_LE;
                        }
                        if rop <= REL_LE {
                            let w0 = FREL_IS_FIELD | pk as u64 << FREL_K_SHIFT | off1 as u64 << FREL_OFF_SHIFT | fa1.mty as u64 << 9 | sg1 as u64 << 8 | rop;
                            let w1 = FREL_IS_FIELD | pk as u64 << FREL_K_SHIFT | off2 as u64 << FREL_OFF_SHIFT;
                            let mut dup = false;
                            for x in 0..self.b.field_rels.len() / 2 {
                                if self.b.field_rels[2 * x] == w0 && self.b.field_rels[2 * x + 1] == w1 {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                self.b.field_rels.push(w0);
                                self.b.field_rels.push(w1);
                            }
                        }
                    }
                }
                // Convert constant comparisons into closed signed/unsigned intervals and intersect existing bounds.
            } else if ff.kind == irc::FFK_FIELD_CMP_CONST && is_int(fa1.mty) {
                let sg1 = Lower::signed(c, fa1.m, fa1.t);
                let w = type_bits(fa1.mty, self.pkg.ptr_bytes);
                let op = ff.op as tt::TokenType;
                let mut ok = false;
                let (mut lo, mut hi) = (0u64, 0u64);
                if sg1 {
                    let smin = sign_extend(1u64 << (w - 1) as u64, w);
                    let smax = ((1u64 << (w - 1) as u64) - 1) as i64;
                    let sv = sign_extend(ff.val, w);
                    if op == tt::TokenType::EqualEqual {
                        lo = sv as u64;
                        hi = sv as u64;
                        ok = true;
                    } else if op == tt::TokenType::LessThan && sv > smin {
                        lo = smin as u64;
                        hi = (sv - 1) as u64;
                        ok = true;
                    } else if op == tt::TokenType::LessThanEqual {
                        lo = smin as u64;
                        hi = sv as u64;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThan && sv < smax {
                        lo = (sv + 1) as u64;
                        hi = smax as u64;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThanEqual {
                        lo = sv as u64;
                        hi = smax as u64;
                        ok = true;
                    }
                } else {
                    let is_bool = fa1.mty == T_I8 && Lower::builtin(c, fa1.m, fa1.t) == BuiltinType::BT_BOOL;
                    let umax = ast::pick(is_bool, 1u64, mask_of(w));
                    let uv = ff.val & umax;
                    if op == tt::TokenType::EqualEqual {
                        lo = uv;
                        hi = uv;
                        ok = true;
                    } else if op == tt::TokenType::LessThan && uv > 0 {
                        lo = 0;
                        hi = uv - 1;
                        ok = true;
                    } else if op == tt::TokenType::LessThanEqual {
                        lo = 0;
                        hi = uv;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThan && uv < umax {
                        lo = uv + 1;
                        hi = umax;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThanEqual {
                        lo = uv;
                        hi = umax;
                        ok = true;
                    } else if op == tt::TokenType::BangEqual && uv == 0 && umax > 0 {
                        lo = 1;
                        hi = umax;
                        ok = true;
                    } else if op == tt::TokenType::BangEqual && uv == umax && umax > 0 {
                        lo = 0;
                        hi = umax - 1;
                        ok = true;
                    }
                }
                if ok {
                    let nhead = pk as u64 << 40 | fa1.off as u64 << 8 | fa1.mty as u64 << 1 | sg1 as u64;
                    let mut merged = false;
                    for x in 0..self.b.field_ranges.len() / 3 {
                        if self.b.field_ranges[3 * x] == nhead {
                            let olo = self.b.field_ranges[3 * x + 1];
                            let ohi = self.b.field_ranges[3 * x + 2];
                            if sg1 {
                                let nlo = (olo as i64).max(lo as i64);
                                let nhi = (ohi as i64).min(hi as i64);
                                if nlo <= nhi {
                                    self.b.field_ranges[3 * x + 1] = nlo as u64;
                                    self.b.field_ranges[3 * x + 2] = nhi as u64;
                                }
                            } else {
                                let nlo = olo.max(lo);
                                let nhi = ohi.min(hi);
                                if nlo <= nhi {
                                    self.b.field_ranges[3 * x + 1] = nlo;
                                    self.b.field_ranges[3 * x + 2] = nhi;
                                }
                            }
                            merged = true;
                            break;
                        }
                    }
                    if !merged {
                        self.b.field_ranges.push(nhead);
                        self.b.field_ranges.push(lo);
                        self.b.field_ranges.push(hi);
                    }
                }
            } else if ff.kind == irc::FFK_FIELD_LE_DIV_TPARAM && is_int(fa1.mty) && !Lower::signed(c, fa1.m, fa1.t) && last_rt != TYPE_NONE {
                let (grm, grt) = self.grounded(c, last_rm, last_rt);
                let gy = *Lower::ast(c, grm).type_at(grt);
                if gy.kind == TypeKind::TYPE_INSTANCE {
                    let it = *Lower::ast(c, grm).instance(gy.as_data.inst);
                    if ff.f2 as usize < it.n as usize {
                        let targ = it.args[ff.f2 as usize];
                        let err0 = self.err;
                        let mut ti = TyI { cls: 0 };
                        let ok_t = self.ty(c, grm, targ, &mut ti);
                        self.err = err0;
                        if ok_t && ti.cls != VC_ZST && ti.size != 0 {
                            let umax = mask_of(type_bits(fa1.mty, self.pkg.ptr_bytes));
                            let hi = (ff.val & umax) / ti.size as u64;
                            if hi < umax {
                                let nhead = pk as u64 << 40 | fa1.off as u64 << 8 | fa1.mty as u64 << 1;
                                let mut merged = false;
                                for x in 0..self.b.field_ranges.len() / 3 {
                                    if self.b.field_ranges[3 * x] == nhead {
                                        let ohi = self.b.field_ranges[3 * x + 2];
                                        let nhi = ohi.min(hi);
                                        if self.b.field_ranges[3 * x + 1] <= nhi {
                                            self.b.field_ranges[3 * x + 2] = nhi;
                                        }
                                        merged = true;
                                        break;
                                    }
                                }
                                if !merged {
                                    self.b.field_ranges.push(nhead);
                                    self.b.field_ranges.push(0);
                                    self.b.field_ranges.push(hi);
                                }
                            }
                        }
                    }
                }
            } else if ff.kind == irc::FFK_FIELD_REM_ZERO && is_int(fa1.mty) && ff.val > 1 {
                let base = self.b.param(b0, pk);
                let v1 = self.load_tagged(fa1.mty, base, fa1.off, fa1.packed, tbaa_of(fa1.mty));
                let sg1 = Lower::signed(c, fa1.m, fa1.t);
                let kv = self.iconst(fa1.mty, ff.val);
                let rem = self.arith(ast::pick(sg1, O_SREM, O_UREM), v1, kv);
                let z = self.iconst(fa1.mty, 0);
                let cmp = self.icmp(C_EQ, rem, z);
                let _ = self.inst(O_ASSUME, T_NONE, AK_COND, cmp, VNONE, VNONE);
            }
        }
        self.give_fields(flds);
    }

    pub(module) fn ret(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        if self.noret && t.args_len != irc::RET_CANCEL {
            self.abort();
            return true;
        }
        if b.returns != 1 || self.li[0].ti.cls != VC_SCALAR {
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if t.args_len == irc::RET_CANCEL {
            let z = self.zero(self.li[0].ti.mty);
            let _ = self.inst(O_RET, T_NONE, 0, z, VNONE, VNONE);
            return true;
        }
        let info = self.li[0];
        let v = if info.kind == LK_VAR {
            self.read_var(info.var, self.cur)
        } else {
            self.load(info.ti.mty, info.addr, 0, false)
        };
        let _ = c;
        let _ = self.inst(O_RET, T_NONE, 0, v, VNONE, VNONE);
        return true;
    }

    fn assert_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let cond = self.operand(c, b, t.a);
        if cond == VNONE {
            return self.fail("assert-operand");
        }
        if t.proved == irc::CP_ASSUME {
            if self.vty(cond) == T_I8 {
                let _ = self.inst(O_ASSUME, T_NONE, AK_COND, cond, VNONE, VNONE);
            }
            self.goto(t.t0);
            return true;
        }
        let fail = self.block();
        self.b.blocks.index_mut(fail as usize).flags = BLOCK_COLD;
        let eo = self.edge(self.lblk[t.t0 as usize], self.cur, t.t0);
        let ef = self.edge(fail, NONE, NONE);
        let _ = self.inst(O_BR, T_NONE, 0, cond, eo, ef);
        self.b.begin(fail);
        let pk = Lower::p(c);
        let src = pk.modules.at(b.module as usize).source.as_str();
        let mut head = String::from_str("assertion failed: `");
        let msg = t.args_len == 1;
        if t.args_len == 4 {
            let l = b.constant(b.operand(b.oper_arg((t.args_start + 2) as usize)).data);
            let r = b.constant(b.operand(b.oper_arg((t.args_start + 3) as usize)).data);
            if t.sw_len == 4 || t.sw_len == 5 {
                head.push_str("allocs(");
                push_src(src.slice(l.raw.start as usize, l.raw.end as usize), &mut head);
                if t.sw_len == 4 {
                    head.push_str(") <= 0");
                } else {
                    head.push_str(") <= ");
                    push_src(src.slice(r.raw.start as usize, r.raw.end as usize), &mut head);
                }
            } else {
                push_src(src.slice(l.raw.start as usize, l.raw.end as usize), &mut head);
                head.push_str(ast::pick(t.sw_len == 2, " == ", " != "));
                push_src(src.slice(r.raw.start as usize, r.raw.end as usize), &mut head);
            }
        } else {
            push_src(src.slice(t.span.start as usize, t.span.end as usize), &mut head);
        }
        head.push_str(ast::pick(msg, "`: ", "`"));
        let mut tail = String::from_str("\n  at ");
        tail.push_str(pk.assert_file(b.module as usize));
        tail.push_str(":");
        tail.push_u64(self.b.lines[self.loc as usize].line);
        tail.push_str("\n");
        if t.args_len == 4 {
            head.push_str("\n");
            let hv = self.cstr(&head);
            let tv = self.cstr(tail.as_str().slice(1, tail.len()));
            let mut kind: u64 = 0;
            let mut w: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
            for k in 0..2u32 {
                let opid = b.oper_arg((t.args_start + k) as usize);
                let ot = b.operand(opid).ty;
                let bt = Lower::builtin(c, b.module, ot);
                let mut v = VNONE;
                let mut n = self.iconst(T_I64, 0);
                if bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 || Lower::is_int_bt(
                    bt,
                ) {
                    v = self.operand(c, b, opid);
                    if v == VNONE {
                        return false;
                    }
                    if bt == BuiltinType::BT_BOOL {
                        kind = 4;
                        v = self.int_to(v, T_I64, false);
                    } else if bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 {
                        kind = 3;
                        if bt == BuiltinType::BT_F32 {
                            v = self.inst(O_FPEXT, T_F64, 0, v, VNONE, VNONE);
                        }
                        v = self.inst(O_BITCAST, T_I64, 0, v, VNONE, VNONE);
                    } else {
                        let sg = Lower::signed(c, b.module, ot);
                        kind = ast::pick(sg, 1u64, 2u64);
                        v = self.int_to(v, T_I64, sg);
                    }
                } else if Lower::is_str(c, b.module, ot) {
                    kind = 5;
                    let strt = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * self.pkg.ptr_bytes, align: self.pkg.ptr_bytes };
                    let sa = self.operand_addr(c, b, opid, strt);
                    if sa == VNONE {
                        return false;
                    }
                    v = self.int_to(self.load(T_PTR, sa, 0, false), T_I64, false);
                    n = self.int_to(self.load(self.ptr_int(), sa, self.pkg.ptr_bytes, false), T_I64, false);
                } else {
                    v = self.iconst(T_I64, 0);
                }
                w[(2 * k) as usize] = v;
                w[(2 * k + 1) as usize] = n;
            }
            let kv = self.iconst(T_I32, kind);
            let vargs: []Value = [hv, kv, w[0], w[1], w[2], w[3], tv];
            let vtys: []u32 = [
                T_PTR as u32,
                T_I32 as u32,
                T_I64 as u32,
                T_I64 as u32,
                T_I64 as u32,
                T_I64 as u32,
                T_PTR as u32,
            ];
            let _ = self.call_sym("__sc_assert_vals", vargs, vtys, T_NONE);
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        let hp = self.cstr(&head);
        let tp = self.cstr(&tail);
        let mut mp = self.iconst(T_PTR, 0);
        let mut ml = self.zero(self.ptr_int());
        if msg {
            let strt = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * self.pkg.ptr_bytes, align: self.pkg.ptr_bytes };
            let sa = self.operand_addr(c, b, b.oper_arg(t.args_start as usize), strt);
            if sa == VNONE {
                return false;
            }
            mp = self.load(T_PTR, sa, 0, false);
            ml = self.load(self.ptr_int(), sa, self.pkg.ptr_bytes, false);
        }
        let args: []Value = [hp, mp, ml, tp];
        let tys: []u32 = [T_PTR as u32, T_PTR as u32, self.ptr_int() as u32, T_PTR as u32];
        let _ = self.call_sym("__sc_assert_fail", args, tys, T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    fn drop_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let pl = b.place(t.a);
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, pl.ty, &mut rm, &mut rt);
        let is_ptr = y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE;
        let uk = Lower::ast(c, b.module).type_at(pl.ty).kind;
        if is_ptr && uk != TypeKind::TYPE_POINTER && uk != TypeKind::TYPE_REFERENCE {
            return true;
        }
        let mut em = rm;
        let mut et = rt;
        if is_ptr && !c.mg.resolve(rm, y.as_data.elem, &mut em, &mut et) {
            return true;
        }
        if is_ptr && !c.is_destructible(em, et) {
            return true;
        }
        if !is_ptr && (y.kind == TypeKind::TYPE_DYN && !y.dyn_owns() || y.kind != TypeKind::TYPE_DYN && !c.is_destructible(
            rm,
            rt,
        )) {
            return true;
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            return true;
        }
        let mut join = NONE;
        if t.args_len == 1 {
            let fl = self.li[t.args_start as usize];
            let f = if fl.kind == LK_VAR {
                self.read_var(fl.var, self.cur)
            } else {
                self.load(T_I8, fl.addr, 0, false)
            };
            let body = self.block();
            join = self.block();
            self.br(f, body, join);
            self.b.begin(body);
        }
        let mut ok = true;
        if is_ptr {
            let p = self.place_addr_or_value(c, b, t.a);
            ok = p != VNONE && self.drop_at(c, em, et, p, 0);
        } else {
            let mut p = PlaceRef { kind: 0 };
            ok = self.place(c, b, t.a, &mut p) && self.drop_at(c, rm, rt, p.addr, 0);
        }
        if !ok {
            return false;
        }
        if join != NONE {
            self.jmp(join);
            self.b.begin(join);
        }
        return true;
    }

    fn place_addr_or_value(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32) Value {
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) {
            return VNONE;
        }
        return self.read(c, p);
    }

    pub(module) fn drop_at(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, addr: Value, depth: u32) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        let pb = self.pkg.ptr_bytes;
        if y.kind == TypeKind::TYPE_DYN {
            if !y.dyn_owns() {
                return true;
            }
            let d = self.load(T_PTR, addr, 0, false);
            let vt = self.load(T_PTR, addr, pb, false);
            let fp = self.load(T_PTR, vt, 0, false);
            let tys: []u32 = [T_PTR as u32];
            let sg = self.b.signature(tys, 1, false, T_NONE);
            let args: []Value = [d];
            let at = self.b.pool_list(args);
            let _ = self.inst(O_CALLIND, T_NONE, 1, fp, sg, at);
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let mut em = rm;
            let mut et = TYPE_NONE;
            if !c.mg.resolve(rm, y.as_data.arr.elem, &mut em, &mut et) || depth > 8 {
                return self.fail("drop-array");
            }
            let n = c.mg.arr_len(rm, &y);
            let mut ei = TyI { cls: 0 };
            if n < 0 || !self.ty(c, em, et, &mut ei) {
                return self.fail("drop-array");
            }
            let pi = self.ptr_int();
            let cnt = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: pb, align: pb });
            let z = self.zero(pi);
            self.store(z, cnt, 0, false);
            let head = self.block();
            let body = self.block();
            let done = self.block();
            self.jmp(head);
            self.b.begin(head);
            let i = self.load(pi, cnt, 0, false);
            let lim = self.iconst(pi, n as u64);
            let more = self.icmp(C_ULT, i, lim);
            self.br(more, body, done);
            self.b.begin(body);
            let i2 = self.load(pi, cnt, 0, false);
            let ea = self.ptradd(addr, i2, ei.size, 0);
            if !self.drop_at(c, em, et, ea, depth + 1) {
                return false;
            }
            let i3 = self.load(pi, cnt, 0, false);
            let one = self.iconst(pi, 1);
            let nx = self.arith(O_ADD, i3, one);
            self.store(nx, cnt, 0, false);
            self.jmp(head);
            self.b.begin(done);
            return true;
        }
        let mut fs = String::new();
        let user = c.user_free_covers(rm, rt);
        if !c.mg.free_target(rm, rt, user, &mut fs) {
            return self.fail("drop-target");
        }
        if c.collect_demand {
            c.note_free(rm, rt, &fs);
        }
        let a = if c.mg.is_zst(rm, rt) {
            self.sentinel(c, rm, rt)
        } else {
            addr
        };
        let args: []Value = [a];
        let tys: []u32 = [T_PTR as u32];
        let ci = self.call_sym(&fs, args, tys, T_NONE);
        if self.drop_noinline && ci != VNONE {
            let sg = self.b.insts[ci as usize].b;
            self.b.pool[sg as usize + 1] |= SIG_NOINLINE;
        }
        return true;
    }
}

fn push_src(t: str, out: &mut String) {
    let mut n = t.len();
    if n > cbe::ASSERT_SRC_MAX {
        n = cbe::ASSERT_SRC_MAX;
        while n > 0 && (t.byte_at(n) & 0xC0) == 0x80 {
            n -= 1;
        }
    }
    out.push_str(t.slice(0, n));
}

extend Lower {
    fn call_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        if t.intr != irc::CI_NONE {
            if !self.intrinsic_call(c, b, t) {
                return false;
            }
            self.after_call(c, t);
            return true;
        }
        let mut ti_len_v: u64 = 0;
        if self.ti_call_len(c, b, t, &mut ti_len_v) {
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, b.dest_arg(t.dests_start as usize), &mut p) || !self.write(
                c,
                p,
                self.iconst(self.ptr_int(), ti_len_v),
            ) {
                return false;
            }
            self.after_call(c, t);
            return true;
        }
        if t.proved == irc::CP_BOUNDS && t.callee.node != NODE_NONE {
            let r = self.proved_bounds_call(c, b, t);
            if r == 1 {
                self.after_call(c, t);
                return true;
            }
            if r == 2 {
                return false;
            }
        }
        let mut args = replace(&mut self.ls.ct_args, Vector::<Value>::new());
        let mut tys = replace(&mut self.ls.ct_tys, Vector::<u32>::new());
        let mut name = replace(&mut self.ls.ct_name, String::new());
        args.truncate(0);
        tys.truncate(0);
        name.clear();
        let ok = self.call_term_in(c, b, t, &mut args, &mut tys, &mut name);
        self.ls.ct_args = args;
        self.ls.ct_tys = tys;
        self.ls.ct_name = name;
        return ok;
    }

    // Lowers a `TM_CALL` terminator covering direct, closure, `dyn` vtable (with sole-target guarded
    // devirtualization), indirect, multi-return, and runtime/math intrinsic calls.
    // Reuses a non-escaping destination slot as the callee out-pointer when alias-safe, and marks
    // `O_UNREACHABLE` after diverging C exit/abort calls.
    fn call_term_in(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: irc::Terminator,
        args: &mut Vector<Value>,
        tys: &mut Vector<u32>,
        name: &mut String,
    ) bool {
        let mut fv = VNONE;
        let mut gvt = VNONE;
        let mut gtab = VNONE;
        let mut gfn = VNONE;
        let mut goff: u32 = 0;
        let mut first: u32 = 0;
        let mut snapped = false;
        let mut pcallee = t.callee;
        let mut nfixed = NONE;
        let mut variadic = t.is_variadic;
        let mut ext = false;
        let mut cold = false;
        let pb = self.pkg.ptr_bytes;
        let fat = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * pb, align: pb };
        if t.callee.node == NODE_NONE {
            let ct = b.operand(t.a).ty;
            let mut cm = b.module;
            let mut ctt = TYPE_NONE;
            let mut cenv: usize = 0;
            if !c.mg.resolve_env(b.module, ct, &mut cm, &mut ctt, &mut cenv) {
                cm = b.module;
                ctt = ct;
                cenv = c.mg.subs.len();
            }
            let mut cy = *Lower::ast(c, cm).type_at(ctt);
            if cy.fn_inst() {
                let h0 = c.mg.hide_from(cenv, cm, ctt);
                let mut gct = TYPE_NONE;
                if c.mg.ground(cm, ctt, b.module, &mut gct) {
                    cm = b.module;
                    ctt = gct;
                    cy = *Lower::ast(c, cm).type_at(ctt);
                }
                c.mg.unhide(h0);
            }
            self.ind_m = cm;
            self.ind_t = ctt;
            if cy.kind == TypeKind::TYPE_DYN {
                self.ind_t = Lower::ast(c, cm).dyn_fn_sig(&cy);
                let fa = self.operand_addr(c, b, t.a, fat);
                if fa == VNONE {
                    return false;
                }
                self.mark_dyn_param(c, b, t.a, fa, 0);
                let d = self.load(T_PTR, fa, 0, false);
                let vt = self.load(T_PTR, fa, pb, false);
                fv = self.load_tagged(T_PTR, vt, pb, false, self.tag_of(T_PTR, false));
                args.push(d);
                tys.push(T_PTR);
            } else if cy.kind == TypeKind::TYPE_FUNCTION && !cy.fn_sig() && Lower::ast(c, cy.module).closure_fact_ref(
                cy.as_data.decl,
            ).is_some() {
                if !c.mg.closure_sym_ty(cm, &cy, name) {
                    return self.fail("closure-sym");
                }
                if Lower::closure_caps(c, cy) != 0 {
                    let mut ei = TyI { cls: 0 };
                    if !self.ty(c, cm, ctt, &mut ei) {
                        return false;
                    }
                    let ea = self.operand_addr(c, b, t.a, ei);
                    if ea == VNONE {
                        return false;
                    }
                    args.push(ea);
                    tys.push(T_PTR);
                }
            } else {
                fv = self.operand(c, b, t.a);
                if fv == VNONE {
                    return self.fail("callee-value");
                }
                if c.mg.reaches_dyn(cm, ctt) {
                    self.dyn_use(DYN_OUT);
                }
            }
        } else {
            let mut om = b.module;
            let mut ot = TYPE_NONE;
            let mut stars: u32 = 0;
            let recv = c.dyn_recv_of(b, &t, &mut om, &mut ot, &mut stars);
            if recv != irc::IR_NONE {
                let mut fa = VNONE;
                if stars == 0 {
                    fa = self.operand_addr(c, b, recv, fat);
                } else {
                    fa = self.operand(c, b, recv);
                    for _ in 1..stars {
                        fa = self.load(T_PTR, fa, 0, false);
                    }
                }
                let mut tsfx = String::new();
                if !c.dyn_slot_targs_suffix(b, &t, &mut tsfx) {
                    return self.fail("dyn-call");
                }
                let slot = c.vt_slot_gen(om, ot, t.callee, &tsfx);
                if fa == VNONE || slot == NONE {
                    return self.fail("dyn-call");
                }
                let mut stem = String::new();
                if !c.mg.dyn_stem(om, Lower::ast(c, om).type_at(ot), &mut stem) {
                    return self.fail("dyn-call");
                }
                self.dyn_use(dyn_key(ast::fnv(&stem), slot));
                self.mark_dyn_param(c, b, recv, fa, stars);
                let d = self.load(T_PTR, fa, 0, false);
                let vt = self.load(T_PTR, fa, pb, false);
                fv = self.load_tagged(T_PTR, vt, slot * pb, false, self.tag_of(T_PTR, false));
                let mut th = String::new();
                let mut tab = String::new();
                if slot >= 2 && c.sole_slot_gen(om, ot, t.callee, &tsfx, &mut tab, &mut th) {
                    gvt = vt;
                    gtab = self.symaddr(&tab, SK_DATA);
                    gfn = self.symaddr(&th, SK_FUNC);
                    goff = slot * pb;
                }
                args.push(d);
                tys.push(T_PTR);
                first = 1;
            } else {
                let ok = if self.generic_callee(c, t.callee) {
                    c.term_callee_sym_binds(b, &t, name, &mut self.binds, &mut snapped)
                } else {
                    c.term_callee_sym(b, &t, true, name)
                };
                if !ok {
                    return self.fail("callee-sym");
                }
                let isa = tgt::isa(Lower::p(c).arch).name;
                if Lower::p(c).c_fns.contains(&(t.callee.module as u64 << 32 | t.callee.node as u64)) && !intrin::has(
                    isa,
                    name.as_str(),
                ) && intrin::lane_form(isa, name.as_str()) == 0 {
                    let ca = Lower::ast(c, t.callee.module);
                    let nm = ca.at_const(ca.ext_name(t.callee.node)).as_data.name.text;
                    self.pend_c = "calls a function no object defines (a C header's `static` function, or an intrinsic the native backend lacks)";
                    self.pend_name = String::from_str(
                        Lower::p(c).modules.at(t.callee.module as usize).source.as_str().slice(
                            nm.start as usize,
                            nm.end as usize,
                        ),
                    );
                }
                if c.mg.in_interface(t.callee.module, t.callee.node) != NODE_NONE && c.mg.last_method_def.node != NODE_NONE {
                    pcallee = c.mg.last_method_def;
                }
            }
            let fd = Lower::ast(c, pcallee.module).at_const(pcallee.node);
            if fd.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, pcallee.module).ext(pcallee.node).function.is_variadic() {
                variadic = true;
            }
            ext = fd.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, pcallee.module).ext(pcallee.node).function.is_extern();
            cold = fd.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, pcallee.module).attr_of(
                pcallee.node,
                AttrKind::ATTR_COLD,
            ) != null;
            if ext && c.mg.takes_secret(pcallee.module, pcallee.node) {
                self.mark_sec(name.as_str());
            }
            if ext && c.mg.sig_reaches_dyn(pcallee.module, pcallee.node) {
                self.dyn_use(DYN_OUT);
            }
            if fd.kind == NodeKind::NODE_FUNCTION && !ext {
                let s = self.pkg.symbol(name.as_str(), SK_FUNC);
                self.ref_attrs(c, s, pcallee.module, pcallee.node);
            }
        }
        // Lower call arguments, tracking fixed-argument boundary for variadic signatures.
        self.bind_callee(c, b, &t, snapped);
        for i in first..t.args_len {
            let opid = b.oper_arg((t.args_start + i) as usize);
            if variadic && nfixed == NONE && t.callee.node != NODE_NONE {
                let fd = Lower::ast(c, pcallee.module).at_const(pcallee.node);
                if fd.kind == NodeKind::NODE_FUNCTION && i >= Lower::ast(c, pcallee.module).ext(pcallee.node).function.params.len {
                    nfixed = args.len() as u32;
                }
            }
            if !self.call_arg(c, b, t.callee, pcallee, i, opid, args, tys) {
                self.binds.clear();
                self.ind_t = TYPE_NONE;
                return false;
            }
        }
        self.binds.clear();
        self.ind_t = TYPE_NONE;
        if nfixed == NONE {
            nfixed = args.len() as u32;
        }
        if cold {
            let cb = self.b.current();
            self.b.blocks.index_mut(cb as usize).flags |= BLOCK_UNLIKELY;
        }
        // Resolve destination storage (untyped multi-return pack, direct sret slot, or staging temp).
        let mut ti = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        let mut dty = TYPE_NONE;
        let mut dst = VNONE;
        let mut dplace = PlaceRef { kind: PR_ZST };
        if t.dests_len == 1 {
            let dp = b.dest_arg(t.dests_start as usize);
            dty = b.place(dp).ty;
            let ub = b.place(dp).base;
            if b.local(ub).ty == TYPE_NONE && b.place(dp).proj_len == 0 && self.upack.contains_key(&ub) {
                let lt = (*self.upack.get(&ub).unwrap() >> 32) as u32;
                let sg = self.b.signature(tys[0..tys.len()], nfixed, variadic, ast::pick(lt == NONE, T_NONE, AGG | lt));
                if lt != NONE {
                    args.push(self.li[ub as usize].addr);
                }
                let at = self.b.pool_list(args[0..args.len()]);
                let _ = if fv != VNONE {
                    self.inst(O_CALLIND, T_NONE, args.len() as u16, fv, sg, at)
                } else {
                    let k = self.sym(name.as_str(), SK_FUNC);
                    self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at)
                };
                self.after_call(c, t);
                return true;
            }
            if dty == TYPE_NONE {
                return self.fail("untyped-dest");
            }
            if !self.ty(c, b.module, dty, &mut ti) {
                return false;
            }
            if ti.cls == VC_MEM {
                if !self.place(c, b, dp, &mut dplace) {
                    return false;
                }
                let pl = b.place(dp);
                let unseen = !self.escaped[pl.base as usize] || self.fresh == pl.base;
                if pl.proj_len == 0 && unseen && self.li[pl.base as usize].kind == LK_MEM && !Lower::moved_arg(
                    b,
                    &t,
                    pl.base,
                ) && !self.word_result(c, b.module, dty, ti, fv != VNONE || ext) {
                    dst = dplace.addr;
                }
            }
        } else if t.dests_len > 1 {
            let mut rtys = Vector::<TypeId>::new();
            for r in 0..t.dests_len {
                rtys.push(b.place(b.dest_arg((t.dests_start + r) as usize)).ty);
            }
            let saved = replace(&mut self.ret_off, Vector::<u32>::new());
            let lt = self.pack(c, b.module, &rtys);
            let offs = replace(&mut self.ret_off, saved);
            if lt == NONE {
                if self.err.len() != 0 {
                    return false;
                }
            } else {
                let pti = TyI {
                    cls: VC_MEM,
                    mty: T_NONE,
                    size: self.b.pool[lt as usize],
                    align: 1u32 << self.b.pool[lt as usize + 1],
                };
                let tmp = self.new_slot(pti);
                args.push(tmp);
                let sg = self.b.signature(tys[0..tys.len()], nfixed, variadic, AGG | lt);
                let at = self.b.pool_list(args[0..args.len()]);
                let _ = if fv != VNONE {
                    self.inst(O_CALLIND, T_NONE, args.len() as u16, fv, sg, at)
                } else {
                    let k = self.sym(name.as_str(), SK_FUNC);
                    self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at)
                };
                for r in 0..t.dests_len {
                    let dp = b.dest_arg((t.dests_start + r) as usize);
                    let mut ri = TyI { cls: 0 };
                    if !self.ty(c, b.module, rtys[r as usize], &mut ri) {
                        return false;
                    }
                    if ri.cls == VC_ZST {
                        continue;
                    }
                    let mut p = PlaceRef { kind: 0 };
                    if !self.place(c, b, dp, &mut p) {
                        return false;
                    }
                    if ri.cls == VC_SCALAR {
                        let v = self.load(ri.mty, tmp, offs[r as usize], false);
                        if !self.write(c, p, v) {
                            return false;
                        }
                    } else {
                        let src = self.ptradd(tmp, VNONE, 0, offs[r as usize]);
                        if !self.copy_small_agg(
                            c,
                            b.module,
                            rtys[r as usize],
                            p.addr,
                            src,
                            ri,
                            pti.align < ri.align,
                            p.packed,
                            false,
                        ) {
                            self.memcpy(p.addr, src, ri.size);
                        }
                    }
                }
                self.after_call(c, t);
                return true;
            }
        }
        // Intercept math/runtime/SIMD intrinsics before emitting a guarded or regular call, then materialize result.
        let mut r = VNONE;
        let nm = name.as_str();
        if fv == VNONE && ext && ti.cls == VC_SCALAR && args.len() == 1 && (nm == "sqrt" && ti.mty == T_F64 || nm == "sqrtf" && ti.mty == T_F32) && self.vty(
            args[0],
        ) == ti.mty {
            r = self.inst(O_FSQRT, ti.mty, 0, args[0], VNONE, VNONE);
        } else if fv == VNONE && ext && self.pkg.cpu_of(&self.b).fma && ti.cls == VC_SCALAR && args.len() == 3 && (nm == "fma" && ti.mty == T_F64 || nm == "fmaf" && ti.mty == T_F32) && self.vty(
            args[0],
        ) == ti.mty && self.vty(args[1]) == ti.mty && self.vty(args[2]) == ti.mty {
            r = self.inst(O_FMA, ti.mty, 0, args[0], args[1], args[2]);
        } else if fv != VNONE || !self.rt_prim(nm, &*args, &mut r) && !self.panic_call(nm, &*args) && !self.mem_intrin(
            c,
            nm,
            &*args,
            &*tys,
            ti,
            &mut r,
        ) && !self.lanes_intrin(c, nm, &*args, ti, &mut r) {
            r = if gfn != VNONE {
                self.guarded_call(nm, goff, gvt, gtab, gfn, &*args, &*tys, nfixed, variadic, ti, c, b.module, dty, dst)
            } else {
                self.emit_call(nm, fv, &*args, &*tys, nfixed, variadic, ti, c, b.module, dty, dst)
            };
            if ext && fv == VNONE {
                self.mark_ext(nm);
            }
        }
        if t.dests_len == 1 && ti.cls == VC_SCALAR {
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, b.dest_arg(t.dests_start as usize), &mut p) || !self.write(c, p, r) {
                return false;
            }
        } else if t.dests_len == 1 && ti.cls == VC_MEM && r != dst {
            if self.word_result(c, b.module, dty, ti, fv != VNONE || ext) {
                let hfa_ty = self.hfa_elem_ty(c, b.module, dty, ti);
                let lay = self.layout_of(c, b.module, dty, ti) as usize;
                self.result_words(ti, dplace.addr, r, hfa_ty, lay);
            } else {
                self.memcpy(dplace.addr, r, ti.size);
            }
        }
        if ext && fv == VNONE && (nm == "abort" || nm == "exit" || nm == "_Exit" || nm == "quick_exit" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail") {
            let cb = self.b.current();
            if nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail" {
                self.b.blocks.index_mut(cb as usize).flags |= BLOCK_COLD;
            }
            let cbk = self.b.blocks[cb as usize];
            if cbk.len == 0 || !is_terminator(self.b.insts[(cbk.start + cbk.len - 1) as usize].op) {
                let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            }
            return true;
        }
        let cb = self.b.current();
        let cbk = self.b.blocks[cb as usize];
        if cbk.len != 0 && is_terminator(self.b.insts[(cbk.start + cbk.len - 1) as usize].op) {
            return true;
        }
        self.after_call(c, t);
        return true;
    }

    // Active only when `opt` runs to promote the staging slot; non-optimizing builds copy memory directly.
    pub(module) fn word_result(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI, cconv: bool) bool {
        if !self.opt {
            return false;
        }
        if cconv && ti.size > self.pkg.c_ret_regs && !(ti.size == 16 && self.int128(c, m, t)) {
            return false;
        }
        if ti.size == 0 || ti.size > self.pkg.ret_regs {
            return false;
        }
        for w in 0..(ti.size + 7) / 8 {
            let n = (ti.size - 8 * w).min(8);
            if (n & n - 1) != 0 {
                return false;
            }
        }
        let l = self.layout_of(c, m, t, ti) as usize;
        let nl = self.b.pool[l + 2] as usize;
        for q in 0..nl {
            let lt = self.b.pool[l + 4 + 2 * q] as u8;
            if !is_int(lt) && lt != T_PTR && !is_float(lt) {
                return false;
            }
        }
        return nl != 0;
    }

    pub(module) const fn is_hfa_layout(self: &Self, l: usize, want: u8) bool {
        let nl = self.b.pool[l + 2] as usize;
        let step = type_bytes(want, self.pkg.ptr_bytes);
        if nl == 0 || nl > 4 || self.b.pool[l] != step * nl as u32 {
            return false;
        }
        for q in 0..nl {
            if self.b.pool[l + 3 + 2 * q] != step * q as u32 || self.b.pool[l + 4 + 2 * q] as u8 != want {
                return false;
            }
        }
        return true;
    }

    fn hfa_elem_ty(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u8 {
        if t == TYPE_NONE || ti.size == 0 || ti.size > 32 {
            return T_NONE;
        }
        let l = self.layout_of(c, m, t, ti) as usize;
        if ti.size % 8 == 0 && self.is_hfa_layout(l, T_F64) {
            return T_F64;
        }
        if self.pkg.hfa_regs && ti.size <= 16 && ti.size % 4 == 0 && self.is_hfa_layout(l, T_F32) {
            return T_F32;
        }
        return T_NONE;
    }

    const fn word_field_ty(self: &Self, lay: usize, off: u32, n: u32) u8 {
        let nl = self.b.pool[lay + 2] as usize;
        for q in 0..nl {
            let fo = self.b.pool[lay + 3 + 2 * q];
            let ft = self.b.pool[lay + 4 + 2 * q] as u8;
            if fo == off && is_float(ft) && type_bytes(ft, self.pkg.ptr_bytes) == n {
                return ft;
            }
        }
        return int_type(n);
    }

    // Loads must immediately follow the call so `codegen::place::result_loads` reads them from return registers.
    fn result_words(self: &mut Self, ti: TyI, dst: Value, src: Value, hfa_ty: u8, lay: usize) {
        let mut ws = [VNONE, VNONE, VNONE, VNONE];
        if hfa_ty == T_F32 {
            let nw = ti.size / 4;
            for w in 0..nw {
                ws[w as usize] = self.load(T_F32, src, 4 * w, ti.align < 4);
            }
            for w in 0..nw {
                self.store(ws[w as usize], dst, 4 * w, ti.align < 4 || self.addr_unaligned(dst, 4 * w, 4));
            }
            return;
        }
        for w in 0..(ti.size + 7) / 8 {
            let off = 8 * w;
            let n = (ti.size - off).min(8);
            let ty = if hfa_ty == T_F64 {
                T_F64
            } else {
                self.word_field_ty(lay, off, n)
            };
            ws[w as usize] = self.load(ty, src, off, ti.align < n);
        }
        for w in 0..(ti.size + 7) / 8 {
            let n = (ti.size - 8 * w).min(8);
            self.store(ws[w as usize], dst, 8 * w, ti.align < n || self.addr_unaligned(dst, 8 * w, n));
        }
    }

    fn mem_intrin(
        self: &mut Self,
        c: &cbe::CEmit,
        name: str,
        a: &Vector<Value>,
        tys: &Vector<u32>,
        ti: TyI,
        out: &mut Value,
    ) bool {
        *out = VNONE;
        let isa = tgt::isa(Lower::p(c).arch).name;
        if !intrin::has(isa, name) {
            return false;
        }
        if intrin::find(isa, name).len() == 0 && a.len() == 1 && ti.cls == VC_SCALAR && (tys[0] & AGG) != 0 {
            let asz = self.b.pool[(tys[0] & ~AGG) as usize];
            let tb = type_bytes(ti.mty, self.pkg.ptr_bytes);
            if tb <= asz {
                *out = self.load(ti.mty, a[0], 0, false);
            } else {
                let s = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: tb, align: 16 });
                self.store(self.zero(ti.mty), s, 0, false);
                self.memcpy(s, a[0], asz);
                *out = self.load(ti.mty, s, 0, false);
            }
            return true;
        }
        if intrin::find(isa, name).len() == 0 && a.len() == 1 && ti.cls == VC_SCALAR {
            let from = self.vty(a[0]);
            let fb = type_bytes(from, self.pkg.ptr_bytes);
            let tb = type_bytes(ti.mty, self.pkg.ptr_bytes);
            if from == ti.mty {
                *out = a[0];
            } else if fb == tb {
                *out = self.inst(O_BITCAST, ti.mty, 0, a[0], VNONE, VNONE);
            } else if is_vec(from) && is_vec(ti.mty) && lane_type(from) == lane_type(ti.mty) && fb == 2 * tb {
                *out = self.vop((irc::OP_SIMD + irc::SIMD_LOW_HALF as u32) as u16, ti.mty, [a[0]], VNONE);
            } else {
                let big = ast::pick(fb > tb, from, ti.mty);
                let s = self.new_slot(
                    TyI { cls: VC_MEM, mty: T_NONE, size: type_bytes(big, self.pkg.ptr_bytes), align: 16 },
                );
                if tb > fb {
                    self.store(self.zero(ti.mty), s, 0, false);
                }
                self.store(a[0], s, 0, false);
                *out = self.load(ti.mty, s, 0, false);
            }
            return true;
        }
        let (sb, sf) = intrin::splat_form(name);
        if (sb != 0 || !sf) && a.len() == 1 && ti.cls == VC_SCALAR && is_vec(ti.mty) {
            let rb = type_bytes(ti.mty, 8);
            let lt = if sb == 0 {
                lane_type(ti.mty)
            } else if sf {
                ast::pick(sb == 4, T_F32, T_F64)
            } else {
                int_type(sb)
            };
            let vt = vec_type(lt, rb / type_bytes(lt, 8));
            let at = self.vty(a[0]);
            if at == lt || is_int(lt) && is_int(at) && type_bytes(at, 8) > type_bytes(lt, 8) {
                let x = if at == lt {
                    a[0]
                } else {
                    self.inst(O_TRUNC, lt, 0, a[0], VNONE, VNONE)
                };
                let v = self.inst(O_SPLAT, vt, 0, x, VNONE, VNONE);
                *out = if vt == ti.mty {
                    v
                } else {
                    self.inst(O_BITCAST, ti.mty, 0, v, VNONE, VNONE)
                };
                return true;
            }
        }
        if intrin::lane_read(name) && a.len() == 2 && ti.cls == VC_SCALAR && is_vec(self.vty(a[0])) && lane_type(
            self.vty(a[0]),
        ) == ti.mty && (a[1] & (VPARAM | VFLAG)) == 0 && self.b.insts[a[1] as usize].op == O_ICONST {
            let k = self.b.insts[a[1] as usize].a;
            if k < lanes(self.vty(a[0])) {
                *out = self.inst(O_VEXTRACT, ti.mty, k as u16, a[0], VNONE, VNONE);
                return true;
            }
        }
        let f = intrin::mem_form(name);
        if f == intrin::MF_LOAD && a.len() == 1 && ti.cls == VC_SCALAR && is_vec(ti.mty) {
            *out = self.load(ti.mty, a[0], 0, true);
            return true;
        }
        if f == intrin::MF_STORE && a.len() == 2 && is_vec(self.vty(a[1])) {
            self.store(a[1], a[0], 0, true);
            return true;
        }
        return false;
    }

    fn lanes_intrin(self: &mut Self, c: &cbe::CEmit, name: str, a: &Vector<Value>, ti: TyI, out: &mut Value) bool {
        if ti.cls != VC_SCALAR || !is_vec(ti.mty) {
            return false;
        }
        let lb = intrin::lane_form(tgt::isa(Lower::p(c).arch).name, name);
        let n = a.len();
        if lb == 0 || n as u32 * lb != ti.size {
            return false;
        }
        let lt = switch lb {
            1 => T_I8,
            2 => T_I16,
            4 => T_I32,
            _ => T_I64,
        };
        let mut konst = true;
        for k in 0..n {
            konst = konst && (a[k] & (VPARAM | VFLAG)) == 0 && self.b.insts[a[k] as usize].op == O_ICONST;
        }
        if konst {
            let mut bytes = String::new();
            for j in 0..n {
                let d = self.b.insts[a[j] as usize];
                let u = d.b as u64 << 32 | d.a as u64;
                for q in 0..lb {
                    bytes.push_byte((u >> 8 * q) as u8);
                }
            }
            let s = self.rodata(&mut bytes);
            let k = self.sym_of(s);
            let at = self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
            *out = self.load(ti.mty, at, 0, true);
            return true;
        }
        let s = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: ti.size, align: ti.align });
        for j in 0..n {
            let mut v = a[j];
            if self.vty(v) != lt {
                v = self.inst(O_TRUNC, lt, 0, v, VNONE, VNONE);
            }
            self.store(v, s, j as u32 * lb, false);
        }
        *out = self.load(ti.mty, s, 0, false);
        return true;
    }

    fn sys_prim(self: &mut Self, name: str, a: &Vector<Value>, out: &mut Value) bool {
        let code = switch name.slice(7, name.len()) {
            "spin" => SYS_SPIN,
            "barrier" => SYS_BARRIER,
            "keep" => SYS_KEEP,
            "cycles" => SYS_CYCLES,
            "fp_save" => SYS_FPSAVE,
            "gs_load" => SYS_GSLOAD,
            "gs_store" => SYS_GSSTORE,
            "cpuid" => SYS_CPUID,
            "xgetbv" => SYS_XGETBV,
            "svl" => SYS_SVL,
            "ctx_swap" => SYS_CTXSWAP,
            "ctx_entry" => SYS_CTXENTRY,
            "tpidrro" => SYS_TPIDRRO,
            "prefetch_r0" => SYS_PREFETCH_R0,
            "prefetch_r1" => SYS_PREFETCH_R1,
            "prefetch_r2" => SYS_PREFETCH_R2,
            "prefetch_rnta" => SYS_PREFETCH_RNTA,
            "prefetch_w0" => SYS_PREFETCH_W0,
            "prefetch_w1" => SYS_PREFETCH_W1,
            "prefetch_w2" => SYS_PREFETCH_W2,
            "prefetch_wnta" => SYS_PREFETCH_WNTA,
            "sfence" => SYS_SFENCE,
            _ => SYS_COUNT,
        };
        if code == SYS_COUNT || a.len() != sys_arity(code) as usize {
            return false;
        }
        let ty = ast::pick(
            code == SYS_CYCLES || code == SYS_GSLOAD || code == SYS_XGETBV || code == SYS_SVL || code == SYS_TPIDRRO,
            T_I64,
            T_NONE,
        );
        let mut ops: [Value; 3] = [VNONE, VNONE, VNONE];
        for k in 0..a.len() {
            ops[k] = a[k];
        }
        let v = self.inst(O_SYS, ty, code, ops[0], ops[1], ops[2]);
        if ty != T_NONE {
            *out = v;
        }
        return true;
    }

    // Intercepts `sc_*` runtime primitives (bit counts, wrapping/overflowing/wide 128-bit arithmetic,
    // half-float conversions, and `sc_sys_*` syscalls) and lowers them directly into LIR ops.
    fn rt_prim(self: &mut Self, name: str, a: &Vector<Value>, out: &mut Value) bool {
        *out = VNONE;
        if !name.starts_with("sc_") {
            return false;
        }
        let n = a.len();
        if name.starts_with("sc_sys_") {
            return self.sys_prim(name, a, out);
        }
        if n == 0 {
            if name == "sc_has_i128" || name == "sc_has_f128" {
                *out = self.iconst(T_I32, ast::pick(name == "sc_has_i128", 1u64, 0u64));
                return true;
            }
            if name == "sc_has_f16" {
                *out = self.iconst(T_I32, ast::pick(self.pkg.cpu_of(&self.b).half != HALF_NONE, 1u64, 0u64));
                return true;
            }
            return false;
        }
        if n == 1 && (name == "sc_clz64" || name == "sc_ctz64" || name == "sc_popcount64") {
            let op = ast::pick(name == "sc_clz64", O_CLZ, ast::pick(name == "sc_ctz64", O_CTZ, O_POPCNT));
            let c = self.inst(op, T_I64, 0, a[0], VNONE, VNONE);
            *out = self.inst(O_TRUNC, T_I32, 0, c, VNONE, VNONE);
            return true;
        }
        if n == 1 && (name == "sc_int_overflow" || name == "sc_int_div_zero" || name == "sc_int_div_overflow") {
            if !self.wrap || name != "sc_int_overflow" {
                self.emit_panic(a[0]);
            }
            return true;
        }
        if n == 2 && (name == "sc_wadd64" || name == "sc_wsub64" || name == "sc_wmul64") {
            *out = self.arith(
                ast::pick(name == "sc_wadd64", O_ADD, ast::pick(name == "sc_wsub64", O_SUB, O_MUL)),
                a[0],
                a[1],
            );
            return true;
        }
        if n == 2 && (name == "sc_wshl64" || name == "sc_wshr64" || name == "sc_wsar64") {
            let s = self.inst(O_ZEXT, T_I64, 0, a[1], VNONE, VNONE);
            *out = self.arith(
                ast::pick(name == "sc_wshl64", O_SHL, ast::pick(name == "sc_wshr64", O_LSHR, O_ASHR)),
                a[0],
                s,
            );
            return true;
        }
        if n == 2 && (name == "sc_mulo_u64" || name == "sc_mulo_i64") {
            *out = VFLAG | self.inst(O_MULO, T_I64, ast::pick(name == "sc_mulo_i64", OV_SIGNED, 0), a[0], a[1], VNONE);
            return true;
        }
        if n == 3 && name == "sc_mul64" {
            if self.pkg.mul_high {
                let lo = self.arith(O_MUL, a[0], a[1]);
                let hi = self.arith(O_MULHU, a[0], a[1]);
                self.store(hi, a[2], 0, false);
                *out = lo;
                return true;
            }
            let p = self.arith(O_MUL, self.wide(a[0]), self.wide(a[1]));
            self.store(self.high(p), a[2], 0, false);
            *out = self.inst(O_TRUNC, T_I64, 0, p, VNONE, VNONE);
            return true;
        }
        if n == 4 && name == "sc_div128by64" {
            let u = self.pair(a[1], a[0]);
            let v = self.wide(a[2]);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.arith(O_UREM, u, v), VNONE, VNONE), a[3], 0, false);
            *out = self.inst(O_TRUNC, T_I64, 0, self.arith(O_UDIV, u, v), VNONE, VNONE);
            return true;
        }
        if n == 7 && (name == "sc_i128_add" || name == "sc_i128_sub") {
            let op = ast::pick(name == "sc_i128_add", O_ADDO, O_SUBO);
            let lo = self.inst(op, T_I64, 0, a[0], a[2], VNONE);
            let c0 = self.inst(O_ZEXT, T_I64, 0, VFLAG | lo, VNONE, VNONE);
            let hi0 = self.inst(op, T_I64, 0, a[1], a[3], VNONE);
            let ch = self.inst(O_ZEXT, T_I64, 0, VFLAG | hi0, VNONE, VNONE);
            let hi = self.inst(op, T_I64, 0, hi0, c0, VNONE);
            let c = self.arith(O_OR, ch, self.inst(O_ZEXT, T_I64, 0, VFLAG | hi, VNONE, VNONE));
            self.store(lo, a[4], 0, false);
            self.store(hi, a[5], 0, false);
            self.store(c, a[6], 0, false);
            return true;
        }
        if n == 8 && name == "sc_i128_mul" {
            if self.pkg.mul_high {
                let p0_lo = self.arith(O_MUL, a[0], a[2]);
                let p0_hi = self.arith(O_MULHU, a[0], a[2]);
                let p1_lo = self.arith(O_MUL, a[0], a[3]);
                let p1_hi = self.arith(O_MULHU, a[0], a[3]);
                let p2_lo = self.arith(O_MUL, a[1], a[2]);
                let p2_hi = self.arith(O_MULHU, a[1], a[2]);
                let p3_lo = self.arith(O_MUL, a[1], a[3]);
                let p3_hi = self.arith(O_MULHU, a[1], a[3]);
                let s1a = self.inst(O_ADDO, T_I64, 0, p0_hi, p1_lo, VNONE);
                let c1a = self.inst(O_ZEXT, T_I64, 0, VFLAG | s1a, VNONE, VNONE);
                let r1 = self.inst(O_ADDO, T_I64, 0, s1a, p2_lo, VNONE);
                let c1b = self.inst(O_ZEXT, T_I64, 0, VFLAG | r1, VNONE, VNONE);
                let c1 = self.arith(O_ADD, c1a, c1b);
                let s2a = self.inst(O_ADDO, T_I64, 0, p1_hi, p2_hi, VNONE);
                let c2a = self.inst(O_ZEXT, T_I64, 0, VFLAG | s2a, VNONE, VNONE);
                let s2b = self.inst(O_ADDO, T_I64, 0, s2a, p3_lo, VNONE);
                let c2b = self.inst(O_ZEXT, T_I64, 0, VFLAG | s2b, VNONE, VNONE);
                let r2 = self.inst(O_ADDO, T_I64, 0, s2b, c1, VNONE);
                let c2c = self.inst(O_ZEXT, T_I64, 0, VFLAG | r2, VNONE, VNONE);
                let c2 = self.arith(O_ADD, self.arith(O_ADD, c2a, c2b), c2c);
                let r3 = self.arith(O_ADD, p3_hi, c2);
                self.store(p0_lo, a[4], 0, false);
                self.store(r1, a[5], 0, false);
                self.store(r2, a[6], 0, false);
                self.store(r3, a[7], 0, false);
                return true;
            }
            let p0 = self.arith(O_MUL, self.wide(a[0]), self.wide(a[2]));
            let m1 = self.arith(O_ADD, self.arith(O_MUL, self.wide(a[0]), self.wide(a[3])), self.high_wide(p0));
            let m2 = self.arith(O_ADD, m1, self.arith(O_MUL, self.wide(a[1]), self.wide(a[2])));
            let cy = self.inst(O_ZEXT, T_I128, 0, self.icmp(C_ULT, m2, m1), VNONE, VNONE);
            let h0 = self.arith(O_ADD, self.arith(O_MUL, self.wide(a[1]), self.wide(a[3])), self.high_wide(m2));
            let hi = self.arith(O_ADD, h0, self.arith(O_SHL, cy, self.w128(64)));
            self.store(self.inst(O_TRUNC, T_I64, 0, p0, VNONE, VNONE), a[4], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, m2, VNONE, VNONE), a[5], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, hi, VNONE, VNONE), a[6], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.high_wide(hi), VNONE, VNONE), a[7], 0, false);
            return true;
        }
        if n == 8 && name == "sc_i128_divmod" {
            let x = self.pair(a[0], a[1]);
            let y = self.pair(a[2], a[3]);
            let q = self.arith(O_UDIV, x, y);
            let r = self.arith(O_UREM, x, y);
            self.store(self.inst(O_TRUNC, T_I64, 0, q, VNONE, VNONE), a[4], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.high_wide(q), VNONE, VNONE), a[5], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, r, VNONE, VNONE), a[6], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.high_wide(r), VNONE, VNONE), a[7], 0, false);
            return true;
        }
        if n == 1 && (name == "sc_f16_to_f32" || name == "sc_f32_to_f16") {
            let to_f = name == "sc_f16_to_f32";
            if self.pkg.cpu_of(&self.b).half == HALF_NONE {
                let _ = self.call_sym("abort", a[0..0], [T_PTR as u32][0..0], T_NONE);
                *out = if to_f {
                    self.fconst(T_F32, 0)
                } else {
                    self.iconst(T_I16, 0)
                };
                return true;
            }
            *out = self.inst(ast::pick(to_f, O_HTOF, O_FTOH), ast::pick(to_f, T_F32, T_I16), 0, a[0], VNONE, VNONE);
            return true;
        }
        if name.starts_with("sc_f128_") {
            let _ = self.call_sym("abort", a[0..0], [T_PTR as u32][0..0], T_NONE);
            return true;
        }
        return false;
    }

    fn w128(self: &mut Self, v: u64) Value {
        let w = self.b.words.len() as u32;
        self.b.words.push(v);
        self.b.words.push(0);
        return self.inst(O_WCONST, T_I128, 0, w, 2, VNONE);
    }

    pub(module) fn wide(self: &mut Self, v: Value) Value {
        return self.inst(O_ZEXT, T_I128, 0, v, VNONE, VNONE);
    }

    pub(module) fn pair(self: &mut Self, lo: Value, hi: Value) Value {
        return self.arith(O_OR, self.arith(O_SHL, self.wide(hi), self.w128(64)), self.wide(lo));
    }

    fn high_wide(self: &mut Self, v: Value) Value {
        return self.arith(O_LSHR, v, self.w128(64));
    }

    fn high(self: &mut Self, v: Value) Value {
        return self.inst(O_TRUNC, T_I64, 0, self.high_wide(v), VNONE, VNONE);
    }

    fn const_cstr(self: &Self, v: Value, out: &mut String) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || v as usize >= self.b.insts.len() {
            return false;
        }
        let t = self.b.insts[v as usize];
        if t.op != O_SYMADDR || t.b != 0 || t.a as usize >= self.b.syms.len() {
            return false;
        }
        let sym = self.pkg.syms[self.b.syms[t.a as usize] as usize];
        if sym.kind != SK_DATA || sym.def == NONE || sym.def as usize >= self.pkg.data.len() {
            return false;
        }
        let dd = self.pkg.data[sym.def as usize];
        if !dd.readonly || dd.nrelocs != 0 || dd.nbytes == 0 || dd.bytes as usize + dd.nbytes as usize > self.pkg.bytes.len() {
            return false;
        }
        let start = dd.bytes as usize;
        let len = dd.nbytes as usize;
        if self.pkg.bytes[start + len - 1] != 0 {
            return false;
        }
        out.clear();
        for i in 0..len - 1 {
            let b = self.pkg.bytes[start + i];
            if b == 0 {
                return false;
            }
            out.push_byte(b);
        }
        return true;
    }

    fn emit_panic(self: &mut Self, msg_ptr: Value) {
        let cb = self.b.current();
        self.b.blocks.index_mut(cb as usize).flags |= BLOCK_COLD;
        let mut msg = String::new();
        if self.const_cstr(msg_ptr, &mut msg) {
            let mid = self.b.ref_msg(self.pkg.add_message(&msg));
            let _ = self.inst(O_PANIC, T_NONE, 0, mid, VNONE, VNONE);
        } else {
            let args: []Value = [msg_ptr];
            let tys: []u32 = [T_PTR as u32];
            let _ = self.call_sym("__sc_panic", args, tys, T_NONE);
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        }
    }

    fn panic_call(self: &mut Self, name: str, a: &Vector<Value>) bool {
        if name == "__sc_panic" && a.len() == 1 {
            self.emit_panic(a[0]);
            return true;
        }
        return false;
    }

    fn after_call(self: &mut Self, c: &cbe::CEmit, t: irc::Terminator) {
        let m = t.callee.module as usize;
        let pk = Lower::p(c);
        let nr = t.callee.node != NODE_NONE && m < pk.modules.len() && pk.modules.at(m).has_ast && Lower::ast(
            c,
            t.callee.module,
        ).attr_of(t.callee.node, AttrKind::ATTR_NORETURN) != null;
        if t.t0 == irc::IR_NONE || nr {
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return;
        }
        self.goto(t.t0);
    }

    const fn moved_arg(b: &irc::CoreBody, t: &irc::Terminator, l: u32) bool {
        for i in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + i) as usize));
            if op.kind != irc::OP_CONST && b.place(op.data).base == l {
                return true;
            }
        }
        return false;
    }

    pub(module) fn closure_caps(c: &cbe::CEmit, y: Ty) u32 {
        return switch Lower::ast(c, y.module).closure_fact_ref(y.as_data.decl) {
            Some(cf) => cf.ncaps,
            None => 0,
        };
    }

    // Mark immutable entry parameters holding a `dyn` fat pointer (`&dyn`, `&mut dyn`, `Box<dyn>`,
    // `&Box<dyn>`, `&&dyn`) as `REF_READONLY` with an owned vtable slot at offset `ptr_bytes`, so
    // vtable loads become `CL_FROZEN` and hoist across indirect calls without freezing `.data`.
    fn mark_dyn_param(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, fa: Value, stars: u32) {
        if fa == VNONE || (fa & VPARAM) == 0 || stars > 1 || self.b.blocks.len() == 0 {
            return;
        }
        let p0 = self.b.blocks[0].param_start;
        let p = fa & ~VPARAM;
        if p < p0 || p >= p0 + self.b.refs.len() as u32 {
            return;
        }
        let op = b.operand(opid);
        if op.kind != irc::OP_COPY && op.kind != irc::OP_MOVE {
            return;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || pl.base < b.returns || pl.base >= b.returns + b.args {
            return;
        }
        let l = pl.base;
        if stars == 0 {
            if b.local(l).is_mutable {
                return;
            }
        } else {
            let mut pm = b.module;
            let mut pt = TYPE_NONE;
            let py = Lower::resolved(c, b.module, b.local(l).ty, &mut pm, &mut pt);
            if py.kind != TypeKind::TYPE_REFERENCE || py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                return;
            }
        }
        let k = p - p0;
        self.b.refs[k as usize] |= REF_READONLY;
        let key = k as u64 << 32 | self.pkg.ptr_bytes as u64;
        for q in 0..self.b.owned.len() {
            if self.b.owned[q] == key {
                return;
            }
        }
        self.b.owned.push(key);
    }

    fn record_proved_bce(self: &mut Self, c: &cbe::CEmit, b: &irc::CoreBody, sp: tok::Span, is_range: bool) {
        let rep = Lower::p(c).opt_rep;
        // Safety: non-null `opt_rep` points to the package's synchronized optimization-report sink.
        if rep == null || !unsafe (*rep).on {
            return;
        }
        let pk = Lower::p(c);
        let m = b.module as usize;
        let file = if m < pk.modules.len() {
            pk.modules.at(m).file.as_str()
        } else {
            "?"
        };
        let (line, col) = if m < pk.lines.len() {
            optr::span_line_col(&pk.lines[m], sp.start)
        } else {
            (0u32, 0u32)
        };
        self.rep_batch.push(
            optr::Entry {
                pass: optr::PASS_BOUNDS_CHECK,
                status: optr::ST_ELIMINATED,
                line: line,
                col: col,
                lanes: 0,
                copies: 0,
                file: String::from_str(file),
                function: self.rep_fn.clone(),
                callee: String::new(),
                kind: String::from_str(
                    if is_range {
                        "range"
                    } else {
                        "element"
                    },
                ),
                reason: String::from_str("prover"),
            },
        );
    }

    // Lowers prover-verified stdlib indexing, slicing, and element-set calls directly to unchecked
    // pointer arithmetic and tagged loads/stores, preserving drop ordering on overwritten elements.
    // Returns `0` when unhandled, `1` when lowered to unchecked pointer/slice ops, or `2` on lowering error.
    fn proved_bounds_call(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) u8 {
        let sbk = inl::std_bounds_kind(Lower::p(c), t.callee, t.args_len);
        if sbk == irc::SBK_NONE {
            return 0;
        }
        let mut dm0 = b.module;
        let mut dt0 = TYPE_NONE;
        let mut ds0: u32 = 0;
        if c.dyn_recv_of(b, &t, &mut dm0, &mut dt0, &mut ds0) != irc::IR_NONE {
            return 0;
        }
        let op0 = b.oper_arg(t.args_start as usize);
        let aty0 = Lower::op_ty(b, op0);
        let mut rti = TyI { cls: 0 };
        if !self.ty(c, b.module, aty0, &mut rti) {
            return 2;
        }
        self.bind_callee(c, b, &t, false);
        let am0 = self.arg_mode(c, b, t.callee, 0, op0);
        let mut recv_ptr = VNONE;
        if sbk == irc::SBK_SLICE_SET {
            if am0 == AM_DEREF {
                recv_ptr = self.operand(c, b, op0);
            } else {
                recv_ptr = self.operand_addr(c, b, op0, rti);
            }
        } else if am0 == AM_REF {
            let op = b.operand(op0);
            recv_ptr = if op.kind == irc::OP_CONST || rti.cls != VC_MEM {
                self.operand_addr(c, b, op0, rti)
            } else {
                self.place_addr(c, b, op.data)
            };
        } else if am0 == AM_ZST_REF {
            recv_ptr = self.sentinel(c, b.module, aty0);
        } else if am0 == AM_BOX || am0 == AM_BOXREF {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let mut y = Lower::resolved(c, b.module, aty0, &mut rm, &mut rt);
            let ba = if am0 == AM_BOXREF {
                let p = self.operand(c, b, op0);
                y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
                p
            } else {
                self.operand_addr(c, b, op0, rti)
            };
            let mut f = FIELD_NONE;
            let _ = y;
            if ba != VNONE && self.named_field(c, rm, rt, "ptr", &mut f) {
                recv_ptr = self.load_tagged(T_PTR, ba, f.off, false, self.tag_of(T_PTR, false));
            }
        } else {
            recv_ptr = self.operand(c, b, op0);
        }
        self.binds.clear();
        if recv_ptr == VNONE {
            return 2;
        }
        // Extract receiver data pointer (unwrapping ref/Box/Slice headers) and dispatch by bounds kind.
        let base = if sbk == irc::SBK_ARR_ELEM_PTR || sbk == irc::SBK_ARR_RANGE_SLICE || sbk == irc::SBK_ARR_SET {
            recv_ptr
        } else {
            self.load_tagged(T_PTR, recv_ptr, 0, false, self.tag_of(T_PTR, false))
        };
        let pi = self.ptr_int();
        let pb = self.pkg.ptr_bytes;
        if sbk == irc::SBK_ELEM_PTR || sbk == irc::SBK_ARR_ELEM_PTR {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let dty = b.place(dp).ty;
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let ry = Lower::resolved(c, b.module, dty, &mut rm, &mut rt);
            if ry.kind != TypeKind::TYPE_REFERENCE && ry.kind != TypeKind::TYPE_POINTER {
                return 0;
            }
            let mut em = rm;
            let mut et = TYPE_NONE;
            if !c.mg.resolve(rm, ry.as_data.elem, &mut em, &mut et) {
                return 0;
            }
            let mut eti = TyI { cls: 0 };
            if !self.ty(c, em, et, &mut eti) {
                return 2;
            }
            let raw_idx = self.operand(c, b, b.oper_arg((t.args_start + 1) as usize));
            if raw_idx == VNONE {
                return 2;
            }
            let idx = self.int_to(raw_idx, pi, false);
            let n0 = self.b.insts.len() as u32;
            let mut ptr = if eti.cls == VC_ZST || eti.size == 0 {
                base
            } else {
                self.ptradd(base, idx, eti.size, 0)
            };
            if ry.kind == TypeKind::TYPE_REFERENCE {
                if (ptr & (VPARAM | VFLAG)) == 0 && ptr != VNONE && ptr >= n0 && self.b.insts[ptr as usize].op == O_PTRADD {
                    self.b.insts.index_mut(ptr as usize).aux |= PTR_NONNULL;
                } else {
                    ptr = self.nonnull_copy(ptr);
                }
            }
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut p) || !self.write(c, p, ptr) {
                return 2;
            }
            self.record_proved_bce(c, b, t.span, false);
            return 1;
        }
        if sbk == irc::SBK_STR_BYTE_AT {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let raw_idx = self.operand(c, b, b.oper_arg((t.args_start + 1) as usize));
            if raw_idx == VNONE {
                return 2;
            }
            let idx = self.int_to(raw_idx, pi, false);
            let ep = self.ptradd(base, idx, 1, 0);
            let byte = self.load_tagged(T_I8, ep, 0, false, self.tag_of(T_I8, false));
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut p) || !self.write(c, p, byte) {
                return 2;
            }
            self.record_proved_bce(c, b, t.span, false);
            return 1;
        }
        if sbk == irc::SBK_STR_SLICE {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let rlo = self.operand(c, b, b.oper_arg((t.args_start + 1) as usize));
            let rhi = self.operand(c, b, b.oper_arg((t.args_start + 2) as usize));
            if rlo == VNONE || rhi == VNONE {
                return 2;
            }
            let lo = self.int_to(rlo, pi, false);
            let hi = self.int_to(rhi, pi, false);
            let ptr = self.ptradd(base, lo, 1, 0);
            let len = self.arith(O_SUB, hi, lo);
            let mut dplace = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut dplace) {
                return 2;
            }
            self.store_tagged(ptr, dplace.addr, 0, false, self.tag_of(T_PTR, false));
            self.store_tagged(len, dplace.addr, pb, false, self.tag_of(pi, false));
            self.record_proved_bce(c, b, t.span, true);
            return 1;
        }
        // Range-slicing (`Range` struct `{ start, end, inclusive }`) computes `hi = end + inclusive`.
        if sbk == irc::SBK_RANGE_SLICE || sbk == irc::SBK_ARR_RANGE_SLICE {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let dty = b.place(dp).ty;
            let mut esize: u32 = 1;
            if !Lower::is_str(c, b.module, dty) {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                let ry = Lower::resolved(c, b.module, dty, &mut rm, &mut rt);
                if ry.kind != TypeKind::TYPE_INSTANCE {
                    return 0;
                }
                let inst = Lower::ast(c, rm).instance(ry.as_data.inst);
                if inst.n == 0 {
                    return 0;
                }
                let mut em = rm;
                let mut et = TYPE_NONE;
                if !c.mg.resolve(rm, inst.args[0], &mut em, &mut et) {
                    return 0;
                }
                let mut eti = TyI { cls: 0 };
                if !self.ty(c, em, et, &mut eti) {
                    return 2;
                }
                esize = ast::pick(eti.cls == VC_ZST, 0u32, eti.size);
            }
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let mut rati = TyI { cls: 0 };
            if !self.ty(c, b.module, Lower::op_ty(b, op1), &mut rati) {
                return 2;
            }
            let ra = self.operand_addr(c, b, op1, rati);
            if ra == VNONE {
                return 2;
            }
            let lo = self.load_tagged(pi, ra, 0, false, self.tag_of(pi, false));
            let end = self.load_tagged(pi, ra, pb, false, self.tag_of(pi, false));
            let inc = self.load(T_I8, ra, 2 * pb, false);
            let inc_u = self.int_to(inc, pi, false);
            let hi = self.arith(O_ADD, end, inc_u);
            let len = self.arith(O_SUB, hi, lo);
            let ptr = if esize == 0 {
                base
            } else {
                self.ptradd(base, lo, esize, 0)
            };
            let mut dplace = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut dplace) {
                return 2;
            }
            self.store_tagged(ptr, dplace.addr, 0, false, self.tag_of(T_PTR, false));
            self.store_tagged(len, dplace.addr, pb, false, self.tag_of(pi, false));
            self.record_proved_bce(c, b, t.span, true);
            return 1;
        }
        // Element-set: preserve drop semantics by saving and dropping the old element after overwriting.
        if sbk == irc::SBK_ELEM_SET || sbk == irc::SBK_SLICE_SET || sbk == irc::SBK_ARR_SET {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let op2 = b.oper_arg((t.args_start + 2) as usize);
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let mut ry = Lower::resolved(c, b.module, aty0, &mut rm, &mut rt);
            if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                ry = Lower::resolved(c, rm, ry.as_data.elem, &mut rm, &mut rt);
            }
            let mut em = rm;
            let mut et = TYPE_NONE;
            if ry.kind == TypeKind::TYPE_ARRAY {
                if !c.mg.resolve(rm, ry.as_data.elem, &mut em, &mut et) {
                    return 0;
                }
            } else if ry.kind == TypeKind::TYPE_INSTANCE {
                let inst = Lower::ast(c, rm).instance(ry.as_data.inst);
                if inst.n == 0 || !c.mg.resolve(rm, inst.args[0], &mut em, &mut et) {
                    return 0;
                }
            } else {
                return 0;
            }
            let mut eti = TyI { cls: 0 };
            if !self.ty(c, em, et, &mut eti) {
                return 2;
            }
            let aty2 = Lower::op_ty(b, op2);
            let mut vti = TyI { cls: 0 };
            if !self.ty(c, b.module, aty2, &mut vti) {
                return 2;
            }
            if eti.cls == VC_SCALAR {
                if aty2 != TYPE_NONE && vti.cls != VC_SCALAR {
                    return 0;
                }
            } else if eti.cls == VC_MEM {
                if vti.cls != VC_MEM || vti.size != eti.size {
                    return 0;
                }
            }
            let raw_idx = self.operand(c, b, op1);
            if raw_idx == VNONE {
                return 2;
            }
            let idx = self.int_to(raw_idx, pi, false);
            let ep = if eti.cls == VC_ZST || eti.size == 0 {
                base
            } else {
                self.ptradd(base, idx, eti.size, 0)
            };
            let etag = self.tag_of_type(c, eti.mty, em, et, false);
            let need_drop = c.is_destructible(em, et);
            if need_drop && eti.cls == VC_ZST {
                if !self.drop_at(c, em, et, ep, 0) {
                    return 2;
                }
            } else {
                let mut tmp = VNONE;
                if need_drop {
                    tmp = self.new_slot(eti);
                    if eti.cls == VC_SCALAR {
                        let old = self.load_tagged(eti.mty, ep, 0, false, etag);
                        self.store_tagged(old, tmp, 0, false, etag);
                    } else {
                        self.memcpy(tmp, ep, eti.size);
                    }
                }
                if eti.cls == VC_SCALAR {
                    self.hint = eti;
                    let mut nv = self.operand(c, b, op2);
                    if nv == VNONE {
                        return 2;
                    }
                    if aty2 != TYPE_NONE && vti.mty != eti.mty {
                        nv = self.fit(nv, eti.mty, Lower::signed(c, b.module, aty2));
                    }
                    self.store_tagged(nv, ep, 0, false, etag);
                } else if eti.cls == VC_MEM || need_drop {
                    if !self.operand_into(c, b, op2, ep, eti) {
                        return 2;
                    }
                }
                if tmp != VNONE && !self.drop_at(c, em, et, tmp, 0) {
                    return 2;
                }
            }
            self.record_proved_bce(c, b, t.span, false);
            return 1;
        }
        return 0;
    }

    fn intrinsic_call(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let k = t.intr;
        let mut v = Vector::<Value>::new();
        for i in 0..t.args_len {
            let x = self.operand(c, b, b.oper_arg((t.args_start + i) as usize));
            if x == VNONE {
                return self.fail("intrinsic-argument");
            }
            v.push(x);
        }
        let mut res = VNONE;
        if k == irc::CI_MEMCPY || k == irc::CI_MEMMOVE {
            let n = self.int_to(v[2], self.ptr_int(), false);
            let _ = self.inst(O_MEMCPY, T_NONE, ast::pick(k == irc::CI_MEMMOVE, MEM_OVERLAP, 0), v[0], v[1], n);
            res = v[0];
        } else if k == irc::CI_MEMSET {
            let n = self.int_to(v[2], self.ptr_int(), false);
            let byte = self.int_to(v[1], T_I8, false);
            let _ = self.inst(O_MEMSET, T_NONE, 0, v[0], byte, n);
            res = v[0];
        } else if k == irc::CI_FENCE {
            return self.with_order(c, b, t, &v, 0, NONE);
        } else if k == irc::CI_ATOMIC_LOAD {
            return self.with_order(c, b, t, &v, 1, NONE);
        } else if k == irc::CI_ATOMIC_STORE || k == irc::CI_ATOMIC_RMW {
            return self.with_order(c, b, t, &v, 2, NONE);
        } else if k == irc::CI_ATOMIC_CAS {
            return self.with_order(c, b, t, &v, 4, 5);
        } else {
            return self.fail("intrinsic-call");
        }
        if t.dests_len == 1 && res != VNONE {
            let mut p = PlaceRef { kind: 0 };
            let mut ti = TyI { cls: 0 };
            let dp = b.dest_arg(t.dests_start as usize);
            if !self.ty(c, b.module, b.place(dp).ty, &mut ti) {
                return false;
            }
            if ti.cls == VC_SCALAR {
                return self.place(c, b, dp, &mut p) && self.write(c, p, res);
            }
        }
        return true;
    }

    fn with_order(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: irc::Terminator,
        v: &Vector<Value>,
        oi: u32,
        fi: u32,
    ) bool {
        let mut so: i64 = 0;
        let mut fo: i64 = 0;
        let sk = self.const_int(c, b, b.oper_arg((t.args_start + oi) as usize), &mut so);
        let fk = fi == NONE || self.const_int(c, b, b.oper_arg((t.args_start + fi) as usize), &mut fo);
        let mut dti = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        if t.dests_len == 1 && !self.ty(c, b.module, b.place(b.dest_arg(t.dests_start as usize)).ty, &mut dti) {
            return false;
        }
        let mut rslot = VNONE;
        if dti.cls == VC_SCALAR {
            rslot = self.new_slot(dti);
        }
        if sk && fk {
            if !self.atomic(c, b, t, v, so, fo, rslot, dti.mty) {
                return false;
            }
        } else {
            let done = self.block();
            let fcodes: []u64 = [0, 1, 4];
            let mut fbl = Vector::<u32>::new();
            if fk {
                let k = self.block();
                self.jmp(k);
                fbl.push(k);
            } else {
                self.order_switch(v[fi as usize], fcodes, &mut fbl);
            }
            for j in 0..fbl.len() {
                self.b.begin(fbl[j]);
                let f = ast::pick(fk, fo, fcodes[j] as i64);
                let scodes: []u64 = [0, 1, 2, 3, 4];
                let mut sbl = Vector::<u32>::new();
                if sk {
                    sbl.push(fbl[j]);
                } else {
                    self.order_switch(v[oi as usize], scodes, &mut sbl);
                }
                for i in 0..sbl.len() {
                    if !sk {
                        self.b.begin(sbl[i]);
                    }
                    if !self.atomic(c, b, t, v, ast::pick(sk, so, i as i64), f, rslot, dti.mty) {
                        return false;
                    }
                    self.jmp(done);
                }
            }
            self.b.begin(done);
        }
        if rslot != VNONE {
            let r = self.load(dti.mty, rslot, 0, false);
            let mut p = PlaceRef { kind: 0 };
            return self.place(c, b, b.dest_arg(t.dests_start as usize), &mut p) && self.write(c, p, r);
        }
        return true;
    }

    fn order_switch(self: &mut Self, ov: Value, codes: []u64, out: &mut Vector<u32>) {
        let mut es = Vector::<u32>::with_capacity(codes.len() + 1);
        let w0 = self.b.words.len() as u32;
        for i in 0..codes.len() {
            let k = self.block();
            out.push(k);
            es.push(self.edge(k, NONE, NONE));
            self.b.words.push(codes[i]);
        }
        let bad = self.panic_block("invalid memory order");
        es.push(self.edge(bad, NONE, NONE));
        let el = self.b.pool_list(es[0..es.len()]);
        let o = self.int_to(ov, T_I32, false);
        let _ = self.inst(O_SWITCH, T_NONE, codes.len() as u16, o, w0, el);
    }

    fn atomic(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: irc::Terminator,
        v: &Vector<Value>,
        so: i64,
        fo: i64,
        rslot: Value,
        rty: u8,
    ) bool {
        let k = t.intr;
        let valid = if k == irc::CI_ATOMIC_LOAD {
            so == 0 || so == 1 || so == 4
        } else if k == irc::CI_ATOMIC_STORE {
            so == 0 || so == 2 || so == 4
        } else {
            so >= 0 && so <= 4 && (fo == 0 || fo == 1 || fo == 4)
        };
        if !valid {
            let one = self.iconst(T_I8, 1);
            self.check(one, "invalid memory order");
            return true;
        }
        let o = so as u16;
        let mut r = VNONE;
        if k == irc::CI_FENCE {
            let _ = self.inst(O_FENCE, T_NONE, o, VNONE, VNONE, VNONE);
        } else if k == irc::CI_ATOMIC_LOAD {
            let ld_o = if self.relaxed_acquire && o == 0 {
                1u16
            } else {
                o
            };
            r = self.inst(O_ALOAD, rty, ld_o, v[0], VNONE, 0);
        } else if k == irc::CI_ATOMIC_STORE {
            let _ = self.inst(O_ASTORE, T_NONE, o, v[0], v[1], 0);
        } else if k == irc::CI_ATOMIC_RMW {
            let mut s = String::new();
            let _ = c.term_callee_sym(b, &t, false, &mut s);
            let nm = s.as_str();
            let op = if nm.contains("_swap_") {
                RMW_XCHG
            } else if nm.contains("_add_") {
                RMW_ADD
            } else if nm.contains("_sub_") {
                RMW_SUB
            } else if nm.contains("_and_") {
                RMW_AND
            } else if nm.contains("_or_") {
                RMW_OR
            } else {
                RMW_XOR
            };
            r = self.inst(O_ARMW, self.vty(v[1]), o | op << 4, v[0], v[1], 0);
        } else {
            let mut wk: i64 = 0;
            let weak = self.const_int(c, b, b.oper_arg((t.args_start + 3) as usize), &mut wk) && wk != 0;
            let mut cas_so = o;
            let mut cas_fo = fo as u16;
            if self.relaxed_acquire && cas_fo == 0 {
                cas_fo = 1;
                if cas_so == 0 {
                    cas_so = 1;
                } else if cas_so == 2 {
                    cas_so = 3;
                }
            }
            r = self.inst(O_ACAS, T_I8, cas_so | cas_fo << 3 | ast::pick(weak, ACAS_WEAK, 0), v[0], v[1], v[2]);
        }
        if rslot != VNONE && r != VNONE {
            self.store(r, rslot, 0, false);
        }
        return true;
    }
}

extend Lower {
    pub(module) fn finish(self: &mut Self) bool {
        let mut k: usize = 0;
        while k < self.phis.len() {
            let ph = self.phis[k];
            let p0 = self.npred[ph.blk as usize];
            let p1 = self.npred[ph.blk as usize + 1];
            let ops = self.phi_ops.len() as u32;
            for q in p0..p1 {
                self.phi_ops.push(VNONE);
            }
            for q in p0..p1 {
                let v = self.read_var(ph.var, self.preds[q as usize]);
                self.phi_ops[(ops + q - p0) as usize] = v;
            }
            self.phis.index_mut(k).ops = ops;
            self.phis.index_mut(k).nops = p1 - p0;
            k += 1;
        }
        let mut changed = true;
        for _ in 0..self.phis.len() + 1 {
            if !changed {
                break;
            }
            changed = false;
            for i in 0..self.phis.len() {
                let ph = self.phis[i];
                if ph.repl != VNONE {
                    continue;
                }
                let me = VPARAM | PHI_TAG | i as u32;
                let mut same = VNONE;
                let mut trivial = true;
                for q in 0..ph.nops {
                    let v = self.find(self.phi_ops[(ph.ops + q) as usize]);
                    if v == me || v == same {
                        continue;
                    }
                    if same != VNONE {
                        trivial = false;
                        break;
                    }
                    same = v;
                }
                if trivial {
                    if same == VNONE {
                        same = self.zero(ph.ty);
                    }
                    self.phis.index_mut(i).repl = same;
                    changed = true;
                }
            }
        }
        for i in 0..self.pan_list.len() {
            let e = self.pan_list[i];
            self.b.begin((e >> 32) as u32);
            self.loc = self.pan_loc[i];
            let m = self.b.ref_msg(e as u32);
            let _ = self.inst(O_PANIC, T_NONE, 0, m, VNONE, VNONE);
        }
        let np0 = self.b.blocks[0].param_len as u32;
        let mut pidx = replace(&mut self.ls.fi_pidx, Vector::<u32>::new());
        fill(&mut pidx, self.phis.len(), 0);
        let mut byblk = replace(&mut self.ls.fi_byblk, Vector::<u64>::new());
        byblk.truncate(0);
        for i in 0..self.phis.len() {
            if self.phis[i].repl == VNONE {
                byblk.push(self.phis[i].blk as u64 << 32 | i as u64);
            }
        }
        byblk.sort();
        self.b.params.truncate(np0 as usize);
        let mut j: usize = 0;
        for blk in 0..self.lblk.len() {
            let lb = self.lblk[blk];
            let st = self.b.params.len() as u32;
            while j < byblk.len() && (byblk[j] >> 32) as usize == blk {
                let i = byblk[j] as u32;
                pidx[i as usize] = self.b.params.len() as u32;
                self.b.params.push(self.phis[i as usize].ty);
                j += 1;
            }
            if lb != NONE {
                let bk = self.b.blocks.index_mut(lb as usize);
                bk.param_start = st;
                bk.param_len = (self.b.params.len() as u32 - st) as u16;
            }
        }
        for bi in 1..self.b.blocks.len() {
            let bk = self.b.blocks[bi];
            if bk.param_len == 0 {
                self.b.blocks.index_mut(bi).param_start = 0;
            }
        }
        if self.b.params.len() > 0x3FFFFFFF {
            self.ls.fi_pidx = pidx;
            self.ls.fi_byblk = byblk;
            return self.fail("parameters");
        }
        for i in 0..self.b.insts.len() {
            let t = self.b.insts[i];
            let f = op_info(t.op).form;
            let a = self.fin(t.a, &pidx, lv::operand_a(f));
            let bb = self.fin(t.b, &pidx, lv::operand_b(f));
            let cc = self.fin(t.c, &pidx, lv::operand_c(f));
            let ins = self.b.insts.index_mut(i);
            ins.a = a;
            ins.b = bb;
            ins.c = cc;
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    let at = (t.c + q) as usize;
                    self.b.pool[at] = self.fin(self.b.pool[at], &pidx, true);
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    let at = (t.a + q) as usize;
                    self.b.pool[at] = self.fin(self.b.pool[at], &pidx, true);
                }
            }
        }
        let mut args = replace(&mut self.ls.fi_args, Vector::<Value>::new());
        for i in 0..self.b.insts.len() {
            let t = self.b.insts[i];
            if t.op == O_JMP {
                let e = self.real_edge(t.a, &pidx, &byblk, &mut args);
                self.b.insts.index_mut(i).a = e;
            } else if t.op == O_BR {
                let e1 = self.real_edge(t.b, &pidx, &byblk, &mut args);
                let e2 = self.real_edge(t.c, &pidx, &byblk, &mut args);
                self.b.insts.index_mut(i).b = e1;
                self.b.insts.index_mut(i).c = e2;
            } else if t.op == O_SWITCH {
                for q in 0..t.aux as u32 + 1 {
                    let at = (t.c + q) as usize;
                    let e = self.real_edge(self.b.pool[at], &pidx, &byblk, &mut args);
                    self.b.pool[at] = e;
                }
            }
        }
        self.ls.fi_pidx = pidx;
        self.ls.fi_byblk = byblk;
        self.ls.fi_args = args;
        return self.err.len() == 0;
    }

    const fn fin(self: &Self, v: Value, pidx: &Vector<u32>, is_value: bool) Value {
        if !is_value || v == VNONE {
            return v;
        }
        let x = self.find(v);
        if (x & VPARAM) != 0 && (x & PHI_TAG) != 0 {
            return VPARAM | pidx[(x & ~(VPARAM | PHI_TAG)) as usize];
        }
        return x;
    }

    fn real_edge(self: &mut Self, d: u32, pidx: &Vector<u32>, byblk: &Vector<u64>, args: &mut Vector<Value>) u32 {
        let de = self.edges[d as usize];
        args.truncate(0);
        if de.dst != NONE {
            let mut lo: usize = 0;
            let mut hi = byblk.len();
            while lo < hi {
                let mid = (lo + hi) / 2;
                if byblk[mid] >> 32 < de.dst as u64 {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            while lo < byblk.len() && (byblk[lo] >> 32) as u32 == de.dst {
                let ph = self.phis[(byblk[lo] as u32) as usize];
                let p0 = self.npred[de.dst as usize];
                let mut v = VNONE;
                for q in 0..ph.nops {
                    if self.preds[(p0 + q) as usize] == de.src {
                        v = self.phi_ops[(ph.ops + q) as usize];
                    }
                }
                args.push(self.fin(v, pidx, true));
                lo += 1;
            }
        }
        return self.b.edge(de.to, args[0..args.len()]);
    }
}
