// Atomic/RC counter obligations (`counted`..`count_start`), separation claims (`share_atom`,
// `nsh*`, `held_g*`, `ov_*`), and ownership-clause queries (`is_owns`, `body_owns`, `inv_owns`).
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import std::collections::heap as hp;
import ir::facts as fx;
import utils::diag_codes as dc;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

extend Prover {
    pub(module) const fn is_pre(self: &Self, d: DefId, want: u32) bool {
        let w = pick(want == 0, self.wpre, self.wpre_any);
        return w.node != NODE_NONE && d.module == w.mid && d.node == w.node;
    }

    pub(module) fn pre_value(self: &mut Self, f: u32, x: u32, state: &Vector<u32>) u32 {
        let i = switch self.fn_items.get(&f) {
            Some(k) => (*k) as usize,
            None => {
                return NONE;
            },
        };
        let d = self.fn_defs[i];
        let c = self.contract_of(d);
        let cb = switch self.contract_body(c) {
            Some(b) => b,
            None => {
                return pick(self.has_clause(c, CT_REQUIRES), NONE, self.tm.boolean(true));
            },
        };
        let mut frame = Vector::<u32>::new();
        fill(&mut frame, cb.locals_len() + 1);
        frame.set(cb.locals_len(), state[state.len() - 1]);
        if cb.args >= 1 {
            frame.set(cb.returns as usize, x);
        }
        let outer = replace(&mut self.subst, self.fn_binds[i].clone());
        let none = Vector::<u32>::new();
        let sp = tok::Span { start: 0, end: 0 };
        let mut g = self.tm.boolean(true);
        for j in 0..cb.contracts.len() {
            let s = cb.contracts[j];
            if s.kind == CT_REQUIRES {
                let (r, _v) = self.chain(cb, c.module, s, &frame, &none, true, sp);
                g = self.tm.and(g, r);
            }
        }
        self.subst = outer;
        return g;
    }

    pub(module) const fn is_shares(self: &Self, d: DefId, want: u32) bool {
        let w = pick(want == 0, self.wshare, self.wunits);
        return w.node != NODE_NONE && d.module == w.mid && d.node == w.node;
    }

    pub(module) fn int_const(self: &mut Self, x: u32) u32 {
        if !self.tm.is_int(x) {
            return NONE;
        }
        let k = self.tm.num_at(x);
        return self.tm.int(k, W_INT, true);
    }

    pub(module) fn counted(self: &mut Self, m: ModuleId, ty: TypeId) bool {
        let k = m as u64 << 32 | ty as u64;
        if let Some(x) = self.ctr_ty.get(&k) {
            return *x;
        }
        let mut fs = Vector::<u32>::new();
        self.counters_of(m, ty, &mut fs);
        self.ctr_ty.insert(k, fs.len() != 0);
        return fs.len() != 0;
    }

    fn counters_of(self: &Self, m: ModuleId, ty: TypeId, out: &mut Vector<u32>) {
        let (dm, dn) = self.decl_of(m, ty);
        if dn == NODE_NONE || !self.pkg().modules.at(dm as usize).has_ast || self.ast_of(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return;
        }
        let a = self.ast_of(dm);
        let ag = a.ext_agg(dn);
        for j in 0..ag.members.len {
            if a.attr_of(a.list(ag.members)[j as usize], AttrKind::ATTR_COUNTER) != null {
                out.push(j);
            }
        }
    }

    fn counter_field(self: &Self, m: ModuleId, ty: TypeId, fi: u32) (u32, DefId, bool) {
        let none = DefId { module: 0, node: NODE_NONE };
        let mut fs = Vector::<u32>::new();
        self.counters_of(m, ty, &mut fs);
        for k in 0..fs.len() {
            if fs[k] != fi {
                continue;
            }
            let (dm, dn) = self.decl_of(m, ty);
            let a = self.ast_of(dm);
            let f = a.list(a.ext(dn).aggregate.members)[fi as usize];
            let at = a.attr_ref(f, AttrKind::ATTR_COUNTER).unwrap();
            let name = self.text(dm, at.str_span);
            let gn = self.pkg().lookup_own(dm, name, false);
            let lock = a.attr_of(f, AttrKind::ATTR_COUNTER_LOCK) != null;
            return k as u32, DefId { module: dm, node: gn }, lock;
        }
        return NONE, none, false;
    }

    pub(module) fn counter_place(self: &Self, cb: &ir::CoreBody, cm: ModuleId, pl: &ir::Place, whole: bool) (
        TypeId,
        u32
    ) {
        let n = pl.proj_len;
        let d = pick(whole, 1u32, 2u32);
        if n < d {
            return TYPE_NONE, NONE;
        }
        let dj = cb.proj(pl.proj_start + n - d);
        if dj.kind != ir::PJ_DEREF {
            return TYPE_NONE, NONE;
        }
        let pty = if n - d == 0 {
            cb.local(pl.base).ty
        } else {
            cb.proj(pl.proj_start + n - d - 1).ty
        };
        if pty == TYPE_NONE || self.ast_of(cm).type_at(pty).kind != TypeKind::TYPE_POINTER {
            return TYPE_NONE, NONE;
        }
        let sty = dj.ty;
        let mut fs = Vector::<u32>::new();
        self.counters_of(cm, sty, &mut fs);
        if fs.len() == 0 {
            return TYPE_NONE, NONE;
        }
        if whole {
            return sty, NONE;
        }
        let fj = cb.proj(pl.proj_start + n - 1);
        if fj.kind != ir::PJ_FIELD {
            return TYPE_NONE, NONE;
        }
        let fi = if fj.sub != NODE_NONE {
            self.field_index(cm, sty, fj.sub)
        } else {
            fj.data as i64
        };
        if fi < 0 || !fs.contains(&(fi as u32)) {
            return TYPE_NONE, NONE;
        }
        return sty, fi as u32;
    }

    fn guard_fields(self: &Self, m: ModuleId, ty: TypeId, out: &mut Vector<u32>) {
        let mut fs = Vector::<u32>::new();
        self.counters_of(m, ty, &mut fs);
        for k in 0..fs.len() {
            let (_k, gd, _l) = self.counter_field(m, ty, fs[k]);
            if gd.node == NODE_NONE {
                continue;
            }
            let gb = switch self.kept(gd) {
                Some(b) => b,
                None => {
                    continue;
                },
            };
            if gb.args == 0 {
                continue;
            }
            for pi in 0..gb.places_len() {
                let pl = gb.place(pi as u32);
                if pl.base != gb.returns || pl.proj_len < 2 || gb.proj(pl.proj_start).kind != ir::PJ_DEREF {
                    continue;
                }
                let fj = gb.proj(pl.proj_start + 1);
                if fj.kind != ir::PJ_FIELD {
                    continue;
                }
                let fi = if fj.sub != NODE_NONE {
                    self.field_index(gd.module, gb.proj(pl.proj_start).ty, fj.sub)
                } else {
                    fj.data as i64
                };
                if fi >= 0 && !out.contains(&(fi as u32)) {
                    out.push(fi as u32);
                }
            }
        }
    }

    pub(module) fn guard_place(self: &Self, cb: &ir::CoreBody, cm: ModuleId, pl: &ir::Place) bool {
        let n = pl.proj_len;
        if n < 2 || cb.proj(pl.proj_start + n - 2).kind != ir::PJ_DEREF {
            return false;
        }
        let fj = cb.proj(pl.proj_start + n - 1);
        if fj.kind != ir::PJ_FIELD {
            return false;
        }
        let sty = cb.proj(pl.proj_start + n - 2).ty;
        let mut gf = Vector::<u32>::new();
        self.guard_fields(cm, sty, &mut gf);
        if gf.len() == 0 {
            return false;
        }
        let fi = if fj.sub != NODE_NONE {
            self.field_index(cm, sty, fj.sub)
        } else {
            fj.data as i64
        };
        return fi >= 0 && gf.contains(&(fi as u32));
    }

    pub(module) fn atomic_op(self: &Self, c: DefId) u8 {
        if c.node == NODE_NONE || (c.node & NODE_BODY) != 0 || self.pkg().modules.at(c.module as usize).path.as_str() != "atomic" {
            return 255;
        }
        let a = self.ast_of(c.module);
        if a.at_const(c.node).kind != NodeKind::NODE_FUNCTION {
            return 255;
        }
        let nm = self.text(c.module, a.at_const(a.ext_name(c.node)).span);
        return if nm.starts_with("add_") {
            CS_ADD
        } else if nm.starts_with("sub_") {
            CS_SUB
        } else if nm.starts_with("cas_") {
            CS_CAS
        } else if nm.starts_with("store_") {
            CS_STORE
        } else if nm.starts_with("load_") {
            9
        } else {
            255
        };
    }

    pub(module) fn ctr_scan(self: &mut Self, b: &ir::CoreBody) {
        self.ctr_tmp.clear();
        self.m = b.module;
        let mut tsp = Map::<u32, u64>::new();
        if self.ghost_fn {
            return;
        }
        for sid in 0..b.stmts_len() {
            let st = b.stmt(sid as u32);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_ADDR && rv.kind != ir::RV_REF {
                continue;
            }
            let rpl = b.place(rv.a);
            if (rv.kind == ir::RV_ADDR || rv.b != 0) && self.guard_place(b, b.module, &rpl) {
                self.report(
                    OB_COUNTER << 56 | 5 << 40 | sid as u64,
                    dc::COUNTER_STEP,
                    st.span,
                    format("a member a counter's guard reads is written only where its struct starts"),
                    String::from_str("write the whole struct (`*p = S { .. }`) where the body holds the guard"),
                );
                continue;
            }
            let (sty, _fi) = self.counter_place(b, b.module, &rpl, false);
            if sty == TYPE_NONE {
                continue;
            }
            let dp = b.place(st.place);
            if dp.proj_len != 0 {
                self.report(
                    OB_COUNTER << 56 | 1 << 40 | sid as u64,
                    dc::COUNTER_STEP,
                    st.span,
                    format("a counter field's address goes only to an atomic operation"),
                    String::from_str("an '@counter' field changes only at the steps the prover counts"),
                );
                continue;
            }
            self.ctr_tmp.insert(dp.base, rv.a);
            tsp.insert(dp.base, st.span.start as u64 << 32 | st.span.end as u64);
        }
        if self.ctr_tmp.len() == 0 {
            return;
        }
        let mut ok = Map::<u32, bool>::new();
        for _r in 0..4 {
            let n0 = self.ctr_tmp.len();
            for sid in 0..b.stmts_len() {
                let st = b.stmt(sid as u32);
                if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind != ir::RV_USE && rv.kind != ir::RV_CAST {
                    continue;
                }
                let op = b.operand(rv.a);
                if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 {
                    continue;
                }
                if let Some(cp) = self.ctr_tmp.get(&b.place(op.data).base) {
                    let c = *cp;
                    let dl = b.place(st.place).base;
                    ok.insert(rv.a, true);
                    if !self.ctr_tmp.contains_key(&dl) {
                        self.ctr_tmp.insert(dl, c);
                        tsp.insert(dl, st.span.start as u64 << 32 | st.span.end as u64);
                    }
                }
            }
            if self.ctr_tmp.len() == n0 {
                break;
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_CALL && t.args_len != 0 && self.atomic_op(t.callee) != 255 {
                ok.insert(b.oper_arg(t.args_start as usize), true);
            }
        }
        let mut bad = Vector::<u32>::new();
        for oi in 0..b.operands_len() {
            let op = b.operand(oi as u32);
            if op.kind == ir::OP_CONST {
                continue;
            }
            let pl = b.place(op.data);
            if self.ctr_tmp.contains_key(&pl.base) && (pl.proj_len != 0 || !ok.contains_key(&(oi as u32))) {
                bad.push(pl.base);
            }
        }
        for pi in 0..b.places_len() {
            let pl = b.place(pi as u32);
            if self.ctr_tmp.contains_key(&pl.base) && pl.proj_len != 0 {
                bad.push(pl.base);
            }
        }
        bad.sort();
        for j in 0..bad.len() {
            if j > 0 && bad[j] == bad[j - 1] {
                continue;
            }
            let l = &bad[j];
            let e = *tsp.get(l).unwrap();
            let sp = tok::Span { start: (e >> 32) as u32, end: e as u32 };
            self.report(
                OB_COUNTER << 56 | 2 << 40 | (*l) as u64,
                dc::COUNTER_STEP,
                sp,
                format("a counter field's address goes only to an atomic operation"),
                String::from_str("an '@counter' field changes only at the steps the prover counts"),
            );
        }
    }

    fn counter_guard(self: &mut Self, m: ModuleId, ty: TypeId, gd: DefId, p: u32, state: &Vector<u32>) u32 {
        if gd.node == NODE_NONE {
            return NONE;
        }
        let ga = self.ast_of(gd.module);
        if ga.at_const(gd.node).kind != NodeKind::NODE_FUNCTION {
            return NONE;
        }
        let fg = ga.ext(gd.node).function.generics;
        let mut binds = Vector::<u64>::new();
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(rm).instance(y.as_data.inst);
            if it.n as u32 != fg.len {
                return NONE;
            }
            for j in 0..fg.len {
                let (am, at) = self.resolve(rm, it.args[j as usize]);
                if self.subst.len() != 0 && !self.bound_generic(rm, it.args[j as usize]) && self.mentions_generic(
                    am,
                    at,
                    0,
                ) {
                    return NONE;
                }
                binds.push(gd.module as u64 << 32 | self.ast_of(gd.module).list(fg)[j as usize] as u64);
                binds.push(am as u64 << 32 | at as u64);
            }
        } else if fg.len != 0 {
            return NONE;
        }
        return self.inv_term(gd, binds, p, p, state);
    }

    fn guard_units(self: &mut Self, g: u32, p: u32, k: u32) i64 {
        if g == NONE {
            return 0;
        }
        let mut sg = Vector::<u64>::new();
        let v = self.ov;
        self.sh_g(g, v, &mut sg);
        let mut n: i64 = 0;
        for j in 0..sg.len() {
            let h = (sg[j] >> 32) as u32;
            let pv = *self.sh_p.get(&h).unwrap();
            let kn = *self.sh_kn.get(&h).unwrap();
            let (kc, nc) = ((kn >> 32) as u32, kn as u32);
            if (pv >> 32) as u32 == p && self.tm.num_at(kc).to_i64() == k as i64 {
                n += self.tm.num_at(nc).to_i64();
            }
        }
        return n;
    }

    fn unit_atom(self: &mut Self, p: u32, k: u32, n: i64) u32 {
        let kt = self.tm.int(wide(k), W_INT, true);
        let nt = self.tm.int(wide(n), W_INT, true);
        return self.share_atom(p, kt, nt);
    }

    fn count_ge(self: &mut Self, x: u32, xi: u32, lock: bool, a1: u32, r: u32) u32 {
        let ge = self.tm.cmp(T_LE, r, xi);
        if !lock {
            return ge;
        }
        let one = self.tm.int(Num::one(), W_INT, true);
        let isl = self.tm.cmp(T_EQ, x, a1);
        let nl = self.tm.not(isl);
        let a = self.tm.or(isl, ge);
        let b = self.tm.or(nl, self.tm.cmp(T_LE, r, one));
        return self.tm.and(a, b);
    }

    // Counter conservation: field value counts live `rc_share` units (locks count 1); a live
    // counter holds its guard, decrementing to 0 releases it, and starting a counter consumes it.
    pub(module) fn count_step(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        ty: TypeId,
        fi: u32,
        p: u32,
        o: u32,
        n: u32,
        d: u32,
        g: u32,
        op: u8,
        sp: tok::Span,
        key: u64,
    ) {
        let (k, gd, lock) = self.counter_field(cm, ty, fi);
        if k == NONE || p == NONE || n == NONE {
            return;
        }
        let mut mts = Vector::<u64>::new();
        self.member_types(cm, ty, &mut mts);
        let (w, sg) = self.ty_of((mts[fi as usize] >> 32) as ModuleId, (mts[fi as usize] & 0xFFFFFFFFu64) as TypeId);
        let a1 = if sg {
            self.tm.int(wide(-1), w, sg)
        } else {
            let (_lo, hi) = Terms::range(w, sg);
            self.tm.int(hi, w, sg)
        };
        let one = self.tm.int(Num::one(), w, sg);
        let one_i = self.tm.int(Num::one(), W_INT, true);
        let zero_i = self.tm.int(Num::zero(), W_INT, true);
        let v = self.ov;
        let mut fs = Vector::<u32>::new();
        self.counters_of(cm, ty, &mut fs);
        let oi = if o == NONE {
            NONE
        } else {
            self.widened(o, W_INT, true)
        };
        let ni = self.widened(n, W_INT, true);
        let mut lc = Vector::<u32>::new();
        self.lent_claims(cb, state, pc, &mut lc);
        let kt = self.tm.int(wide(k), W_INT, true);
        let nk = self.nsh(p, kt, v);
        // Phase 1: build the liveness predicate across all share-counting fields and locate old/new counts.
        let mut alive = self.tm.boolean(false);
        for j in 0..fs.len() {
            let jt = self.tm.int(wide(j as i64), W_INT, true);
            let nj = self.nsh(p, jt, v);
            alive = self.tm.or(alive, self.tm.cmp(T_LE, one_i, nj));
            if oi == NONE || j as u32 == k {
                continue;
            }
            let (_kj, gj, _lj) = self.counter_field(cm, ty, fs[j]);
            let gt = self.counter_guard(cm, ty, gj, p, state);
            let mk = self.guard_units(gt, p, k);
            if mk > 0 {
                let live = self.tm.cmp(T_LE, one_i, nj);
                let s0 = self.tm.arith(T_ADD, nk, self.tm.int(wide(mk), W_INT, true), W_INT, true);
                let f = self.tm.or(self.tm.not(live), self.count_ge(o, oi, lock, a1, s0));
                pc.push(self.tm.or(self.tm.not(g), f));
            }
        }
        if oi != NONE {
            let f = self.count_ge(o, oi, lock, a1, nk);
            pc.push(self.tm.or(self.tm.not(g), f));
        }
        let mut pg = pc.clone();
        pg.push(g);
        let gt0 = self.counter_guard(cm, ty, gd, p, state);
        if gt0 == NONE {
            self.report(
                OB_COUNTER << 56 | 4 << 40 | key,
                dc::COUNTER_STEP,
                sp,
                format("cannot find this counter's guard: the '@counter' spec function of the struct's file"),
                String::from_str("the guard takes the block's pointer and has the struct's type parameters"),
            );
            return;
        }
        let mut excl = true;
        for j in 0..fs.len() {
            excl = excl && self.guard_units(gt0, p, j as u32) == 0;
        }
        // Phase 2: classify the atomic/store counter operation (`CS_INIT`, `CS_STORE`, `CS_ADD`/`CS_SUB` by +/-1).
        let mut kind: u8 = 0;
        if op == CS_INIT {
            kind = 5;
        } else if op == CS_STORE {
            kind = pick(lock, 4u8, 0u8);
        } else if op == CS_ADD || op == CS_SUB {
            if self.holds(&pg, self.tm.cmp(T_EQ, d, one)) {
                kind = pick(op == CS_ADD, 1u8, 2u8);
            }
        } else if o != NONE && lock && self.holds(&pg, self.tm.cmp(T_EQ, n, a1)) {
            kind = 3;
        } else if o != NONE && self.holds(&pg, self.tm.cmp(T_EQ, n, self.tm.arith(T_ADD, o, one, w, sg))) {
            kind = 1;
        } else if o != NONE && self.holds(&pg, self.tm.cmp(T_EQ, n, self.tm.arith(T_SUB, o, one, w, sg))) {
            kind = 2;
        } else if op == CS_PLAIN && excl {
            kind = 5;
        }
        let nlit = if self.tm.is_int(n) {
            self.tm.num_at(n).to_i64()
        } else {
            0
        };
        // Phase 3: reject malformed counter steps, then verify guard transfer / release conservation obligations.
        if kind == 0 || kind == 5 && nlit < 1 || (kind == 1 || kind == 2) && oi == NONE || ni == NONE {
            self.report(
                OB_COUNTER << 56 | key,
                dc::COUNTER_STEP,
                sp,
                format("cannot prove that this write changes the counter by one, or starts it"),
                String::from_str(
                    "an '@counter' field steps by one (a plain or atomic add, sub or compare-and-swap), or starts at a positive literal where the body holds its guard",
                ),
            );
            return;
        }
        let ng = self.tm.not(g);
        let (req, pre, msg) = if kind == 1 {
            let ge1 = self.count_ge(o, oi, lock, a1, one_i);
            (
                NONE,
                self.tm.and(alive, self.tm.or(ng, ge1)),
                "cannot prove that the body holds a unit of this counter's block, and the count is at least 1"
            )
        } else if kind == 2 {
            (self.unit_atom(p, k, 1), self.tm.boolean(true), "cannot prove that the body holds a unit of this counter")
        } else if kind == 3 {
            (NONE, self.tm.or(ng, self.tm.cmp(T_EQ, o, one)), "cannot prove that this lock finds the count at 1")
        } else if kind == 4 {
            (
                self.unit_atom(p, LOCK_UNIT + k, 1),
                self.tm.cmp(T_EQ, n, one),
                "cannot prove that the body holds this counter's lock, and stores 1"
            )
        } else {
            (gt0, self.tm.boolean(true), "cannot prove that the body holds this counter's guard where it starts")
        };
        let nl = self.null_ptr();
        let isn = self.tm.cmp(T_EQ, p, nl);
        self.begin_ov_step(cb, state);
        let ob = if req == NONE {
            self.tm.or(isn, pre)
        } else {
            let rq = self.tm.or(isn, req);
            self.ov_name(rq, SRC_REQ);
            self.tm.or(isn, self.tm.and(req, pre))
        };
        self.oblige(pc, ob, OB_COUNTER << 56 | 1 << 39 | key, sp, String::from_str(msg), String::new());
        self.ov_apart(pc, sp);
        let tk = self.ov_take.clone();
        self.lent_take(cb, state, pc, &tk, sp);
        self.ov_switch();
        let lockok = if lock && o != NONE {
            self.tm.and(self.tm.cmp(T_NE, o, a1), self.tm.cmp(T_NE, n, a1))
        } else {
            self.tm.boolean(true)
        };
        let ens = if kind == 1 {
            let st = self.tm.cmp(T_EQ, ni, self.tm.arith(T_ADD, oi, one_i, W_INT, true));
            let c = self.tm.and(g, self.tm.and(st, lockok));
            self.tm.or(self.tm.not(c), self.unit_atom(p, k, 1))
        } else if kind == 2 {
            let st = self.tm.cmp(T_EQ, ni, self.tm.arith(T_SUB, oi, one_i, W_INT, true));
            let z = self.tm.and(g, self.tm.and(st, self.tm.and(lockok, self.tm.cmp(T_EQ, ni, zero_i))));
            let gt1 = self.counter_guard(cm, ty, gd, p, state);
            let e0 = self.tm.or(self.tm.not(z), pick(gt1 == NONE, self.tm.boolean(true), gt1));
            if op == CS_CAS {
                self.tm.and(e0, self.tm.or(g, self.unit_atom(p, k, 1)))
            } else {
                e0
            }
        } else if kind == 3 {
            self.tm.or(ng, self.unit_atom(p, LOCK_UNIT + k, 1))
        } else if kind == 4 {
            self.tm.boolean(true)
        } else {
            self.unit_atom(p, k, nlit)
        };
        pc.push(self.tm.not(isn));
        pc.push(ens);
        self.src_mark(ens, SRC_RES);
        self.sh_give(ens);
        self.ov_end();
    }

    pub(module) fn count_start(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        ty: TypeId,
        p: u32,
        x: u32,
        sp: tok::Span,
        key: u64,
    ) {
        let mut fs = Vector::<u32>::new();
        self.counters_of(cm, ty, &mut fs);
        let xa = self.tm.at(x);
        for pass in 0..2u32 {
            for k in 0..fs.len() {
                let (_k, gd, _l) = self.counter_field(cm, ty, fs[k]);
                let gt = self.counter_guard(cm, ty, gd, p, state);
                let mut shared = false;
                for j in 0..fs.len() {
                    shared = shared || self.guard_units(gt, p, j as u32) != 0;
                }
                if shared != (pass == 1) {
                    continue;
                }
                let n = if xa.op == T_AGG && fs[k] < xa.b {
                    self.tm.args[(xa.a + fs[k]) as usize]
                } else {
                    NONE
                };
                if n == NONE {
                    self.report(
                        OB_COUNTER << 56 | key | 3 << 40,
                        dc::COUNTER_STEP,
                        sp,
                        format("cannot prove that this write starts the counters at positive literals"),
                        String::new(),
                    );
                    return;
                }
                self.count_step(
                    cb,
                    cm,
                    state,
                    pc,
                    ty,
                    fs[k],
                    p,
                    NONE,
                    n,
                    NONE,
                    self.tm.boolean(true),
                    CS_INIT,
                    sp,
                    key | k as u64 << 44,
                );
            }
        }
    }

    pub(module) fn share_atom(self: &mut Self, p: u32, k: u32, n: u32) u32 {
        let (kc, nc) = (self.int_const(k), self.int_const(n));
        if kc == NONE || nc == NONE {
            return self.tm.var(W_BOOL, false);
        }
        let v = self.ov;
        let vt = self.tm.int(wide(v), 32, false);
        let mut xs = Vector::<u32>::with_capacity(4);
        xs.push(p);
        xs.push(kc);
        xs.push(nc);
        xs.push(vt);
        let h = self.tm.call(SHARE_KEY, &xs, W_BOOL, false);
        if !self.sh_p.contains_key(&h) {
            self.sh_p.insert(h, p as u64 << 32 | v as u64);
            self.sh_kn.insert(h, kc as u64 << 32 | nc as u64);
            let c = self.nsh(p, kc, v);
            let ge = self.tm.cmp(T_LE, nc, c);
            let nh = self.tm.not(h);
            let nge = self.tm.not(ge);
            let a = self.tm.or(nh, ge);
            let b = self.tm.or(h, nge);
            let f = self.tm.and(a, b);
            self.anchor(h, f);
        }
        return h;
    }

    pub(module) fn nsh(self: &mut Self, p: u32, k: u32, v: u32) u32 {
        let vt = self.tm.int(wide(v), 32, false);
        let mut xs = Vector::<u32>::with_capacity(3);
        xs.push(p);
        xs.push(k);
        xs.push(vt);
        let c = self.tm.call(NSH_KEY, &xs, W_INT, true);
        if self.tflag(c, TF_OV_DEFD) {
            return c;
        }
        self.tflag_set(c, TF_OV_DEFD);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let f = self.tm.cmp(T_LE, z, c);
        self.anchor(c, f);
        if v as usize >= self.ov_kind.len() || self.ov_kind[v as usize] == OV_BASE {
            return c;
        }
        if self.ov_psn[v as usize] == NONE {
            self.nsh_wait.push(c);
            self.nsh_wait.push(p);
            self.nsh_wait.push(k);
            self.nsh_wait.push(v);
            return c;
        }
        self.nsh_def(c, p, k, v);
        return c;
    }

    pub(module) fn fresh_apart(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let mut cs = Vector::<u64>::new();
        for (h, pv) in self.sh_p.iter() {
            let pk = *pv >> 32 << 32 | *self.sh_kn.get(h).unwrap() >> 32;
            push_uniq(&mut cs, pk);
        }
        cs.sort();
        let one = self.tm.int(Num::one(), W_INT, true);
        for j in 0..cs.len() {
            let (p, k) = ((cs[j] >> 32) as u32, cs[j] as u32);
            let c = self.nsh(p, k, self.ov_pre);
            let live = self.tm.cmp(T_LE, one, c);
            let nl = self.null_ptr();
            let isn = self.tm.cmp(T_EQ, p, nl);
            let e = self.tm.cmp(T_EQ, r, p);
            if self.holds(pc, self.tm.or(isn, live)) {
                pc.push(self.tm.not(e));
            }
        }
    }

    fn nsh_def(self: &mut Self, c: u32, p: u32, k: u32, v: u32) {
        let prev = self.ov_prev[v as usize];
        let c0 = self.nsh(p, k, prev);
        let rem = self.ov_kind[v as usize] == OV_REMOVE;
        let es = if rem {
            switch self.sh_tk.get(&v) {
                Some(x) => x.clone(),
                None => Vector::<u32>::new(),
            }
        } else {
            switch self.sh_gv.get(&v) {
                Some(x) => x.clone(),
                None => Vector::<u32>::new(),
            }
        };
        let mut sum = self.tm.int(Num::zero(), W_INT, true);
        let z = sum;
        let mut j: usize = 0;
        while j < es.len() {
            let x = es[j];
            let kn = *self.sh_kn.get(&x).unwrap();
            let (pj, kj, nj, g) = (
                (*self.sh_p.get(&x).unwrap() >> 32) as u32,
                (kn >> 32) as u32,
                (kn & 0xFFFFFFFFu64) as u32,
                es[j + 1]
            );
            j += 2;
            if kj != k {
                continue;
            }
            let mut ys = Vector::<u32>::with_capacity(4);
            ys.push(p);
            ys.push(k);
            ys.push(self.tm.int(wide(v), 32, false));
            ys.push(self.tm.int(wide(j as i64), 32, false));
            let d = self.tm.call(DSH_KEY, &ys, W_INT, true);
            let same = self.tm.cmp(T_EQ, p, pj);
            let on = self.tm.and(g, same);
            let dn = self.tm.cmp(T_EQ, d, nj);
            let dz = self.tm.cmp(T_EQ, d, z);
            let non = self.tm.not(on);
            let a = self.tm.or(non, dn);
            let b = self.tm.or(on, dz);
            let fd = self.tm.and(a, b);
            self.anchor(d, fd);
            sum = self.tm.arith(T_ADD, sum, d, W_INT, true);
        }
        let rhs = if rem {
            self.tm.arith(T_SUB, c0, sum, W_INT, true)
        } else {
            self.tm.arith(T_ADD, c0, sum, W_INT, true)
        };
        let f = self.tm.cmp(T_EQ, c, rhs);
        self.anchor(c, f);
    }

    pub(module) fn sh_give(self: &mut Self, f: u32) {
        if self.ov_col == NONE {
            return;
        }
        let v = self.ov_col;
        let mut out = Vector::<u32>::new();
        self.sh_claims(f, v, &mut out);
        self.sh_seen.extend_copy(&out);
    }

    pub(module) fn ov_close(self: &mut Self, v: u32, e: &Vector<u32>) {
        self.ov_fin(v, e);
        let g = replace(&mut self.sh_seen, Vector::<u32>::new());
        if g.len() != 0 {
            self.sh_gv.insert(v, g);
        }
        let w = replace(&mut self.nsh_wait, Vector::<u32>::new());
        let mut keep = Vector::<u32>::new();
        let mut j: usize = 0;
        while j < w.len() {
            if w[j + 3] == v {
                self.nsh_def(w[j], w[j + 1], w[j + 2], v);
            } else {
                for q in 0..4usize {
                    keep.push(w[j + q]);
                }
            }
            j += 4;
        }
        self.nsh_wait = keep;
    }

    pub(module) fn sh_fit(self: &mut Self, cs0: &Vector<u32>, ls: &Vector<u32>) u32 {
        let mut cs = cs0.clone();
        cs.extend_copy(ls);
        let nown = cs0.len();
        let mut g = self.tm.boolean(true);
        let z = self.tm.int(Num::zero(), W_INT, true);
        let f0 = self.tm.boolean(false);
        let mut i: usize = 0;
        while i < cs.len() {
            let pv = *self.sh_p.get(&cs[i]).unwrap();
            let (p, v) = ((pv >> 32) as u32, (pv & 0xFFFFFFFFu64) as u32);
            let ki = (*self.sh_kn.get(&cs[i]).unwrap() >> 32) as u32;
            let mut sum = z;
            let mut lany = f0;
            let mut lmax: i64 = 0;
            let mut j: usize = 0;
            while j < cs.len() {
                let kn = *self.sh_kn.get(&cs[j]).unwrap();
                if (kn >> 32) as u32 == ki && j >= nown {
                    let pj = (*self.sh_p.get(&cs[j]).unwrap() >> 32) as u32;
                    let same = self.tm.cmp(T_EQ, p, pj);
                    let on = self.tm.and(cs[j + 1], same);
                    lany = self.tm.or(lany, on);
                    let nv = self.tm.num_at((kn & 0xFFFFFFFFu64) as u32).to_i64();
                    if nv > lmax {
                        lmax = nv;
                    }
                } else if (kn >> 32) as u32 == ki {
                    let pj = (*self.sh_p.get(&cs[j]).unwrap() >> 32) as u32;
                    let nj = (kn & 0xFFFFFFFFu64) as u32;
                    let mut ys = Vector::<u32>::with_capacity(4);
                    ys.push(p);
                    ys.push(pj);
                    ys.push(nj);
                    ys.push(cs[j + 1]);
                    let d = self.tm.call(DSH_KEY | 1, &ys, W_INT, true);
                    let same = self.tm.cmp(T_EQ, p, pj);
                    let on = self.tm.and(cs[j + 1], same);
                    let dn = self.tm.cmp(T_EQ, d, nj);
                    let dz = self.tm.cmp(T_EQ, d, z);
                    let non = self.tm.not(on);
                    let a = self.tm.or(non, dn);
                    let b = self.tm.or(on, dz);
                    let fd = self.tm.and(a, b);
                    self.anchor(d, fd);
                    sum = self.tm.arith(T_ADD, sum, d, W_INT, true);
                }
                j += 2;
            }
            if lmax != 0 {
                let nl = self.tm.int(wide(lmax), W_INT, true);
                let mut ys = Vector::<u32>::with_capacity(2);
                ys.push(lany);
                ys.push(nl);
                let d = self.tm.call(DSH_KEY | 2, &ys, W_INT, true);
                let dn = self.tm.cmp(T_EQ, d, nl);
                let dz = self.tm.cmp(T_EQ, d, z);
                let nany = self.tm.not(lany);
                let a = self.tm.or(nany, dn);
                let b = self.tm.or(lany, dz);
                let fd = self.tm.and(a, b);
                self.anchor(d, fd);
                sum = self.tm.arith(T_ADD, sum, d, W_INT, true);
            }
            let c = self.nsh(p, ki, v);
            let le = self.tm.cmp(T_LE, sum, c);
            g = self.tm.and(g, le);
            i += 2;
        }
        return g;
    }

    pub(module) fn sh_claims(self: &mut Self, f: u32, v: u32, out: &mut Vector<u32>) {
        if f == NONE {
            return;
        }
        let mut sg = Vector::<u64>::new();
        self.sh_g(f, v, &mut sg);
        for j in 0..sg.len() {
            let g = (sg[j] & 0xFFFFFFFFu64) as u32;
            out.push((sg[j] >> 32) as u32);
            out.push(pick(g == NONE, self.tm.boolean(true), g));
        }
    }

    fn sh_g(self: &mut Self, f: u32, v: u32, out: &mut Vector<u64>) {
        let m0 = replace(&mut self.sh_mode, true);
        self.held_g(f, v, out);
        self.sh_mode = m0;
    }

    pub(module) fn src_mark(self: &mut Self, f: u32, src: u32) {
        if f == NONE || src == 0 {
            return;
        }
        let mut cs = Vector::<u32>::new();
        self.closures_in(f, &mut cs, 0);
        for j in 0..cs.len() {
            if !self.asm_ci.contains(&cs[j]) {
                self.asm_ci.push(cs[j]);
                self.asm_src.insert(cs[j], self.ov as u64 << 32 | src as u64);
            }
        }
        self.mark_src_table(f, src, false);
        self.mark_src_table(f, src, true);
    }

    fn mark_src_table(self: &mut Self, f: u32, src: u32, exact: bool) {
        let v = self.ov;
        let mut hg = Vector::<u64>::new();
        if exact {
            let ex0 = replace(&mut self.hg_exact, true);
            self.held_g(f, v, &mut hg);
            self.hg_exact = ex0;
        } else {
            self.held_g(f, v, &mut hg);
        }
        if hg.len() == 0 {
            return;
        }
        let mut tab = if exact {
            switch self.src_lent.remove(&v) {
                Some(x) => x,
                None => Vector::<u32>::new(),
            }
        } else {
            switch self.src_tab.remove(&v) {
                Some(x) => x,
                None => Vector::<u32>::new(),
            }
        };
        for q in 0..hg.len() {
            let h = (hg[q] >> 32) as u32;
            let g = (hg[q] & 0xFFFFFFFFu64) as u32;
            if g == NONE {
                continue;
            }
            let mut known = false;
            let mut j: usize = 0;
            while j < tab.len() {
                if tab[j] == h && tab[j + 1] == g && tab[j + 2] == src {
                    known = true;
                    break;
                }
                j += 3;
            }
            if known {
                continue;
            }
            let p = (*self.held_p.get(&h).unwrap() >> 32) as u32;
            j = 0;
            while j < tab.len() {
                let (h2, g2, s2) = (tab[j], tab[j + 1], tab[j + 2]);
                j += 3;
                if h2 == h || s2 != src && ((s2 & SRC_REF) != 0 && (src & SRC_REF) != 0 || ((s2 | src) & SRC_MEM) != 0) {
                    continue;
                }
                let p2 = (*self.held_p.get(&h2).unwrap() >> 32) as u32;
                let d = self.apart(g, p, g2, p2);
                if !exact {
                    self.anchor(h, d);
                }
                self.ptr_apart_add(p, d);
                self.ptr_apart_add(p2, d);
            }
            tab.push(h);
            tab.push(g);
            tab.push(src);
        }
        if exact {
            self.src_lent.insert(v, tab);
        } else {
            self.src_tab.insert(v, tab);
        }
    }

    fn closures_in(self: &mut Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        let w = self.tw1.get_mut();
        w.begin_one(self.tm.ts.len(), f);
        let mut left: usize = 4096;
        for _k in 0..4096 {
            let t = w.step(&mut left);
            if t == NONE {
                return;
            }
            if let Some(c) = self.qof.get(&t) {
                if !out.contains(c) && self.qclo[(*c) as usize].ov == self.ov {
                    out.push(*c);
                }
                continue;
            }
            let x = self.tm.at(t);
            if x.op == T_AND || x.op == T_OR {
                w.stack.push(x.a);
                w.stack.push(x.b);
            } else if x.op == T_EQ && self.tm.at(x.a).w == W_BOOL {
                w.stack.push(pick(w.has(x.a), x.b, x.a));
            } else if x.op == T_CALL && x.w == W_BOOL && depth < 8 {
                if let Some(d) = self.def_of.get(&t) {
                    w.stack.push(self.defs[(*d) as usize]);
                }
            }
        }
    }

    fn ptr_apart_add(self: &mut Self, p: u32, d: u32) {
        let mut l = switch self.ptr_apart.get(&p) {
            Some(x) => x.clone(),
            None => Vector::<u32>::new(),
        };
        if !l.contains(&d) {
            l.push(d);
            self.ptr_apart.insert(p, l);
        }
    }

    pub(module) fn held_g(self: &mut Self, f: u32, v: u32, out: &mut Vector<u64>) {
        self.hg_cut = false;
        let mut budget: u32 = 4096;
        let t = self.tm.boolean(true);
        let mut raw = Vector::<u64>::new();
        self.held_g_at(f, t, v, &mut raw, &mut budget, 0);
        self.merge_guards(&raw, out);
    }

    pub(module) fn merge_guards(self: &mut Self, raw: &Vector<u64>, out: &mut Vector<u64>) {
        if raw.len() == 0 {
            return;
        }
        if raw.len() == 1 {
            out.push(raw[0]);
            return;
        }
        let mut atoms = Vector::<u32>::new();
        let mut guards = Vector::<u32>::new();
        for j in 0..raw.len() {
            let h = (raw[j] >> 32) as u32;
            let g = (raw[j] & 0xFFFFFFFFu64) as u32;
            let mut k = atoms.len();
            for q in 0..atoms.len() {
                if atoms[q] == h {
                    k = q;
                    break;
                }
            }
            if k == atoms.len() {
                atoms.push(h);
                guards.push(g);
            } else if guards[k] != NONE && g != NONE {
                let o = self.tm.or(guards[k], g);
                guards.set(k, o);
            } else {
                guards.set(k, NONE);
            }
        }
        for q in 0..atoms.len() {
            out.push(atoms[q] as u64 << 32 | guards[q] as u64);
        }
    }

    pub(module) fn held_g_at(
        self: &mut Self,
        t: u32,
        g: u32,
        v: u32,
        out: &mut Vector<u64>,
        budget: &mut u32,
        depth: u32,
    ) {
        if t == NONE {
            return;
        }
        if *budget == 0 || depth >= 32 {
            self.hg_cut = true;
            return;
        }
        *budget -= 1;
        if let Some(pv) = self.atom_pv(t) {
            if v == NONE || (pv & 0xFFFFFFFFu64) as u32 == v {
                let e = t as u64 << 32 | g as u64;
                push_uniq(out, e);
            }
            return;
        }
        let x = self.tm.at(t);
        if x.op == T_AND {
            self.held_g_at(x.a, g, v, out, budget, depth + 1);
            self.held_g_at(x.b, g, v, out, budget, depth + 1);
            return;
        }
        if let Some(c) = self.qof.get(&t) {
            let ci = *c;
            let k = self.qclo[ci as usize].k;
            let ex = (self.qclo[ci as usize].quant().flags & ir::QF_EXISTS) != 0;
            if !ex && k != NONE && g != NONE {
                let inr = self.quant_range(ci, k);
                let mut pc1 = Vector::<u32>::new();
                pc1.push(inr);
                let e = self.body_at(ci, k, &pc1);
                let g1 = self.tm.and(g, inr);
                if !self.hg_qs.contains(&ci) {
                    self.hg_qs.push(ci);
                }
                self.held_g_at(e, g1, v, out, budget, depth + 1);
                return;
            }
        }
        if x.op == T_CALL {
            let d = match_def(&self.def_of, &self.defs, t);
            let body = if d == NONE {
                NONE
            } else {
                self.def_body_of(d, t)
            };
            if body != NONE {
                self.held_g_at(body, g, v, out, budget, depth + 1);
            } else if self.tflag(t, TF_OWNS_CALL) {
                self.hg_cut = true;
            }
            return;
        }
        let mut hs = Vector::<u32>::new();
        self.held_in(t, v, &mut hs);
        for j in 0..hs.len() {
            let ps = self.ps.get_mut();
            ps.sf_now = ps.sf_now.wrapping_add(1);
            if ps.sf_now == 0 {
                zero_vec(&mut ps.sf_stamp);
                ps.sf_now = 1;
            }
            let sf_now = ps.sf_now;
            let mut exact = true;
            let f0 = self.subst_false(t, hs[j], sf_now, &mut exact, 0);
            let gh = if exact && g != NONE {
                let nf = self.tm.not(f0);
                self.tm.and(g, nf)
            } else {
                NONE
            };
            let e = hs[j] as u64 << 32 | gh as u64;
            push_uniq(out, e);
        }
    }

    fn subst_false(self: &mut Self, t: u32, h: u32, sf_now: u16, exact: &mut bool, depth: u32) u32 {
        if t == h {
            return self.tm.boolean(false);
        }
        let ps = self.ps.get_mut();
        let ti = t as usize;
        if ti < ps.sf_stamp.len() && ps.sf_stamp[ti] == sf_now {
            return ps.sf_val[ti];
        }
        let x = self.tm.at(t);
        let r = if depth > 48 {
            *exact = false;
            t
        } else if x.op == T_AND {
            let a = self.subst_false(x.a, h, sf_now, exact, depth + 1);
            let b = self.subst_false(x.b, h, sf_now, exact, depth + 1);
            self.tm.and(a, b)
        } else if x.op == T_OR {
            let a = self.subst_false(x.a, h, sf_now, exact, depth + 1);
            let b = self.subst_false(x.b, h, sf_now, exact, depth + 1);
            self.tm.or(a, b)
        } else if x.op == T_NOT {
            let a = self.subst_false(x.a, h, sf_now, exact, depth + 1);
            self.tm.not(a)
        } else if x.op == T_CALL && self.reaches_h(t, h) {
            let d = match_def(&self.def_of, &self.defs, t);
            let (body, req) = if d == NONE {
                (NONE, NONE)
            } else {
                self.def_req_body(d, t)
            };
            if body == NONE || req != NONE && !self.hg_exact {
                *exact = false;
                t
            } else {
                self.subst_false(body, h, sf_now, exact, depth + 1)
            }
        } else if x.op != T_CALL && self.reaches_h(t, h) {
            let c = switch self.qof.get(&t) {
                Some(v) => *v,
                None => NONE,
            };
            let k = if c == NONE {
                NONE
            } else {
                self.qclo[c as usize].k
            };
            if self.hg_exact && k != NONE && (self.qclo[c as usize].quant().flags & ir::QF_EXISTS) == 0 {
                let inr = self.quant_range(c, k);
                let mut pc1 = Vector::<u32>::new();
                pc1.push(inr);
                let e = self.body_at(c, k, &pc1);
                let e0 = self.subst_false(e, h, sf_now, exact, depth + 1);
                let out = self.tm.not(inr);
                let o = self.tm.or(out, e0);
                self.tm.and(t, o)
            } else {
                *exact = false;
                t
            }
        } else {
            t
        };
        let ps2 = self.ps.get_mut();
        if ti >= ps2.sf_stamp.len() {
            let nl = (ti + 1).max(ps2.sf_stamp.len() * 2);
            vec_grow_zero_u16(&mut ps2.sf_stamp, nl);
            vec_grow_zero_u32(&mut ps2.sf_val, nl);
        }
        ps2.sf_stamp.set(ti, sf_now);
        ps2.sf_val.set(ti, r);
        return r;
    }

    fn reaches_h(self: &mut Self, f: u32, h: u32) bool {
        let nt = self.tm.ts.len();
        let ps = unsafe &mut *self.ps.get();
        if ps.held_stamp.len() < nt {
            ps.held_stamp.resize_default(nt);
        }
        ps.held_now = ps.held_now.wrapping_add(1);
        if ps.held_now == 0 {
            zero_vec(&mut ps.held_stamp);
            ps.held_now = 1;
        }
        let now = ps.held_now;
        ps.held_stack.clear_copy();
        ps.held_stack.push(f);
        while ps.held_stack.len() != 0 {
            let t = ps.held_stack.pop().unwrap();
            if t == h {
                return true;
            }
            if t == NONE || t as usize < ps.held_stamp.len() && ps.held_stamp[t as usize] == now {
                continue;
            }
            if t as usize < ps.held_stamp.len() {
                ps.held_stamp.set(t as usize, now);
            }
            if self.atom_pv(t).is_some() {
                continue;
            }
            if self.tm.ref_at(t).w == W_BOOL {
                if let Some(i) = self.def_of.get(&t) {
                    ps.held_stack.push(self.defs[(*i) as usize]);
                }
            }
            self.tm.push_ops(t, &mut ps.held_stack);
        }
        return false;
    }

    const fn def_req_body(self: &Self, d: u32, t: u32) (u32, u32) {
        let mut stack: [u32; 65] = [0; 65];
        let mut sp: usize = 1;
        stack[0] = d;
        for _k in 0..64 {
            if sp == 0 {
                break;
            }
            sp -= 1;
            let f = stack[sp];
            let x = self.tm.at(f);
            if x.op == T_EQ && (x.a == t || x.b == t) {
                return (pick(x.a == t, x.b, x.a), NONE);
            }
            if x.op == T_AND {
                stack[sp] = x.a;
                stack[sp + 1] = x.b;
                sp += 2;
            }
            if x.op == T_OR {
                for side in 0usize..2 {
                    let (n, e) = pick(side == 0, (x.a, x.b), (x.b, x.a));
                    let nx = self.tm.at(n);
                    let ex = self.tm.at(e);
                    if nx.op == T_NOT && ex.op == T_EQ && (ex.a == t || ex.b == t) {
                        return (pick(ex.a == t, ex.b, ex.a), nx.a);
                    }
                }
            }
        }
        return (NONE, NONE);
    }

    pub(module) const fn def_body_of(self: &Self, d: u32, t: u32) u32 {
        let mut stack: [u32; 65] = [0; 65];
        let mut sp: usize = 1;
        stack[0] = d;
        for _k in 0..64 {
            if sp == 0 {
                return NONE;
            }
            sp -= 1;
            let f = stack[sp];
            let x = self.tm.at(f);
            if x.op == T_EQ && x.a == t {
                return x.b;
            }
            if x.op == T_EQ && x.b == t {
                return x.a;
            }
            if x.op == T_AND {
                stack[sp] = x.a;
                stack[sp + 1] = x.b;
                sp += 2;
            }
        }
        return NONE;
    }

    pub(module) const fn guard_or(self: &Self, h: u32, g: u32) u32 {
        return pick(g == NONE, h, g);
    }

    fn held_alt_of(self: &Self, h: u32, hi: u32) bool {
        if let Some(alts) = self.held_alt.get(&h) {
            return alts.contains(&hi);
        }
        return false;
    }

    pub(module) fn apart_need(self: &mut Self, g: u32, p: u32, g2: u32, p2: u32) u32 {
        let d = self.apart(g, p, g2, p2);
        let d2 = self.apart(g2, p2, g, p);
        if let Some(ds) = self.ptr_apart.get(&p) {
            if ds.contains(&d) || ds.contains(&d2) {
                return self.tm.boolean(true);
            }
        }
        return d;
    }

    pub(module) fn apart(self: &mut Self, h: u32, p: u32, h2: u32, p2: u32) u32 {
        let n1 = self.tm.not(h);
        let n2 = self.tm.not(h2);
        let e = self.tm.cmp(T_EQ, p, p2);
        let ne = self.tm.not(e);
        let o = self.tm.or(n2, ne);
        return self.tm.or(n1, o);
    }

    pub(module) fn held_def(self: &mut Self, h: u32, k: u64, p: u32, n: u32, a: u32, v: u32) {
        if v as usize >= self.ov_kind.len() || self.tflag(h, TF_OV_DEFD) {
            return;
        }
        let kd = self.ov_kind[v as usize];
        if kd == OV_BASE {
            return;
        }
        self.tflag_set(h, TF_OV_DEFD);
        if self.ov_psn[v as usize] == NONE {
            return;
        }
        let ov0 = self.ov;
        self.ov = self.ov_prev[v as usize];
        let hp = self.held_atom(k, p, n, a);
        self.ov = ov0;
        let mut ne = self.tm.boolean(true);
        let st = self.ov_pst[v as usize] as usize;
        let mut j = st;
        while j < st + self.ov_psn[v as usize] as usize {
            let x = self.ov_ps[j];
            let (px, gx) = if kd == OV_REMOVE {
                ((*self.held_p.get(&x).unwrap() >> 32) as u32, self.ov_ps[j + 1])
            } else {
                (x, NONE)
            };
            j += pick(kd == OV_REMOVE, 2usize, 1usize);
            let e = self.tm.cmp(T_EQ, p, px);
            let ne1 = self.tm.not(e);
            let ne2 = if kd == OV_REMOVE {
                let nx = self.tm.not(gx);
                self.tm.or(nx, ne1)
            } else {
                ne1
            };
            ne = self.tm.and(ne, ne2);
        }
        let nhp = self.tm.not(hp);
        let f = if kd == OV_REMOVE {
            let nne = self.tm.not(ne);
            let o = self.tm.or(nne, h);
            self.tm.or(nhp, o)
        } else {
            let a = self.tm.and(ne, h);
            self.tm.or(nhp, a)
        };
        self.anchor(h, f);
    }

    pub(module) fn ov_name(self: &mut Self, f: u32, src: u32) {
        self.ov_name_as(f, src, true);
    }

    pub(module) fn ov_name_as(self: &mut Self, f: u32, src: u32, take: bool) {
        if f == NONE {
            return;
        }
        let v = self.ov;
        if take {
            let mut sg = Vector::<u64>::new();
            self.sh_g(f, v, &mut sg);
            for j in 0..sg.len() {
                let h = (sg[j] >> 32) as u32;
                let g = (sg[j] & 0xFFFFFFFFu64) as u32;
                let g1 = pick(g == NONE, self.tm.boolean(true), g);
                self.ov_take_sh.push(h);
                self.ov_take_sh.push(g1);
            }
        }
        let mut hg = Vector::<u64>::new();
        self.held_g(f, v, &mut hg);
        let mut hx = Vector::<u64>::new();
        if take {
            let ex0 = replace(&mut self.hg_exact, true);
            self.held_g(f, v, &mut hx);
            self.hg_exact = ex0;
        }
        for j in 0..hg.len() {
            let h = (hg[j] >> 32) as u32;
            let g = self.guard_or(h, (hg[j] & 0xFFFFFFFFu64) as u32);
            let mut known = !take;
            let mut q: usize = 0;
            while q < self.ov_take.len() {
                known = known || self.ov_take[q] == h && self.ov_take[q + 1] == g;
                q += 2;
            }
            if !known {
                let mut gx = g;
                for q2 in 0..hx.len() {
                    if (hx[q2] >> 32) as u32 == h {
                        gx = self.guard_or(h, (hx[q2] & 0xFFFFFFFFu64) as u32);
                    }
                }
                self.ov_take.push(h);
                self.ov_take.push(g);
                self.ov_take_ex.push(gx);
            }
            if src != 0 {
                self.tk_atoms.push(h);
                self.tk_atoms.push(g);
                self.tk_src.push(src);
            }
        }
    }

    pub(module) fn ov_apart(self: &mut Self, pc: &Vector<u32>, sp: tok::Span) {
        let mut g = self.tm.boolean(true);
        let mut done = Vector::<u64>::new();
        self.gift_pc = pc.clone();
        for i in 0..self.tk_src.len() {
            for j in i + 1..self.tk_src.len() {
                let (si, sj) = (self.tk_src[i], self.tk_src[j]);
                let clause = (si & SRC_REQ) != 0 || (sj & SRC_REQ) != 0;
                if si != sj && !clause || si != sj && (si & SRC_REF) != 0 && (sj & SRC_REF) != 0 {
                    continue;
                }
                let (h, g1, h2, g2) = (
                    self.tk_atoms[2 * i],
                    self.tk_atoms[2 * i + 1],
                    self.tk_atoms[2 * j],
                    self.tk_atoms[2 * j + 1]
                );
                if h == h2 && si == sj || self.held_alt_of(h, h2) || self.held_alt_of(h2, h) || si == sj && self.same_q(
                    h,
                    h2,
                ) {
                    continue;
                }
                if self.atom_ci.contains_key(&h) || self.atom_ci.contains_key(&h2) {
                    let e = self.claim_pair(h, g1, h2, g2, si == sj, &mut done);
                    g = self.tm.and(g, e);
                    continue;
                }
                let p = (*self.held_p.get(&h).unwrap() >> 32) as u32;
                let p2 = (*self.held_p.get(&h2).unwrap() >> 32) as u32;
                let d = self.apart_need(g1, p, g2, p2);
                g = self.tm.and(g, d);
            }
        }
        self.tk_atoms.clear_copy();
        self.tk_src.clear_copy();
        self.gift_pc.clear_copy();
        if self.tm.is_true(g) || self.apart_holds(pc, g) {
            return;
        }
        self.oblige(
            pc,
            g,
            OB_REQUIRES << 56 | 1 << 55 | sp.start as u64,
            sp,
            String::from_str("cannot prove that the blocks this call takes are distinct"),
            String::from_str(
                "each block has one holder: the 'owns' of the callee's clauses and of an argument's invariant name distinct blocks",
            ),
        );
    }

    pub(module) fn loop_apart(self: &mut Self, pc: &Vector<u32>, fs: &Vector<u32>, sp: tok::Span, key: u64) {
        let mut all = self.tm.boolean(true);
        for j in 0..fs.len() {
            all = self.tm.and(all, fs[j]);
        }
        let mut hg = Vector::<u64>::new();
        let v = self.ov;
        self.held_g(all, v, &mut hg);
        let mut g = self.tm.boolean(true);
        for i in 0..hg.len() {
            for j in i + 1..hg.len() {
                let (h, g1) = ((hg[i] >> 32) as u32, (hg[i] & 0xFFFFFFFFu64) as u32);
                let (h2, g2) = ((hg[j] >> 32) as u32, (hg[j] & 0xFFFFFFFFu64) as u32);
                if g1 == NONE || g2 == NONE || h == h2 || self.held_alt_of(h, h2) || self.held_alt_of(h2, h) {
                    continue;
                }
                let p = (*self.held_p.get(&h).unwrap() >> 32) as u32;
                let p2 = (*self.held_p.get(&h2).unwrap() >> 32) as u32;
                let d = self.apart_need(g1, p, g2, p2);
                let e = self.held_apart(h, h2, d);
                g = self.tm.and(g, e);
            }
        }
        if self.tm.is_true(g) || self.apart_holds(pc, g) {
            return;
        }
        self.oblige(
            pc,
            g,
            key,
            sp,
            String::from_str("cannot prove that the blocks the loop's invariants name are distinct"),
            String::from_str("each block has one holder: the 'owns' of the invariants name distinct blocks"),
        );
    }

    pub(module) fn ov_remove(self: &mut Self) {
        if self.ov_take.len() == 0 && self.ov_take_sh.len() == 0 {
            return;
        }
        let x = self.ov_new(OV_REMOVE, self.ov);
        let tk = replace(&mut self.ov_take, Vector::<u32>::new());
        self.uw_took = self.uw_took || tk.len() != 0;
        self.ov_take_ex.clear_copy();
        let mut j: usize = 0;
        while j + 1 < tk.len() {
            let ng = self.tm.not(tk[j + 1]);
            let f = self.tm.or(ng, tk[j]);
            if !self.tm.is_true(f) {
                self.ov_had.push(f);
            }
            j += 2;
        }
        self.ov_fin(x, &tk);
        self.taken_points(&tk);
        let ts = replace(&mut self.ov_take_sh, Vector::<u32>::new());
        if ts.len() != 0 {
            self.sh_tk.insert(x, ts);
        }
        self.ov = x;
    }

    fn taken_points(self: &mut Self, tk: &Vector<u32>) {
        if self.asm_ci.is_empty() {
            return;
        }
        let mut j: usize = 0;
        while j + 1 < tk.len() {
            let (x, gx) = (tk[j], tk[j + 1]);
            j += 2;
            let c0 = switch self.atom_ci.get(&x) {
                Some(c) => *c,
                None => NONE,
            };
            let mut c2 = NONE;
            for q in 0..self.asm_ci.len() {
                let a = self.asm_ci[q];
                if self.atom_in.contains_key(&(x as u64 << 32 | a as u64)) || c0 != NONE && c0 != a && self.qclo[c0 as usize].ov == self.qclo[a as usize].ov && self.quant_same(
                    c0,
                    a,
                ) {
                    c2 = a;
                }
            }
            if c2 == NONE {
                continue;
            }
            let vs = *self.asm_src.get(&c2).unwrap();
            let (v2, s2) = ((vs >> 32) as u32, (vs & 0xFFFFFFFFu64) as u32);
            if !self.src_tab.contains_key(&v2) {
                continue;
            }
            let tab = self.src_tab.get(&v2).unwrap().clone();
            let px = (*self.held_p.get(&x).unwrap() >> 32) as u32;
            let mut i: usize = 0;
            while i < tab.len() {
                let (h1, g1, s1) = (tab[i], tab[i + 1], tab[i + 2]);
                i += 3;
                if h1 == x || s1 == s2 || (s1 & SRC_REF) != 0 && (s2 & SRC_REF) != 0 || ((s1 | s2) & SRC_MEM) != 0 {
                    continue;
                }
                let p1 = (*self.held_p.get(&h1).unwrap() >> 32) as u32;
                let d = self.apart(g1, p1, gx, px);
                self.anchor(px, d);
            }
        }
    }

    pub(module) fn ov_switch(self: &mut Self) {
        self.ov_pre = self.ov;
        self.ov_remove();
        if self.al_pend != NONE && self.al_pend_ov == self.ov_pre {
            self.al_rm.set(self.al_pend as usize, self.ov);
        }
        self.al_pend = NONE;
        let v2 = self.ov_new(OV_ADD, self.ov);
        self.sh_seen.clear_copy();
        self.ov = v2;
        self.ov_col = v2;
        self.ov_seen.clear_copy();
        self.ov_src = SRC_RES;
    }

    pub(module) fn ov_end(self: &mut Self) {
        if self.ov_col == NONE {
            return;
        }
        let e = replace(&mut self.ov_seen, Vector::<u32>::new());
        let v2 = self.ov_col;
        if e.len() == 0 && self.sh_seen.len() == 0 && self.ov_prev[v2 as usize] == self.ov_pre && self.ov == v2 {
            self.ov = self.ov_pre;
            self.ov_col = NONE;
            self.ov_src = 0;
            return;
        }
        self.ov_close(v2, &e);
        self.ov_col = NONE;
        self.ov_src = 0;
    }

    fn atom_pv(self: &Self, t: u32) Option<u64> {
        let m = if self.sh_mode {
            &self.sh_p
        } else {
            &self.held_p
        };
        return switch m.get(&t) {
            Some(x) => Some(*x),
            None => None,
        };
    }

    pub(module) fn may_claim(self: &Self, t: u32, depth: u32) bool {
        if depth > 8 || self.held_p.contains_key(&t) || self.sh_p.contains_key(&t) || self.tflag(t, TF_OWNS_CALL) || self.qof.contains_key(
            &t,
        ) {
            return true;
        }
        let x = self.tm.at(t);
        return (x.op == T_AND || x.op == T_OR) && (self.may_claim(x.a, depth + 1) || self.may_claim(x.b, depth + 1));
    }

    pub(module) fn names_held(self: &mut Self, g: u32) bool {
        let sc = self.ps.get_mut();
        let nt = self.tm.ts.len();
        sc.tw_begin_one(nt, g);
        let mut left: usize = 0xFFFFFFFFusize;
        for _w in 0..nt + 1 {
            let cur = sc.tw_step(&mut left);
            if cur == NONE {
                break;
            }
            if self.held_p.contains_key(&cur) {
                return true;
            }
            self.tm.push_ops(cur, &mut sc.tw_stack);
        }
        return false;
    }

    fn held_in(self: &mut Self, f: u32, v: u32, out: &mut Vector<u32>) {
        let nt = self.tm.ts.len();
        let ps = unsafe &mut *self.ps.get();
        if ps.held_stamp.len() < nt {
            ps.held_stamp.resize_default(nt);
        }
        ps.held_now = ps.held_now.wrapping_add(1);
        if ps.held_now == 0 {
            zero_vec(&mut ps.held_stamp);
            ps.held_now = 1;
        }
        let now = ps.held_now;
        ps.held_stack.clear_copy();
        ps.held_stack.push(f);
        while ps.held_stack.len() != 0 {
            let t = ps.held_stack.pop().unwrap();
            if t == NONE || t as usize < ps.held_stamp.len() && ps.held_stamp[t as usize] == now {
                continue;
            }
            if t as usize < ps.held_stamp.len() {
                ps.held_stamp.set(t as usize, now);
            }
            if let Some(pv) = self.atom_pv(t) {
                if v == NONE || (pv & 0xFFFFFFFFu64) as u32 == v {
                    out.push(t);
                }
                continue;
            }
            if self.tm.ref_at(t).w == W_BOOL {
                if let Some(i) = self.def_of.get(&t) {
                    ps.held_stack.push(self.defs[(*i) as usize]);
                }
            }
            self.tm.push_ops(t, &mut ps.held_stack);
        }
    }

    pub(module) fn is_memcmp(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_extern() && self.text(
            d.module,
            a.at_const(a.ext_name(d.node)).span,
        ) == "memcmp";
    }

    pub(module) fn is_forget(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module != self.wcore.mid {
            return false;
        }
        let a = self.ast_of(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.container_of(d.node) == NODE_NONE && self.text(
            d.module,
            a.at_const(a.ext_name(d.node)).span,
        ) == "forget";
    }

    pub(module) fn is_owns(self: &mut Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(r) = self.owns_d.get(&key) {
            return *r;
        }
        let a = self.ast_of(d.module);
        let mut r = false;
        if a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && self.text(
            d.module,
            a.at_const(a.ext_name(d.node)).span,
        ) == "owns" {
            let c = a.container_of(d.node);
            if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE {
                r = d.module == self.walloc.mid && c == self.walloc.node;
            } else if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND {
                let it = a.ext(c).extend_def.interface_type;
                r = it != NODE_NONE && self.iface_named_allocator(d.module, it);
            }
        }
        self.owns_d.insert(key, r);
        return r;
    }

    pub(module) fn alloc_conf_key(self: &Self, d: DefId) u64 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return 0;
        }
        let a = self.ast_of(d.module);
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return 0;
        }
        let it = a.ext(c).extend_def.interface_type;
        if it == NODE_NONE || !self.iface_named_allocator(d.module, it) {
            return 0;
        }
        return self.alloc_key(d.module, a.type_of(a.ext(c).extend_def.target_type));
    }

    pub(module) fn alloc_key(self: &Self, m: ModuleId, ty: TypeId) u64 {
        if ty == TYPE_NONE {
            return 0;
        }
        let (dm, dn) = self.decl_of(m, ty);
        if dn == NODE_NONE {
            return skey_mix(1, self.type_key(m, ty, 0));
        }
        return skey_mix(2, dm as u64 << 32 | dn as u64);
    }

    fn iface_named_allocator(self: &Self, m: ModuleId, it: NodeId) bool {
        let idef = self.ast_of(m).resolution_def(it);
        return idef.module == self.walloc.mid && idef.node == self.walloc.node;
    }

    pub(module) fn reads_raw(self: &mut Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 {
            return false;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(r) = self.raw_m.get(&key) {
            return *r != 1;
        }
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return false;
            },
        };
        self.raw_m.insert(key, 3);
        let mut r = false;
        for k in 0..cb.places_len() {
            let p = cb.place(k as u32);
            for j in 0..p.proj_len {
                if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF && self.raw_ptr_ty(
                    cb.module,
                    self.proj_base_ty(cb, &p, j),
                ) {
                    r = true;
                }
            }
        }
        for k in 0..cb.blocks_len() {
            let t = cb.block(k as u32).term;
            r = r || t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && (t.callee.module != d.module || t.callee.node != d.node) && self.reads_raw(
                t.callee,
            );
        }
        self.raw_m.insert(key, pick(r, 2u8, 1u8));
        return r;
    }

    pub(module) fn body_owns(self: &mut Self, d: DefId, depth: u32) bool {
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return self.mentions_owns(d) || depth > 8;
            },
        };
        if depth > 8 {
            return true;
        }
        for k in 0..cb.blocks_len() {
            let t = cb.block(k as u32).term;
            if self.site_block(cb, k) || t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            if self.is_owns(t.callee) || self.is_shares(t.callee, 0) || self.is_shares(t.callee, 1) || self.is_ghost(
                t.callee,
            ) && !(t.callee.module == d.module && t.callee.node == d.node) && self.body_owns(t.callee, depth + 1) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn mentions_owns(self: &mut Self, d: DefId) bool {
        if d.node == NODE_NONE {
            return false;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(r) = self.owns_m.get(&key) {
            return *r == 2;
        }
        self.owns_m.insert(key, 3);
        let mut cbp = self.kept(d);
        if cbp.is_none() && (d.node & NODE_BODY) == 0 && self.pkg().modules.at(d.module as usize).has_ast && self.ast_of(
            d.module,
        ).at_const(d.node).kind == NodeKind::NODE_FUNCTION && self.ast_of(d.module).ext(d.node).function.body == NODE_NONE {
            cbp = self.contract_body(d);
        }
        let mut r = false;
        if let Some(cb) = cbp {
            for k in 0..cb.blocks_len() {
                let t = cb.block(k as u32).term;
                if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
                    continue;
                }
                if self.is_owns(t.callee) || self.is_shares(t.callee, 0) || self.is_shares(t.callee, 1) || self.is_ghost(
                    t.callee,
                ) && self.mentions_owns(t.callee) {
                    r = true;
                    break;
                }
            }
        }
        self.owns_m.insert(key, pick(r, 2u8, 1u8));
        return r;
    }

    pub(module) fn loop_owns(self: &mut Self, b: &ir::CoreBody) bool {
        for j in 0..self.fx.lblocks.len() {
            let bb = b.block(self.fx.lblocks[j]);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let pl = b.place(st.place);
                for q in 0..pl.proj_len {
                    let pj = b.proj(pl.proj_start + q);
                    if pj.kind == ir::PJ_DEREF && self.raw_ptr_ty(b.module, self.proj_base_ty(b, &pl, q)) && self.inv_owns(
                        b.module,
                        pj.ty,
                    ) {
                        return true;
                    }
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_DROP {
                if self.inv_owns(b.module, b.place(t.a).ty) {
                    return true;
                }
                continue;
            }
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || self.is_ghost(t.callee) {
                continue;
            }
            if self.clauses_own(t.callee) {
                return true;
            }
            for q in 0..t.args_len {
                let op = b.operand(b.oper_arg((t.args_start + q) as usize));
                if op.kind == ir::OP_CONST || op.ty == TYPE_NONE || self.arg_shared(b, &t, q) {
                    continue;
                }
                let y = *self.ast_of(b.module).type_at(op.ty);
                let ty = pick(y.kind == TypeKind::TYPE_REFERENCE, y.as_data.elem, op.ty);
                if self.inv_owns(b.module, ty) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn inv_owns(self: &mut Self, m: ModuleId, ty: TypeId) bool {
        let d = self.inv_method_of(m, ty);
        if d.node == NODE_NONE {
            let mut es = self.take_u64();
            self.enum_invs(m, ty, &mut es);
            let mut q: usize = 2;
            while q < es.len() {
                if es[q] != 0 && self.inv_owns((es[q] >> 32) as ModuleId, (es[q] & 0xFFFFFFFFu64) as TypeId) {
                    self.put_u64(es);
                    return true;
                }
                q += 3;
            }
            self.put_u64(es);
            let mut fs = self.take_u64();
            self.struct_field_invs(m, ty, &mut fs);
            let mut k: usize = 1;
            while k < fs.len() {
                if self.inv_owns((fs[k] >> 32) as ModuleId, (fs[k] & 0xFFFFFFFFu64) as TypeId) {
                    self.put_u64(fs);
                    return true;
                }
                k += 2;
            }
            self.put_u64(fs);
            return false;
        }
        return d.module == self.m && self.mentions_owns(d);
    }

    fn clauses_own(self: &mut Self, d: DefId) bool {
        let c = self.contract_of(d);
        let key = skey_mix(9, c.module as u64 << 32 | c.node as u64);
        if let Some(r) = self.owns_m.get(&key) {
            return *r == 2;
        }
        self.owns_m.insert(key, 1);
        let mut r = false;
        if let Some(cb) = self.contract_body(c) {
            for j in 0..cb.contracts.len() {
                let s = cb.contracts[j];
                if s.kind != CT_REQUIRES && s.kind != CT_ENSURES || r {
                    continue;
                }
                let mut stack = Vector::<u32>::new();
                let mut seen = Map::<u32, bool>::new();
                stack.push(s.chain);
                for _k in 0..cb.blocks_len() + 1 {
                    if stack.len() == 0 || r {
                        break;
                    }
                    let blk = stack.pop().unwrap();
                    if blk == NONE || blk as usize >= cb.blocks_len() || seen.contains_key(&blk) {
                        continue;
                    }
                    seen.insert(blk, true);
                    let t = cb.block(blk).term;
                    if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && (self.is_owns(t.callee) || self.is_ghost(
                        t.callee,
                    ) && self.mentions_owns(t.callee)) {
                        r = true;
                    }
                    if blk == s.check {
                        continue;
                    }
                    if t.kind == ir::TM_GOTO || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP {
                        stack.push(t.t0);
                    } else if t.kind == ir::TM_SWITCH {
                        stack.push(t.t0);
                        for q in t.sw_start..t.sw_start + t.sw_len {
                            stack.push((cb.switch_pair(q as usize) & 0xFFFFFFFFu64) as u32);
                        }
                    }
                }
            }
        }
        self.owns_m.insert(key, pick(r, 2u8, 1u8));
        return r;
    }
}
