// Core-to-LIR package/unit lowering, CTFE evaluation, static data, tidy passes, and wrappers.
import lir::lower::types as *;
import lir::lower::body as *;
import lir::lower::expr as *;
import lir::lower::stmt as *;
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import ir::core as irc;
import ir::interp as iri;
import ir::layout as lay;
import lexer::token_type as tt;
import module::loader as loader;
import std::float as fl;
import lir::verify as lv;
import lir::print as lp;
import lir::eval as le;
import lir::ct as lct;
import stdlib;
import std::parallel::sync as psync;

/// Evaluate each test `(m, node)` in `tests` under CTFE for later comparison against the LIR evaluator.
///
/// Safety: `pk` must point to a fully typed, immutable `loader::Package` whose function ASTs remain live.
pub(package) fn probe_tests(pk: *const loader::Package, tests: &Vector<u64>, panics: &Vector<bool>) Vector<CtfeRes> {
    let mut out = Vector::<CtfeRes>::with_capacity(tests.len());
    if tests.len() == 0 {
        return out;
    }
    let mut it = iri::interp_new(pk);
    it.all_typed = true;
    it.max_steps = CTFE_PROBE_STEPS;
    for i in 0..tests.len() {
        let m = (tests[i] >> 32) as ModuleId;
        let n = tests[i] as NodeId;
        let k = it.probe_test(m, n);
        let mut r = CtfeRes {
            m: m,
            node: n,
            kind: k,
            msg: String::from_str(it.trap),
            line: 0,
            col: 0,
            ffi: it.ffi,
            panics: panics[i],
        };
        if k != iri::IT_TRAP_NONE {
            // Safety: `pk` is valid and immutable for the duration of `probe_tests`, and `m` is a valid module id.
            line_col(unsafe (*pk).modules.at(m as usize).source.as_str(), it.trap_span.start, &mut r.line, &mut r.col);
        }
        out.push(r);
    }
    return out;
}

extend Lower {
    /// Assign functions lowered since the previous `claim` to `unit` (`own` marks module-owned items).
    ///
    /// Marks `unit` C-only in `conly` when no LIR body was produced or a body recorded a C-only dependency.
    pub(package) fn claim(self: &mut Self, unit: u32, what: str, own: bool) {
        if self.pend.len() == 0 || self.pend_c.len() != 0 {
            self.conly.push(unit);
            let mut why = String::new();
            if self.pend_c.len() != 0 && self.pend.len() != 0 {
                let nm = self.pkg.spell(self.pkg.syms[self.pend[0] as usize].name);
                why.format_into("{} `{}` {}: `{}`", what, nm, self.pend_c, self.pend_name.as_str());
            } else if self.pend_c.len() != 0 {
                why.format_into("{} {}: `{}`", what, self.pend_c, self.pend_name.as_str());
            } else if self.fails.len() > self.fails_seen {
                let f = self.fails.at(self.fails.len() - 1);
                why.format_into("{} `{}` refused: {}", what, f.sym.as_str(), f.why);
            } else {
                why.format_into("{} has no LIR", what);
            }
            self.conly_why.push(why);
        }
        self.fails_seen = self.fails.len();
        self.pend_c = "";
        if own && self.pend_dyn.len() != 0 {
            while self.pkg.dyn_own.len() <= unit as usize {
                self.pkg.dyn_own.push(Vector::<u64>::new());
            }
            self.pkg.dyn_own.index_mut(unit as usize).extend_copy(&self.pend_dyn);
        }
        self.pend_dyn.truncate(0);
        for i in 0..self.pend.len() {
            let y = self.pkg.syms.index_mut(self.pend[i] as usize);
            y.unit = unit;
            y.own = own;
        }
        self.pend.truncate(0);
    }

    /// Apply `@used`, `@export`, `@noinline`, `@always_inline`, `@cold`, and `@unsafe(link_section)` from item `(m, n)` onto defined symbol `name`.
    pub(package) fn item_attrs_named(self: &mut Self, c: &mut cbe::CEmit, name: str, m: ModuleId, n: NodeId) {
        let s = self.pkg.find_symbol(name);
        if s != NONE {
            self.item_attrs(c, s, m, n);
        }
    }

    pub(module) fn ref_attrs(self: &mut Self, c: &mut cbe::CEmit, s: u32, m: ModuleId, n: NodeId) {
        if self.attr_seen.contains(&s) {
            return;
        }
        self.attr_seen.insert(s);
        self.item_attrs(c, s, m, n);
    }

    pub(module) fn item_attrs(self: &mut Self, c: &mut cbe::CEmit, s: u32, m: ModuleId, n: NodeId) {
        if n == NODE_NONE {
            return;
        }
        let a = Lower::ast(c, m);
        let mut has_ls = false;
        if let Some(ua) = a.attr_ref(n, AttrKind::ATTR_UNSAFE) {
            if (ua.arg & UNSAFE_LINK_SECTION) != 0 {
                let ss = ua.str_span;
                let spec = Lower::p(c).modules.at(m as usize).source.as_str().slice(ss.start as usize, ss.end as usize);
                self.pkg.set_section(s, spec);
                self.pkg.syms.index_mut(s as usize).used = true;
                has_ls = true;
            }
        }
        if !has_ls && a.attr_of(n, AttrKind::ATTR_USED) != null {
            self.pkg.syms.index_mut(s as usize).used = true;
            self.pkg.syms.index_mut(s as usize).no_retain = false;
        } else if a.attr_of(n, AttrKind::ATTR_EXPORT) != null {
            self.pkg.syms.index_mut(s as usize).used = true;
            if Lower::p(c).is_rt(m) {
                self.pkg.syms.index_mut(s as usize).no_retain = true;
            }
        }
        if a.attr_of(n, AttrKind::ATTR_USED) != null || a.attr_of(n, AttrKind::ATTR_EXPORT) != null {
            let nd = a.at_const(n);
            let out = if nd.kind == NodeKind::NODE_FUNCTION {
                c.mg.sig_reaches_dyn(m, n)
            } else {
                nd.kind == NodeKind::NODE_CONST && c.mg.reaches_dyn(m, a.type_of(nd.as_data.const_def.ty))
            };
            if out {
                self.dyn_use(DYN_OUT);
            }
        }
        if a.attr_of(n, AttrKind::ATTR_NOINLINE) != null {
            self.pkg.syms.index_mut(s as usize).noinline = true;
        }
        if a.attr_of(n, AttrKind::ATTR_ALWAYS_INLINE) != null {
            self.pkg.syms.index_mut(s as usize).always = true;
        }
        if a.attr_of(n, AttrKind::ATTR_INLINE) != null {
            self.pkg.syms.index_mut(s as usize).inline_hint = true;
        }
        if a.attr_of(n, AttrKind::ATTR_COLD) != null && (a.unsafe_claims(n) & UNSAFE_NAKED) == 0 {
            self.pkg.syms.index_mut(s as usize).cold = true;
        }
        let y = self.pkg.syms[s as usize];
        let ct = a.container_of(n);
        let inherent = ct == NODE_NONE || a.at_const(ct).kind == NodeKind::NODE_EXTEND && a.ext(ct).extend_def.interface_type == NODE_NONE && a.ext(
            ct,
        ).extend_def.generics.len == 0;
        if a.at_const(n).kind == NodeKind::NODE_CLOSURE && !y.used && y.sect == NONE {
            self.pkg.syms.index_mut(s as usize).internal = true;
            self.pkg.syms.index_mut(s as usize).synth = true;
        } else if a.at_const(n).kind == NodeKind::NODE_FUNCTION && !vis_exported(a.ext(n).function.vis) && a.ext(n).function.generics.len == 0 && inherent && !y.used && y.sect == NONE && a.attr_of(
            n,
            AttrKind::ATTR_TEST,
        ) == null && a.attr_of(n, AttrKind::ATTR_TEST_INIT) == null && a.attr_of(n, AttrKind::ATTR_TEST_FREE) == null && a.attr_of(
            n,
            AttrKind::ATTR_BENCH,
        ) == null {
            let nm = self.pkg.spell(y.name);
            if nm != "main" && nm != "__sc_user_main" && !nm.ends_with("__free") && !nm.ends_with("__free__fb") {
                self.pkg.syms.index_mut(s as usize).internal = true;
            }
        }
    }

    /// Assign data symbol `name` to `unit`, or mark `unit` C-only if `name` has no LIR definition.
    pub(package) fn claim_data(self: &mut Self, name: str, unit: u32) {
        let s = self.pkg.find_symbol(name);
        if s != NONE && self.pkg.syms[s as usize].def != NONE {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            return;
        }
        self.conly.push(unit);
        self.conly_why.push(format("`{}` has no LIR", name));
    }

    /// Return and clear whether a body lowered since the last `claim` required a C-only item.
    pub(package) const fn take_pend_c(self: &mut Self) bool {
        let r = self.pend_c.len() != 0;
        self.pend_c = "";
        return r;
    }

    /// Merge `other`'s lowered package, refusals, C-only unit marks, and test list into `self`, resetting `other`.
    pub(package) fn absorb(self: &mut Self, other: &mut Lower) {
        let _ = self.pkg.absorb_move(&mut other.pkg);
        for i in 0..other.conly.len() {
            self.conly.push(other.conly[i]);
            self.conly_why.push(replace(other.conly_why.index_mut(i), String::new()));
        }
        other.conly.truncate(0);
        other.conly_why.truncate(0);
        for i in 0..other.fails.len() {
            self.fails.push(LFail { sym: other.fails[i].sym.clone(), why: other.fails[i].why });
        }
        self.nbodies += other.nbodies;
        for i in 0..other.tests.len() {
            let t = &other.tests[i];
            self.tests.push(LTest { sym: t.sym.clone(), m: t.m, node: t.node });
        }
        other.tests.clear();
        other.pkg = Package::new(other.pkg.ptr_bytes);
        other.fids.truncate(0);
        other.fails.truncate(0);
        other.nbodies = 0;
    }

    /// Verify `@constant_time` bodies and strip `O_SECRET` markers via `lir::ct::run`; returns true when all pass.
    pub(package) fn ct_check(self: &mut Self, p: &mut loader::Package) bool {
        return lct::run(p, &mut self.pkg);
    }

    /// Run `SC_LIR` verification and optional `SC_LIR_EVAL` CTFE comparison across the merged package.
    ///
    /// Safety: `pk` must point to a valid, immutable `loader::Package` for the duration of the check.
    pub(package) fn check_all(self: &mut Self, pk: *const loader::Package) bool {
        let mut nasm: u64 = 0;
        for i in 0..self.fails.len() {
            if self.fails[i].why == "asm" {
                nasm += 1;
            }
        }
        let mut ok = self.fails.len() as u64 == nasm;
        let mut v = lv::Verifier::new();
        let mut nbad: u64 = 0;
        for i in 0..self.pkg.syms.len() {
            let s = self.pkg.syms[i];
            if s.def == NONE || s.kind != SK_FUNC {
                continue;
            }
            if !v.check(&self.pkg, self.pkg.spell(s.name), &self.pkg.bodies[s.def as usize]) || !v.check_calls(
                &self.pkg,
                self.pkg.spell(s.name),
                &self.pkg.bodies[s.def as usize],
            ) {
                if nbad < 20 {
                    eprint("lir: verify: {}\n", v.err.as_str());
                }
                if nbad < 3 && stdlib::getenv("SC_LIR_DUMP") != null {
                    let mut t = String::new();
                    lp::print_body(&self.pkg, self.pkg.spell(s.name), &self.pkg.bodies[s.def as usize], &mut t);
                    eprint("{}", t.as_str());
                }
                nbad += 1;
            }
        }
        let mut why = Vector::<str<'static>>::new();
        let mut cnt = Vector::<u64>::new();
        for i in 0..self.fails.len() {
            let w = self.fails[i].why;
            if w == "asm" {
                continue;
            }
            let mut k = why.len();
            for j in 0..why.len() {
                if why[j] == w {
                    k = j;
                }
            }
            if k == why.len() {
                why.push(w);
                cnt.push(0);
                eprint("lir: refused {}: {}\n", self.fails[i].sym.as_str(), w);
            }
            cnt[k] += 1;
        }
        for j in 0..why.len() {
            eprint("lir: {} bodies refused: {}\n", cnt[j], why[j]);
        }
        let ctfe_ok = self.ctfe_agrees(pk);
        if let Some(rn) = stdlib::get_env("SC_LIR_RUN") {
            let mut ev = le::Eval::new(&self.pkg);
            let o = ev.run(self.pkg.find_symbol(&rn), []);
            let mut lt = String::new();
            le::outcome_text(&self.pkg, &o, &mut lt);
            eprint("lir: run {}: {} value {}\n", rn.as_str(), lt.as_str(), o.value);
        }
        ok = ok && nbad == 0 && ctfe_ok;
        if ok && stdlib::getenv("SC_LIR_STATS") == null {
            return true;
        }
        eprint(
            "lir: {} bodies emitted, {} lowered, {} with inline assembly kept in C, {} refused, {} fail the verifier\n",
            self.nbodies,
            self.pkg.bodies.len(),
            nasm,
            self.fails.len() as u64 - nasm,
            nbad,
        );
        return ok;
    }
}

extend Lower {
    pub(module) fn fit(self: &mut Self, v: Value, to: u8, signed: bool) Value {
        let from = self.vty(v);
        if from == to || is_vec(from) || is_vec(to) {
            return v;
        }
        if (v & (VPARAM | VFLAG)) == 0 && is_int(from) && is_int(to) && self.b.insts[v as usize].op == O_ICONST {
            let k = self.b.insts[v as usize];
            let mut x = k.a as u64 | k.b as u64 << 32;
            let fb = type_bits(from, self.pkg.ptr_bytes);
            if signed && fb < 64 && (x >> (fb - 1) as u64 & 1) != 0 {
                x |= ~0u64 << fb as u64;
            }
            if v as usize + 1 != self.b.insts.len() {
                return self.iconst(to, x);
            }
            let tb = type_bits(to, self.pkg.ptr_bytes);
            if tb < 64 {
                x &= (1u64 << tb as u64) - 1;
            }
            let ins = self.b.insts.index_mut(v as usize);
            ins.ty = to;
            ins.a = x as u32;
            ins.b = (x >> 32) as u32;
            return v;
        }
        return self.convert(v, from, to, signed, signed, false);
    }
}

extend Lower {
    // Infers packed aggregate layouts for untyped multi-return locals (`local.ty == TYPE_NONE`) by
    // propagating call-dest roots across copies and inspecting callee return lists and field projections.
    // Populates `self.upack` and `self.uoffs` so later place lowering resolves tuple-like return fields.
    pub(module) fn untyped(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody) bool {
        let n = b.locals_len();
        let mut root = Vector::<u32>::new();
        let mut any = false;
        for bi in 0..b.blocks_len() {
            let t = &b.block_ref(bi as u32).term;
            if t.kind != irc::TM_CALL || t.dests_len != 1 {
                continue;
            }
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.proj_len == 0 && b.local(dp.base).ty == TYPE_NONE {
                if !any {
                    root.reserve(n);
                    for _ in 0..n {
                        root.push(NONE);
                    }
                    any = true;
                }
                root[dp.base as usize] = dp.base;
            }
        }
        if !any {
            return true;
        }
        // Propagate untyped call-destination roots through direct local-to-local copies (bounded by `n`).
        let mut grew = true;
        for _ in 0..n {
            if !grew {
                break;
            }
            grew = false;
            for si in 0..b.stmts_len() {
                let st = b.stmt(si as u32);
                if st.kind != irc::ST_ASSIGN {
                    continue;
                }
                let dp = b.place(st.place);
                let rv = b.rvalue(st.rvalue);
                if dp.proj_len != 0 || root[dp.base as usize] != NONE || b.local(dp.base).ty != TYPE_NONE || rv.kind != irc::RV_USE {
                    continue;
                }
                let op = b.operand(rv.a);
                if op.kind != irc::OP_CONST && b.place(op.data).proj_len == 0 && root[b.place(op.data).base as usize] != NONE {
                    root[dp.base as usize] = root[b.place(op.data).base as usize];
                    grew = true;
                }
            }
        }
        let mut seen = Map::<u64, TypeId>::new();
        for pi in 0..b.places_len() {
            let pl = b.place(pi as u32);
            if pl.proj_len == 0 || root[pl.base as usize] == NONE {
                continue;
            }
            let pj = b.proj(pl.proj_start);
            if pj.kind == irc::PJ_FIELD && pj.ty != TYPE_NONE {
                seen.insert(root[pl.base as usize] as u64 << 32 | pj.data as u64, pj.ty);
            }
        }
        // Compute packed return layout from callee signature (preferring observed field projection types).
        for bi in 0..b.blocks_len() {
            let t = &b.block_ref(bi as u32).term;
            if t.kind != irc::TM_CALL || t.dests_len != 1 {
                continue;
            }
            let l = b.place(b.dest_arg(t.dests_start as usize)).base;
            if root[l as usize] != l || self.upack.contains_key(&l) {
                continue;
            }
            let mut tys = Vector::<TypeId>::new();
            let mut tm = b.module;
            let mut nb: usize = 0;
            if t.callee.node != NODE_NONE {
                let fa = Lower::ast(c, t.callee.module);
                let fd = fa.ext(t.callee.node).function;
                let rs = fd.returns;
                tm = t.callee.module;
                let mut dm0 = b.module;
                let mut dt0 = TYPE_NONE;
                let mut st0: u32 = 0;
                let is_dyn = c.dyn_recv_of(b, t, &mut dm0, &mut dt0, &mut st0) != irc::IR_NONE;
                let mut gdt0 = dt0;
                let mut dit = TyInstance { decl: NODE_NONE };
                if is_dyn {
                    let _ = c.mg.ground(dm0, dt0, dm0, &mut gdt0);
                    if c.dyn_iface_inst(dm0, gdt0, t.callee, &mut dit) {
                        let ifn = Lower::ast(c, dit.module).ext(dit.decl).interface_def;
                        nb += c.mg.push_generics(dit.module, ifn.generics, dm0, &dit);
                    }
                }
                let own = fd.generics.len;
                let tn = ast::pick(own < t.targs_len, own, t.targs_len);
                for k in 0..tn {
                    let at = b.targ_pool[(t.targs_start + t.targs_len - tn + k) as usize];
                    c.mg.push_sub(tm, fa.list(fd.generics)[(own - tn + k) as usize], b.module, at);
                }
                nb += tn as usize;
                let mut raw_tys = Vector::<TypeId>::new();
                for k in 0..rs.len {
                    raw_tys.push(fa.type_of(fa.list(rs)[k as usize]));
                }
                if is_dyn && dit.decl != NODE_NONE {
                    let _ = c.dyn_erase_rtys(
                        tm,
                        &raw_tys,
                        DefId { module: dit.module, node: dit.decl },
                        dm0,
                        gdt0,
                        &mut tys,
                    );
                } else {
                    tys = raw_tys;
                }
            } else {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                let mut renv: usize = 0;
                if !c.mg.resolve_env(b.module, b.operand(t.a).ty, &mut rm, &mut rt, &mut renv) {
                    rm = b.module;
                    rt = b.operand(t.a).ty;
                    renv = c.mg.subs.len();
                }
                let mut y = *Lower::ast(c, rm).type_at(rt);
                if y.fn_inst() {
                    let h0 = c.mg.hide_from(renv, rm, rt);
                    let mut grt = TYPE_NONE;
                    if c.mg.ground(rm, rt, b.module, &mut grt) {
                        rm = b.module;
                        rt = grt;
                        y = *Lower::ast(c, rm).type_at(rt);
                    }
                    c.mg.unhide(h0);
                }
                let a = Lower::ast(c, rm);
                if y.kind == TypeKind::TYPE_DYN {
                    y = *a.type_at(a.dyn_fn_sig(&y));
                }
                let item = y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig();
                let da = Lower::ast(c, y.module);
                let mut is_clos = false;
                if item {
                    if let Some(cf) = da.closure_fact_ref(y.as_data.decl) {
                        let at = cf.cap_start + cf.ncaps + cf.nparams;
                        for r in 0..cf.nrets {
                            tys.push(da.cap_facts[(at + r) as usize].ty);
                        }
                        nb = c.mg.push_closure_subs(rm, &y);
                        tm = y.module;
                        is_clos = true;
                    }
                }
                if is_clos {} else if item {
                    let rs = da.ext(y.as_data.decl).function.returns;
                    for k in 0..rs.len {
                        tys.push(da.type_of(da.list(rs)[k as usize]));
                    }
                    tm = y.module;
                } else {
                    for k in 0..a.sig_len(&y, true) {
                        tys.push(a.sig_at(&y, true, k));
                    }
                    tm = rm;
                }
            }
            let mut all = true;
            for k in 0..tys.len() {
                all = all && seen.contains_key(&(l as u64 << 32 | k as u64));
            }
            if all {
                c.mg.pop_subs(nb);
                nb = 0;
                tm = b.module;
                for k in 0..tys.len() {
                    tys[k] = *seen.get(&(l as u64 << 32 | k as u64)).unwrap();
                }
            }
            let lt = self.pack(c, tm, &tys);
            c.mg.pop_subs(nb);
            if lt == NONE && self.err.len() != 0 {
                return self.fail("untyped-results");
            }
            let e = lt as u64 << 32 | self.uoffs.len() as u64;
            for k in 0..self.ret_off.len() {
                self.uoffs.push(self.ret_off[k]);
            }
            for x in 0..n {
                if root[x] == l {
                    self.upack.insert(x as u32, e);
                }
            }
        }
        return true;
    }
}

extend Lower {
    pub(module) fn debug_ty(self: &Self, c: &mut cbe::CEmit, why: str, m: ModuleId, t: TypeId) {
        if !self.dbg || self.err.len() != 0 {
            return;
        }
        let mut sp = String::new();
        let _ = c.mg.type_m(m, t, &mut sp);
        let y = *Lower::ast(c, m).type_at(t);
        let mut rm = m;
        let mut rt = t;
        let rs = c.mg.resolve(m, t, &mut rm, &mut rt);
        let lo = c.mg.layout_sub(m, t);
        eprint(
            "lir-debug {}: m{} t{} kind {} `{}` resolve {} -> m{} t{} layout ok {} unbound {} nsubs {}\n",
            why,
            m,
            t,
            y.kind as u32,
            sp.as_str(),
            rs,
            rm,
            rt,
            lo.ok,
            lo.unbound,
            c.mg.subs.len(),
        );
        if y.kind == TypeKind::TYPE_ARRAY {
            let ey = *Lower::ast(c, m).type_at(y.as_data.arr.elem);
            eprint("lir-debug   elem kind {} len {}\n", ey.kind as u32, c.mg.arr_len(m, &y));
        }
    }
}

extend Lower {
    pub(module) fn grounded(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) (ModuleId, TypeId) {
        if Lower::ast(c, m).type_concrete(t) {
            if Lower::p(c).has_gen_syntax {
                let gm = Lower::p(c).gen_ty_of(t);
                if gm != TYPE_NONE {
                    return (m, gm);
                }
            }
            return (m, t);
        }
        let mut g = TYPE_NONE;
        if c.mg.ground(m, t, self.bm, &mut g) {
            return (self.bm, g);
        }
        return (m, t);
    }
}

extend Lower {
    pub(module) fn type_info(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId) Value {
        let mut s = String::new();
        if !c.ti_need(rm, rt, &mut s) {
            return self.fail_v("type-info");
        }
        return self.symaddr(&s, SK_DATA);
    }

    pub(module) fn custom_attr(
        self: &mut Self,
        c: &mut cbe::CEmit,
        em: ModuleId,
        target: DefId,
        attr_ty: TypeId,
        res_ty: TypeId,
        mode: u8,
    ) Value {
        let mut s = String::new();
        if !c.ca_need(em, target, attr_ty, res_ty, mode, &mut s) {
            return self.fail_v("custom-attr");
        }
        return self.symaddr(&s, SK_DATA);
    }
}

extend Lower {
    pub(module) fn fields_layout(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId) lay::Layout {
        let y = *Lower::ast(c, rm).type_at(rt);
        let mut dm = y.module;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT {
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        if y.kind != TypeKind::TYPE_FUNCTION && (dn == NODE_NONE || Lower::ast(c, dm).attr_of(dn, AttrKind::ATTR_ALIGN) != null) {
            return lay::Layout { ok: false };
        }
        if self.fl_depth >= 8 {
            return lay::Layout { ok: false };
        }
        let mut fl = self.take_fields();
        self.fl_depth += 1;
        let ok = self.fields_of(c, rm, rt, &mut fl);
        self.fl_depth -= 1;
        if !ok {
            return lay::Layout { ok: false };
        }
        let mut size: u64 = 0;
        let mut al: u64 = 1;
        for k in 0..fl.len() {
            let f = fl[k];
            let mut ti = TyI {
                cls: VC_SCALAR,
                mty: f.mty,
                size: type_bytes(f.mty, self.pkg.ptr_bytes),
                align: type_bytes(f.mty, self.pkg.ptr_bytes),
            };
            let tok = f.t == TYPE_NONE || self.ty(c, f.m, f.t, &mut ti);
            if !tok {
                return lay::Layout { ok: false };
            }
            let end = f.off as u64 + ti.size as u64;
            if end > size {
                size = end;
            }
            if !f.packed && ti.align as u64 > al {
                al = ti.align;
            }
        }
        self.give_fields(fl);
        return lay::Layout { ok: true, size: round_up(size as u32, al as u32), align: al };
    }
}

extend Lower {
    pub(module) fn extern_enum_members(a: &Ast, vd: NodeId) NodeList {
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let n = a.at_const(a.list(its)[i as usize]);
            if n.kind != NodeKind::NODE_EXTERN_BLOCK {
                continue;
            }
            let inner = n.as_data.extern_block.items;
            for j in 0..inner.len {
                let e = a.at_const(a.list(inner)[j as usize]);
                if e.kind != NodeKind::NODE_ENUM {
                    continue;
                }
                let ms = a.ext(a.list(inner)[j as usize]).aggregate.members;
                for k in 0..ms.len {
                    if a.list(ms)[k as usize] == vd {
                        return ms;
                    }
                }
            }
        }
        return NodeList { start: 0, len: 0 };
    }
}

extend Lower {
    fn ctfe_agrees(self: &mut Self, pk: *const loader::Package) bool {
        if self.ctfe.len() == 0 {
            return true;
        }
        let mut by = Map::<u64, u32>::new();
        for i in 0..self.tests.len() {
            by.insert(self.tests[i].m as u64 << 32 | self.tests[i].node as u64, i as u32);
        }
        let n = self.ctfe.len();
        let mut syms = Vector::<u32>::with_capacity(n);
        let mut test_of = Vector::<u32>::with_capacity(n);
        for i in 0..n {
            let r = self.ctfe.at(i);
            let ti = by.get(&(r.m as u64 << 32 | r.node as u64));
            if r.ffi || ti.is_none() || ctfe_budget(r.kind) {
                test_of.push(NONE);
            } else {
                test_of.push(*ti.unwrap());
                syms.push(self.pkg.find_symbol(&self.tests[(*ti.unwrap()) as usize].sym));
            }
        }
        let nr = syms.len();
        // Safety: `pk` is a valid immutable `loader::Package` pointer passed from `check_all`.
        let jobs = (unsafe (*pk).jobs) as usize;
        let nw = if jobs < 2 || nr < 2 {
            1usize
        } else if jobs < nr {
            jobs
        } else {
            nr
        };
        let mut outs = Vector::<Vector<le::Outcome>>::with_capacity(nw);
        for _ in 0..nw {
            outs.push(Vector::<le::Outcome>::new());
        }
        if nw == 1 {
            eval_task(EvalTask { pkg: &self.pkg, syms: &syms, w: 0, nw: 1, outs: outs.index_mut(0) });
        } else {
            let wg = psync::WaitGroup::new();
            for w in 0..nw {
                wg.add(1);
                let t = EvalTask { pkg: &self.pkg, syms: &syms, w: w, nw: nw, outs: outs.index_mut(w) };
                let wgc = wg.clone();
                launch || {
                    eval_task(t);
                    wgc.done();
                };
            }
            wg.wait_masked();
        }
        let mut ran: u64 = 0;
        let mut alone: u64 = 0;
        let mut bad: u64 = 0;
        let mut bad_c: u64 = 0;
        let mut ffi: u64 = 0;
        let mut budget: u64 = 0;
        let stats = stdlib::getenv("SC_LIR_STATS") != null;
        let mut j: usize = 0;
        for i in 0..n {
            let r = self.ctfe.at(i);
            let k = r.kind;
            if test_of[i] == NONE {
                if ctfe_budget(k) {
                    budget += 1;
                } else {
                    ffi += 1;
                }
                continue;
            }
            let t = &self.tests[test_of[i] as usize];
            let o = outs.at(j % nw).at(j / nw);
            j += 1;
            let lk = trap_class(o);
            let ctfe_ran = k != iri::IT_TRAP_UNSUPPORTED;
            if o.kind == le::EV_FFI {
                ffi += 1;
                if stats {
                    eprint("lir: ctfe: {}: the evaluator calls FFI: {}\n", t.sym.as_str(), o.msg.as_str());
                }
                continue;
            }
            if lk == iri::IT_TRAP_BUDGET_STEPS || lk == iri::IT_TRAP_BUDGET_MEMORY || lk == iri::IT_TRAP_BUDGET_DEPTH {
                budget += 1;
                continue;
            }
            let same = if ctfe_ran {
                lk == k && (k == iri::IT_TRAP_NONE || o.top.line == r.line && o.top.col == r.col)
            } else {
                lk == iri::IT_TRAP_NONE != r.panics
            };
            if ctfe_ran {
                ran += 1;
            } else {
                alone += 1;
            }
            if same {
                continue;
            }
            bad += 1;
            if ctfe_ran {
                bad_c += 1;
            }
            if bad <= 20 || stats {
                let mut lt = String::new();
                le::outcome_text(&self.pkg, o, &mut lt);
                if ctfe_ran {
                    eprint(
                        "lir: ctfe: {}: CTFE kind {} \"{}\" at {}:{}, the evaluator {} (test statement {}:{})\n",
                        t.sym.as_str(),
                        k,
                        r.msg.as_str(),
                        r.line,
                        r.col,
                        lt.as_str(),
                        o.top.line,
                        o.top.col,
                    );
                } else {
                    eprint(
                        "lir: ctfe: {}: the test {}, the evaluator {} (test statement {}:{})\n",
                        t.sym.as_str(),
                        ast::pick(r.panics, "panics", "passes"),
                        lt.as_str(),
                        o.top.line,
                        o.top.col,
                    );
                }
            }
        }
        if bad != 0 || stats {
            eprint(
                "lir: ctfe: {} tests: {} compared with CTFE ({} disagree), {} CTFE does not finish checked against their expectation ({} fail it), {} call FFI, {} past a budget\n",
                self.ctfe.len(),
                ran,
                bad_c,
                alone,
                bad - bad_c,
                ffi,
                budget,
            );
        }
        return bad == 0;
    }
}

const fn ctfe_budget(k: u8) bool {
    return k == iri::IT_TRAP_BUDGET_STEPS || k == iri::IT_TRAP_BUDGET_MEMORY || k == iri::IT_TRAP_BUDGET_DEPTH || k == iri::IT_TRAP_CYCLE || k == iri::IT_TRAP_TOO_LARGE;
}

// Worker slice for parallel LIR test evaluation; worker `w` evaluates strided indices `w, w+nw, ...`.
struct EvalTask {
    pub(package) pkg: *const Package,
    pub(package) syms: *const Vector<u32>,
    pub(package) w: usize,
    pub(package) nw: usize,
    pub(package) outs: *mut Vector<le::Outcome>,
}

extend EvalTask as Copy {}

// Safety: `pkg` and `syms` are read-only and outlive the worker group; each worker owns a disjoint `outs` pointer.
unsafe extend EvalTask as Send {}

fn eval_task(t: EvalTask) {
    // Safety: pointers remain valid for the worker lifetime and `t.outs` is exclusively owned by worker `t.w`.
    let syms = unsafe &*t.syms;
    let outs = unsafe &mut *t.outs;
    let mut ev = le::Eval::new(unsafe &*t.pkg);
    ev.max_steps = EVAL_STEPS;
    let mut i = t.w;
    while i < syms.len() {
        outs.push(ev.run(syms[i], []));
        i += t.nw;
    }
}

const fn trap_class(o: &le::Outcome) u8 {
    if o.kind == le::EV_OK {
        return iri::IT_TRAP_NONE;
    }
    if o.kind != iri::IT_TRAP_PANIC {
        return o.kind;
    }
    let m = o.msg.as_str();
    if m.starts_with("attempt to shift") {
        return iri::IT_TRAP_UB_SHIFT;
    }
    if m == "attempt to divide by zero" || m == "attempt to calculate the remainder with a divisor of zero" {
        return iri::IT_TRAP_UB_DIV_ZERO;
    }
    if m.starts_with("attempt to ") && m.ends_with(" with overflow") {
        return iri::IT_TRAP_UB_OVERFLOW;
    }
    return ast::pick(
        m.starts_with("index out of bounds") || m == "range out of bounds",
        iri::IT_TRAP_UB_OOB,
        iri::IT_TRAP_PANIC,
    );
}

const fn line_col(src: str, pos: u32, line: &mut u32, col: &mut u32) {
    let mut l: u32 = 1;
    let mut st: usize = 0;
    let end = if pos as usize > src.len() {
        src.len()
    } else {
        pos as usize
    };
    for k in 0..end {
        if src.byte_at(k) == b'\n' {
            l += 1;
            st = k + 1;
        }
    }
    *line = l;
    *col = (end - st) as u32 + 1;
}

// Staging byte image and symbolic relocation list for lowering a static global initializer.
struct DataBuf {
    pub(package) bytes: Vector<u8>,
    pub(package) relocs: Vector<Reloc>,
}

extend Lower {
    pub(package) fn static_value(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &mut iri::Interp,
        name: str,
        em: ModuleId,
        ty: TypeId,
        v: iri::IVal,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        self.bm = em;
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, em, ty, &mut ti) {
            self.data_fail(name);
            return;
        }
        let mut d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        d.bytes.resize_default(ti.size as usize);
        if self.dump.len() != 0 && self.dump.as_str() == name {
            eprint("lir: data {}: value kind {}\n", name, v.kind);
        }
        if v.kind == iri::IV_OBJ {
            let sr = cev.capture(v, true);
            if !sr.ok {
                self.data_fail(name);
                return;
            }
            self.static_group(c, cev, name, sr.root, ro, tls, align);
            return;
        }
        if v.kind == iri::IV_INT || v.kind == iri::IV_BOOL {
            put_le(&mut d.bytes, 0, v.i as u64, ti.size);
        } else if v.kind == iri::IV_FLOAT {
            let bits = if ti.mty == T_F32 {
                fl::f32_bits(v.f as f32) as u64
            } else {
                fl::f64_bits(v.f)
            };
            put_le(&mut d.bytes, 0, bits, ti.size);
        } else if v.kind == iri::IV_STR {
            let src = Lower::p(c).modules.at(v.tm as usize).source.as_str();
            let a0 = (v.i >> 32) as usize;
            let b0 = (v.i & 0xFFFFFFFF) as usize;
            if b0 > src.len() || a0 >= b0 || ti.size != 2 * self.pkg.ptr_bytes {
                self.data_fail(name);
                return;
            }
            let mut tmp = String::new();
            let mut bytes = String::new();
            cbe::str_const_bytes(src.slice(a0, b0), v.f as i64, &mut tmp, &mut bytes);
            let n = bytes.len() as u64;
            let s = self.rodata(&mut bytes);
            d.relocs.push(Reloc { offset: 0, sym: s, addend: 0 });
            put_le(&mut d.bytes, self.pkg.ptr_bytes, n, self.pkg.ptr_bytes);
        } else if !(v.kind == iri::IV_PTR && v.i == 0) {
            self.data_fail(name);
            return;
        }
        self.data_define(name, ti, ro, tls, align, &d);
    }

    pub(package) fn static_zero(
        self: &mut Self,
        c: &mut cbe::CEmit,
        name: str,
        em: ModuleId,
        ty: TypeId,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, em, ty, &mut ti) {
            self.data_fail(name);
            return;
        }
        let d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        self.data_define(name, ti, ro, tls, align, &d);
    }

    /// Define static object group rooted at `root` as `name` and read-only auxiliaries `name__ct<k>`.
    pub(package) fn static_group(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        name: str,
        root: u32,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        let groupn = cev.static_at(root).groupn;
        for gi in root..root + groupn {
            let g = cev.static_at(gi);
            if gi != root && (g.parent != iri::S_NO_PARENT || g.inode != NODE_NONE) {
                continue;
            }
            let mut ti = TyI { cls: 0 };
            if !self.obj_ty(c, cev, gi, &mut ti) {
                self.data_fail(name);
                return;
            }
            if gi != root && ti.size == 0 {
                continue;
            }
            let mut d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
            d.bytes.resize_default(ti.size as usize);
            if !self.write_obj(c, cev, name, gi, 0, &mut d) {
                self.data_fail(name);
                return;
            }
            let mut sn = String::from_str(name);
            if gi != root {
                sn.format_into("__ct{}", g.ord - 1);
            }
            self.data_define(&sn, ti, gi != root || ro, gi == root && tls, ast::pick(gi == root, align, 1u64), &d);
        }
    }

    fn data_define(self: &mut Self, name: str, ti: TyI, ro: bool, tls: bool, align: u64, d: &DataBuf) {
        let s = self.pkg.symbol(name, ast::pick(tls, SK_TLS, SK_DATA));
        if self.pkg.syms[s as usize].def != NONE {
            return;
        }
        let mut al = ast::pick(ti.align == 0, 1u64, ti.align);
        if align > al {
            al = align;
        }
        let mut n = d.bytes.len();
        while n > 0 && d.bytes[n - 1] == 0 {
            n -= 1;
        }
        if !self.pkg.add_data(s, ti.size, log2(al as u32) as u8, ro, d.bytes[0..n], d.relocs[0..d.relocs.len()]) {
            self.data_fail(name);
        }
    }

    fn data_fail(self: &mut Self, name: str) {
        if self.dump.len() != 0 && self.dump.as_str() == name {
            eprint("lir: data {} refused: {}\n", name, self.err);
        }
        self.fails.push(
            LFail { sym: String::from_str(name), why: ast::pick(self.err.len() == 0, "static-data", self.err) },
        );
    }

    fn obj_ty(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, gi: u32, out: &mut TyI) bool {
        let g = cev.static_at(gi);
        let shape = g.shape;
        if g.vt != TYPE_NONE {
            return self.ty(c, g.vm, g.vt, out);
        }
        if shape == iri::SS_HEAP || shape == iri::SS_ARRAY || shape == iri::SS_CELL {
            if !self.elem_ty(c, cev, gi, out) {
                return false;
            }
            if shape != iri::SS_CELL {
                let n = ast::pick(g.n == 0, 1u32, g.n);
                *out = TyI { cls: VC_MEM, mty: T_NONE, size: out.size * n, align: out.align };
            }
            return true;
        }
        let nb = self.push_obj_args(c, g);
        let ok = self.decl_ty(c, g.dm, g.dn, out);
        c.mg.pop_subs(nb);
        return ok;
    }

    fn elem_ty(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, gi: u32, out: &mut TyI) bool {
        let g = cev.static_at(gi);
        if g.ety != TYPE_NONE {
            return self.ty(c, g.etm, g.ety, out);
        }
        let n = g.slots.len() as u32;
        if g.inode != NODE_NONE {
            let a = Lower::ast(c, g.im);
            let tn = a.at_const(g.inode).as_data.const_def.ty;
            if tn != NODE_NONE {
                let mut rm = g.im;
                let mut rt = TYPE_NONE;
                let y = Lower::resolved(c, g.im, a.type_of(tn), &mut rm, &mut rt);
                if y.kind == TypeKind::TYPE_ARRAY && g.shape != iri::SS_CELL {
                    return self.ty(c, rm, y.as_data.arr.elem, out);
                }
                return self.ty(c, rm, rt, out);
            }
        }
        if g.parent != iri::S_NO_PARENT && n != 0 {
            let mut pt = TyI { cls: 0 };
            let mut po: u32 = 0;
            let mut zal: u64 = 0;
            if !self.slot_ty(c, cev, g.parent, g.pslot, &mut po, &mut zal, &mut pt) {
                return false;
            }
            *out = TyI { cls: VC_MEM, mty: T_NONE, size: pt.size / n, align: pt.align };
            return true;
        }
        for k in 0..n {
            let sl = *g.slots.at(k as usize);
            if sl.ty != TYPE_NONE {
                return self.ty(c, sl.tm, sl.ty, out);
            }
        }
        if n == 0 {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
            return true;
        }
        return self.fail("static-elem");
    }

    fn push_obj_args(self: &mut Self, c: &mut cbe::CEmit, g: &iri::StaticObj) usize {
        let dm = g.dm;
        let a = Lower::ast(c, dm);
        let gens = a.ext(g.dn).aggregate.generics;
        let mut nb: usize = 0;
        for i in 0..gens.len {
            if i as u8 >= g.nargs {
                break;
            }
            c.mg.push_sub(dm, a.list(gens)[i as usize], g.am[i as usize], g.at[i as usize]);
            nb += 1;
        }
        return nb;
    }

    fn decl_ty(self: &mut Self, c: &mut cbe::CEmit, dm: ModuleId, dn: NodeId, out: &mut TyI) bool {
        let a = Lower::ast(c, dm);
        if a.at_const(dn).kind == NodeKind::NODE_ENUM {
            if !a.enum_has_payload(dn) {
                let tb = (lay::bare_int(Lower::p(c), dm, dn) & ~ast::ENUM_INT_SIGNED) as u32;
                *out = TyI { cls: VC_MEM, mty: T_NONE, size: tb, align: tb };
                return true;
            }
            let mut el = EnumL { ok: false };
            if !self.enum_shape(c, dm, dn, &mut el) {
                return false;
            }
            *out = TyI { cls: VC_MEM, mty: T_NONE, size: el.size, align: el.align };
            return true;
        }
        let mut fl = Vector::<FieldAt>::new();
        if !self.decl_fields(c, dm, dn, &mut fl) {
            return false;
        }
        let mut size: u32 = 0;
        let mut al: u32 = 1;
        for k in 0..fl.len() {
            let f = fl[k];
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, f.m, f.t, &mut ti) {
                return false;
            }
            if f.off + ti.size > size {
                size = f.off + ti.size;
            }
            if !f.packed && ti.align > al {
                al = ti.align;
            }
        }
        if let Some(at) = a.attr_ref(dn, AttrKind::ATTR_ALIGN) {
            let mut v = at.arg as u64;
            if at.expr {
                let av = a.attr_value(dn, AttrKind::ATTR_ALIGN);
                if !av.ok {
                    return self.fail("align");
                }
                v = av.v;
            }
            if v as u32 > al {
                al = v as u32;
            }
        }
        *out = TyI { cls: VC_MEM, mty: T_NONE, size: round_up(size, al), align: al };
        return true;
    }

    fn write_obj(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, off: u32, d: &mut DataBuf) bool {
        let g = cev.static_at(gi);
        let shape = g.shape;
        let nslots = g.slots.len() as u32;
        if shape == iri::SS_CELL {
            return nslots == 0 || self.write_slot(c, cev, name, gi, 0, off, g.etm, g.ety, d);
        }
        if shape == iri::SS_ARRAY || shape == iri::SS_HEAP {
            let mut ei = TyI { cls: 0 };
            if !self.elem_ty(c, cev, gi, &mut ei) {
                return false;
            }
            for k in 0..nslots {
                if !self.write_slot(c, cev, name, gi, k, off + k * ei.size, g.etm, g.ety, d) {
                    return false;
                }
            }
            return true;
        }
        let nb = self.push_obj_args(c, g);
        let ok = self.write_agg(c, cev, name, gi, off, d);
        c.mg.pop_subs(nb);
        return ok;
    }

    fn write_agg(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, off: u32, d: &mut DataBuf) bool {
        let g = cev.static_at(gi);
        let dm = g.dm;
        let dn = g.dn;
        let a = Lower::ast(c, dm);
        let nslots = g.slots.len() as u32;
        if g.shape == iri::SS_ENUM {
            let ms = a.ext(dn).aggregate.members;
            let ord = g.slots.at(0).i;
            if ord < 0 || ord as u32 >= ms.len {
                return true;
            }
            let vid = a.list(ms)[ord as usize];
            let mut dv: i64 = 0;
            if !self.variant_value(c, dm, vid, &mut dv) {
                return false;
            }
            if !a.enum_has_payload(dn) {
                put_le(&mut d.bytes, off, dv as u64, lay::bare_int(Lower::p(c), dm, dn) & ~ast::ENUM_INT_SIGNED);
                return true;
            }
            let mut el = EnumL { ok: false };
            if !self.enum_shape(c, dm, dn, &mut el) {
                return false;
            }
            if el.niche.kind != lay::NK_NONE && vid != el.some {
                put_le(&mut d.bytes, off + el.niche.off, el.niche.none, el.niche.bytes);
                return true;
            }
            let mut fl = Vector::<FieldAt>::new();
            if !self.decl_fields(c, dm, dn, &mut fl) {
                return false;
            }
            for i in 0..fl.len() {
                let f = fl[i];
                if f.idx == 0xFFFFFFFF {
                    put_le(&mut d.bytes, off + f.off, dv as u64, type_bytes(f.mty, self.pkg.ptr_bytes));
                } else if f.variant == vid && f.idx + 1 < nslots {
                    if !self.write_slot(c, cev, name, gi, f.idx + 1, off + f.off, f.m, f.t, d) {
                        return false;
                    }
                }
            }
            return true;
        }
        let mut fl = Vector::<FieldAt>::new();
        if !self.decl_fields(c, dm, dn, &mut fl) {
            return false;
        }
        let uact = g.uactive;
        for i in 0..fl.len() {
            let f = fl[i];
            if f.idx >= nslots || uact >= 0 && f.idx != uact as u32 {
                continue;
            }
            if !self.write_slot(c, cev, name, gi, f.idx, off + f.off, f.m, f.t, d) {
                return false;
            }
        }
        return true;
    }

    fn write_slot(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        name: str,
        gi: u32,
        k: u32,
        off: u32,
        m: ModuleId,
        t: TypeId,
        d: &mut DataBuf,
    ) bool {
        let g = cev.static_at(gi);
        let sl = *g.slots.at(k as usize);
        if sl.kind == iri::SK_ZERO || sl.kind == iri::SK_NULL {
            return true;
        }
        if sl.kind == iri::SK_AGG {
            return self.write_obj(c, cev, name, sl.child(), off, d);
        }
        if sl.kind == iri::SK_REL {
            for ri in 0..g.rels.len() {
                let r = *g.rels.at(ri);
                if r.slot == k {
                    return self.data_reloc(c, cev, name, r, off, d);
                }
            }
            return true;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, t, &mut ti) || ti.cls != VC_SCALAR {
            return self.fail("static-slot");
        }
        let bits = if sl.kind == iri::SK_FLOAT && ti.mty == T_F32 {
            fl::f32_bits(sl.f() as f32) as u64
        } else {
            sl.i as u64
        };
        put_le(&mut d.bytes, off, bits, ti.size);
        return true;
    }

    fn data_reloc(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        name: str,
        r: iri::SRel,
        off: u32,
        d: &mut DataBuf,
    ) bool {
        let mut sn = String::new();
        if r.kind == iri::SREL_FN {
            let tgt = c.mg.method_target(r.fm, r.fnode);
            if !c.mg.fn_sym(r.fm, r.fnode, tgt, &mut sn) {
                return self.fail("static-fn");
            }
            let k = self.pkg.symbol(&sn, SK_FUNC);
            d.relocs.push(Reloc { offset: off, sym: k, addend: 0 });
            return self.ref_sig(c, k, r.fm, r.fnode);
        }
        let t = cev.static_at(r.target);
        let mut ti = TyI { cls: 0 };
        if !self.obj_ty(c, cev, r.target, &mut ti) {
            return false;
        }
        if t.ety != TYPE_NONE && ti.size == 0 && t.inode == NODE_NONE {
            let lo = c.mg.layout_sub(t.etm, t.ety);
            let al: u64 = ast::pick(lo.ok && lo.align > 1, lo.align, 1u64);
            d.relocs.push(Reloc { offset: off, sym: self.sentinel_sym(c, al), addend: 0 });
            return true;
        }
        let mut add: u32 = 0;
        let mut zal: u64 = 0;
        if r.toff != 0 && !self.slot_off(c, cev, r.target, r.toff, &mut add, &mut zal) {
            return false;
        }
        if zal != 0 {
            d.relocs.push(Reloc { offset: off, sym: self.sentinel_sym(c, zal), addend: 0 });
            return true;
        }
        let mut o = r.target;
        for _ in 0..1024 {
            let og = cev.static_at(o);
            if og.parent == iri::S_NO_PARENT || og.inode != NODE_NONE {
                break;
            }
            let mut so: u32 = 0;
            if !self.slot_off(c, cev, og.parent, og.pslot, &mut so, &mut zal) {
                return false;
            }
            add += so;
            o = og.parent;
        }
        let og = cev.static_at(o);
        if og.inode != NODE_NONE {
            if !c.mg.const_sym(og.im, og.inode, &mut sn) {
                return self.fail("static-item");
            }
        } else {
            sn.push_str(name);
            if og.ord != 0 {
                sn.format_into("__ct{}", og.ord - 1);
            }
        }
        d.relocs.push(Reloc { offset: off, sym: self.pkg.symbol(&sn, SK_DATA), addend: add });
        return true;
    }

    fn slot_off(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, gi: u32, k: u32, out: &mut u32, zal: &mut u64) bool {
        let mut st = TyI { cls: 0 };
        return self.slot_ty(c, cev, gi, k, out, zal, &mut st);
    }

    fn slot_ty(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        gi: u32,
        k: u32,
        out: &mut u32,
        zal: &mut u64,
        st: &mut TyI,
    ) bool {
        let g = cev.static_at(gi);
        let shape = g.shape;
        *zal = 0;
        if shape == iri::SS_CELL || shape == iri::SS_ARRAY || shape == iri::SS_HEAP {
            if !self.elem_ty(c, cev, gi, st) {
                return false;
            }
            *out = ast::pick(shape == iri::SS_CELL, 0u32, k * st.size);
        } else {
            let nb = self.push_obj_args(c, g);
            let ok = self.field_slot(c, g, k, out, st);
            c.mg.pop_subs(nb);
            if !ok {
                return false;
            }
        }
        if st.size == 0 {
            *zal = ast::pick(st.align > 1, st.align, 1u32);
        }
        return true;
    }

    fn field_slot(self: &mut Self, c: &mut cbe::CEmit, g: &iri::StaticObj, k: u32, out: &mut u32, st: &mut TyI) bool {
        let mut fl = Vector::<FieldAt>::new();
        if !self.decl_fields(c, g.dm, g.dn, &mut fl) {
            return false;
        }
        let mut variant = NODE_NONE;
        let mut idx = k;
        if g.shape == iri::SS_ENUM {
            let a = Lower::ast(c, g.dm);
            let ms = a.ext(g.dn).aggregate.members;
            variant = a.list(ms)[g.slots.at(0).i as usize];
            idx = k - 1;
        }
        for i in 0..fl.len() {
            if fl[i].idx == idx && fl[i].variant == variant {
                *out = fl[i].off;
                return self.ty(c, fl[i].m, fl[i].t, st);
            }
        }
        return self.fail("static-place");
    }
}

pub(module) const fn niche_int(k: lay::Niche) u8 {
    return if k.bytes == 1 {
        T_I8
    } else if k.bytes == 2 {
        T_I16
    } else if k.bytes == 4 {
        T_I32
    } else {
        T_I64
    };
}

const fn put_le(b: &mut Vector<u8>, off: u32, v: u64, n: u32) {
    for i in 0..n {
        if i < 8 {
            b[(off + i) as usize] = (v >> (8 * i) as u64) as u8;
        }
    }
}

extend Lower {
    /// Define constant array, vector, or view `name` from literal/struct elements `els` (emitting `name__data` for views).
    pub(package) fn static_elems(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &mut iri::Interp,
        name: str,
        em: ModuleId,
        ty: TypeId,
        cm: ModuleId,
        els: NodeList,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        self.bm = em;
        let mut rm = em;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, em, ty, &mut rm, &mut rt);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, em, ty, &mut ti) {
            self.data_fail(name);
            return;
        }
        let a = Lower::ast(c, cm);
        let mut view = false;
        let erm = rm;
        let mut ert = TYPE_NONE;
        if y.kind == TypeKind::TYPE_INSTANCE && Lower::ast(c, rm).instance(y.as_data.inst).n > 0 {
            view = true;
            ert = Lower::ast(c, rm).instance(y.as_data.inst).args[0];
        } else if y.kind == TypeKind::TYPE_ARRAY {
            ert = y.as_data.arr.elem;
        } else if y.kind == TypeKind::TYPE_SIMD {
            ert = y.as_data.elem;
        }
        let mut ei = TyI { cls: 0 };
        if ert == TYPE_NONE || !self.ty(c, erm, ert, &mut ei) {
            self.data_fail(name);
            return;
        }
        let mut d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        d.bytes.resize_default((ei.size * els.len) as usize);
        for k in 0..els.len {
            if !self.write_elem(c, cev, cm, a.list(els)[k as usize], k * ei.size, erm, ert, &mut d) {
                self.data_fail(name);
                return;
            }
        }
        if !view {
            if d.bytes.len() < ti.size as usize {
                d.bytes.resize_default(ti.size as usize);
            }
            self.data_define(name, ti, ro, tls, align, &d);
            return;
        }
        let mut v = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        v.bytes.resize_default(ti.size as usize);
        let ds = if els.len == 0 {
            self.sentinel_sym(c, ast::pick(ei.align > 1, ei.align, 1u64))
        } else {
            let mut dn = String::from_str(name);
            dn.push_str("__data");
            self.data_define(
                &dn,
                TyI { cls: VC_MEM, mty: T_NONE, size: ei.size * els.len, align: ei.align },
                true,
                false,
                0,
                &d,
            );
            self.pkg.symbol(&dn, SK_DATA)
        };
        v.relocs.push(Reloc { offset: 0, sym: ds, addend: 0 });
        put_le(&mut v.bytes, self.pkg.ptr_bytes, els.len, self.pkg.ptr_bytes);
        self.data_define(name, ti, ro, tls, align, &v);
    }

    fn write_elem(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &mut iri::Interp,
        cm: ModuleId,
        eid: NodeId,
        off: u32,
        m: ModuleId,
        t: TypeId,
        d: &mut DataBuf,
    ) bool {
        let a = Lower::ast(c, cm);
        let n = a.at_const(eid);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, t, &mut ti) {
            return false;
        }
        if n.kind == NodeKind::NODE_STRUCT_INITIALIZER {
            let mut rm = m;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, m, t, &mut rm, &mut rt);
            let mut fl = self.take_fields();
            if !self.fields_of(c, rm, rt, &mut fl) {
                return false;
            }
            let fls = n.as_data.struct_initializer.fields;
            for i in 0..fls.len {
                let fi = a.list(fls)[i as usize];
                let fd = a.resolution_def(a.at_const(fi).as_data.field_initializer.name);
                let mut hit = false;
                for k in 0..fl.len() {
                    if fl[k].node == fd.node {
                        hit = true;
                        if !self.write_elem(
                            c,
                            cev,
                            cm,
                            a.at_const(fi).as_data.field_initializer.value,
                            off + fl[k].off,
                            fl[k].m,
                            fl[k].t,
                            d,
                        ) {
                            return false;
                        }
                    }
                }
                if !hit {
                    return self.fail("static-field");
                }
            }
            self.give_fields(fl);
            return true;
        }
        if n.kind != NodeKind::NODE_LITERAL {
            return self.fail("static-element");
        }
        let tk = n.as_literal().token_type;
        if tk == tt::TokenType::StringLiteral || tk == tt::TokenType::ByteStringLiteral || tk == tt::TokenType::MatchertextLiteral {
            if ti.size != 2 * self.pkg.ptr_bytes {
                return self.fail("static-string");
            }
            let rsp = n.as_data.literal.raw;
            let src = Lower::p(c).modules.at(cm as usize).source.as_str();
            let mut tmp = String::new();
            let mut bytes = String::new();
            cbe::str_const_bytes(src.slice(rsp.start as usize, rsp.end as usize), tk as i64, &mut tmp, &mut bytes);
            let len = bytes.len() as u64;
            let s = self.rodata(&mut bytes);
            d.relocs.push(Reloc { offset: off, sym: s, addend: 0 });
            put_le(&mut d.bytes, off + self.pkg.ptr_bytes, len, self.pkg.ptr_bytes);
            return true;
        }
        if tk == tt::TokenType::Null {
            return true;
        }
        let v = cev.eval(cm, eid);
        if ti.cls != VC_SCALAR {
            return self.fail("static-literal");
        }
        let bits = if v.kind == iri::IV_FLOAT && ti.mty == T_F32 {
            fl::f32_bits(v.f as f32) as u64
        } else if v.kind == iri::IV_FLOAT {
            fl::f64_bits(v.f)
        } else if v.kind == iri::IV_INT || v.kind == iri::IV_BOOL {
            v.i as u64
        } else {
            return self.fail("static-literal");
        };
        put_le(&mut d.bytes, off, bits, ti.size);
        return true;
    }
}

extend Lower {
    pub(module) fn push_binds(self: &Self, c: &mut cbe::CEmit) {
        for k in 0..self.binds.len() {
            c.mg.push_msub(self.binds[k]);
        }
    }

    pub(module) fn generic_callee(self: &Self, c: &mut cbe::CEmit, cl: DefId) bool {
        if cl.node == NODE_NONE {
            return false;
        }
        let fa = Lower::ast(c, cl.module);
        let fd = fa.at_const(cl.node);
        if fd.kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        if fa.ext(cl.node).function.generics.len != 0 || c.mg.in_generic_extend(cl.module, cl.node) || c.mg.in_keyed_extend(
            cl.module,
            cl.node,
        ) {
            return true;
        }
        let ino = c.mg.in_interface(cl.module, cl.node);
        return ino != NODE_NONE && fa.ext(ino).interface_def.generics.len != 0;
    }

    pub(module) fn bind_callee(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: &irc::Terminator,
        snapped: bool,
    ) {
        if !self.generic_callee(c, t.callee) {
            self.binds.clear();
            return;
        }
        if !snapped {
            c.callee_binds(b, t, &mut self.binds);
        }
        let base = c.mg.subs.len();
        let mut k: usize = 0;
        while base + k < self.binds.len() {
            self.binds[k] = self.binds[base + k];
            k += 1;
        }
        self.binds.truncate(k);
    }
}

// Reusable scratch tables for the post-lowering `tidy` cleanup (DCE, jump threading, constant hoisting, slot forwarding).
pub(module) struct Tidy {
    pub(package) bmap: Vector<u32>, // old block index -> compacted block index (`NONE` if unreachable)
    pub(package) fwd: Vector<u32>, // forwarding edge or merged block chain link
    pub(package) jp: Vector<u32>,
    pub(package) psub: Vector<Value>,
    pub(package) puse: Vector<u32>,
    pub(package) hoisted: Vector<bool>,
    pub(package) consts: Vector<u32>,
    pub(package) ckey: Map<u64, u32>,
    pub(package) imap: Vector<u32>, // old inst id -> compacted inst id (`NONE` if dead)
    pub(package) pmap: Vector<u32>,
    pub(package) work: Vector<u32>,
    pub(package) uses: Vector<Value>,
    pub(package) done: Vector<bool>,
    pub(package) insts: Vector<Inst>,
    pub(package) locs: Vector<u32>,
    pub(package) params: Vector<u8>,
    pub(package) blocks: Vector<Block>,
    pub(package) counts: Vector<u64>,
    pub(package) kill: Vector<bool>,
    pub(package) smap: Vector<u32>,
    pub(package) srep: Vector<u32>,
    pub(package) snuse: Vector<u32>,
    pub(package) sseen: Vector<u32>,
    pub(package) sblk: Vector<u32>,
    pub(package) sfirst: Vector<u32>,
    pub(package) slast: Vector<u32>,
    pub(package) slastb: Vector<u32>,
    pub(package) sesc: Vector<bool>,
    pub(package) uat: Vector<u32>,
    pub(package) ul: Vector<Value>,
}

extend Tidy {
    pub(module) const fn new() Tidy {
        return Tidy {};
    }
}

const MULTI: u32 = 0xFFFFFFFE;

const fn slot_access(t: Inst, u: Value) bool {
    if t.op == O_LOAD {
        return true;
    }
    if t.op == O_STORE || t.op == O_MEMSET {
        return t.a == u && t.b != u && t.c != u;
    }
    return t.op == O_MEMCPY && t.c != u;
}

pub(module) const fn sig_code(t: u8, signed: bool) u32 {
    return t as u32 | ast::pick(signed && (t == T_I8 || t == T_I16), SIG_SEXT, 0);
}

pub(module) fn ret_code(c: &cbe::CEmit, m: ModuleId, t: TypeId, mty: u8) u32 {
    let known = t != TYPE_NONE;
    let mut nn: u32 = 0;
    if known && mty == T_PTR {
        let mut rm = m;
        let mut rt = t;
        if Lower::resolved(c, m, t, &mut rm, &mut rt).kind == TypeKind::TYPE_REFERENCE {
            nn = SIG_NONNULL;
        }
    }
    return sig_code(mty, known && Lower::signed(c, m, t)) | ast::pick(
        known && mty == T_I8 && Lower::builtin(c, m, t) == BuiltinType::BT_BOOL,
        SIG_BOOL,
        0,
    ) | nn;
}

const fn pure_inst(t: Inst) bool {
    let op = t.op;
    return op >= O_ICONST && op <= O_MUL || op >= O_AND && op <= O_INTTOPTR || op == O_PTRADD || op == O_SELECT || op == O_RETADDR || op == O_SECRET || op == O_PUBLIC || op == O_LOAD && (t.aux & MEM_VOLATILE) == 0;
}

const fn cha_guard_of(b: &Body, pk: &Package, bi: u32, pb: u32) (Value, u32, u32, u32) {
    let bk = b.blocks[bi as usize];
    if bk.len == 0 {
        return (VNONE, NONE, NONE, NONE);
    }
    let tm = b.insts[(bk.start + bk.len - 1) as usize];
    if tm.op != O_BR || b.edge_nargs(tm.b) != 0 || b.edge_nargs(tm.c) != 0 {
        return (VNONE, NONE, NONE, NONE);
    }
    let mut yes = b.edge_target(tm.b);
    let mut no = b.edge_target(tm.c);
    if yes == no || tm.a == VNONE || (tm.a & (VPARAM | VFLAG)) != 0 {
        return (VNONE, NONE, NONE, NONE);
    }
    let cmp = b.insts[tm.a as usize];
    if cmp.op != O_ICMP || cmp.aux != C_EQ && cmp.aux != C_NE {
        return (VNONE, NONE, NONE, NONE);
    }
    if cmp.aux == C_NE {
        let tmp = yes;
        yes = no;
        no = tmp;
    }
    if cmp.a == VNONE || cmp.b == VNONE || (cmp.a & (VPARAM | VFLAG)) != 0 || (cmp.b & (VPARAM | VFLAG)) != 0 {
        return (VNONE, NONE, NONE, NONE);
    }
    let ia = b.insts[cmp.a as usize];
    let ib = b.insts[cmp.b as usize];
    if ia.op == O_LOAD && ia.ty == T_PTR && (ia.aux & MEM_VOLATILE) == 0 && ia.c == pb && ib.op == O_SYMADDR && ib.b == 0 {
        let sym = b.syms[ib.a as usize];
        if pk.syms[sym as usize].kind == SK_DATA {
            return (ia.a, sym, yes, no);
        }
    }
    if ib.op == O_LOAD && ib.ty == T_PTR && (ib.aux & MEM_VOLATILE) == 0 && ib.c == pb && ia.op == O_SYMADDR && ia.b == 0 {
        let sym = b.syms[ia.a as usize];
        if pk.syms[sym as usize].kind == SK_DATA {
            return (ib.a, sym, yes, no);
        }
    }
    return (VNONE, NONE, NONE, NONE);
}

const fn cha_fa_immut(b: &Body, fa: Value, pt: u32, pf: u32, bj: u32) bool {
    if fa == VNONE || (fa & VFLAG) != 0 {
        return false;
    }
    if (fa & VPARAM) != 0 {
        let e0 = b.blocks[0];
        let p = fa & ~VPARAM;
        return p >= e0.param_start && p < e0.param_start + b.refs.len() as u32 && (b.refs[(p - e0.param_start) as usize] & REF_READONLY) != 0;
    }
    let d = b.insts[fa as usize];
    if d.op != O_SLOTADDR {
        return false;
    }
    let sid = d.a;
    // Verify slot `sid` never escapes (only direct `O_LOAD`/`O_STORE` on `O_SLOTADDR sid`) and is
    // never stored to inside `pt`, `pf`, or `bj`.
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        let f = op_info(t.op).form;
        if t.op == O_LOAD {
            continue;
        }
        if t.op == O_STORE {
            if t.b == fa || (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_SLOTADDR && b.insts[t.b as usize].a == sid {
                return false;
            }
            continue;
        }
        if lv::operand_a(f) && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && (t.a == fa || b.insts[t.a as usize].op == O_SLOTADDR && b.insts[t.a as usize].a == sid) {
            return false;
        }
        if lv::operand_b(f) && t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && (t.b == fa || b.insts[t.b as usize].op == O_SLOTADDR && b.insts[t.b as usize].a == sid) {
            return false;
        }
        if lv::operand_c(f) && t.c != VNONE && (t.c & (VPARAM | VFLAG)) == 0 && (t.c == fa || b.insts[t.c as usize].op == O_SLOTADDR && b.insts[t.c as usize].a == sid) {
            return false;
        }
        if f == F_CALL || f == F_CALLIND {
            for k in 0..t.aux as u32 {
                let v = b.pool[(t.c + k) as usize];
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && (v == fa || b.insts[v as usize].op == O_SLOTADDR && b.insts[v as usize].a == sid) {
                    return false;
                }
            }
        } else if f == F_VOP || f == F_ASM {
            for k in 0..t.b {
                let v = b.pool[(t.a + k) as usize];
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && (v == fa || b.insts[v as usize].op == O_SLOTADDR && b.insts[v as usize].a == sid) {
                    return false;
                }
            }
        }
        for k in 0..edge_count(t) {
            let e = edge_of(b, t, k);
            for x in 0..b.edge_nargs(e) {
                let v = b.edge_arg(e, x);
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && (v == fa || b.insts[v as usize].op == O_SLOTADDR && b.insts[v as usize].a == sid) {
                    return false;
                }
            }
        }
    }
    let blks: [u32; 3] = [pt, pf, bj];
    for bi in 0..3usize {
        let bk = b.blocks[blks[bi] as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_STORE && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && (t.a == fa || b.insts[t.a as usize].op == O_SLOTADDR && b.insts[t.a as usize].a == sid) {
                return false;
            }
        }
    }
    return true;
}

const fn cha_clone_safe(t: Inst) bool {
    let op = t.op;
    return op >= O_ICONST && op <= O_MUL || op >= O_AND && op <= O_INTTOPTR || op == O_PTRADD || op == O_SELECT || op == O_SYMADDR || (op == O_LOAD || op == O_STORE) && (t.aux & MEM_VOLATILE) == 0;
}

const fn cha_remap_val(v: Value, lo: u32, hi: u32, map: &Vector<Value>) Value {
    if v == VNONE || (v & VPARAM) != 0 {
        return v;
    }
    let d = v & ~VFLAG;
    if d >= lo && d < hi {
        let nv = map[(d - lo) as usize];
        if nv != VNONE {
            return v & VFLAG | nv;
        }
    }
    return v;
}

const fn cha_remap_inst(t0: Inst, lo: u32, hi: u32, map: &Vector<Value>) Inst {
    let mut t = t0;
    let f = op_info(t.op).form;
    if lv::operand_a(f) {
        t.a = cha_remap_val(t.a, lo, hi, map);
    }
    if lv::operand_b(f) {
        t.b = cha_remap_val(t.b, lo, hi, map);
    }
    if lv::operand_c(f) {
        t.c = cha_remap_val(t.c, lo, hi, map);
    }
    return t;
}

const fn cha_rewrite_block(b: &mut Body, bi: u32, lo: u32, hi: u32, map: &Vector<Value>) {
    let bk = b.blocks[bi as usize];
    for i in bk.start..bk.start + bk.len {
        let t0 = b.insts[i as usize];
        let t = cha_remap_inst(t0, lo, hi, map);
        b.insts[i as usize] = t;
        let f = op_info(t.op).form;
        if f == F_CALL || f == F_CALLIND {
            for k in 0..t.aux as u32 {
                let at = (t.c + k) as usize;
                b.pool[at] = cha_remap_val(b.pool[at], lo, hi, map);
            }
        } else if f == F_VOP || f == F_ASM {
            for k in 0..t.b {
                let at = (t.a + k) as usize;
                b.pool[at] = cha_remap_val(b.pool[at], lo, hi, map);
            }
        }
        for k in 0..edge_count(t) {
            let e = edge_of(b, t, k);
            for x in 0..b.edge_nargs(e) {
                let at = (e + 2 + x) as usize;
                b.pool[at] = cha_remap_val(b.pool[at], lo, hi, map);
            }
        }
    }
}

extend Lower {
    pub(module) fn tidy(self: &mut Self) {
        fill(&mut self.td.kill, self.b.insts.len(), false);
        self.tidy_pass(false);
        let _ = self.collapse_cha_guards();
        let forwarded = self.forward_slots();
        if forwarded {
            self.tidy_pass(true);
        }
        self.drop_unused_slots(!forwarded && self.b.slots.len() >= 2);
        if self.b.tail_call && self.fold_tail_ret_jmps() {
            fill(&mut self.td.kill, self.b.insts.len(), false);
            self.tidy_pass(false);
        }
    }

    // Folds `call; jmp b_ret` into `call; ret` in `@tail_call` bodies so `-O0` codegen still emits direct tail returns.
    const fn fold_tail_ret_jmps(self: &mut Self) bool {
        let mut changed = false;
        let nb = self.b.blocks.len();
        for bi in 0..nb {
            let bk = self.b.blocks[bi];
            if bk.len < 2 {
                continue;
            }
            let ti = bk.start + bk.len - 1;
            let ci = ti - 1;
            let call_i = self.b.insts[ci as usize];
            let tm = self.b.insts[ti as usize];
            if call_i.op != O_CALL && call_i.op != O_CALLIND || tm.op != O_JMP {
                continue;
            }
            let e = tm.a;
            let tb = self.b.edge_target(e);
            let tbk = self.b.blocks[tb as usize];
            if tbk.len != 1 {
                continue;
            }
            let rt = self.b.insts[tbk.start as usize];
            if rt.op != O_RET {
                continue;
            }
            let mut rv = rt.a;
            if rv != VNONE && (rv & VPARAM) != 0 {
                let p = rv & ~VPARAM;
                if p >= tbk.param_start && p < tbk.param_start + tbk.param_len as u32 {
                    rv = self.b.edge_arg(e, p - tbk.param_start);
                }
            }
            if rv == ci && call_i.ty != T_NONE || rv == VNONE && call_i.ty == T_NONE {
                self.b.insts[ti as usize] = Inst { op: O_RET, ty: T_NONE, aux: 0, a: rv, b: VNONE, c: VNONE };
                changed = true;
            }
        }
        return changed;
    }

    // Fuse consecutive CHA devirtualization diamonds guarding the same immutable `dyn` receiver's
    // vtable pointer (`load.ptr fa+pb == @vtbl`), collapsing N consecutive calls into a single
    // vtable guard branch at the top and letting `tidy_pass` merge the fast and slow paths.
    fn collapse_cha_guards(self: &mut Self) bool {
        if self.b.blocks.len() < 7 || self.b.blocks.len() > 256 || self.b.inl.len() != 0 {
            return false;
        }
        let mut any = false;
        let pb = self.pkg.ptr_bytes;
        let empty_p: []u8 = [];
        for _iter in 0..16usize {
            let nb = self.b.blocks.len();
            if nb < 7 || nb > 256 {
                break;
            }
            let mut pcnt = Vector::<u32>::new();
            let mut p0 = Vector::<u32>::new();
            let mut p1 = Vector::<u32>::new();
            fill(&mut pcnt, nb, 0u32);
            fill(&mut p0, nb, NONE);
            fill(&mut p1, nb, NONE);
            for bi in 0..nb {
                let bk = self.b.blocks[bi];
                if bk.len == 0 {
                    continue;
                }
                let tm = self.b.insts[(bk.start + bk.len - 1) as usize];
                for ek in 0..edge_count(tm) {
                    let dst = self.b.edge_target(edge_of(&self.b, tm, ek)) as usize;
                    if pcnt[dst] == 0 {
                        p0[dst] = bi as u32;
                    } else if pcnt[dst] == 1 {
                        p1[dst] = bi as u32;
                    }
                    pcnt[dst] += 1;
                }
            }
            let mut g_fa = Vector::<Value>::new();
            let mut g_tab = Vector::<u32>::new();
            let mut g_val = Vector::<u8>::new();
            fill(&mut g_fa, nb, VNONE);
            fill(&mut g_tab, nb, NONE);
            fill(&mut g_val, nb, 0u8);
            for bi in 0..nb {
                let (fa, tab, yes, no) = cha_guard_of(&self.b, &self.pkg, bi as u32, pb);
                if fa == VNONE {
                    continue;
                }
                if pcnt[yes as usize] == 1 && self.b.blocks[yes as usize].param_len == 0 {
                    g_fa[yes as usize] = fa;
                    g_tab[yes as usize] = tab;
                    g_val[yes as usize] = 1;
                }
                if pcnt[no as usize] == 1 && self.b.blocks[no as usize].param_len == 0 {
                    g_fa[no as usize] = fa;
                    g_tab[no as usize] = tab;
                    g_val[no as usize] = 2;
                }
            }
            for _prop in 0..2usize {
                for bi in 0..nb {
                    if g_val[bi] == 0 {
                        continue;
                    }
                    let bk = self.b.blocks[bi];
                    if bk.len == 0 {
                        continue;
                    }
                    let tm = self.b.insts[(bk.start + bk.len - 1) as usize];
                    if tm.op != O_JMP {
                        continue;
                    }
                    let dst = self.b.edge_target(tm.a) as usize;
                    if pcnt[dst] == 1 && self.b.blocks[dst].param_len == 0 && g_val[dst] == 0 {
                        g_fa[dst] = g_fa[bi];
                        g_tab[dst] = g_tab[bi];
                        g_val[dst] = g_val[bi];
                    }
                }
            }
            let mut fused = false;
            for bj in 1..nb {
                let bjk = self.b.blocks[bj];
                if bjk.param_len != 0 || pcnt[bj] != 2 || (bjk.flags & BLOCK_RARE) != 0 || bjk.len == 0 || bjk.len > 32 {
                    continue;
                }
                let a = p0[bj] as usize;
                let b_pred = p1[bj] as usize;
                let (fa, tab, bt2, bf2) = cha_guard_of(&self.b, &self.pkg, bj as u32, pb);
                if fa == VNONE || bt2 == bj as u32 || bf2 == bj as u32 {
                    continue;
                }
                let mut pt = NONE;
                let mut pf = NONE;
                if g_fa[a] == fa && g_tab[a] == tab && g_val[a] == 1 && g_fa[b_pred] == fa && g_tab[b_pred] == tab && g_val[b_pred] == 2 {
                    pt = a as u32;
                    pf = b_pred as u32;
                } else if g_fa[b_pred] == fa && g_tab[b_pred] == tab && g_val[b_pred] == 1 && g_fa[a] == fa && g_tab[a] == tab && g_val[a] == 2 {
                    pt = b_pred as u32;
                    pf = a as u32;
                } else {
                    continue;
                }
                if pt == bj as u32 || pf == bj as u32 {
                    continue;
                }
                let ptk = self.b.blocks[pt as usize];
                let pfk = self.b.blocks[pf as usize];
                if ptk.len == 0 || pfk.len == 0 {
                    continue;
                }
                let tm_pt = self.b.insts[(ptk.start + ptk.len - 1) as usize];
                let tm_pf = self.b.insts[(pfk.start + pfk.len - 1) as usize];
                if tm_pt.op != O_JMP || tm_pf.op != O_JMP || self.b.edge_nargs(tm_pt.a) != 0 || self.b.edge_nargs(
                    tm_pf.a,
                ) != 0 {
                    continue;
                }
                if pcnt[bt2 as usize] != 1 || pcnt[bf2 as usize] != 1 || self.b.blocks[bt2 as usize].param_len != 0 || self.b.blocks[bf2 as usize].param_len != 0 {
                    continue;
                }
                let bt2k = self.b.blocks[bt2 as usize];
                let bf2k = self.b.blocks[bf2 as usize];
                if bt2k.len == 0 || bf2k.len == 0 {
                    continue;
                }
                let tm_t2 = self.b.insts[(bt2k.start + bt2k.len - 1) as usize];
                let tm_f2 = self.b.insts[(bf2k.start + bf2k.len - 1) as usize];
                if tm_t2.op != O_JMP || tm_f2.op != O_JMP || self.b.edge_nargs(tm_t2.a) != 0 || self.b.edge_nargs(
                    tm_f2.a,
                ) != 0 {
                    continue;
                }
                let bj2 = self.b.edge_target(tm_t2.a);
                if bj2 != self.b.edge_target(tm_f2.a) || bj2 == bj as u32 || bj2 == bt2 || bj2 == bf2 || pcnt[bj2 as usize] != 2 || self.b.blocks[bj2 as usize].param_len != 0 {
                    continue;
                }
                if !cha_fa_immut(&self.b, fa, pt, pf, bj as u32) {
                    continue;
                }
                let lo = bjk.start;
                let hi = bjk.start + bjk.len - 1;
                let mut ok_prefix = true;
                for i in lo..hi {
                    if !cha_clone_safe(self.b.insts[i as usize]) {
                        ok_prefix = false;
                        break;
                    }
                }
                if !ok_prefix {
                    continue;
                }
                let plen = (hi - lo) as usize;
                let mut is_esc = Vector::<bool>::new();
                fill(&mut is_esc, plen, false);
                let mut esc_bad = false;
                for bi in 0..nb {
                    if bi == bj || bi == bt2 as usize || bi == bf2 as usize {
                        continue;
                    }
                    let bk = self.b.blocks[bi];
                    for i in bk.start..bk.start + bk.len {
                        lv::uses_edges(&self.b, self.b.insts[i as usize], &mut self.td.uses);
                        for u in 0..self.td.uses.len() {
                            let v = self.td.uses[u];
                            if (v & VPARAM) != 0 {
                                continue;
                            }
                            let d = v & ~VFLAG;
                            if d >= lo && d < hi {
                                if (v & VFLAG) != 0 {
                                    esc_bad = true;
                                    break;
                                }
                                is_esc[(d - lo) as usize] = true;
                            }
                        }
                        if esc_bad {
                            break;
                        }
                    }
                    if esc_bad {
                        break;
                    }
                }
                if esc_bad {
                    continue;
                }
                let mut esc = Vector::<u32>::new();
                for q in 0..plen {
                    if is_esc[q] {
                        let ty = self.b.insts[(lo + q as u32) as usize].ty;
                        let sz = type_bytes(ty, pb);
                        if ty == T_NONE || sz == 0 || is_vec(ty) || ty == T_I128 {
                            esc_bad = true;
                            break;
                        }
                        esc.push(lo + q as u32);
                    }
                }
                if esc_bad || esc.len() > 8 {
                    continue;
                }
                let mut slots = Vector::<u32>::with_capacity(esc.len());
                for q in 0..esc.len() {
                    let ty = self.b.insts[esc[q] as usize].ty;
                    let sz = type_bytes(ty, pb);
                    slots.push(self.b.slot(sz, log2(sz) as u8));
                }
                let bt_tail = self.b.add_block(empty_p);
                let bf_tail = self.b.add_block(empty_p);
                if self.b.counts.len() != 0 {
                    let ct = self.b.counts[pt as usize];
                    let cf = self.b.counts[pf as usize];
                    self.b.counts.push(ct);
                    self.b.counts.push(cf);
                }
                self.b.pool[tm_pt.a as usize] = bt_tail;
                self.b.pool[tm_pf.a as usize] = bf_tail;
                let mut cmap = Vector::<Value>::new();
                for arm in 0..2usize {
                    fill(&mut cmap, plen, VNONE);
                    let tail = ast::pick(arm == 0, bt_tail, bf_tail);
                    let dst_arm = ast::pick(arm == 0, bt2, bf2);
                    self.b.begin(tail);
                    for i in lo..hi {
                        let orig = self.b.insts[i as usize];
                        let cloned = cha_remap_inst(orig, lo, hi, &cmap);
                        let nv = self.b.emit(cloned, self.b.locs[i as usize]);
                        cmap[(i - lo) as usize] = nv;
                    }
                    for q in 0..esc.len() {
                        let orig_i = esc[q];
                        let ty = self.b.insts[orig_i as usize].ty;
                        let al = log2(type_bytes(ty, pb)) as u16;
                        let sa = self.b.emit(
                            Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: slots[q], b: VNONE, c: VNONE },
                            self.b.locs[orig_i as usize],
                        );
                        let _ = self.b.emit(
                            Inst { op: O_STORE, ty: T_NONE, aux: al, a: sa, b: cmap[(orig_i - lo) as usize], c: 0 },
                            self.b.locs[orig_i as usize],
                        );
                    }
                    let e_dst = self.b.pool.len() as u32;
                    self.b.pool.push(dst_arm);
                    self.b.pool.push(0);
                    let _ = self.b.emit(
                        Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_dst, b: VNONE, c: VNONE },
                        self.b.locs[hi as usize],
                    );
                    cha_rewrite_block(&mut self.b, dst_arm, lo, hi, &cmap);
                }
                if esc.len() != 0 {
                    let bj2_head = self.b.add_block(empty_p);
                    if self.b.counts.len() != 0 {
                        let cj = self.b.counts[bj2 as usize];
                        self.b.counts.push(cj);
                    }
                    self.b.pool[tm_t2.a as usize] = bj2_head;
                    self.b.pool[tm_f2.a as usize] = bj2_head;
                    self.b.begin(bj2_head);
                    fill(&mut cmap, plen, VNONE);
                    for q in 0..esc.len() {
                        let orig_i = esc[q];
                        let ty = self.b.insts[orig_i as usize].ty;
                        let al = log2(type_bytes(ty, pb)) as u16;
                        let sa = self.b.emit(
                            Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: slots[q], b: VNONE, c: VNONE },
                            self.b.locs[orig_i as usize],
                        );
                        let ld = self.b.emit(
                            Inst { op: O_LOAD, ty: ty, aux: al, a: sa, b: VNONE, c: 0 },
                            self.b.locs[orig_i as usize],
                        );
                        cmap[(orig_i - lo) as usize] = ld;
                    }
                    let e_j2 = self.b.pool.len() as u32;
                    self.b.pool.push(bj2);
                    self.b.pool.push(0);
                    let _ = self.b.emit(
                        Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_j2, b: VNONE, c: VNONE },
                        self.b.locs[hi as usize],
                    );
                    for bi in 0..nb {
                        if bi == bj || bi == bt2 as usize || bi == bf2 as usize {
                            continue;
                        }
                        cha_rewrite_block(&mut self.b, bi as u32, lo, hi, &cmap);
                    }
                }
                fill(&mut self.td.kill, self.b.insts.len(), false);
                self.tidy_pass(false);
                fused = true;
                any = true;
                break;
            }
            if !fused {
                break;
            }
        }
        return any;
    }

    // Post-lowering cleanup pass: folds trivial conversions, marks live instructions from side-effecting
    // roots, threads pure jump-only blocks (preserving `BLOCK_RARE`), merges single-pred blocks, hoists
    // constants to entry, and compacts/renumbers blocks, instructions, and block parameters in place.
    fn tidy_pass(self: &mut Self, reached: bool) {
        let nb = self.b.blocks.len();
        let ni = self.b.insts.len();
        self.fold_conversions();
        if reached {
            self.td.bmap.truncate(0);
            for k in 0..nb {
                self.td.bmap.push(k as u32);
            }
        } else {
            self.tidy_reach();
        }
        // Mark side-effecting roots live and backward-propagate liveness through SSA uses.
        fill(&mut self.td.imap, ni, NONE);
        self.td.work.truncate(0);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                if !pure_inst(self.b.insts[i as usize]) && !self.td.kill[i as usize] {
                    self.td.imap[i as usize] = 0;
                    self.td.work.push(i);
                }
            }
        }
        fill(&mut self.td.puse, self.b.params.len(), 0);
        while self.td.work.len() != 0 {
            let i = self.td.work.pop().unwrap();
            lv::uses_edges(&self.b, self.b.insts[i as usize], &mut self.td.uses);
            for u in 0..self.td.uses.len() {
                let v = self.td.uses[u];
                let d = v & ~VFLAG;
                if (v & VPARAM) != 0 {
                    self.td.puse[(v & ~VPARAM) as usize] += 1;
                } else if self.td.imap[d as usize] == NONE {
                    self.td.imap[d as usize] = 0;
                    self.td.work.push(d);
                }
            }
        }
        // Identify jump-only forwarding blocks and thread incoming terminator edges through them.
        fill(&mut self.td.fwd, nb, NONE);
        let mut any = false;
        for k in 1..nb {
            let bk = self.b.blocks[k];
            if self.td.bmap[k] == NONE {
                continue;
            }
            let end = bk.start + bk.len - 1;
            let j = self.b.insts[end as usize];
            // Never thread `BLOCK_RARE`: the rare flag belongs to the incoming hinted edge, not the jump target.
            let mut only = j.op == O_JMP && (bk.flags & BLOCK_RARE) == 0 && (bk.param_len == 0 || self.b.edge_nargs(j.a) == bk.param_len as u32);
            for q in 0..bk.param_len as u32 {
                only = only && self.b.edge_arg(j.a, q) == (VPARAM | bk.param_start + q) && self.td.puse[(bk.param_start + q) as usize] == 1;
            }
            let mut i = bk.start;
            while only && i < end {
                only = self.td.imap[i as usize] == NONE;
                i += 1;
            }
            if only {
                self.td.fwd[k] = self.b.insts[end as usize].a;
                any = true;
            }
        }
        if any {
            for k in 0..nb {
                if self.td.bmap[k] == NONE {
                    continue;
                }
                let bk = self.b.blocks[k];
                let ti = (bk.start + bk.len - 1) as usize;
                let t = self.b.insts[ti];
                if t.op == O_JMP {
                    self.b.insts.index_mut(ti).a = self.thread(t.a, nb);
                } else if t.op == O_BR {
                    let e1 = self.thread(t.b, nb);
                    let e2 = self.thread(t.c, nb);
                    self.b.insts.index_mut(ti).b = e1;
                    self.b.insts.index_mut(ti).c = e2;
                } else if t.op == O_SWITCH {
                    for q in 0..t.aux as u32 + 1 {
                        let e = self.thread(self.b.switch_edge(t, q), nb);
                        self.b.pool[(t.c + q) as usize] = e;
                    }
                }
            }
            self.tidy_reach();
        }
        let _ = self.tidy_merges();
        let mut n = self.hoist_constants();
        let mut np: u32 = 0;
        fill(&mut self.td.pmap, self.b.params.len(), NONE);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            for q in 0..bk.param_len as u32 {
                self.td.pmap[(bk.param_start + q) as usize] = np;
                np += 1;
            }
            let mut cur = k as u32;
            for _ in 0..nb {
                let nx = self.td.fwd[cur as usize];
                let ck = self.b.blocks[cur as usize];
                for i in ck.start..ck.start + ck.len - ast::pick(nx != NONE, 1u32, 0) {
                    if self.td.imap[i as usize] != NONE && !self.td.hoisted[i as usize] {
                        self.td.imap[i as usize] = n;
                        n += 1;
                    }
                }
                if nx == NONE {
                    break;
                }
                cur = nx;
            }
        }
        // Compact surviving blocks, parameters, hoisted constants, and instructions with renumbered operands.
        self.td.insts.truncate(0);
        self.td.locs.truncate(0);
        self.td.params.truncate(0);
        self.td.blocks.truncate(0);
        let have_counts = self.b.counts.len() == nb;
        self.td.counts.truncate(0);
        fill(&mut self.td.done, self.b.pool.len(), false);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            let start = self.td.insts.len() as u32;
            let ps = self.td.params.len() as u32;
            for q in 0..bk.param_len as u32 {
                self.td.params.push(self.b.params[(bk.param_start + q) as usize]);
            }
            if k == 0 {
                for q in 0..self.td.consts.len() {
                    self.td.insts.push(self.b.insts[self.td.consts[q] as usize]);
                    self.td.locs.push(0);
                }
            }
            let mut cur = k as u32;
            for _ in 0..nb {
                let nx = self.td.fwd[cur as usize];
                let ck = self.b.blocks[cur as usize];
                for i in ck.start..ck.start + ck.len - ast::pick(nx != NONE, 1u32, 0) {
                    if self.td.imap[i as usize] != NONE && !self.td.hoisted[i as usize] {
                        let t = self.renumber(self.b.insts[i as usize]);
                        self.td.insts.push(t);
                        self.td.locs.push(self.b.locs[i as usize]);
                    }
                }
                if nx == NONE {
                    break;
                }
                cur = nx;
            }
            self.td.blocks.push(
                Block {
                    start: start,
                    len: self.td.insts.len() as u32 - start,
                    param_start: ast::pick(bk.param_len == 0, 0u32, ps),
                    param_len: bk.param_len,
                    flags: bk.flags,
                },
            );
            if have_counts {
                self.td.counts.push(self.b.counts[k]);
            }
        }
        self.td.insts = replace(&mut self.b.insts, replace(&mut self.td.insts, Vector::<Inst>::new()));
        self.td.locs = replace(&mut self.b.locs, replace(&mut self.td.locs, Vector::<u32>::new()));
        self.td.params = replace(&mut self.b.params, replace(&mut self.td.params, Vector::<u8>::new()));
        self.td.blocks = replace(&mut self.b.blocks, replace(&mut self.td.blocks, Vector::<Block>::new()));
        if have_counts {
            self.td.counts = replace(&mut self.b.counts, replace(&mut self.td.counts, Vector::<u64>::new()));
            self.td.counts.truncate(0);
        }
        self.td.blocks.truncate(0);
    }

    fn forward_slots(self: &mut Self) bool
        panics if true
    {
        let ni = self.b.insts.len();
        let ns = self.b.slots.len();
        fill(&mut self.td.kill, ni, false);
        if ns < 2 {
            return false;
        }
        fill(&mut self.td.smap, ni, NONE);
        for i in 0..ni {
            if self.b.insts[i].op == O_SLOTADDR {
                self.td.smap[i] = self.b.insts[i].a;
            }
        }
        fill(&mut self.td.snuse, ns, 0);
        fill(&mut self.td.sblk, ns, NONE);
        fill(&mut self.td.sesc, ns, false);
        let nb = self.b.blocks.len();
        fill(&mut self.td.uat, ni + 1, 0);
        self.td.ul.truncate(0);
        for k in 0..nb {
            let bk = self.b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = self.b.insts[i as usize];
                lv::uses_edges(&self.b, t, &mut self.td.uses);
                self.td.uat[i as usize] = self.td.ul.len() as u32;
                self.td.ul.extend_copy(&self.td.uses);
                self.td.uat[i as usize + 1] = self.td.ul.len() as u32;
                for q in 0..self.td.uses.len() {
                    let u = self.td.uses[q];
                    if !self.is_slot_addr(u) {
                        continue;
                    }
                    let sl = self.td.smap[u as usize] as usize;
                    self.td.snuse[sl] += 1;
                    self.td.sblk[sl] = ast::pick(
                        self.td.sblk[sl] == NONE || self.td.sblk[sl] == k as u32,
                        k as u32,
                        MULTI,
                    );
                    if !slot_access(t, u) {
                        self.td.sesc[sl] = true;
                    }
                }
            }
        }
        fill(&mut self.td.srep, ns, 0);
        for sl in 0..ns {
            self.td.srep[sl] = sl as u32;
        }
        fill(&mut self.td.sseen, ns, 0);
        fill(&mut self.td.sfirst, ns, NONE);
        fill(&mut self.td.slast, ns, NONE);
        fill(&mut self.td.slastb, ns, NONE);
        let mut any = false;
        for k in 0..nb
            invariant self.b.slots.view().len() == ns as int && self.td.srep.view().len() == ns as int && self.td.sesc.view().len() == ns as int && self.td.sblk.view().len() == ns as int && self.td.sseen.view().len() == ns as int && self.td.snuse.view().len() == ns as int && self.td.sfirst.view().len() == ns as int && self.td.slast.view().len() == ns as int && self.td.slastb.view().len() == ns as int
        {
            let bk = self.b.blocks[k];
            let mut opaque = NONE;
            for i in bk.start..bk.start + bk.len
                invariant self.b.slots.view().len() == ns as int && self.td.srep.view().len() == ns as int && self.td.sesc.view().len() == ns as int && self.td.sblk.view().len() == ns as int && self.td.sseen.view().len() == ns as int && self.td.snuse.view().len() == ns as int && self.td.sfirst.view().len() == ns as int && self.td.slast.view().len() == ns as int && self.td.slastb.view().len() == ns as int
            {
                let t = self.b.insts[i as usize];
                if t.op == O_MEMCPY && self.forward_copy(t, i, k as u32, opaque) {
                    any = true;
                    continue;
                }
                for q in self.td.uat[i as usize]..self.td.uat[i as usize + 1]
                    invariant self.b.slots.view().len() == ns as int && self.td.srep.view().len() == ns as int && self.td.sesc.view().len() == ns as int && self.td.sblk.view().len() == ns as int && self.td.sseen.view().len() == ns as int && self.td.snuse.view().len() == ns as int && self.td.sfirst.view().len() == ns as int && self.td.slast.view().len() == ns as int && self.td.slastb.view().len() == ns as int
                {
                    let u = self.td.ul[q as usize];
                    if !self.is_slot_addr(u) {
                        continue;
                    }
                    let sl = self.slot_rep(self.td.smap[u as usize]) as usize;
                    self.td.sseen[sl] += 1;
                    if self.td.sfirst[sl] == NONE {
                        self.td.sfirst[sl] = i;
                    }
                    self.td.slast[sl] = i;
                    self.td.slastb[sl] = k as u32;
                }
                let mem = t.op == O_LOAD || t.op == O_STORE || t.op == O_MEMSET || t.op == O_MEMCPY;
                let through_slots = mem && self.is_slot_addr(t.a) && (t.op != O_MEMCPY || self.is_slot_addr(t.b));
                if mem && !through_slots || !mem && !pure_inst(t) {
                    opaque = i;
                }
            }
        }
        if !any {
            return false;
        }
        for i in 0..ni {
            if self.b.insts[i].op == O_SLOTADDR {
                let r = self.slot_rep(self.b.insts[i].a);
                self.b.insts.index_mut(i).a = r;
            }
        }
        return true;
    }

    fn forward_copy(self: &mut Self, t: Inst, i: u32, k: u32, opaque: u32) bool
        requires self.td.srep.view().len() == self.b.slots.view().len() && self.td.sesc.view().len() == self.b.slots.view().len() && self.td.sblk.view().len() == self.b.slots.view().len() && self.td.sseen.view().len() == self.b.slots.view().len() && self.td.snuse.view().len() == self.b.slots.view().len() && self.td.sfirst.view().len() == self.b.slots.view().len() && self.td.slast.view().len() == self.b.slots.view().len() && self.td.slastb.view().len() == self.b.slots.view().len()
        panics if true
        ensures self.b.slots.view().len() == old(self.b.slots.view()).len() && self.td.srep.view().len() == old(self.td.srep.view()).len() && self.td.sesc.view().len() == old(self.td.sesc.view()).len() && self.td.sblk.view().len() == old(self.td.sblk.view()).len() && self.td.sseen.view().len() == old(self.td.sseen.view()).len() && self.td.snuse.view().len() == old(self.td.snuse.view()).len() && self.td.sfirst.view().len() == old(self.td.sfirst.view()).len() && self.td.slast.view().len() == old(self.td.slast.view()).len() && self.td.slastb.view().len() == old(self.td.slastb.view()).len() && self.td.kill.view().len() == old(self.td.kill.view()).len() && self.td.smap.view().len() == old(self.td.smap.view()).len() && self.td.uat.view().len() == old(self.td.uat.view()).len()
    {
        if !self.is_slot_addr(t.a) || !self.is_slot_addr(t.b) || (t.c & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ct = self.b.insts[t.c as usize];
        if ct.op != O_ICONST {
            return false;
        }
        let n = ct.a as u64 | ct.b as u64 << 32;
        let d = self.slot_rep(self.td.smap[t.a as usize]) as usize;
        let sl = self.slot_rep(self.td.smap[t.b as usize]) as usize;
        let first = ast::pick(self.td.sfirst[sl] == NONE, i, self.td.sfirst[sl]);
        let ok = sl != d && !self.td.sesc[sl] && self.td.sblk[sl] == k && self.td.sseen[sl] + 1 == self.td.snuse[sl] && self.b.slots[sl].size as u64 == n && self.b.slots[d].size as u64 >= n && !(self.td.slastb[d] == k && self.td.slast[d] >= first) && (!self.td.sesc[d] || opaque == NONE || opaque < first);
        if !ok {
            return false;
        }
        self.td.kill[i as usize] = true;
        self.td.srep[sl] = d as u32;
        self.td.snuse[d] = self.td.snuse[d] + self.td.snuse[sl] - 2;
        self.td.sseen[d] = self.td.sseen[d] + self.td.sseen[sl];
        self.td.sblk[d] = ast::pick(self.td.sblk[d] == NONE || self.td.sblk[d] == k, k, MULTI);
        if self.td.sfirst[d] == NONE || self.td.sfirst[sl] < self.td.sfirst[d] {
            self.td.sfirst[d] = self.td.sfirst[sl];
        }
        if self.td.slast[sl] != NONE {
            self.td.slast[d] = self.td.slast[sl];
            self.td.slastb[d] = k;
        }
        let al = self.b.slots[sl].align_log2;
        if al > self.b.slots[d].align_log2 {
            self.b.slots.index_mut(d).align_log2 = al;
        }
        return true;
    }

    const fn is_slot_addr(self: &Self, v: Value) bool
        panics if (v & (VPARAM | VFLAG)) == 0 && v as int >= self.td.smap.view().len()
        ensures |r| !r || v as int < self.td.smap.view().len()
    {
        return (v & (VPARAM | VFLAG)) == 0 && self.td.smap[v as usize] != NONE;
    }

    const fn slot_rep(self: &Self, s: u32) u32
        panics if true
        ensures |r| r as int < self.td.srep.view().len()
    {
        let mut r = s;
        for _ in 0..self.td.srep.len() {
            let p = self.td.srep[r as usize];
            if p == r {
                return r;
            }
            r = p;
        }
        panic("a slot forwarding chain is acyclic");
    }

    fn drop_unused_slots(self: &mut Self, counted: bool) {
        let ns = self.b.slots.len();
        fill(&mut self.td.smap, ns, NONE);
        if counted {
            for sl in 0..ns {
                if self.td.snuse[sl] != 0 {
                    self.td.smap[sl] = 0;
                }
            }
        } else {
            for i in 0..self.b.insts.len() {
                if self.b.insts[i].op == O_SLOTADDR {
                    self.td.smap[self.b.insts[i].a as usize] = 0;
                }
            }
        }
        let mut n: u32 = 0;
        for sl in 0..ns {
            if self.td.smap[sl] != NONE {
                self.td.smap[sl] = n;
                self.b.slots.set(n as usize, self.b.slots[sl]);
                n += 1;
            }
        }
        if n as usize == ns {
            return;
        }
        self.b.slots.truncate(n as usize);
        for i in 0..self.b.insts.len() {
            if self.b.insts[i].op == O_SLOTADDR {
                let to = self.td.smap[self.b.insts[i].a as usize];
                self.b.insts.index_mut(i).a = to;
            }
        }
    }

    fn tidy_merges(self: &mut Self) u32 {
        let nb = self.b.blocks.len();
        fill(&mut self.td.fwd, nb, 0);
        fill(&mut self.td.jp, nb, NONE);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            let t = self.b.insts[(bk.start + bk.len - 1) as usize];
            for q in 0..edge_count(t) {
                let to = self.b.edge_target(edge_of(&self.b, t, q)) as usize;
                self.td.fwd[to] += 1;
                if t.op == O_JMP {
                    self.td.jp[to] = k as u32;
                }
            }
        }
        let mut m: u32 = 0;
        self.td.jp[0] = NONE;
        for k in 1..nb {
            let bk = self.b.blocks[k];
            let p = self.td.jp[k];
            if p == NONE || self.td.fwd[k] != 1 || self.b.blocks[p as usize].flags != bk.flags {
                self.td.jp[k] = NONE;
            } else {
                m += 1;
            }
        }
        fill(&mut self.td.psub, self.b.params.len(), VNONE);
        if m == 0 {
            fill(&mut self.td.fwd, nb, NONE);
            return 0;
        }
        for k in 1..nb {
            let p = self.td.jp[k];
            let bk = self.b.blocks[k];
            if p == NONE || bk.param_len == 0 {
                continue;
            }
            let pb = self.b.blocks[p as usize];
            let e = self.b.insts[(pb.start + pb.len - 1) as usize].a;
            for q in 0..bk.param_len as u32 {
                self.td.psub[(bk.param_start + q) as usize] = self.b.edge_arg(e, q);
            }
        }
        for k in 0..nb {
            self.td.fwd[k] = if self.td.bmap[k] != NONE || self.td.jp[k] != NONE {
                self.chain_next(k as u32)
            } else {
                NONE
            };
        }
        let mut n: u32 = 0;
        for k in 0..nb {
            if self.td.bmap[k] != NONE && self.td.jp[k] == NONE {
                self.td.bmap[k] = n;
                n += 1;
            } else {
                self.td.bmap[k] = NONE;
            }
        }
        return m;
    }

    const fn chain_next(self: &Self, k: u32) u32 {
        let bk = self.b.blocks[k as usize];
        let t = self.b.insts[(bk.start + bk.len - 1) as usize];
        if t.op != O_JMP {
            return NONE;
        }
        let to = self.b.edge_target(t.a);
        return ast::pick(self.td.jp[to as usize] != NONE, to, NONE);
    }

    fn hoist_constants(self: &mut Self) u32 {
        let nb = self.b.blocks.len();
        fill(&mut self.td.hoisted, self.b.insts.len(), false);
        self.td.consts.truncate(0);
        self.td.ckey.clear();
        for k in 0..nb {
            if self.td.bmap[k] == NONE && self.td.jp[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = self.b.insts[i as usize];
                if self.td.imap[i as usize] == NONE || t.op != O_ICONST && t.op != O_FCONST && t.op != O_SYMADDR && t.op != O_SLOTADDR {
                    continue;
                }
                // Never hoist TLS addresses to entry: coroutines may resume on a different OS thread.
                if t.op == O_SYMADDR && self.pkg.syms[self.b.syms[t.a as usize] as usize].kind == SK_TLS {
                    continue;
                }
                self.td.hoisted[i as usize] = true;
                let key = (t.op as u64 << 56 | t.ty as u64 << 48 | t.b as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ t.a as u64;
                let mut at = NONE;
                if let Some(f) = self.td.ckey.get(&key) {
                    let r = self.b.insts[(*f) as usize];
                    if r.op == t.op && r.ty == t.ty && r.aux == t.aux && r.a == t.a && r.b == t.b {
                        at = *f;
                    }
                }
                if at != NONE {
                    self.td.imap[i as usize] = self.td.imap[at as usize];
                    continue;
                }
                if !self.td.ckey.contains_key(&key) {
                    self.td.ckey.insert(key, i);
                }
                self.td.imap[i as usize] = self.td.consts.len() as u32;
                self.td.consts.push(i);
            }
        }
        return self.td.consts.len() as u32;
    }

    fn fold_conversions(self: &mut Self) {
        let ptr = self.pkg.ptr_bytes;
        for i in 0..self.b.insts.len() {
            let t = self.b.insts[i];
            if t.op != O_SEXT && t.op != O_ZEXT && t.op != O_TRUNC || (t.a & (VPARAM | VFLAG)) != 0 || !is_int(t.ty) || t.ty == T_I128 {
                continue;
            }
            let x = self.b.insts[t.a as usize];
            if x.op != O_ICONST || x.ty == T_I128 {
                continue;
            }
            let v = x.b as u64 << 32 | x.a as u64;
            let u = if t.op == O_SEXT {
                sign_extend(v, type_bits(x.ty, ptr)) as u64
            } else {
                v
            };
            let tb = type_bits(t.ty, ptr);
            let r = if tb >= 64 {
                u
            } else {
                u & (1u64 << tb as u64) - 1
            };
            let ins = self.b.insts.index_mut(i);
            ins.op = O_ICONST;
            ins.aux = 0;
            ins.a = r as u32;
            ins.b = (r >> 32) as u32;
            ins.c = VNONE;
        }
    }

    fn tidy_reach(self: &mut Self) {
        let nb = self.b.blocks.len();
        fill(&mut self.td.bmap, nb, NONE);
        self.td.work.truncate(0);
        self.td.bmap[0] = 0;
        self.td.work.push(0);
        while self.td.work.len() != 0 {
            let k = self.td.work.pop().unwrap();
            let bk = self.b.blocks[k as usize];
            let t = self.b.insts[(bk.start + bk.len - 1) as usize];
            for q in 0..edge_count(t) {
                let to = self.b.edge_target(edge_of(&self.b, t, q));
                if self.td.bmap[to as usize] == NONE {
                    self.td.bmap[to as usize] = 0;
                    self.td.work.push(to);
                }
            }
        }
        let mut n: u32 = 0;
        for k in 0..nb {
            if self.td.bmap[k] != NONE {
                self.td.bmap[k] = n;
                n += 1;
            }
        }
    }

    const fn thread(self: &mut Self, e: u32, nb: usize) u32 {
        let mut x = e;
        for _ in 0..nb {
            let t = self.b.edge_target(x) as usize;
            let f = self.td.fwd[t];
            if f == NONE || f == x {
                break;
            }
            if self.b.blocks[t].param_len == 0 {
                x = f;
            } else {
                self.b.pool[x as usize] = self.b.edge_target(f);
            }
        }
        return x;
    }

    const fn renum(self: &Self, v0: Value) Value {
        let mut v = v0;
        for _ in 0..self.td.psub.len() {
            if v == VNONE || (v & VPARAM) == 0 || self.td.psub[(v & ~VPARAM) as usize] == VNONE {
                break;
            }
            v = self.td.psub[(v & ~VPARAM) as usize];
        }
        if v == VNONE {
            return v;
        }
        if (v & VPARAM) != 0 {
            return VPARAM | self.td.pmap[(v & ~VPARAM) as usize];
        }
        return v & VFLAG | self.td.imap[(v & ~VFLAG) as usize];
    }

    const fn renumber(self: &mut Self, t0: Inst) Inst {
        let mut t = t0;
        let f = op_info(t.op).form;
        if lv::operand_a(f) {
            t.a = self.renum(t.a);
        }
        if lv::operand_b(f) {
            t.b = self.renum(t.b);
        }
        if lv::operand_c(f) {
            t.c = self.renum(t.c);
        }
        if f == F_CALL || f == F_CALLIND {
            for k in 0..t.aux as u32 {
                let at = (t.c + k) as usize;
                self.b.pool[at] = self.renum(self.b.pool[at]);
            }
        } else if f == F_VOP || f == F_ASM {
            for k in 0..t.b {
                let at = (t.a + k) as usize;
                self.b.pool[at] = self.renum(self.b.pool[at]);
            }
        }
        for k in 0..edge_count(t) {
            let e = edge_of(&self.b, t, k);
            if self.td.done[e as usize] {
                continue;
            }
            self.td.done[e as usize] = true;
            self.b.pool[e as usize] = self.td.bmap[self.b.pool[e as usize] as usize];
            for x in 0..self.b.edge_nargs(e) {
                let at = (e + 2 + x) as usize;
                self.b.pool[at] = self.renum(self.b.pool[at]);
            }
        }
        return t;
    }
}

extend Lower {
    /// Lower destructor `sym` for `(rm, rt)`: derived destructor when `fb` is empty, else wrapper calling `fb` then dropping `fields`.
    pub(package) fn glue(
        self: &mut Self,
        c: &mut cbe::CEmit,
        rm: ModuleId,
        rt: TypeId,
        sym: str,
        fb: str,
        fields: []NodeId,
    ) bool {
        let s0 = self.pkg.find_symbol(sym);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, rm);
        if !c.spells(rm) {
            c.collect_demand = cd && Lower::p(c).native;
            c.mg.rec_on = ro;
        }
        let ok = self.glue_i(c, rm, rt, fb, fields);
        return self.synth_end(c, cd, ro, sym, ok);
    }

    fn synth_begin(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId) (bool, bool) {
        self.nbodies += 1;
        let cd = c.collect_demand;
        let ro = c.mg.rec_on;
        c.collect_demand = false;
        c.mg.rec_on = false;
        self.err = "";
        self.reset(m);
        self.bm = m;
        self.noret = false;
        self.file = self.file_of(c, m);
        return (cd, ro);
    }

    fn synth_end(self: &mut Self, c: &mut cbe::CEmit, cd: bool, ro: bool, sym: str, ok: bool) bool {
        let done = ok && self.finish();
        c.collect_demand = cd;
        c.mg.rec_on = ro;
        if !done {
            self.fails.push(LFail { sym: String::from_str(sym), why: self.err });
            return false;
        }
        self.tidy();
        let s = self.pkg.symbol(sym, SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pend.push(s);
        return true;
    }

    /// Lower test wrapper `__sc_test_w_<tm>_<func>(genv)`; `wants` bit 0 initializes fixture `fx_init`, bit 1 passes global env.
    pub(package) fn test_wrapper(
        self: &mut Self,
        c: &mut cbe::CEmit,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) bool {
        let mut name = String::new();
        name.format_into("__sc_test_w_{}_{}", tm, func);
        let s0 = self.pkg.find_symbol(&name);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, tm);
        let ok = self.test_wrapper_i(c, tm, func, wants, fx_init, fx_free);
        return self.synth_end(c, cd, ro, &name, ok);
    }

    fn test_wrapper_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) bool {
        let pt: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(pt, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let genv = self.b.param(b0, 0);
        let mut fx = VNONE;
        let mut fxt = TYPE_NONE;
        if (wants & 1) != 0 {
            fxt = c.fn_ret_ty(tm, fx_init);
            if fxt == TYPE_NONE {
                return self.fail("test-fx");
            }
            fx = self.call_init(c, tm, fx_init, fxt);
            if fx == VNONE {
                return false;
            }
        }
        let mut args = Vector::<Value>::new();
        if (wants & 1) != 0 {
            args.push(fx);
        }
        if (wants & 2) != 0 {
            args.push(genv);
        }
        if !self.call_fn(c, tm, func, args[0..args.len()]) {
            return false;
        }
        if (wants & 1) != 0 {
            if fx_free != NODE_NONE {
                let one: []Value = [fx];
                if !self.call_fn(c, tm, fx_free, one) {
                    return false;
                }
            }
            if c.is_destructible(tm, fxt) && !self.drop_at(c, tm, fxt, fx, 0) {
                return false;
            }
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    fn call_init(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, f: NodeId, ty: TypeId) Value {
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, ty, &mut ti) {
            return VNONE;
        }
        let mut s = String::new();
        if !c.mg.fn_sym(m, f, c.mg.method_target(m, f), &mut s) {
            return self.fail_v("test-sym");
        }
        let k = self.sym(&s, SK_FUNC);
        let none: []u32 = [];
        let nv: []Value = [];
        if ti.cls == VC_ZST {
            let sg = self.b.signature(none, 0, false, T_NONE);
            let at = self.b.pool_list(nv);
            let _ = self.inst(O_CALL, T_NONE, 0, k, sg, at);
            return self.sentinel(c, m, ty);
        }
        let slot = self.new_slot(ti);
        if ti.cls == VC_SCALAR {
            let sg = self.b.signature(none, 0, false, ret_code(c, m, ty, ti.mty));
            let at = self.b.pool_list(nv);
            let r = self.inst(O_CALL, ti.mty, 0, k, sg, at);
            self.store(r, slot, 0, false);
            return slot;
        }
        let lt = self.layout_of(c, m, ty, ti);
        let sg = self.b.signature(none, 0, false, AGG | lt);
        let one: [Value; 1] = [slot];
        let at = self.b.pool_list(one[0..1]);
        let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
        return slot;
    }

    /// Lower extern wrapper `wn` for `callee` (`blocking` offloads via `__sc_blocking_run` + `<wn>_run`); refuses array parameters.
    pub(package) fn blk_wrapper(self: &mut Self, c: &mut cbe::CEmit, d: DefId, wn: str, callee: str, blocking: bool) bool {
        let s0 = self.pkg.find_symbol(wn);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let m = d.module;
        let a = Lower::ast(c, m);
        let f = a.ext(d.node).function;
        let mut pts = Vector::<TypeId>::new();
        let mut tis = Vector::<TyI>::new();
        let mut offs = Vector::<u32>::new();
        let mut at: u32 = 0;
        let mut al: u32 = 1;
        let mut ok = true;
        for k in 0..f.params.len {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            let mut ti = TyI { cls: 0 };
            if Lower::is_array(c, m, pt) || Lower::is_sysv_valist(c, m, pt) {
                let pb = self.pkg.ptr_bytes;
                ti = TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb };
            } else {
                ok = self.ty(c, m, pt, &mut ti);
            }
            if !ok {
                break;
            }
            at = round_up(at, ti.align);
            offs.push(at);
            at += ti.size;
            al = ast::pick(ti.align > al, ti.align, al);
            pts.push(pt);
            tis.push(ti);
        }
        let mut rt = TYPE_NONE;
        let mut ri = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        if ok && f.returns.len == 1 {
            rt = a.type_of(a.list(f.returns)[0]);
            ok = self.ty(c, m, rt, &mut ri);
        }
        if !ok {
            self.fails.push(LFail { sym: String::from_str(wn), why: "blocking-wrapper" });
            return false;
        }
        at = round_up(at, ri.align);
        let roff = at;
        at += ri.size;
        let env = TyI { cls: VC_MEM, mty: T_NONE, size: round_up(at, al), align: al };
        let mut run = String::from_str(wn);
        run.push_str("_run");
        let (cd, ro) = self.synth_begin(c, m);
        let ok1 = self.blk_outer(c, m, &pts, &tis, &offs, rt, ri, roff, env, &run, callee, blocking);
        if !self.synth_end(c, cd, ro, wn, ok1) {
            return false;
        }
        self.own_last(m);
        if !blocking {
            return true;
        }
        let (cd2, ro2) = self.synth_begin(c, m);
        let ok2 = self.blk_run(c, m, &pts, &tis, &offs, rt, ri, roff, callee);
        if !self.synth_end(c, cd2, ro2, &run, ok2) {
            return false;
        }
        self.own_last(m);
        return true;
    }

    fn own_last(self: &mut Self, m: ModuleId) {
        let s = self.pend.pop().unwrap();
        self.pkg.syms.index_mut(s as usize).unit = m;
    }

    fn blk_sig(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        rt: TypeId,
        ri: TyI,
        etys: &mut Vector<u8>,
    ) {
        let mut ptys = Vector::<u32>::new();
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_SCALAR {
                ptys.push(sig_code(ti.mty, Lower::signed(c, m, pts[k])));
                etys.push(ti.mty);
            } else if ti.cls == VC_MEM {
                ptys.push(self.param_sig(c, m, pts[k], ti));
                etys.push(T_PTR);
            }
        }
        let mut ret = T_NONE as u32;
        if ri.cls == VC_SCALAR {
            ret = ret_code(c, m, rt, ri.mty);
        } else if ri.cls == VC_MEM {
            ret = AGG | self.layout_of(c, m, rt, ri);
            etys.push(T_PTR);
        }
        self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, false, ret);
    }

    fn blk_outer(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        offs: &Vector<u32>,
        rt: TypeId,
        ri: TyI,
        roff: u32,
        env: TyI,
        run: str,
        callee: str,
        blocking: bool,
    ) bool {
        let mut etys = Vector::<u8>::new();
        self.blk_sig(c, m, pts, tis, rt, ri, &mut etys);
        let sig = self.b.sig;
        let b0 = self.b.add_block(etys[0..etys.len()]);
        self.b.begin(b0);
        let mut ps = Vector::<Value>::new();
        for k in 0..etys.len() {
            ps.push(self.b.param(b0, k as u32));
        }
        let rmem = if ri.cls == VC_MEM {
            ps[ps.len() - 1]
        } else {
            VNONE
        };
        if !blocking {
            let k = self.sym(callee, SK_FUNC);
            let at = self.b.pool_list(ps[0..ps.len()]);
            let r = self.inst(O_CALL, ast::pick(ri.cls == VC_SCALAR, ri.mty, T_NONE), ps.len() as u16, k, sig, at);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(ri.cls == VC_SCALAR, r, VNONE), VNONE, VNONE);
            return true;
        }
        let e = self.new_slot(env);
        let mut q: usize = 0;
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_ZST {
                continue;
            }
            let fa = self.ptradd(e, VNONE, 0, offs[k]);
            if ti.cls == VC_SCALAR {
                self.store(ps[q], fa, 0, false);
            } else {
                self.memcpy(fa, ps[q], ti.size);
            }
            q += 1;
        }
        let kr = self.symaddr(run, SK_FUNC);
        let two: []u32 = [T_PTR as u32, T_PTR as u32];
        let rsig = self.b.signature(two, 2, false, T_NONE);
        let args: []Value = [kr, e];
        let at = self.b.pool_list(args);
        let kb = self.sym("__sc_blocking_run", SK_FUNC);
        let _ = self.inst(O_CALL, T_NONE, 2, kb, rsig, at);
        let ra = self.ptradd(e, VNONE, 0, roff);
        let mut r = VNONE;
        if ri.cls == VC_SCALAR {
            r = self.load(ri.mty, ra, 0, false);
        } else if ri.cls == VC_MEM {
            self.memcpy(rmem, ra, ri.size);
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn blk_run(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        offs: &Vector<u32>,
        rt: TypeId,
        ri: TyI,
        roff: u32,
        callee: str,
    ) bool {
        let one: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(one, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let e = self.b.param(b0, 0);
        let mut etys = Vector::<u8>::new();
        let saved = self.b.sig;
        self.blk_sig(c, m, pts, tis, rt, ri, &mut etys);
        let csig = self.b.sig;
        self.b.sig = saved;
        let mut args = Vector::<Value>::new();
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_ZST {
                continue;
            }
            let fa = self.ptradd(e, VNONE, 0, offs[k]);
            if ti.cls == VC_SCALAR {
                args.push(self.load(ti.mty, fa, 0, false));
            } else {
                args.push(fa);
            }
        }
        let ra = self.ptradd(e, VNONE, 0, roff);
        if ri.cls == VC_MEM {
            args.push(ra);
        }
        let k = self.sym(callee, SK_FUNC);
        let at = self.b.pool_list(args[0..args.len()]);
        let r = self.inst(O_CALL, ast::pick(ri.cls == VC_SCALAR, ri.mty, T_NONE), args.len() as u16, k, csig, at);
        if ri.cls == VC_SCALAR {
            self.store(r, ra, 0, false);
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    const fn defined(self: &Self, sym: str) bool {
        let s = self.pkg.find_symbol(sym);
        return s != NONE && self.pkg.syms[s as usize].def != NONE;
    }

    /// Extended dyn thunk lowering supporting by-value `self: Self` consumption and `Self` return erasure.
    pub(package) fn dyn_thunk_ex(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ps: &Vector<TypeId>,
        raw_rs: &Vector<TypeId>,
        erased_rs: &Vector<TypeId>,
        sym: str,
        callee: str,
        env: bool,
        by_val: bool,
        need_conv: bool,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        am: ModuleId,
        at: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, m);
        let ok = self.thunk_i(
            c,
            m,
            ps,
            raw_rs,
            erased_rs,
            callee,
            env,
            by_val,
            need_conv,
            self_iface,
            srm,
            srt,
            am,
            at,
            vpm,
            vdt,
        );
        if !self.synth_end(c, cd, ro, sym, ok) {
            return false;
        }
        self.own_last(unit);
        return true;
    }

    fn dyn_dealloc_ptr(self: &mut Self, c: &mut cbe::CEmit, p: Value, ti: TyI, am: ModuleId, at: TypeId) bool {
        if ti.size == 0 {
            return true;
        }
        let pi = self.ptr_int();
        let sz = self.iconst(pi, ti.size);
        let al = self.iconst(pi, ast::pick(ti.align == 0, 1u32, ti.align));
        let dt: []u32 = [T_PTR as u32, T_PTR as u32, pi as u32, pi as u32];
        if at == TYPE_NONE {
            let g = self.sentinel1(c);
            let args: []Value = [g, p, sz, al];
            let _ = self.call_sym("Global__dealloc", args, dt, T_NONE);
            return true;
        }
        let mut ds = String::new();
        let mut dd = String::new();
        let mut ai = TyI { cls: 0 };
        if !c.mg.method_by_name(am, at, "default", &mut ds) || !c.mg.method_by_name(am, at, "dealloc", &mut dd) || !self.ty(
            c,
            am,
            at,
            &mut ai,
        ) {
            return self.fail("dyn-free-allocator");
        }
        let none: []Value = [];
        let nt: []u32 = [];
        let mut a = VNONE;
        if ai.cls == VC_ZST {
            let _ = self.call_sym(&ds, none, nt, T_NONE);
            a = self.sentinel(c, am, at);
        } else if ai.cls == VC_SCALAR {
            let v = self.call_sym(&ds, none, nt, sig_code(ai.mty, Lower::signed(c, am, at)));
            a = self.new_slot(ai);
            self.store(v, a, 0, false);
        } else {
            a = self.new_slot(ai);
            let sr: []Value = [a];
            let _ = self.call_sym(&ds, sr, nt, AGG | self.layout_of(c, am, at, ai));
        }
        let args: []Value = [a, p, sz, al];
        let _ = self.call_sym(&dd, args, dt, T_NONE);
        return true;
    }

    fn lir_dyn_ret_conv(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        raw_t: TypeId,
        erased_t: TypeId,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
        src_addr: Value,
        dst_addr: Value,
        depth: u32,
    ) bool {
        if depth > 12 {
            return self.fail("dyn-ret-depth");
        }
        if !c.dyn_ty_mentions_self(dm, raw_t, self_iface) {
            let mut eti = TyI { cls: 0 };
            if !self.ty(c, dm, erased_t, &mut eti) {
                return false;
            }
            if eti.cls != VC_ZST && src_addr != VNONE {
                self.memcpy(dst_addr, src_addr, eti.size);
            }
            return true;
        }
        let pb = self.pkg.ptr_bytes;
        let da = Lower::ast(c, dm);
        let ry = *da.type_at(raw_t);
        if c.dyn_ty_is_self(dm, raw_t, self_iface) {
            let mut pair = String::new();
            if !c.dyn_pair(vpm, vdt, srm, srt, true, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-ret-self");
            }
            let mut sti = TyI { cls: 0 };
            if !self.ty(c, srm, srt, &mut sti) {
                return false;
            }
            let p = if sti.cls == VC_ZST {
                self.sentinel(c, srm, srt)
            } else {
                let pa = self.sentinel1(c);
                let pi = self.ptr_int();
                let sz = self.iconst(pi, sti.size);
                let al = self.iconst(pi, ast::pick(sti.align == 0, 1u32, sti.align));
                let aargs: []Value = [pa, sz, al];
                let atys: []u32 = [T_PTR as u32, pi as u32, pi as u32];
                let hp = self.call_sym("Global__alloc", aargs, atys, T_PTR);
                self.memcpy(hp, src_addr, sti.size);
                hp
            };
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(p, dst_addr, 0, false);
            self.store(vt, dst_addr, pb, false);
            return true;
        }
        if ry.kind == TypeKind::TYPE_REFERENCE && c.dyn_ty_is_self(dm, ry.as_data.elem, self_iface) {
            let mut pair = String::new();
            if !c.dyn_pair(vpm, vdt, srm, srt, false, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-ret-ref");
            }
            let p = self.load(T_PTR, src_addr, 0, false);
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(p, dst_addr, 0, false);
            self.store(vt, dst_addr, pb, false);
            return true;
        }
        if ry.kind == TypeKind::TYPE_INSTANCE {
            let rit = *da.instance(ry.as_data.inst);
            if c.is_prelude(rit.module, rit.decl, "Box") && rit.n >= 1 && c.dyn_ty_is_self(dm, rit.args[0], self_iface) {
                let mut alm = dm;
                let mut alt = TYPE_NONE;
                if rit.n >= 2 {
                    if c.mg.resolve(dm, rit.args[1], &mut alm, &mut alt) && c.mg.is_global(alm, alt) {
                        alt = TYPE_NONE;
                    }
                }
                let mut pair = String::new();
                if !c.dyn_pair(vpm, vdt, srm, srt, true, alm, alt, &mut pair) {
                    return self.fail("dyn-ret-box");
                }
                let mut f = FIELD_NONE;
                if !self.named_field(c, dm, raw_t, "ptr", &mut f) {
                    return self.fail("dyn-ret-box-ptr");
                }
                let p = self.load(T_PTR, src_addr, f.off, false);
                pair.push_str("__vtbl");
                let vt = self.symaddr(&pair, SK_DATA);
                self.store(p, dst_addr, 0, false);
                self.store(vt, dst_addr, pb, false);
                return true;
            }
            let ey = *da.type_at(erased_t);
            let eit = *da.instance(ey.as_data.inst);
            if c.is_prelude(rit.module, rit.decl, "Option") && rit.n == 1 || c.is_prelude(
                rit.module,
                rit.decl,
                "Result",
            ) && rit.n == 2 {
                let mut rel = EnumL { ok: false };
                let mut eel = EnumL { ok: false };
                if !self.enum_of(c, dm, raw_t, &mut rel) || !self.enum_of(c, dm, erased_t, &mut eel) {
                    return self.fail("dyn-ret-enum");
                }
                let ea = Lower::ast(c, rit.module);
                let ms = ea.ext(rit.decl).aggregate.members;
                let v0 = ea.list(ms)[0];
                let v1 = ea.list(ms)[1];
                let b_v0 = self.block();
                let b_v1 = self.block();
                let b_join = self.block();
                let mut cond = VNONE;
                let mut swap = false;
                if rel.niche.kind != lay::NK_NONE {
                    cond = self.niche_some(rel.niche, src_addr);
                    swap = rel.some == v1;
                } else {
                    let tag = self.load(rel.tag, src_addr, 0, false);
                    cond = self.icmp(C_EQ, tag, self.iconst(rel.tag, 0));
                }
                let e0 = self.edge(ast::pick(swap, b_v1, b_v0), NONE, NONE);
                let e1 = self.edge(ast::pick(swap, b_v0, b_v1), NONE, NONE);
                let _ = self.inst(O_BR, T_NONE, 0, cond, e0, e1);
                for bi in 0..2 {
                    let vid = ast::pick(bi == 0, v0, v1);
                    self.b.begin(ast::pick(bi == 0, b_v0, b_v1));
                    self.memset0(dst_addr, eel.size);
                    let has_pl = ea.at_const(vid).as_data.variant.payload.len != 0;
                    if eel.niche.kind != lay::NK_NONE {
                        if vid != eel.some {
                            let w = self.iconst(niche_int(eel.niche), eel.niche.none);
                            self.store(w, dst_addr, eel.niche.off, false);
                        } else if has_pl {
                            let sp = if src_addr == VNONE || rel.payload_off == 0 {
                                src_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, src_addr, VNONE, rel.payload_off)
                            };
                            let dp = if eel.payload_off == 0 {
                                dst_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, dst_addr, VNONE, eel.payload_off)
                            };
                            if !self.lir_dyn_ret_conv(
                                c,
                                dm,
                                rit.args[bi],
                                eit.args[bi],
                                self_iface,
                                srm,
                                srt,
                                vpm,
                                vdt,
                                sp,
                                dp,
                                depth + 1,
                            ) {
                                return false;
                            }
                        }
                    } else {
                        self.store(self.iconst(eel.tag, bi as u64), dst_addr, 0, false);
                        if has_pl {
                            let sp = if src_addr == VNONE || rel.payload_off == 0 {
                                src_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, src_addr, VNONE, rel.payload_off)
                            };
                            let dp = if eel.payload_off == 0 {
                                dst_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, dst_addr, VNONE, eel.payload_off)
                            };
                            if !self.lir_dyn_ret_conv(
                                c,
                                dm,
                                rit.args[bi],
                                eit.args[bi],
                                self_iface,
                                srm,
                                srt,
                                vpm,
                                vdt,
                                sp,
                                dp,
                                depth + 1,
                            ) {
                                return false;
                            }
                        }
                    }
                    let ej = self.edge(b_join, NONE, NONE);
                    let _ = self.inst(O_JMP, T_NONE, 0, ej, VNONE, VNONE);
                }
                self.b.begin(b_join);
                return true;
            }
            if c.dyn_is_tuple(rit.module, rit.decl) == rit.n && rit.n >= 2 {
                let mut eti = TyI { cls: 0 };
                if !self.ty(c, dm, erased_t, &mut eti) {
                    return false;
                }
                self.memset0(dst_addr, eti.size);
                let mut rfl = self.take_fields();
                let mut efl = self.take_fields();
                let okf = self.fields_of(c, dm, raw_t, &mut rfl) && self.fields_of(c, dm, erased_t, &mut efl);
                if !okf {
                    self.give_fields(efl);
                    self.give_fields(rfl);
                    return self.fail("dyn-ret-tuple");
                }
                let mut ok = true;
                for k in 0..rit.n as usize {
                    let mut fi = TyI { cls: 0 };
                    if !self.ty(c, dm, eit.args[k], &mut fi) {
                        ok = false;
                        break;
                    }
                    if fi.cls == VC_ZST {
                        continue;
                    }
                    let roff = if k < rfl.len() {
                        rfl[k].off
                    } else {
                        0u32
                    };
                    let eoff = if k < efl.len() {
                        efl[k].off
                    } else {
                        0u32
                    };
                    let sp = if src_addr == VNONE || roff == 0 {
                        src_addr
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, src_addr, VNONE, roff)
                    };
                    let dp = if eoff == 0 {
                        dst_addr
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, dst_addr, VNONE, eoff)
                    };
                    if !self.lir_dyn_ret_conv(
                        c,
                        dm,
                        rit.args[k],
                        eit.args[k],
                        self_iface,
                        srm,
                        srt,
                        vpm,
                        vdt,
                        sp,
                        dp,
                        depth + 1,
                    ) {
                        ok = false;
                        break;
                    }
                }
                self.give_fields(efl);
                self.give_fields(rfl);
                return ok;
            }
        }
        return self.fail("dyn-ret-unsupported");
    }

    fn thunk_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ps: &Vector<TypeId>,
        raw_rs: &Vector<TypeId>,
        erased_rs: &Vector<TypeId>,
        callee: str,
        env: bool,
        by_val: bool,
        need_conv: bool,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        am: ModuleId,
        at: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
    ) bool {
        let mut ptys = Vector::<u32>::new();
        let mut etys = Vector::<u8>::new();
        ptys.push(T_PTR);
        etys.push(T_PTR);
        for k in 0..ps.len() {
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, m, ps[k], &mut ti) {
                return false;
            }
            if ti.cls == VC_SCALAR {
                ptys.push(sig_code(ti.mty, Lower::signed(c, m, ps[k])));
                etys.push(ti.mty);
            } else if ti.cls == VC_MEM {
                ptys.push(self.param_sig(c, m, ps[k], ti));
                etys.push(T_PTR);
            }
        }
        let mut ret = T_NONE as u32;
        let mut rty = T_NONE;
        let mut er_offs = Vector::<u32>::new();
        let mut er_size: u32 = 0;
        let mut er_ti = TyI { cls: 0 };
        if erased_rs.len() == 1 {
            if !self.ty(c, m, erased_rs[0], &mut er_ti) {
                return false;
            }
            if er_ti.cls == VC_SCALAR {
                ret = ret_code(c, m, erased_rs[0], er_ti.mty);
                rty = er_ti.mty;
            } else if er_ti.cls == VC_MEM {
                ret = AGG | self.layout_of(c, m, erased_rs[0], er_ti);
                er_size = er_ti.size;
            }
        } else if erased_rs.len() > 1 {
            let saved = replace(&mut self.ret_off, Vector::<u32>::new());
            let lt = self.pack(c, m, erased_rs);
            er_offs = replace(&mut self.ret_off, saved);
            if lt == NONE && self.err.len() != 0 {
                return false;
            }
            if lt != NONE {
                ret = AGG | lt;
                er_size = self.b.pool[lt as usize];
            }
        }
        let n_non_sret = etys.len() as u32;
        if (ret & AGG) != 0 {
            etys.push(T_PTR);
        }
        let n = ptys.len() as u32;
        self.b.sig = self.b.signature(ptys[0..ptys.len()], n, false, ret);
        let b0 = self.b.add_block(etys[0..etys.len()]);
        self.b.begin(b0);
        if !by_val && !need_conv {
            let skip = ast::pick(env, 0u32, 1u32);
            let csig = if env {
                self.b.sig
            } else {
                self.b.signature(ptys[1..ptys.len()], n - 1, false, ret)
            };
            let mut args = Vector::<Value>::new();
            for k in skip..etys.len() as u32 {
                args.push(self.b.param(b0, k));
            }
            let kf = self.sym(callee, SK_FUNC);
            let at_p = self.b.pool_list(args[0..args.len()]);
            let r = self.inst(O_CALL, rty, args.len() as u16, kf, csig, at_p);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
            return true;
        }
        let mut cptys = Vector::<u32>::new();
        let mut cargs = Vector::<Value>::new();
        if env {
            let self_p = self.b.param(b0, 0);
            if !by_val {
                cptys.push(T_PTR);
                cargs.push(self_p);
            } else {
                let mut sti = TyI { cls: 0 };
                if !self.ty(c, srm, srt, &mut sti) {
                    return false;
                }
                if sti.cls == VC_ZST {
                    // ZST receiver: no value argument, no heap deallocation.
                } else if sti.cls == VC_SCALAR {
                    let sv = self.load(sti.mty, self_p, 0, false);
                    if !self.dyn_dealloc_ptr(c, self_p, sti, am, at) {
                        return false;
                    }
                    cptys.push(sig_code(sti.mty, Lower::signed(c, srm, srt)));
                    cargs.push(sv);
                } else {
                    let sslot = self.new_slot(sti);
                    self.memcpy(sslot, self_p, sti.size);
                    if !self.dyn_dealloc_ptr(c, self_p, sti, am, at) {
                        return false;
                    }
                    cptys.push(self.param_sig(c, srm, srt, sti));
                    cargs.push(sslot);
                }
            }
        }
        for k in 1..n_non_sret {
            cptys.push(ptys[k as usize]);
            cargs.push(self.b.param(b0, k));
        }
        if !need_conv {
            let cn = cptys.len() as u32;
            let csig = self.b.signature(cptys[0..cptys.len()], cn, false, ret);
            if (ret & AGG) != 0 {
                cargs.push(self.b.param(b0, n_non_sret));
            }
            let kf = self.sym(callee, SK_FUNC);
            let at_p = self.b.pool_list(cargs[0..cargs.len()]);
            let r = self.inst(O_CALL, rty, cargs.len() as u16, kf, csig, at_p);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
            return true;
        }
        // Push `Self := (srm, srt)` while lowering concrete return and conversion.
        c.mg.push_sub(self_iface.module, self_iface.node, srm, srt);
        let mut cret = T_NONE as u32;
        let mut crty = T_NONE;
        let mut raw_slot = VNONE;
        let mut raw_ti = TyI { cls: 0 };
        let mut raw_offs = Vector::<u32>::new();
        let mut ok = true;
        if raw_rs.len() == 1 {
            if !self.ty(c, m, raw_rs[0], &mut raw_ti) {
                ok = false;
            } else if raw_ti.cls == VC_SCALAR {
                cret = ret_code(c, m, raw_rs[0], raw_ti.mty);
                crty = raw_ti.mty;
            } else if raw_ti.cls == VC_MEM {
                cret = AGG | self.layout_of(c, m, raw_rs[0], raw_ti);
                raw_slot = self.new_slot(raw_ti);
                cargs.push(raw_slot);
            }
        } else if raw_rs.len() > 1 {
            let saved = replace(&mut self.ret_off, Vector::<u32>::new());
            let rlt = self.pack(c, m, raw_rs);
            raw_offs = replace(&mut self.ret_off, saved);
            if rlt == NONE && self.err.len() != 0 {
                ok = false;
            } else if rlt != NONE {
                cret = AGG | rlt;
                let rsz = self.b.pool[rlt as usize];
                let ral = 1u32 << self.b.pool[rlt as usize + 1];
                raw_slot = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: rsz, align: ral });
                cargs.push(raw_slot);
            }
        }
        if !ok {
            c.mg.pop_subs(1);
            return false;
        }
        let cn = cptys.len() as u32;
        let csig = self.b.signature(cptys[0..cptys.len()], cn, false, cret);
        let kf = self.sym(callee, SK_FUNC);
        let at_p = self.b.pool_list(cargs[0..cargs.len()]);
        let cr = self.inst(O_CALL, crty, cargs.len() as u16, kf, csig, at_p);
        if crty != T_NONE {
            raw_slot = self.new_slot(raw_ti);
            self.store(cr, raw_slot, 0, false);
        }
        let out_addr = if (ret & AGG) != 0 {
            self.b.param(b0, n_non_sret)
        } else if rty != T_NONE {
            self.new_slot(er_ti)
        } else {
            VNONE
        };
        if erased_rs.len() == 1 {
            if out_addr != VNONE {
                ok = self.lir_dyn_ret_conv(
                    c,
                    m,
                    raw_rs[0],
                    erased_rs[0],
                    self_iface,
                    srm,
                    srt,
                    vpm,
                    vdt,
                    raw_slot,
                    out_addr,
                    0,
                );
            }
        } else if erased_rs.len() > 1 && out_addr != VNONE {
            self.memset0(out_addr, er_size);
            for k in 0..erased_rs.len() {
                let mut efi = TyI { cls: 0 };
                if !self.ty(c, m, erased_rs[k], &mut efi) {
                    ok = false;
                    break;
                }
                if efi.cls == VC_ZST {
                    continue;
                }
                let mut rfi = TyI { cls: 0 };
                if !self.ty(c, m, raw_rs[k], &mut rfi) {
                    ok = false;
                    break;
                }
                let sp = if raw_slot == VNONE || rfi.cls == VC_ZST {
                    VNONE
                } else if raw_offs[k] == 0 {
                    raw_slot
                } else {
                    self.inst(O_PTRADD, T_PTR, 0, raw_slot, VNONE, raw_offs[k])
                };
                let dp = if er_offs[k] == 0 {
                    out_addr
                } else {
                    self.inst(O_PTRADD, T_PTR, 0, out_addr, VNONE, er_offs[k])
                };
                if !self.lir_dyn_ret_conv(c, m, raw_rs[k], erased_rs[k], self_iface, srm, srt, vpm, vdt, sp, dp, 0) {
                    ok = false;
                    break;
                }
            }
        }
        c.mg.pop_subs(1);
        if !ok {
            return false;
        }
        let rv = if rty != T_NONE {
            self.load(rty, out_addr, 0, false)
        } else {
            VNONE
        };
        let _ = self.inst(O_RET, T_NONE, 0, rv, VNONE, VNONE);
        return true;
    }

    /// Lower owned dyn `__free` slot `sym(self)`: drops `(sm, st)` and deallocates via `Global` or default-constructed `(am, at)`.
    pub(package) fn dyn_free(
        self: &mut Self,
        c: &mut cbe::CEmit,
        sm: ModuleId,
        st: TypeId,
        am: ModuleId,
        at: TypeId,
        sym: str,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, sm);
        let ok = self.dyn_free_i(c, sm, st, am, at);
        if !self.synth_end(c, cd, ro, sym, ok) {
            return false;
        }
        self.own_last(unit);
        return true;
    }

    fn dyn_free_i(self: &mut Self, c: &mut cbe::CEmit, sm: ModuleId, st: TypeId, am: ModuleId, at: TypeId) bool {
        let one: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(one, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let p = self.b.param(b0, 0);
        let mut rm = sm;
        let mut rt = TYPE_NONE;
        let _ = Lower::resolved(c, sm, st, &mut rm, &mut rt);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, sm, st, &mut ti) || c.is_destructible(rm, rt) && !self.drop_at(c, rm, rt, p, 0) {
            return false;
        }
        if !self.dyn_dealloc_ptr(c, p, ti, am, at) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    /// Emit dyn vtable data `sym`: optional `__free` slot, optional type-id string when `named`, then function/subtable `slots`.
    pub(package) fn dyn_table(
        self: &mut Self,
        sym: str,
        stem: u64,
        free: str,
        named: bool,
        tid: str,
        slots: &Vector<String>,
        data: &Vector<bool>,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let pb = self.pkg.ptr_bytes;
        let mut rs = Vector::<Reloc>::with_capacity(slots.len() + 2);
        let mut at: u32 = 0;
        if free.len() != 0 {
            rs.push(Reloc { offset: 0, sym: self.pkg.symbol(free, SK_FUNC), addend: 0 });
        }
        at += pb;
        if named {
            let mut bytes = String::from_str(tid);
            rs.push(Reloc { offset: at, sym: self.rodata(&mut bytes), addend: 0 });
            at += pb;
        }
        for k in 0..slots.len() {
            if slots.at(k).len() != 0 {
                let kd = ast::pick(data[k], SK_DATA, SK_FUNC);
                rs.push(Reloc { offset: at, sym: self.pkg.symbol(slots.at(k).as_str(), kd), addend: 0 });
            }
            at += pb;
        }
        let s = self.pkg.symbol(sym, SK_DATA);
        let none: []u8 = [];
        if !self.pkg.add_data(s, at, log2(pb) as u8, true, none, rs[0..rs.len()]) {
            return false;
        }
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).synth = true;
        if named {
            self.pkg.dyn_tabs.push((s, stem));
        }
        return true;
    }

    pub(module) fn dyn_use(self: &mut Self, k: u64) {
        if !self.pkg.dyn_used.contains(&k) {
            self.pkg.dyn_used.insert(k);
        }
        self.pend_dyn.push(k);
    }

    fn call_fn(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, f: NodeId, args: []Value) bool {
        let mut s = String::new();
        if !c.mg.fn_sym(m, f, c.mg.method_target(m, f), &mut s) {
            return self.fail("test-sym");
        }
        let k = self.sym(&s, SK_FUNC);
        let mut pt = Vector::<u32>::new();
        for _ in 0..args.len() {
            pt.push(T_PTR);
        }
        let sg = self.b.signature(pt[0..pt.len()], args.len() as u32, false, T_NONE);
        let at = self.b.pool_list(args);
        let _ = self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at);
        return true;
    }

    /// Lower global test environment hooks `__sc_test_genv_init` and `__sc_test_genv_free`.
    pub(package) fn test_genv(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, ginit: NodeId, gfree: NodeId) bool {
        let gt = c.fn_ret_ty(gm, ginit);
        if gt == TYPE_NONE {
            return false;
        }
        let (cd, ro) = self.synth_begin(c, gm);
        let ok = self.genv_init_i(c, gm, ginit, gt);
        if !self.synth_end(c, cd, ro, "__sc_test_genv_init", ok) {
            return false;
        }
        let (cd2, ro2) = self.synth_begin(c, gm);
        let ok2 = self.genv_free_i(c, gm, gfree, gt);
        return self.synth_end(c, cd2, ro2, "__sc_test_genv_free", ok2);
    }

    fn genv_init_i(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, ginit: NodeId, gt: TypeId) bool {
        let none: []u32 = [];
        self.b.sig = self.b.signature(none, 0, false, T_PTR);
        let pb: []u8 = [];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, gm, gt, &mut ti) {
            return false;
        }
        let mut r = VNONE;
        if ti.cls == VC_ZST {
            r = self.call_init(c, gm, ginit, gt);
        } else {
            let s = self.pkg.symbol("__sc_test_genv", SK_DATA);
            if self.pkg.syms[s as usize].def == NONE {
                let nb: []u8 = [];
                let nr: []Reloc = [];
                let _ = self.pkg.add_data(s, ti.size, log2(ti.align) as u8, false, nb, nr);
                self.pend.push(s);
            }
            let v = self.call_init(c, gm, ginit, gt);
            if v == VNONE {
                return false;
            }
            r = self.symaddr("__sc_test_genv", SK_DATA);
            self.memcpy(r, v, ti.size);
        }
        if r == VNONE {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn genv_free_i(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, gfree: NodeId, gt: TypeId) bool {
        let pt: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(pt, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let p = self.b.param(b0, 0);
        if gfree != NODE_NONE {
            let one: []Value = [p];
            if !self.call_fn(c, gm, gfree, one) {
                return false;
            }
        }
        if c.is_destructible(gm, gt) && !self.drop_at(c, gm, gt, p, 0) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    /// Lower C entry `main(argc, argv)` forwarding to `__sc_user_main`, registering active profiling/instrumentation hooks, and tearing down linked parallel runtimes.
    pub(package) fn main_wrapper(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, argv: bool, shut: u32) bool {
        let (cd, ro) = self.synth_begin(c, m);
        let ok = self.main_i(c, argv, shut);
        return self.synth_end(c, cd, ro, "main", ok);
    }

    /// Pack `-fblock-counts` counters into `__sc_bcr.main`, rewrite body `O_SYMADDR`s to buffer offsets, and emit sorted registry accessors in `unit`.
    pub(package) fn count_registry(self: &mut Self, unit: u32, file: str) {
        let mut ctrs = Vector::<(String, u32)>::new();
        for s in 0..self.pkg.syms.len() {
            let y = self.pkg.syms[s];
            let nm = self.pkg.spell(y.name);
            if y.kind == SK_DATA && y.def != NONE && nm.starts_with(COUNTER_PREFIX) {
                ctrs.push((String::from_str(nm.slice(COUNTER_PREFIX.len(), nm.len())), s as u32));
            }
        }
        ctrs.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
        let pb = self.pkg.ptr_bytes;
        let mut names = Vector::<u8>::new();
        let mut init = Vector::<u8>::new();
        let mut relocs = Vector::<Reloc>::new();
        init.resize_default(ctrs.len() * 4 * pb as usize);
        let ns = self.pkg.symbol("__sc_bcr.names", SK_DATA);
        let mut sym_off = Vector::<u32>::new();
        sym_off.assign_fill(self.pkg.syms.len(), NONE);
        let mut total_words: u64 = 0;
        for k in 0..ctrs.len() {
            let e = k as u32 * 4 * pb;
            let n = ctrs[k].0.as_str();
            let cs = ctrs[k].1;
            let words = self.pkg.data[self.pkg.syms[cs as usize].def as usize].size as u64 / 8;
            sym_off.set(cs as usize, (total_words * 8) as u32);
            relocs.push(Reloc { offset: e, sym: ns, addend: names.len() as i64 });
            for j in 0..pb {
                init.set((e + pb + j) as usize, (n.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 2 * pb + j) as usize, (total_words >> (8 * j) as u64) as u8);
                init.set((e + 3 * pb + j) as usize, (words >> (8 * j) as u64) as u8);
            }
            total_words += words;
            for j in 0..n.len() {
                names.push(n.byte_at(j));
            }
        }
        let main_sym = self.pkg.symbol("__sc_bcr.main", SK_DATA);
        let empty_b: []u8 = [];
        let nr: []Reloc = [];
        let _ = self.pkg.add_data(main_sym, ((total_words * 8) as u32).max(8), 3, false, empty_b, nr);
        let delta_sym = self.pkg.symbol("__sc_bc_delta", SK_TLS);
        let z8: [u8; 8] = [0; 8];
        let _ = self.pkg.add_data(delta_sym, pb, log2(pb) as u8, false, z8[0..pb as usize], nr);
        let mut q_off = Vector::<u32>::new();
        for bi in 0..self.pkg.bodies.len() {
            let b = self.pkg.bodies.index_mut(bi);
            let mut has = false;
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                if sy < sym_off.len() && sym_off[sy] != NONE {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            q_off.truncate(0);
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                let off = if sy < sym_off.len() {
                    sym_off[sy]
                } else {
                    NONE
                };
                q_off.push(off);
                if off != NONE {
                    b.syms.set(q, main_sym);
                }
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SYMADDR && q_off[t.a as usize] != NONE {
                    b.insts.set(
                        i,
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: t.a, b: q_off[t.a as usize] + t.b, c: VNONE },
                    );
                }
            }
        }
        for k in 0..ctrs.len() {
            let cs = ctrs[k].1 as usize;
            self.pkg.syms.index_mut(cs).def = NONE;
            self.pkg.syms.index_mut(cs).own = false;
        }
        let _ = self.pkg.add_data(ns, (names.len() as u32).max(1), 0, true, names[0..names.len()], nr);
        let ts = self.pkg.symbol("__sc_bcr.entries", SK_DATA);
        let _ = self.pkg.add_data(
            ts,
            (init.len() as u32).max(pb),
            log2(pb) as u8,
            false,
            init[0..init.len()],
            relocs[0..relocs.len()],
        );
        for s in [ns, ts, main_sym, delta_sym] {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            self.pkg.syms.index_mut(s as usize).own = true;
        }
        let fid = self.pkg.add_file(file);
        self.reg_fn(unit, fid, "__sc_bc_table", "__sc_bcr.entries", 0);
        self.reg_fn(unit, fid, "__sc_bc_len", "", ctrs.len() as u64);
        self.reg_fn(unit, fid, "__sc_bc_main", "__sc_bcr.main", 0);
        self.reg_fn(unit, fid, "__sc_bc_words", "", total_words);
        self.reg_set_delta(unit, fid);
        // Bootstrap compatibility: older `std::rt::base` builds lack `__sc_rt_bc_hooks`.
        let hooks = self.pkg.symbol("__sc_rt_bc_hooks", SK_FUNC);
        if self.pkg.syms[hooks as usize].def == NONE {
            self.reg_noop_hooks(unit, fid);
        }
    }

    pub(module) fn record_branch_hint(self: &mut Self, c: &mut cbe::CEmit, cond: Value, is_likely: bool) {
        let seq = self.bh_seq;
        self.bh_seq += 1;
        let line = if self.loc as usize < self.b.lines.len() {
            self.b.lines[self.loc as usize].line
        } else {
            0u32
        };
        let file = Lower::p(c).modules.at(self.m as usize).file.as_str();
        let kind = if is_likely {
            "L"
        } else {
            "U"
        };
        let sym_name = format("{}{}\t{}\t{}\t{}\t{}", BH_PREFIX, self.bh_fn.as_str(), seq, kind, line, file);
        let sym = self.pkg.symbol(&sym_name, SK_DATA);
        if self.pkg.syms[sym as usize].def == NONE {
            let nb: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(sym, 16, 3, false, nb, nr);
            self.pend.push(sym);
        }
        let nz = self.icmp(C_NE, cond, self.iconst(T_I8, 0));
        let miss = if is_likely {
            self.arith(O_XOR, nz, self.iconst(T_I8, 1))
        } else {
            nz
        };
        let base = self.symaddr(&sym_name, SK_DATA);
        let idx = self.int_to(miss, self.ptr_int(), false);
        let slot = self.inst(O_PTRADD, T_PTR, 8, base, idx, 0);
        let one = self.iconst(T_I64, 1);
        let _ = self.inst(O_ARMW, T_I64, MO_RELAXED | RMW_ADD << 4, slot, one, 0);
    }

    /// Pack `-fbranch-hint-check` site counters into `__sc_bhr.counts`, rewrite site `O_SYMADDR`s to offsets, and emit registry accessors in `unit`.
    pub(package) fn branch_hint_registry(self: &mut Self, unit: u32, file: str) {
        let mut sites = Vector::<(String, u32)>::new();
        for s in 0..self.pkg.syms.len() {
            let y = self.pkg.syms[s];
            let nm = self.pkg.spell(y.name);
            if y.kind == SK_DATA && y.def != NONE && nm.starts_with(BH_PREFIX) {
                sites.push((String::from_str(nm.slice(BH_PREFIX.len(), nm.len())), s as u32));
            }
        }
        sites.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
        let pb = self.pkg.ptr_bytes;
        let mut strings = Vector::<u8>::new();
        let mut init = Vector::<u8>::new();
        let mut relocs = Vector::<Reloc>::new();
        init.resize_default(sites.len() * 6 * pb as usize);
        let ss = self.pkg.symbol("__sc_bhr.strings", SK_DATA);
        let mut sym_off = Vector::<u32>::new();
        sym_off.assign_fill(self.pkg.syms.len(), NONE);
        for k in 0..sites.len() {
            let e = k as u32 * 6 * pb;
            let raw = sites[k].0.as_str();
            let cs = sites[k].1;
            sym_off.set(cs as usize, k as u32 * 16);
            let mut tabs: [usize; 4] = [0; 4];
            let mut nt: usize = 0;
            for i in 0..raw.len() {
                if raw.byte_at(i) == b'\t' && nt < 4 {
                    tabs[nt] = i;
                    nt += 1;
                }
            }
            let func_s = if nt >= 1 {
                raw.slice(0, tabs[0])
            } else {
                raw
            };
            let kind_s = if nt >= 3 {
                raw.slice(tabs[1] + 1, tabs[2])
            } else {
                "L"
            };
            let line_s = if nt >= 4 {
                raw.slice(tabs[2] + 1, tabs[3])
            } else {
                "0"
            };
            let file_s = if nt >= 4 {
                raw.slice(tabs[3] + 1, raw.len())
            } else {
                ""
            };
            let expect_true: u64 = if kind_s == "L" {
                1
            } else {
                0
            };
            let mut line_num: u64 = 0;
            for i in 0..line_s.len() {
                let ch = line_s.byte_at(i);
                if ch >= b'0' && ch <= b'9' {
                    line_num = line_num * 10 + (ch - b'0') as u64;
                }
            }
            let file_off = strings.len() as i64;
            for j in 0..file_s.len() {
                strings.push(file_s.byte_at(j));
            }
            let func_off = strings.len() as i64;
            for j in 0..func_s.len() {
                strings.push(func_s.byte_at(j));
            }
            relocs.push(Reloc { offset: e, sym: ss, addend: file_off });
            relocs.push(Reloc { offset: e + 2 * pb, sym: ss, addend: func_off });
            for j in 0..pb {
                init.set((e + pb + j) as usize, (file_s.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 3 * pb + j) as usize, (func_s.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 4 * pb + j) as usize, (line_num >> (8 * j) as u64) as u8);
                init.set((e + 5 * pb + j) as usize, (expect_true >> (8 * j) as u64) as u8);
            }
        }
        let cnt_sym = self.pkg.symbol("__sc_bhr.counts", SK_DATA);
        let empty_b: []u8 = [];
        let nr: []Reloc = [];
        let _ = self.pkg.add_data(cnt_sym, (sites.len() as u32 * 16).max(16), 3, false, empty_b, nr);
        let mut q_off = Vector::<u32>::new();
        for bi in 0..self.pkg.bodies.len() {
            let b = self.pkg.bodies.index_mut(bi);
            let mut has = false;
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                if sy < sym_off.len() && sym_off[sy] != NONE {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            q_off.truncate(0);
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                let off = if sy < sym_off.len() {
                    sym_off[sy]
                } else {
                    NONE
                };
                q_off.push(off);
                if off != NONE {
                    b.syms.set(q, cnt_sym);
                }
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SYMADDR && q_off[t.a as usize] != NONE {
                    b.insts.set(
                        i,
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: t.a, b: q_off[t.a as usize] + t.b, c: VNONE },
                    );
                }
            }
        }
        for k in 0..sites.len() {
            let cs = sites[k].1 as usize;
            self.pkg.syms.index_mut(cs).def = NONE;
            self.pkg.syms.index_mut(cs).own = false;
        }
        let _ = self.pkg.add_data(ss, (strings.len() as u32).max(1), 0, true, strings[0..strings.len()], nr);
        let ts = self.pkg.symbol("__sc_bhr.entries", SK_DATA);
        let _ = self.pkg.add_data(
            ts,
            (init.len() as u32).max(pb),
            log2(pb) as u8,
            false,
            init[0..init.len()],
            relocs[0..relocs.len()],
        );
        for s in [ss, ts, cnt_sym] {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            self.pkg.syms.index_mut(s as usize).own = true;
        }
        let fid = self.pkg.add_file(file);
        self.reg_fn(unit, fid, "__sc_bh_table", "__sc_bhr.entries", 0);
        self.reg_fn(unit, fid, "__sc_bh_len", "", sites.len() as u64);
        self.reg_fn(unit, fid, "__sc_bh_counts", "__sc_bhr.counts", 0);
    }

    fn reg_fn(self: &mut Self, unit: u32, fid: u32, name: str, sym: str, n: u64) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let pi = self.ptr_int();
        let none: []u32 = [];
        let addr = sym.len() != 0;
        self.b.sig = self.b.signature(none, 0, false, ast::pick(addr, T_PTR, pi));
        let pb0: []u8 = [];
        let b0 = self.b.add_block(pb0);
        self.b.begin(b0);
        let v = if addr {
            self.symaddr(sym, SK_DATA)
        } else {
            self.iconst(pi, n)
        };
        let _ = self.inst(O_RET, T_NONE, 0, v, VNONE, VNONE);
        let _ = self.finish();
        self.tidy();
        let s = self.pkg.symbol(name, SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    fn reg_set_delta(self: &mut Self, unit: u32, fid: u32) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let pi = self.ptr_int();
        let tys: []u32 = [pi as u32];
        self.b.sig = self.b.signature(tys, 1, false, T_NONE);
        let pt: []u8 = [pi];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let d = self.b.param(b0, 0);
        let td = self.symaddr("__sc_bc_delta", SK_TLS);
        self.store(d, td, 0, false);
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        let _ = self.finish();
        self.tidy();
        let s = self.pkg.symbol("__sc_bc_set_delta", SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    fn reg_noop_hooks(self: &mut Self, unit: u32, fid: u32) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let tys: []u32 = [T_PTR as u32, T_PTR as u32];
        self.b.sig = self.b.signature(tys, 2, false, T_NONE);
        let pt: []u8 = [T_PTR, T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        let _ = self.finish();
        self.tidy();
        let s = self.pkg.symbol("__sc_rt_bc_hooks", SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    fn main_i(self: &mut Self, c: &mut cbe::CEmit, wants: bool, shut: u32) bool {
        let pb = self.pkg.ptr_bytes;
        let pi = self.ptr_int();
        let np = wants as u32;
        let tys: []u32 = [T_I32 as u32, T_PTR as u32];
        self.b.sig = self.b.signature(tys, 2, false, T_I32);
        let pt: []u8 = [T_I32, T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let argc = self.b.param(b0, 0);
        let argv = self.b.param(b0, 1);
        if self.counts {
            let noa: []Value = [];
            let not: []u32 = [];
            let _ = self.call_sym("__sc_bc_init", noa, not, T_NONE);
            let f = self.symaddr("__sc_bc_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        if self.branch_hints {
            let f = self.symaddr("__sc_bh_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        if self.sample_profile {
            let noa: []Value = [];
            let not: []u32 = [];
            let _ = self.call_sym("__sc_sp_init", noa, not, T_NONE);
            let f = self.symaddr("__sc_sp_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        let mut args = Vector::<Value>::new();
        let mut atys = Vector::<u32>::new();
        if wants {
            let al = log2(pb);
            let mut leaves = Vector::<(u32, u8)>::new();
            leaves.push((0u32, T_PTR));
            leaves.push((pb, pi));
            leaves.push((2 * pb, pi));
            let lt = self.layout(3 * pb, al, &leaves);
            let vec = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: 3 * pb, align: pb });
            let zero = self.iconst(pi, 0);
            for k in 0..3u32 {
                self.store(zero, vec, k * pb, false);
            }
            let n = self.int_to(argc, pi, true);
            let some = self.icmp(C_SGT, argc, self.iconst(T_I32, 0));
            let done = self.block();
            self.split(some, done, false);
            let bytes = self.arith(O_MUL, n, self.iconst(pi, 2 * pb as u64));
            let atys3: []u32 = [T_PTR as u32, pi as u32, pi as u32];
            let sg = self.b.signature(atys3, 3, false, T_PTR);
            let g = self.sentinel1(c);
            let alv = self.iconst(pi, pb);
            let av: []Value = [g, bytes, alv];
            let at = self.b.pool_list(av);
            let k = self.sym("Global__alloc", SK_FUNC);
            let buf = self.inst(O_CALL, T_PTR, 3, k, sg, at);
            self.store(buf, vec, 0, false);
            self.store(n, vec, pb, false);
            self.store(n, vec, 2 * pb, false);
            let islot = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: pb, align: pb });
            self.store(zero, islot, 0, false);
            let lp = self.block();
            self.jmp(lp);
            self.b.begin(lp);
            let i = self.load(pi, islot, 0, false);
            let pa = self.ptradd(argv, i, pb, 0);
            let s = self.load(T_PTR, pa, 0, false);
            let st: []u32 = [T_PTR as u32];
            let ssg = self.b.signature(st, 1, false, pi);
            let sv: []Value = [s];
            let sat = self.b.pool_list(sv);
            let sk = self.sym("strlen", SK_FUNC);
            let len = self.inst(O_CALL, pi, 1, sk, ssg, sat);
            let ea = self.ptradd(buf, i, 2 * pb, 0);
            self.store(s, ea, 0, false);
            self.store(len, ea, pb, false);
            let i1 = self.arith(O_ADD, i, self.iconst(pi, 1));
            self.store(i1, islot, 0, false);
            let more = self.icmp(C_ULT, i1, n);
            self.br(more, lp, done);
            self.b.begin(done);
            args.push(vec);
            atys.push(AGG | lt);
        }
        let usg = self.b.signature(atys[0..atys.len()], np, false, T_I32);
        let uat = self.b.pool_list(args[0..args.len()]);
        let uk = self.sym("__sc_user_main", SK_FUNC);
        let r = self.inst(O_CALL, T_I32, np as u16, uk, usg, uat);
        if shut != 0 {
            let noa: []Value = [];
            let not: []u32 = [];
            if (shut & 1) != 0 {
                let _ = self.call_sym("__sc_parallel_io_auto_shutdown", noa, not, T_NONE);
            }
            if (shut & 2) != 0 {
                let _ = self.call_sym("__sc_parallel_blocking_auto_shutdown", noa, not, T_NONE);
            }
            if (shut & 4) != 0 {
                let _ = self.call_sym("__sc_parallel_runtime_auto_shutdown", noa, not, T_NONE);
            }
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn box_global_inner(
        self: &Self,
        c: &mut cbe::CEmit,
        bm: ModuleId,
        bt: TypeId,
        out_m: &mut ModuleId,
        out_t: &mut TypeId,
    ) bool {
        let by = *Lower::ast(c, bm).type_at(bt);
        let boxd = Lower::p(c).prelude_lookup("Box", true);
        if by.kind != TypeKind::TYPE_INSTANCE || boxd.node == NODE_NONE {
            return false;
        }
        let bit = *Lower::ast(c, bm).instance(by.as_data.inst);
        if bit.module != boxd.mid || bit.decl != boxd.node || bit.n < 1 || bit.n > 2 {
            return false;
        }
        if bit.n == 2 {
            let mut am = bm;
            let mut at = TYPE_NONE;
            if !c.mg.resolve(bm, bit.args[1], &mut am, &mut at) || !c.mg.is_global(am, at) {
                return false;
            }
        }
        return c.mg.resolve(bm, bit.args[0], out_m, out_t);
    }

    fn self_rec_kind(self: &mut Self, c: &mut cbe::CEmit, fm: ModuleId, ft: TypeId, self_m: str) u8 {
        let mut im = fm;
        let mut it = TYPE_NONE;
        if self.box_global_inner(c, fm, ft, &mut im, &mut it) {
            let mut ms = String::new();
            if c.mg.type_m(im, it, &mut ms) && ms.as_str() == self_m {
                return 1;
            }
            return 0;
        }
        if !Lower::is_enum(c, fm, ft) {
            return 0;
        }
        let mut nel = EnumL { ok: false };
        let pb = self.pkg.ptr_bytes;
        if !self.enum_of(c, fm, ft, &mut nel) || !nel.ok || nel.niche.kind != lay::NK_BOX || nel.niche.off != 0 || nel.niche.none != 0 || nel.niche.bytes != pb || nel.payload_off != 0 || nel.size != pb || nel.some == NODE_NONE {
            return 0;
        }
        let ny = *Lower::ast(c, fm).type_at(ft);
        let (ndm, ndn) = if ny.kind == TypeKind::TYPE_INSTANCE {
            let nit = *Lower::ast(c, fm).instance(ny.as_data.inst);
            (nit.module, nit.decl)
        } else {
            (ny.module, ny.as_data.decl)
        };
        let optd = Lower::p(c).prelude_lookup("Option", true);
        let is_std_opt = optd.node != NODE_NONE && ndm == optd.mid && ndn == optd.node;
        let mut fext = NODE_NONE;
        if ndn == NODE_NONE || !is_std_opt && c.mg.free_method(ndm, ndn, &mut fext) != NODE_NONE {
            return 0;
        }
        let mut nfl = self.take_fields();
        let ok = self.fields_of(c, fm, ft, &mut nfl) && nfl.len() == 1 && nfl[0].variant == nel.some && nfl[0].off == 0;
        let mut bm = fm;
        let mut bt = TYPE_NONE;
        let resolved = ok && c.mg.resolve(nfl[0].m, nfl[0].t, &mut bm, &mut bt);
        self.give_fields(nfl);
        if !resolved || !self.box_global_inner(c, bm, bt, &mut im, &mut it) {
            return 0;
        }
        let mut ms = String::new();
        if c.mg.type_m(im, it, &mut ms) && ms.as_str() == self_m {
            return 2;
        }
        return 0;
    }

    fn emit_glue_groups(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        fl: &Vector<FieldAt>,
        el: &EnumL,
        is_enum: bool,
        fb: str,
        fields: []NodeId,
        base_ptr: Value,
        tag: Value,
        rec_at: &Vector<usize>,
        next_slot: Value,
    ) bool {
        let mut total_drops: usize = 0;
        for j in 0..fl.len() {
            if Lower::listed(fb, fields, fl[j].node) && self.freed(c, fl[j]).1 != TYPE_NONE {
                total_drops += 1;
            }
        }
        let saved_dni = self.drop_noinline;
        if total_drops >= 2 {
            self.drop_noinline = true;
        }
        let mut fr = Vector::<(ModuleId, TypeId)>::new();
        let mut k: usize = 0;
        let mut gi: usize = 0;
        for _ in 0..fl.len() {
            if k >= fl.len() {
                break;
            }
            let v = fl[k].variant;
            let mut end = k + 1;
            while end < fl.len() && fl[end].variant == v {
                end += 1;
            }
            fr.truncate(0);
            let mut any = false;
            for j in k..end {
                let r = if Lower::listed(fb, fields, fl[j].node) {
                    self.freed(c, fl[j])
                } else {
                    (fl[j].m, TYPE_NONE)
                };
                any = any || r.1 != TYPE_NONE;
                fr.push(r);
            }
            let rj = if gi < rec_at.len() {
                rec_at[gi]
            } else {
                usize::MAX
            };
            if any {
                let mut skip = NONE;
                if is_enum && v != NODE_NONE {
                    let mut hit = tag;
                    if el.niche.kind == lay::NK_NONE {
                        let mut d: i64 = 0;
                        if !self.variant_value(c, dm, v, &mut d) {
                            self.drop_noinline = saved_dni;
                            return false;
                        }
                        let dv = self.iconst(el.tag, d as u64);
                        hit = self.icmp(C_EQ, tag, dv);
                    }
                    let body = self.block();
                    skip = self.block();
                    self.br(hit, body, skip);
                    self.b.begin(body);
                }
                for j in k..end {
                    let (frm, frt) = fr[j - k];
                    if frt != TYPE_NONE {
                        let at = self.ptradd(base_ptr, VNONE, 0, fl[j].off);
                        if j == rj {
                            let np = self.load(T_PTR, at, 0, false);
                            self.store(np, next_slot, 0, false);
                        } else {
                            let _ = self.drop_at(c, frm, frt, at, 0);
                        }
                    }
                    if self.err.len() != 0 {
                        self.drop_noinline = saved_dni;
                        return false;
                    }
                }
                if skip != NONE {
                    self.jmp(skip);
                    self.b.begin(skip);
                }
            }
            k = end;
            gi += 1;
        }
        self.drop_noinline = saved_dni;
        return true;
    }

    fn glue_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, fb: str, fields: []NodeId) bool {
        let tys: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(tys, 1, false, T_NONE);
        let pt: []u8 = [T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let me = self.b.param(b0, 0);
        let mut fl = Vector::<FieldAt>::new();
        let y = *Lower::ast(c, rm).type_at(rt);
        let decl = if y.kind == TypeKind::TYPE_ENUM {
            y.as_data.decl
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            Lower::ast(c, rm).instance(y.as_data.inst).decl
        } else {
            NODE_NONE
        };
        let dm = if y.kind == TypeKind::TYPE_INSTANCE {
            Lower::ast(c, rm).instance(y.as_data.inst).module
        } else {
            y.module
        };
        let is_enum = decl != NODE_NONE && Lower::ast(c, dm).at_const(decl).kind == NodeKind::NODE_ENUM;
        if is_enum && !Lower::ast(c, dm).enum_has_payload(decl) || y.kind != TypeKind::TYPE_FUNCTION && y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            if fb.len() != 0 {
                let k = self.sym(fb, SK_FUNC);
                let sg = self.b.signature(tys, 1, false, T_NONE);
                let ms: []Value = [me];
                let at = self.b.pool_list(ms);
                let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
            }
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if !self.fields_of(c, rm, rt, &mut fl) {
            return self.fail("glue-fields");
        }
        let mut el = EnumL { ok: false };
        if is_enum && !self.enum_of(c, rm, rt, &mut el) {
            return self.fail("glue-enum");
        }
        let mut rec_at = Vector::<usize>::new();
        let mut self_ti = TyI { cls: 0 };
        let mut self_m = String::new();
        let mut iter_ok = y.kind != TypeKind::TYPE_FUNCTION && (decl == NODE_NONE || !Lower::ast(c, dm).ext_agg(decl).is_union) && self.ty(
            c,
            rm,
            rt,
            &mut self_ti,
        ) && self_ti.size != 0 && c.mg.type_m(rm, rt, &mut self_m);
        let mut any_rec = false;
        if iter_ok {
            let mut k: usize = 0;
            for _ in 0..fl.len() {
                if k >= fl.len() {
                    break;
                }
                let v = fl[k].variant;
                let mut end = k + 1;
                while end < fl.len() && fl[end].variant == v {
                    end += 1;
                }
                let mut rj = usize::MAX;
                for j in k..end {
                    let (frm, frt) = if Lower::listed(fb, fields, fl[j].node) {
                        self.freed(c, fl[j])
                    } else {
                        (fl[j].m, TYPE_NONE)
                    };
                    if frt == TYPE_NONE {
                        continue;
                    }
                    if self.self_rec_kind(c, frm, frt, &self_m) != 0 {
                        if rj != usize::MAX {
                            iter_ok = false;
                            break;
                        }
                        rj = j;
                        any_rec = true;
                    } else if rj != usize::MAX {
                        iter_ok = false;
                        break;
                    }
                }
                if !iter_ok {
                    break;
                }
                rec_at.push(rj);
                k = end;
            }
        }
        if iter_ok && any_rec {
            let pb = self.pkg.ptr_bytes;
            let pi = self.ptr_int();
            let cur_slot = self.new_slot(TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb });
            let free_slot = self.new_slot(TyI { cls: VC_SCALAR, mty: T_I8, size: 1, align: 1 });
            let next_slot = self.new_slot(TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb });
            self.store(me, cur_slot, 0, false);
            self.store(self.iconst(T_I8, 0), free_slot, 0, false);
            let head = self.block();
            self.jmp(head);
            self.b.begin(head);
            let cur = self.load(T_PTR, cur_slot, 0, false);
            self.store(self.zero(T_PTR), next_slot, 0, false);
            if fb.len() != 0 {
                let k = self.sym(fb, SK_FUNC);
                let sg = self.b.signature(tys, 1, false, T_NONE);
                let ms: []Value = [cur];
                let at = self.b.pool_list(ms);
                let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
            }
            let tag = if is_enum {
                if el.niche.kind != lay::NK_NONE {
                    self.niche_some(el.niche, cur)
                } else {
                    self.load(el.tag, cur, 0, false)
                }
            } else {
                VNONE
            };
            if !self.emit_glue_groups(c, dm, &fl, &el, is_enum, fb, fields, cur, tag, &rec_at, next_slot) {
                return false;
            }
            let do_free = self.block();
            let after_free = self.block();
            let fc = self.load(T_I8, free_slot, 0, false);
            let is_heap = self.icmp(C_NE, fc, self.iconst(T_I8, 0));
            self.br(is_heap, do_free, after_free);
            self.b.begin(do_free);
            if self_ti.align > 2 * pb {
                let dt: []u32 = [T_PTR as u32];
                let args: []Value = [cur];
                let _ = self.call_sym("sc_lk_aligned_free", args, dt, T_NONE);
                self.mark_ext("sc_lk_aligned_free");
            } else {
                let sz = self.iconst(pi, self_ti.size);
                let dt: []u32 = [T_PTR as u32, pi as u32];
                let args: []Value = [cur, sz];
                let _ = self.call_sym("sc_lk_free_sized", args, dt, T_NONE);
                self.mark_ext("sc_lk_free_sized");
            }
            self.jmp(after_free);
            self.b.begin(after_free);
            let nx = self.load(T_PTR, next_slot, 0, false);
            let more = self.icmp(C_NE, nx, self.zero(T_PTR));
            let cont = self.block();
            let done = self.block();
            self.br(more, cont, done);
            self.b.begin(cont);
            self.store(nx, cur_slot, 0, false);
            self.store(self.iconst(T_I8, 1), free_slot, 0, false);
            self.jmp(head);
            self.b.begin(done);
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if fb.len() != 0 {
            let k = self.sym(fb, SK_FUNC);
            let sg = self.b.signature(tys, 1, false, T_NONE);
            let ms: []Value = [me];
            let at = self.b.pool_list(ms);
            let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
        }
        let tag = if is_enum {
            if el.niche.kind != lay::NK_NONE {
                self.niche_some(el.niche, me)
            } else {
                self.load(el.tag, me, 0, false)
            }
        } else {
            VNONE
        };
        rec_at.truncate(0);
        if !self.emit_glue_groups(c, dm, &fl, &el, is_enum, fb, fields, me, tag, &rec_at, VNONE) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    const fn listed(fb: str, fields: []NodeId, node: NodeId) bool {
        if fb.len() == 0 {
            return true;
        }
        for i in 0..fields.len() {
            if fields[i] == node {
                return true;
            }
        }
        return false;
    }

    fn freed(self: &mut Self, c: &mut cbe::CEmit, f: FieldAt) (ModuleId, TypeId) {
        if f.t == TYPE_NONE || f.idx == 0xFFFFFFFF {
            return (f.m, TYPE_NONE);
        }
        let mut frm = f.m;
        let mut frt = f.t;
        if !c.mg.resolve(f.m, f.t, &mut frm, &mut frt) || !c.is_destructible(frm, frt) {
            return (f.m, TYPE_NONE);
        }
        return (frm, frt);
    }
}
