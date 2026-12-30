// Extend indexing and lookup (`ext_*`), member/method/associated-const resolution,
// bound method dispatch, overload scoring (`CandScore`), and open-extend unification.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::ops_fmt as *;
import typechecker::typechecker::exprs as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import graph::items as gitems;
import module::loader as loader;
import pattern::pattern as pat;
import target::table as tgt;
import utils::errors as diag;
import ir::cpu_features as cf;
import ast::parser as par;
import typechecker::render as *;
import utils::diag_codes as dc;

// Lexicographic overload candidate score ranked by `score_better`; ties diagnose as ambiguous.
struct CandScore {
    pub(package) viable: bool,
    pub(package) conv: i32, // Safe implicit conversions required
    pub(package) radj: i32, // Auto-ref/auto-deref adjustments required
    pub(package) litd: i32, // Untyped literals defaulted rather than exact-matched
    pub(package) gdef: i32, // Default generic arguments filled in
    pub(package) exact: i32, // Exact parameter type matches (higher is better)
}

// Lexicographic overload preference: fewer safe conversions, ref adjustments, literal defaults,
// generic defaults, then more exact matches; ties are ambiguous rather than source-order picks.
const fn score_better(a: &CandScore, b: &CandScore) bool {
    if a.conv != b.conv {
        return a.conv < b.conv;
    }
    if a.radj != b.radj {
        return a.radj < b.radj;
    }
    if a.litd != b.litd {
        return a.litd < b.litd;
    }
    if a.gdef != b.gdef {
        return a.gdef < b.gdef;
    }
    return a.exact > b.exact;
}

extend<'a> TypeChecker<'a> {
    fn frame_ext_push(
        self: &Self,
        m: ModuleId,
        ext: NodeId,
        ea: &Tys8,
        g: i32,
        ps: &mut Defs8,
        ts: &mut Tys8,
        k: &mut i32,
    ) {
        let a = self.mod_ast_ref(m);
        let ig = a.ext(ext).extend_def.generics;
        for i in 0..g {
            if ea[i as usize] != TYPE_NONE && *k < 8 {
                ps[(*k) as usize] = DefId { module: m, node: a.list(ig)[i as usize] };
                ts[(*k) as usize] = ea[i as usize];
                *k = *k + 1;
            }
        }
    }

    pub(module) fn frame_ext(
        self: &mut Self,
        m: ModuleId,
        ext: NodeId,
        args: &Tys8,
        n: i32,
        ps: &mut Defs8,
        ts: &mut Tys8,
        k: &mut i32,
    ) {
        let mut ea = Tys8 {};
        let g = self.tc_ext_args(m, ext, args, n, &mut ea);
        self.frame_ext_push(m, ext, &ea, g, ps, ts, k);
    }

    pub(module) fn tc_solve_call_open(
        self: &mut Self,
        md: DefId,
        ext: NodeId,
        ka: &mut Tys8,
        kn: i32,
        args: NodeList,
        skip: u32,
        rsubp: &mut Defs8,
        rsuba: &mut Tys8,
        nrsub: i32,
        sp: tok::Span,
    ) i32 {
        let gens = self.mod_ast_ref(md.module).ext(ext).extend_def.generics;
        let params = self.mod_ast_ref(md.module).ext(md.node).function.params;
        let mut open = false;
        for i in 0..kn {
            open = open || ka[i as usize] == TYPE_NONE;
        }
        let mut n = nrsub;
        if open {
            let mut pats = Tys8 {};
            let mut vals = Tys8 {};
            let mut np: i32 = 0;
            for i in 0..args.len {
                if i + skip >= params.len || np >= 8 {
                    break;
                }
                let pid = self.mod_ast_ref(md.module).list(params)[(i + skip) as usize];
                pats[np as usize] = self.subst_type(self.decl_type_in(md.module, pid), &rsubp[0], &rsuba[0], nrsub);
                vals[np as usize] = self.ast_ref().type_of(self.ast_ref().list(args)[i as usize]);
                np += 1;
            }
            let before = *ka;
            self.tc_solve_open(md.module, ext, ka, kn, pats.as_slice()[0..np as usize], vals.as_slice()[0..np as usize]);
            for i in 0..kn {
                let gid = self.mod_ast_ref(md.module).list(gens)[i as usize];
                if before[i as usize] != TYPE_NONE {
                    continue;
                }
                if ka[i as usize] == TYPE_NONE {
                    self.err_unresolved_generic(sp, md.module, gid);
                    ka[i as usize] = TYPE_ERROR;
                } else if n < 8 {
                    rsubp[n as usize] = DefId { module: md.module, node: gid };
                    rsuba[n as usize] = ka[i as usize];
                    n += 1;
                }
            }
        }
        return n;
    }

    pub(module) fn tc_record_keyed(self: &mut Self, id: NodeId, ka: &Tys8, kn: i32, ga: &Tys8, gn: i32) {
        let mut all = Tys8 {};
        let mut n: i32 = 0;
        for i in 0..kn {
            if n < 8 {
                all[n as usize] = ka[i as usize];
                n += 1;
            }
        }
        for i in 0..gn {
            if n < 8 {
                all[n as usize] = ga[i as usize];
                n += 1;
            }
        }
        self.ast_mut().set_type_args(id, all.as_slice()[0..n as usize]);
    }

    pub(module) fn frame_ext_recv(
        self: &mut Self,
        m: ModuleId,
        ext: NodeId,
        recv: TypeId,
        ps: &mut Defs8,
        ts: &mut Tys8,
        k: &mut i32,
    ) {
        let mut ea = Tys8 {};
        let g = self.tc_ext_bind(m, ext, recv, &mut ea);
        self.frame_ext_push(m, ext, &ea, g, ps, ts, k);
    }

    pub(module) fn tc_ext_pattern(self: &mut Self, m: ModuleId, ext: NodeId) TypeId {
        return self.node_type_in(m, self.mod_ast_ref(m).ext(ext).extend_def.target_type);
    }

    fn tc_ext_identity(self: &mut Self, m: ModuleId, ext: NodeId) bool {
        let key = m as u64 << 32 | ext as u64;
        switch self.ext_id_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        let pat = self.tc_ext_pattern(m, ext);
        let r = ext_is_identity(self.ast_ref(), pat, self.mod_ast_ref(m), m, ext);
        self.ext_id_memo.insert(key, r);
        return r;
    }

    pub(module) fn tc_ext_args(self: &mut Self, m: ModuleId, ext: NodeId, ta: &Tys8, tn: i32, out: &mut Tys8) i32 {
        let gens = self.mod_ast_ref(m).ext(ext).extend_def.generics;
        let g = pick(gens.len < 8, gens.len, 8) as i32;
        let pat = self.tc_ext_pattern(m, ext);
        if ext_blanket(self.ast_ref(), pat, self.mod_ast_ref(m), m, ext) >= 0 {
            return -1;
        }
        let free = ext_free_params(self.ast_ref(), pat, self.mod_ast_ref(m), m, ext);
        if self.tc_ext_identity(m, ext) {
            let mut i: i32 = 0;
            while i < g && i < tn {
                out[i as usize] = ta[i as usize];
                i += 1;
            }
            if free == 0 {
                return i;
            }
            while i < g {
                out[i as usize] = TYPE_NONE;
                i += 1;
            }
            return g;
        }
        let mut it = TyInstance {};
        let _ = self.ast_ref().targs_of(pat, &mut it);
        let np = ext_arity(self.mod_ast_ref(m), ext, it.n);
        for i in 0..g {
            out[i as usize] = TYPE_NONE;
        }
        for j in 0..np {
            if j as i32 >= tn {
                return -1;
            }
            let pj = it.args[j as usize];
            let r = ta[j as usize];
            let x = xarg_of(self.ast_ref(), pj, self.mod_ast_ref(m), m, gens);
            if x.kind == XA_FIXED {
                if pj != r {
                    return -1;
                }
                continue;
            }
            let mut v = TYPE_NONE;
            if x.kind == XA_PARAM {
                v = r;
            } else if x.kind == XA_FORM {
                let bt = self.pkg().const_param_bt(m, self.mod_ast_ref(m).list(gens)[x.par as usize]);
                v = self.tc_ext_solve(r, &x, bt);
            }
            if v == TYPE_NONE || x.par as i32 >= g {
                return -1;
            }
            let prev = out[x.par as usize];
            if prev != TYPE_NONE && prev != v {
                return -1;
            }
            out[x.par as usize] = v;
        }
        for i in 0..g {
            if out[i as usize] == TYPE_NONE && (free >> i as u64 & 1u64) == 0 {
                return -1;
            }
        }
        return g;
    }

    pub(module) fn tc_ext_bind(self: &mut Self, m: ModuleId, ext: NodeId, recv: TypeId, out: &mut Tys8) i32 {
        let gens = self.mod_ast_ref(m).ext(ext).extend_def.generics;
        let g = pick(gens.len < 8, gens.len, 8) as i32;
        let r = self.tc_strip_refs(recv);
        let pat = self.tc_ext_pattern(m, ext);
        let b = ext_blanket(self.ast_ref(), pat, self.mod_ast_ref(m), m, ext);
        if b >= 0 {
            for i in 0..g {
                out[i as usize] = TYPE_NONE;
            }
            if r == TYPE_NONE || b >= g {
                return -1;
            }
            out[b as usize] = r;
            return pick(self.ext_bounds_hold(m, ext, out, g, 0), g, -1);
        }
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if r == TYPE_NONE || !self.aggregate_of(r, &mut tm, &mut td, &mut gp, &mut ga, &mut gn) {
            return self.tc_ext_args(m, ext, &ga, 0, out);
        }
        return self.tc_ext_args(m, ext, &ga, gn, out);
    }

    pub(package) fn tc_ext_keyed(self: &mut Self, m: ModuleId, ext: NodeId) bool {
        let pat = self.tc_ext_pattern(m, ext);
        return pat != TYPE_NONE && (ext_blanket(self.ast_ref(), pat, self.mod_ast_ref(m), m, ext) >= 0 || ext_free_params(
            self.ast_ref(),
            pat,
            self.mod_ast_ref(m),
            m,
            ext,
        ) != 0);
    }

    pub(module) fn tc_ext_is_blanket(self: &mut Self, m: ModuleId, ext: NodeId) bool {
        let pat = self.tc_ext_pattern(m, ext);
        return ext_blanket(self.ast_ref(), pat, self.mod_ast_ref(m), m, ext) >= 0;
    }

    pub(module) fn tc_ext_args_for(
        self: &mut Self,
        m: ModuleId,
        ext: NodeId,
        ty: TypeId,
        ta: &Tys8,
        tn: i32,
        out: &mut Tys8,
    ) i32 {
        if self.tc_ext_is_blanket(m, ext) {
            return pick(ty == TYPE_NONE, -1, self.tc_ext_bind(m, ext, ty, out));
        }
        return self.tc_ext_args(m, ext, ta, tn, out);
    }

    pub(module) fn tc_solve_open(
        self: &mut Self,
        m: ModuleId,
        ext: NodeId,
        ea: &mut Tys8,
        g: i32,
        pats: []TypeId,
        vals: []TypeId,
    ) {
        let gens = self.mod_ast_ref(m).ext(ext).extend_def.generics;
        let mark = self.icx.sv.probe_begin();
        let mut slot = [0u32; 8];
        for i in 0..g {
            if ea[i as usize] == TYPE_NONE {
                let gid = self.mod_ast_ref(m).list(gens)[i as usize];
                slot[i as usize] = self.icx.sv.map_param(
                    DefId { module: m, node: gid },
                    self.mod_ast_ref(m).ext_gparam(gid).is_const,
                );
            }
        }
        let n = pick(pats.len() < vals.len(), pats.len(), vals.len());
        for k in 0..n {
            let v = vals[k];
            if v != TYPE_NONE && v != TYPE_ERROR {
                self.tc_infer_ev(pats[k], v, true);
            }
        }
        for i in 0..g {
            if ea[i as usize] == TYPE_NONE {
                ea[i as usize] = self.icx.sv.s_resolve(slot[i as usize], it_conv_join);
            }
        }
        self.icx.sv.probe_end(&mark);
    }

    fn tc_ext_solve(self: &mut Self, r: TypeId, x: &XArg, bt: BuiltinType) TypeId {
        let y = *self.type_at(r);
        let ptr32 = self.tc_ptr32();
        let mut q = i128::zero();
        if y.kind == TypeKind::TYPE_CONST {
            if !xarg_solve(x, y.cval(), bt, ptr32, &mut q) {
                return TYPE_NONE;
            }
            return self.ast_mut().const_value(cval_bits(q), bt);
        }
        let mut rl = ConstLin::new(bt);
        if y.kind == TypeKind::TYPE_GENERIC {
            let rbt = self.pkg().const_param_bt(y.module, y.as_data.decl);
            if rbt == BuiltinType::BT_COUNT {
                return TYPE_NONE;
            }
            rl = ConstLin::new(rbt);
            let _ = rl.add_term(DefId { module: y.module, node: y.as_data.decl }, i128::one());
        } else if y.kind == TypeKind::TYPE_CONST_EXPR {
            rl = *self.ast_ref().const_lin_at(y.as_data.inst);
        } else {
            return TYPE_NONE;
        }
        let mut lo = i128::zero();
        let mut hi = i128::zero();
        if !self.tc_lin_range(&rl, &mut lo, &mut hi) {
            return TYPE_NONE;
        }
        let mut s = ConstLin::new(bt);
        if !xarg_solve_lin(x, &rl, bt, &mut s) {
            return TYPE_NONE;
        }
        let mut rem = i128::zero();
        let mut e = lo;
        if !lin_acc(&mut e, i128::from_i64(-1), x.k) || !bt_holds(bt, e.divmod(&x.c, &mut rem), ptr32) {
            return TYPE_NONE;
        }
        e = hi;
        if !lin_acc(&mut e, i128::from_i64(-1), x.k) || !bt_holds(bt, e.divmod(&x.c, &mut rem), ptr32) {
            return TYPE_NONE;
        }
        return self.tc_intern_form(&s);
    }

    pub(module) fn tc_method_applies(self: &mut Self, recv: TypeId, md: DefId) bool {
        if md.node == NODE_NONE || recv == TYPE_NONE {
            return true;
        }
        let ext = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        if ext == NODE_NONE || self.tc_ext_identity(md.module, ext) {
            return true;
        }
        let mut ea = Tys8 {};
        if self.tc_ext_is_blanket(md.module, ext) {
            return self.tc_ext_bind(md.module, ext, self.strip(recv), &mut ea) >= 0;
        }
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(recv), &mut tm, &mut td, &mut gp, &mut ga, &mut gn) {
            return true;
        }
        return self.tc_ext_args(md.module, ext, &ga, gn, &mut ea) >= 0;
    }

    pub(module) fn tc_exts_overlap(self: &mut Self, e1: DefId, e2: DefId) bool {
        let p1 = self.tc_ext_pattern(e1.module, e1.node);
        let p2 = self.tc_ext_pattern(e2.module, e2.node);
        let mut i1 = TyInstance {};
        let mut i2 = TyInstance {};
        if p1 == TYPE_NONE || p2 == TYPE_NONE || !self.ast_ref().targs_of(p1, &mut i1) || !self.ast_ref().targs_of(
            p2,
            &mut i2,
        ) {
            return true;
        }
        let g1 = self.mod_ast_ref(e1.module).ext(e1.node).extend_def.generics;
        let g2 = self.mod_ast_ref(e2.module).ext(e2.node).extend_def.generics;
        let n1 = ext_arity(self.mod_ast_ref(e1.module), e1.node, i1.n);
        let n2 = ext_arity(self.mod_ast_ref(e2.module), e2.node, i2.n);
        let tgens = self.mod_ast_ref(i1.module).ext(i1.decl).aggregate.generics;
        let mut j: u32 = 0;
        while j < i1.n as u32 && j < i2.n as u32 {
            let t1 = i1.args[j as usize];
            let t2 = i2.args[j as usize];
            let mut x1 = XArg { c: i128::one(), k: i128::zero(), par: 0, kind: XA_PARAM };
            let mut x2 = x1;
            if j < n1 {
                x1 = xarg_of(self.ast_ref(), t1, self.mod_ast_ref(e1.module), e1.module, g1);
            }
            if j < n2 {
                x2 = xarg_of(self.ast_ref(), t2, self.mod_ast_ref(e2.module), e2.module, g2);
            }
            let vj = j;
            j += 1;
            if x1.kind == XA_BAD || x2.kind == XA_BAD {
                return false;
            }
            if x1.kind == XA_PARAM || x2.kind == XA_PARAM {
                continue;
            }
            if x1.kind == XA_FIXED && x2.kind == XA_FIXED {
                if t1 != t2 {
                    return false;
                }
                continue;
            }
            if x1.kind == XA_FIXED || x2.kind == XA_FIXED {
                let xf = pick(x1.kind == XA_FORM, x1, x2);
                let em = pick(x1.kind == XA_FORM, e1.module, e2.module);
                let eg = pick(x1.kind == XA_FORM, g1, g2);
                let bt = self.pkg().const_param_bt(em, self.mod_ast_ref(em).list(eg)[xf.par as usize]);
                if self.tc_ext_solve(pick(x1.kind == XA_FIXED, t1, t2), &xf, bt) == TYPE_NONE {
                    return false;
                }
                continue;
            }
            let bt1 = self.pkg().const_param_bt(e1.module, self.mod_ast_ref(e1.module).list(g1)[x1.par as usize]);
            let bt2 = self.pkg().const_param_bt(e2.module, self.mod_ast_ref(e2.module).list(g2)[x2.par as usize]);
            let vbt = self.pkg().const_param_bt(i1.module, self.mod_ast_ref(i1.module).list(tgens)[vj as usize]);
            if !xarg_forms_meet(&x1, bt1, &x2, bt2, vbt, self.tc_ptr32()) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn tc_applicable_method(self: &mut Self, m: ModuleId, decl: NodeId, name: tok::Span, recv: TypeId) DefId {
        let mut cands = Cands {};
        let mut n = self.find_method_all(m, decl, name, "", &mut cands);
        if n as usize > cands.len() {
            n = cands.len() as i32;
        }
        for i in 0..n {
            if self.tc_method_applies(recv, cands[i as usize]) {
                self.mark(self.strip(recv));
                self.tc_mark_method_used(cands[i as usize]);
                return cands[i as usize];
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn tc_check_receivers(self: &mut Self, id: NodeId) {
        let m = self.cur_module();
        let target = self.tc_erase_lts(self.tc_ext_pattern(m, id), 0);
        let items = self.ast_ref().ext(id).extend_def.items;
        for i in 0..items.len {
            let it = self.ast_ref().list(items)[i as usize];
            if self.ast_ref().at_const(it).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let ps = self.ast_ref().ext(it).function.params;
            if ps.len == 0 {
                continue;
            }
            let p0 = self.ast_ref().list(ps)[0];
            if self.ast_ref().at_const(p0).kind != NodeKind::NODE_PARAMETER || !span_is(
                self.source,
                self.ast_ref().at_const(self.ast_ref().at_const(p0).as_data.parameter.name).as_data.name.text,
                "self",
            ) {
                continue;
            }
            let pt = self.tc_erase_lts(self.decl_type(p0), 0);
            if untyped(pt) || pt == target {
                continue;
            }
            let y = *self.type_at(pt);
            if (y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER) && y.as_data.elem == target {
                continue;
            }
            let tn = self.type_str(target);
            let sp = self.ast_ref().at_const(self.ast_ref().slot_type_node(p0)).span;
            self.errors.emit_span(
                dc::SELF_PARAMETER_MUST_REFERENCE_RAW_POINTER,
                sp,
                format("a 'self' parameter must be '{}', a reference to it or a raw pointer to it", tn.as_str()),
            );
        }
    }

    pub(module) fn tc_check_ext_target(self: &mut Self, id: NodeId) {
        let m = self.cur_module();
        let ed = self.ast_ref().ext_extend(id);
        let pat = self.tc_ext_pattern(m, id);
        let free = ext_free_params(self.ast_ref(), pat, self.ast_ref(), m, id);
        if ext_blanket(self.ast_ref(), pat, self.ast_ref(), m, id) >= 0 {
            let tsp = self.ast_ref().at_const(ed.target_type).span;
            if ed.interface_type == NODE_NONE {
                self.errors.emit_span(
                    dc::EXTEND_WHOSE_TARGET_ONE_GENERIC_PARAMETERS,
                    tsp,
                    format("an extend whose target is one of its generic parameters must be a conformance"),
                );
                self.errors.note(format("write the interface it conforms to: `extend<T: Bound> T as Interface`"));
                return;
            }
            if self.is_free_iface(self.ast_ref().resolution_def(ed.interface_type)) {
                self.errors.emit_span(
                    dc::FREE_CANNOT_IMPLEMENTED_EVERY_TYPE_SATISFIES,
                    tsp,
                    format("'Free' cannot be implemented for every type that satisfies a bound"),
                );
                return;
            }
            self.tc_check_free_params(id, free);
            return;
        }
        if self.tc_ext_identity(m, id) {
            self.tc_check_free_params(id, free);
            return;
        }
        let mut it = TyInstance {};
        let _ = self.ast_ref().targs_of(pat, &mut it);
        let np = ext_arity(self.ast_ref(), id, it.n);
        let targs = self.ast_ref().at_const(ed.target_type).as_data.type_path.args;
        let mut seen: u64 = 0;
        let mut bad = false;
        let mut w: u32 = 0;
        for j in 0..np {
            let mut an = ed.target_type;
            while w < targs.len && self.ast_ref().at_const(self.ast_ref().list(targs)[w as usize]).kind == NodeKind::NODE_LIFETIME {
                w += 1;
            }
            if w < targs.len {
                an = self.ast_ref().list(targs)[w as usize];
                w += 1;
            }
            let sp = self.ast_ref().at_const(an).span;
            let x = xarg_of(self.ast_ref(), it.args[j as usize], self.ast_ref(), m, ed.generics);
            if x.kind == XA_BAD {
                bad = true;
                self.errors.emit_span(
                    dc::EXTEND_S_TARGET_ARGUMENT_MUST_ONE,
                    sp,
                    format(
                        "an extend's target argument must be one of its generic parameters, a const form `c * N + k` of one, or a type that names none of them",
                    ),
                );
            } else if x.kind != XA_FIXED && x.par < 64 {
                if (seen >> x.par as u64 & 1u64) != 0 {
                    let gn = self.ast_ref().ext(self.ast_ref().list(ed.generics)[x.par as usize]).generic_param.name;
                    let gs = self.ast_ref().at_const(gn).as_data.name.text;
                    self.errors.emit_span(
                        dc::GENERIC_PARAMETER_APPEARS_TWO_ARGUMENTS_EXTEND,
                        sp,
                        format(
                            "the generic parameter '{}' appears in two arguments of the extend's target",
                            diag::span_str(self.source, gs.start, gs.end),
                        ),
                    );
                }
                seen = seen | 1u64 << x.par as u64;
            }
        }
        if !bad {
            self.tc_check_free_params(id, free & ~seen);
        }
        if ed.interface_type != NODE_NONE && self.is_free_iface(self.ast_ref().resolution_def(ed.interface_type)) {
            self.errors.emit_span(
                dc::FREE_IMPLEMENTED_EVERY_INSTANCE_TYPE_WRITE,
                self.ast_ref().at_const(ed.target_type).span,
                format(
                    "'Free' is implemented for every instance of a type: write the target with the extend's parameters in order",
                ),
            );
        }
    }

    fn tc_check_free_params(self: &mut Self, id: NodeId, free: u64) {
        if free == 0 {
            return;
        }
        let m = self.cur_module();
        let ed = self.ast_ref().ext_extend(id);
        let mut subp = Defs8 {};
        let mut suba = Tys8 {};
        let mut nsub: i32 = 0;
        if ed.interface_type != NODE_NONE && self.ast_ref().resolution_def(ed.interface_type).node != NODE_NONE {
            nsub = self.tc_extend_self_frame(id, self.ast_ref().resolution_def(ed.interface_type), &mut subp, &mut suba);
        }
        for i in 0..pick(ed.generics.len < 64, ed.generics.len, 64) {
            let gid = self.ast_ref().list(ed.generics)[i as usize];
            let mut named = false;
            for k in 1..nsub {
                named = named || self.tc_ty_names_param(suba[k as usize], m, gid, 0);
            }
            if (free >> i as u64 & 1u64) == 0 || named {
                continue;
            }
            let gs = self.ast_ref().at_const(self.ast_ref().ext_name(gid)).as_data.name.text;
            if ed.interface_type == NODE_NONE {
                self.errors.emit_span(
                    dc::GENERIC_PARAMETER_EXTEND_DOES_NOT_APPEAR,
                    gs,
                    format(
                        "the generic parameter '{}' of this extend does not appear in its target",
                        diag::span_str(self.source, gs.start, gs.end),
                    ),
                );
                self.errors.note(format("an extend solves its parameters from its target's arguments"));
                continue;
            }
            self.errors.emit_span(
                dc::GENERIC_PARAMETER_EXTEND_APPEARS_NEITHER_TARGET,
                gs,
                format(
                    "the generic parameter '{}' of this extend appears neither in its target nor in its interface's arguments",
                    diag::span_str(self.source, gs.start, gs.end),
                ),
            );
            self.errors.note(
                format("a conformance solves its parameters from its target's and its interface's arguments"),
            );
        }
    }

    fn ext_index_module(self: &mut Self, m: ModuleId, scoped: bool) {
        self.ext_indexed[m as usize] = 1;
        for i in 0..self.ext_count(m) {
            let iid = self.ext_at(m, i);
            let tn = self.mod_ast_ref(m).ext(iid).extend_def.target_type;
            if tn == NODE_NONE {
                continue;
            }
            let tg = self.tc_peel_target(self.mod_ast_ref(m).resolution_def(tn));
            if tg.node == NODE_NONE {
                continue;
            }
            if tg.module == m && self.mod_ast_ref(m).at_const(tg.node).kind == NodeKind::NODE_GENERIC_PARAM {
                let gens = self.mod_ast_ref(m).ext(iid).extend_def.generics;
                for g in 0..gens.len {
                    if scoped && self.mod_ast_ref(m).list(gens)[g as usize] == tg.node {
                        self.ext_blankets.push(ExtHit { m: m, node: iid, next: EXT_END });
                    }
                }
                continue;
            }
            let own = tg.module == m;
            if !own && !scoped {
                continue;
            }
            let key = tg.module as u64 << 32 | tg.node as u64;
            let li = switch self.ext_heads.entry(key) {
                Occupied(o) => *o.get(),
                Vacant(v) => {
                    let idx = self.ext_lists.len() as u32;
                    self.ext_lists.push(ExtList { head: EXT_END, own: EXT_END, last: EXT_END });
                    *v.insert(idx)
                },
            };
            let at = self.ext_hits.len() as u32;
            let mut l = self.ext_lists[li as usize];
            let mut h = ExtHit { m: m, node: iid, next: EXT_END };
            if own && l.own == EXT_END {
                h.next = l.head;
                l.head = at;
            } else if own {
                h.next = self.ext_hits[l.own as usize].next;
                self.ext_hits[l.own as usize].next = at;
            } else if l.last == EXT_END {
                l.head = at;
            } else {
                self.ext_hits[l.last as usize].next = at;
            }
            if !own || l.last == l.own {
                l.last = at;
            }
            if own {
                l.own = at;
            }
            self.ext_hits.push(h);
            self.ext_lists[li as usize] = l;
        }
    }

    pub(module) fn ext_begin(self: &mut Self, tmod: ModuleId, tdecl: NodeId) ExtCursor {
        if unlikely(self.ext_indexed.len() == 0) {
            self.ext_indexed.resize_default(self.pkg_count());
            if self.cur_module() as usize < self.pkg_count() {
                self.ext_index_module(self.cur_module(), true);
                let closure = self.pkg().import_closure(self.cur_module());
                for i in 0..closure.len() {
                    if self.ext_indexed[closure[i] as usize] == 0 {
                        self.ext_index_module(closure[i], true);
                    }
                }
            } else {
                for m in 0..self.pkg_count() {
                    if self.ext_indexed[m] == 0 && self.pkg().modules.at(m).has_ast {
                        self.ext_index_module(m as ModuleId, true);
                    }
                }
            }
            for m in 0..self.pkg_count() {
                if self.ext_indexed[m] == 0 && self.pkg().modules.at(m).prelude {
                    self.ext_index_module(m as ModuleId, true);
                }
            }
        }
        if unlikely(self.ext_indexed[tmod as usize] == 0) {
            self.ext_index_module(tmod, false);
        }
        let head = switch self.ext_heads.get(&(tmod as u64 << 32 | tdecl as u64)) {
            Some(v) => self.ext_lists[(*v) as usize].head,
            None => EXT_END,
        };
        return ExtCursor { at: head, blk: 0 };
    }

    pub(module) const fn ext_next(self: &Self, c: &mut ExtCursor) DefId {
        if c.at != EXT_END {
            let h = self.ext_hits[c.at as usize];
            c.at = h.next;
            return DefId { module: h.m, node: h.node };
        }
        if c.blk as usize >= self.ext_blankets.len() {
            return DefId { module: 0, node: NODE_NONE };
        }
        let h = self.ext_blankets[c.blk as usize];
        c.blk += 1;
        return DefId { module: h.m, node: h.node };
    }

    pub(module) const fn ext_bound(self: &Self) usize {
        return self.pkg().idx().exts.len() + 1;
    }

    pub(module) const fn ext_count(self: &Self, m: ModuleId) usize {
        let x = self.pkg().idx();
        return (x.mod_exts[m as usize + 1] - x.mod_exts[m as usize]) as usize;
    }
    pub(module) const fn ext_at(self: &Self, m: ModuleId, i: usize) NodeId {
        let x = self.pkg().idx();
        return x.exts[x.mod_exts[m as usize] as usize + i];
    }

    /// Peel transparent non-generic type aliases to the declaration an `extend` dispatches on.
    /// Pure over frozen declarations; first peel performs `named_type_of` interning so memoizing
    /// preserves type-pool order.
    pub(package) fn tc_peel_target(self: &mut Self, tg: DefId) DefId {
        if tg.node == NODE_NONE || self.mod_ast_ref(tg.module).at_const(tg.node).kind != NodeKind::NODE_TYPE_ALIAS {
            return tg;
        }
        let pk = tg.module as u64 << 32 | tg.node as u64;
        switch self.peel_memo.get(&pk) {
            Some(v) => {
                return DefId { module: (*v >> 32) as ModuleId, node: (*v) as NodeId };
            },
            None => {},
        }
        let r = self.tc_peel_target_uncached(tg);
        self.peel_memo.insert(pk, r.module as u64 << 32 | r.node as u64);
        return r;
    }
    fn tc_peel_target_uncached(self: &mut Self, tg: DefId) DefId {
        let dn = *self.mod_ast_ref(tg.module).at_const(tg.node);
        if dn.kind != NodeKind::NODE_TYPE_ALIAS || dn.as_data.type_alias.ty == NODE_NONE || dn.as_data.type_alias.generics.len != 0 {
            return tg;
        }
        let tid = self.named_type_of(tg.module, tg.node);
        let ty = *self.type_at(tid);
        if ty.kind == TypeKind::TYPE_BUILTIN {
            let bd = self.pkg().builtin_decl(ty.builtin());
            if bd != NODE_NONE {
                return DefId { module: self.pkg().core_module, node: bd };
            }
            return tg;
        }
        if ty.kind == TypeKind::TYPE_STRUCT || ty.kind == TypeKind::TYPE_ENUM {
            return DefId { module: ty.module, node: ty.as_data.decl };
        }
        let mut it = TyInstance {};
        if (ty.kind == TypeKind::TYPE_INSTANCE || ty.is_vec()) && self.ast_ref().targs_of(tid, &mut it) {
            return DefId { module: it.module, node: it.decl };
        }
        return tg;
    }

    pub(module) fn find_member(self: &mut Self, m: ModuleId, decl: NodeId, name: tok::Span) NodeId {
        let qname = self.source.slice(name.start as usize, name.end as usize);
        let mq = MQKey { m: m, decl: decl, kind: 0, name: qname };
        if let Some(hit) = self.member_memo.get(&mq) {
            return *hit;
        }
        let r = self.find_member_cstr(m, decl, qname);
        self.member_memo.insert(mq, r);
        return r;
    }
    pub(module) fn find_ghost_field(self: &Self, m: ModuleId, decl: NodeId, name: tok::Span) NodeId {
        let a = self.mod_ast_ref(m);
        let src = self.mod_src(m);
        let want = self.source.slice(name.start as usize, name.end as usize);
        let gs = a.ghosts_of(decl);
        for i in 0..gs.len {
            let mid = a.list(gs)[i as usize];
            let sp = a.at_const(a.at_const(mid).as_data.field.name).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == want {
                return mid;
            }
        }
        return NODE_NONE;
    }

    pub(module) fn find_member_cstr(self: &Self, m: ModuleId, decl: NodeId, name: str) NodeId {
        let a = self.mod_ast_ref(m);
        let src = self.mod_src(m);
        let d = a.at_const(decl);
        if d.kind != NodeKind::NODE_STRUCT && d.kind != NodeKind::NODE_ENUM {
            return NODE_NONE;
        }
        let members = a.ext(decl).aggregate.members;
        for i in 0..members.len {
            let mid = a.list(members)[i as usize];
            let mem = a.at_const(mid);
            let mname = pick(mem.kind == NodeKind::NODE_FIELD, mem.as_data.field.name, mem.as_data.variant.name);
            let sp = a.at_const(mname).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == name {
                return mid;
            }
        }
        return NODE_NONE;
    }

    pub(module) fn self_extend_of(self: &Self, id: NodeId, agg: DefId) NodeId {
        return self.self_extend_in(self.cur_module(), id, agg, self.current_extend);
    }

    pub(module) fn self_extend_in(self: &Self, m: ModuleId, id: NodeId, agg: DefId, cur_ext: NodeId) NodeId {
        let a = self.mod_ast_ref(m);
        let mut ext = cur_ext;
        let pk = self.pkg();
        let it = gitems::owner_of(pk, m, id);
        if it != loader::ITEM_NONE {
            let meta = *pk.idx().items.at(it as usize);
            if a.at_const(meta.node).kind == NodeKind::NODE_EXTEND {
                ext = meta.node;
            } else if meta.owner != loader::ITEM_NONE {
                ext = pk.idx().items.at(meta.owner as usize).node;
            }
        }
        if ext == NODE_NONE || a.at_const(ext).kind != NodeKind::NODE_EXTEND {
            return NODE_NONE;
        }
        let tg = a.resolution_def(a.ext(ext).extend_def.target_type);
        if tg.module != agg.module || tg.node != agg.node {
            return NODE_NONE;
        }
        return ext;
    }

    pub(module) fn tc_mark_method_used(self: &mut Self, d: DefId) {
        if d.node != NODE_NONE {
            let r = self.mark_recv.get();
            if r == TYPE_NONE {
                if self.mark_log != null {
                    let lg = unsafe &mut *self.mark_log;
                    lg.kinds.push(1);
                    lg.a.push(d.module as u64 << 32 | d.node as u64);
                } else {
                    self.pkg_mut().always_methods.insert(d.module as u64 << 32 | d.node as u64);
                }
            } else {
                let cf = self.icx.current_fn;
                self.ast_mut().push_method_ref(MethodRef { owner: cf, recv: r, callee: d });
            }
        }
        if self.mark_log != null {
            if (unsafe &*self.mark_log).used.contains(&(d.module as u64 << 32 | d.node as u64)) {
                return;
            }
        } else if self.pkg().method_used_get(d) {
            return;
        }
        let cf = self.icx.current_fn;
        if cf != NODE_NONE {
            let m = self.cur_module();
            let ext = self.enclosing(m, cf, NodeKind::NODE_EXTEND);
            if ext != NODE_NONE {
                let ed = self.mod_ast_ref(m).ext_extend(ext);
                if ed.generics.len != 0 && ed.interface_type == NODE_NONE && ed.target_type != NODE_NONE && self.mod_ast_ref(
                    m,
                ).ext(cf).function.generics.len == 0 && !self.tc_mark_always_root(d) {
                    let tg = self.tc_peel_target(self.mod_ast_ref(m).resolution_def(ed.target_type));
                    if tg.node != NODE_NONE && self.tc_attr(tg.module, tg.node, AttrKind::ATTR_EMIT_MACRO) == null {
                        return;
                    }
                }
            }
        }
        if self.mark_log != null {
            let lg = unsafe &mut *self.mark_log;
            lg.kinds.push(2);
            lg.a.push(d.module as u64 << 32 | d.node as u64);
            lg.used.insert(d.module as u64 << 32 | d.node as u64);
        } else {
            self.pkg_mut().mark_method_used(d);
        }
    }

    fn find_method_impl(self: &mut Self, m: ModuleId, decl: NodeId, name: tok::Span, lit: str) DefId {
        if lit.len() != 0 {
            return self.find_method_scan(m, decl, name, lit);
        }
        let mq = MQKey { m: m, decl: decl, kind: 0, name: self.source.slice(name.start as usize, name.end as usize) };
        switch self.method_memo.get(&mq) {
            Some(v) => {
                let d = DefId { module: (*v >> 32) as ModuleId, node: (*v) as NodeId };
                if d.node != NODE_NONE {
                    self.tc_mark_method_used(d);
                }
                return d;
            },
            None => {},
        }
        let r = self.find_method_scan(m, decl, name, lit);
        self.method_memo.insert(mq, r.module as u64 << 32 | r.node as u64);
        return r;
    }
    fn tc_match_ext_method(self: &Self, mm: ModuleId, ext: NodeId, mid: NodeId, name: tok::Span, lit: str) bool {
        let a = self.mod_ast_ref(mm);
        if a.at_const(mid).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let mname = a.at_const(a.ext_name(mid)).as_data.name.text;
        let hit = if lit.len() != 0 {
            span_is(self.mod_src(mm), mname, lit)
        } else {
            spans_eq2(self.source, name, self.mod_src(mm), mname)
        };
        return hit && self.member_seen(mm, ext, a.ext(mid).function.vis);
    }
    fn find_method_scan(self: &mut Self, m: ModuleId, decl: NodeId, name: tok::Span, lit: str) DefId {
        let mut c = self.ext_begin(m, decl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let ms = self.mod_ast_ref(e.module).ext(e.node).extend_def.items;
            for j in 0..ms.len {
                let mid = self.mod_ast_ref(e.module).list(ms)[j as usize];
                if self.tc_match_ext_method(e.module, e.node, mid, name, lit) {
                    let hit = DefId { module: e.module, node: mid };
                    self.tc_mark_method_used(hit);
                    return hit;
                }
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }
    pub(module) fn find_method(self: &mut Self, m: ModuleId, decl: NodeId, name: tok::Span) DefId {
        return self.find_method_impl(m, decl, name, "");
    }

    pub(module) fn tc_blanket_admits(self: &mut Self, md: DefId, ty: TypeId) bool {
        let ext = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        if ext == NODE_NONE || !self.tc_ext_is_blanket(md.module, ext) {
            return true;
        }
        let mut ea = Tys8 {};
        return self.tc_ext_bind(md.module, ext, ty, &mut ea) >= 0;
    }

    pub(module) fn find_method_all(
        self: &mut Self,
        m: ModuleId,
        decl: NodeId,
        name: tok::Span,
        lit: str,
        out: &mut Cands,
    ) i32 {
        let qname = if lit.len() != 0 {
            lit
        } else {
            self.source.slice(name.start as usize, name.end as usize)
        };
        let mq = MQKey { m: m, decl: decl, kind: 2, name: qname };
        switch self.method_all_memo.get(&mq) {
            Some(v) => {
                let start = (*v >> 8) as usize;
                let n = (*v & 0xFF) as i32;
                for i in 0..n {
                    if i as usize == out.len() {
                        break;
                    }
                    out[i as usize] = self.method_all_pool[start + i as usize];
                }
                return n;
            },
            None => {},
        }
        let mut nout: i32 = 0;
        let mut c = self.ext_begin(m, decl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let mm = e.module;
            let iid = e.node;
            let ms = self.mod_ast_ref(mm).ext(iid).extend_def.items;
            for j in 0..ms.len {
                let mid = self.mod_ast_ref(mm).list(ms)[j as usize];
                if nout as usize <= out.len() && self.tc_match_ext_method(mm, iid, mid, name, lit) {
                    if nout as usize < out.len() {
                        out[nout as usize] = DefId { module: mm, node: mid };
                    }
                    nout = nout + 1;
                }
            }
        }
        let start = self.method_all_pool.len();
        for i in 0..nout {
            if i as usize == out.len() {
                break;
            }
            self.method_all_pool.push(out[i as usize]);
        }
        if nout != 0 {
            let d = out[0];
            let sp = self.mod_ast_ref(d.module).at_const(self.mod_ast_ref(d.module).ext_name(d.node)).as_data.name.text;
            let stable = self.mod_src(d.module).slice(sp.start as usize, sp.end as usize);
            self.method_all_memo.insert(
                MQKey { m: m, decl: decl, kind: 2, name: stable },
                start as u64 << 8 | nout as u64,
            );
        } else if lit.len() == 0 {
            let key = MQKey {
                m: m,
                decl: decl,
                kind: 2,
                name: self.source.slice(name.start as usize, name.end as usize),
            };
            self.method_all_memo.insert(key, start as u64 << 8);
        }
        return nout;
    }

    pub(module) const fn tc_peek_lit_class(self: &Self, id: NodeId) u8 {
        let a = self.ast_ref();
        let mut lid = id;
        if a.at_const(lid).kind == NodeKind::NODE_UNARY && a.at_const(lid).as_unary().op == TokenType::Minus {
            lid = a.at_const(lid).as_data.unary.operand;
        }
        let n = *a.at_const(lid);
        if n.kind == NodeKind::NODE_BINARY {
            return self.tc_lit_kind(id);
        }
        if n.kind != NodeKind::NODE_LITERAL {
            return 0;
        }
        let tt = n.as_literal().token_type;
        if tt != TokenType::IntegerLiteral && tt != TokenType::FloatLiteral || self.tc_literal_pinned(lid) {
            return 0;
        }
        if tt == TokenType::FloatLiteral {
            return 2;
        }
        return 1;
    }

    pub(module) const fn tc_ref_lit(self: &Self, id: NodeId, depth: &mut u32) NodeId {
        let a = self.ast_ref();
        let mut e = id;
        *depth = 0;
        while a.at_const(e).kind == NodeKind::NODE_UNARY && a.at_const(e).as_unary().op == TokenType::Ampersand {
            e = a.at_const(e).as_data.unary.operand;
            *depth += 1;
        }
        return pick(*depth != 0 && self.tc_peek_lit_class(e) != 0, e, NODE_NONE);
    }

    pub(module) fn tc_lit_default(self: &mut Self, v: NodeId, pty: TypeId, bound: &Tys8) bool {
        let mut lit = v;
        let mut rd: u32 = 0;
        if self.tc_peek_lit_class(v) == 0 {
            lit = self.tc_ref_lit(v, &mut rd);
            if lit == NODE_NONE {
                return false;
            }
        }
        let mut pt = pty;
        for _ in 0..rd {
            if pt == TYPE_NONE || self.type_at(pt).kind != TypeKind::TYPE_REFERENCE && self.type_at(pt).kind != TypeKind::TYPE_POINTER {
                return false;
            }
            pt = self.type_at(pt).as_data.elem;
        }
        if pt == TYPE_NONE || self.type_at(pt).kind != TypeKind::TYPE_GENERIC {
            return false;
        }
        let py = *self.type_at(pt);
        let slot = self.icx.sv.slot_of(DefId { module: py.module, node: py.as_data.decl });
        if slot < 0 || bound[slot as usize] != TYPE_NONE {
            return false;
        }
        let lt = self.tc_lit_by_bounds(py.module, py.as_data.decl, self.ast_ref().type_of(lit), bound);
        self.icx.sv.s_lb(slot as u32, lt);
        return true;
    }

    fn tc_lit_by_bounds(self: &mut Self, pm: ModuleId, pdecl: NodeId, lt: TypeId, bound: &Tys8) TypeId {
        let lb = self.bt_of(lt);
        let float = lb == BuiltinType::BT_F32 || lb == BuiltinType::BT_F64;
        if !float && !bt_is_int(lb) {
            return lt;
        }
        let gty = self.named_type_of(pm, pdecl);
        let mut bs = BoundArr8 {};
        let mut nb: i32 = 0;
        self.add_bound_ifaces_full(pm, self.mod_ast_ref(pm).ext(pdecl).generic_param.bounds, gty, &mut bs, &mut nb);
        let mut cp = Defs8 {};
        let mut ca = Tys8 {};
        let mut cn: i32 = 0;
        let ns = self.icx.sv.slot_count();
        for k in 0..ns {
            let t = bound[k as usize];
            if t != TYPE_NONE && t != TYPE_ERROR && cn < 8 {
                cp[cn as usize] = self.icx.sv.slot_def(k);
                ca[cn as usize] = t;
                cn += 1;
            }
        }
        let mut ck = BoundArr8 {};
        let mut nk: i32 = 0;
        for b in 0..nb {
            let n = bs[b as usize].n;
            if n == 0 {
                continue;
            }
            let mut fixed = true;
            ck[nk as usize].iface = bs[b as usize].iface;
            ck[nk as usize].n = n;
            for i in 0..n {
                let w = self.subst_type(bs[b as usize].args[i as usize], &cp[0], &ca[0], cn);
                fixed = fixed && w != TYPE_NONE && self.ast_ref().type_concrete(w);
                ck[nk as usize].args[i as usize] = w;
            }
            if fixed {
                nk += 1;
            }
        }
        if nk == 0 || self.tc_lit_fits_bounds(lt, &ck, nk) {
            return lt;
        }
        let tbl = [
            BuiltinType::BT_F32,
            BuiltinType::BT_F64,
            BuiltinType::BT_I32,
            BuiltinType::BT_I64,
            BuiltinType::BT_U64,
            BuiltinType::BT_U32,
            BuiltinType::BT_I16,
            BuiltinType::BT_U16,
            BuiltinType::BT_I8,
            BuiltinType::BT_U8,
            BuiltinType::BT_ISIZE,
            BuiltinType::BT_USIZE,
        ];
        let lo: usize = pick(float, 0, 2);
        let hi: usize = pick(float, 2, 12);
        let mut found = TYPE_NONE;
        for i in lo..hi {
            let t = Ast::builtin(tbl[i]);
            if t == lt || !self.tc_lit_fits_bounds(t, &ck, nk) {
                continue;
            }
            if found != TYPE_NONE {
                return lt;
            }
            found = t;
        }
        return pick(found == TYPE_NONE, lt, found);
    }

    fn tc_lit_fits_bounds(self: &mut Self, t: TypeId, ck: &BoundArr8, nk: i32) bool {
        for b in 0..nk {
            if !self.type_satisfies_in(
                t,
                ck[b as usize].iface,
                ck[b as usize].args.as_slice()[0..ck[b as usize].n as usize],
                0,
            ) {
                return false;
            }
        }
        return true;
    }

    fn tc_peek_arg_type(self: &mut Self, id: NodeId) TypeId {
        if id == NODE_NONE {
            return TYPE_NONE;
        }
        let n = *self.ast_ref().at_const(id);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            let d = self.ast_ref().resolution_def(id);
            if d.node == NODE_NONE {
                return TYPE_NONE;
            }
            return self.decl_type_in(d.module, d.node);
        }
        if n.kind == NodeKind::NODE_STRUCT_INITIALIZER {
            if self.tc_lit_generic_alias(n.as_data.struct_initializer.ty).node != NODE_NONE || self.tc_bare_generic_variant(
                id,
            ) {
                return TYPE_NONE;
            }
            let st = self.type_of_type_node(n.as_data.struct_initializer.ty);
            return pick(self.tc_open_generic_struct(st), TYPE_NONE, st);
        }
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Ampersand {
            let inner = self.tc_peek_arg_type(n.as_data.unary.operand);
            if inner == TYPE_NONE {
                return TYPE_NONE;
            }
            return self.ast_mut().intern_type(
                Ty { kind: TYPE_REFERENCE, qualifier: n.as_unary().qualifier as u8, as_data: TyAs { elem: inner } },
            );
        }
        return TYPE_NONE;
    }

    fn tc_arg_self_typed(self: &mut Self, id: NodeId) bool {
        let k = self.ast_ref().at_const(id).kind;
        return k != NodeKind::NODE_CLOSURE && k != NodeKind::NODE_RANGE && !self.tc_is_iface_assoc_call(id) && !self.tc_wants_param_type(
            id,
        );
    }

    pub(module) fn tc_call_method(
        self: &mut Self,
        recv: TypeId,
        bmod: ModuleId,
        bdecl: NodeId,
        name: tok::Span,
        want: TypeId,
        conf: &mut TypeId,
    ) DefId {
        *conf = TYPE_NONE;
        if self.tc_overloaded(bmod, bdecl, name) {
            return self.tc_pick_conf_method(recv, bmod, bdecl, name, want, true, 1, conf);
        }
        let m = self.find_method(bmod, bdecl, name);
        if self.tc_method_applies(recv, m) {
            return m;
        }
        return self.tc_applicable_method(bmod, bdecl, name, recv);
    }

    pub(module) fn tc_pick_conf_method(
        self: &mut Self,
        recv: TypeId,
        bmod: ModuleId,
        bdecl: NodeId,
        name: tok::Span,
        want: TypeId,
        call: bool,
        dot: i32,
        conf: &mut TypeId,
    ) DefId {
        *conf = TYPE_NONE;
        let rs = self.strip(recv);
        let nm = self.source.slice(name.start as usize, name.end as usize);
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        let mut tgp = Defs8 {};
        let mut sa = Tys8 {};
        let mut sn: i32 = 0;
        let agg = self.aggregate_of(rs, &mut tm, &mut td, &mut tgp, &mut sa, &mut sn);
        let mut cm = Cands {};
        let mut cx = Cands {};
        let mut cc = CandTys {};
        let mut n: usize = 0;
        let mut c = self.ext_begin(bmod, bdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let mut ea = Tys8 {};
            let mut eg: i32 = 0;
            if agg || self.tc_ext_is_blanket(e.module, e.node) {
                eg = self.tc_ext_args_for(e.module, e.node, rs, &sa, sn, &mut ea);
                if eg < 0 {
                    continue;
                }
            }
            let ed = self.mod_ast_ref(e.module).ext_extend(e.node);
            let n0 = n;
            let mut over = false;
            for j in 0..ed.items.len {
                let mid = self.mod_ast_ref(e.module).list(ed.items)[j as usize];
                let mn = self.mod_ast_ref(e.module).at_const(mid);
                if mn.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let mname = self.mod_ast_ref(e.module).at_const(self.mod_ast_ref(e.module).ext_name(mid)).as_data.name.text;
                if spans_eq2(self.source, name, self.mod_src(e.module), mname) && self.member_seen(
                    e.module,
                    e.node,
                    self.mod_ast_ref(e.module).ext(mid).function.vis,
                ) {
                    if n == TC_MAX_CANDIDATES {
                        over = true;
                        break;
                    }
                    cm[n] = DefId { module: e.module, node: mid };
                    cx[n] = e;
                    cc[n] = TYPE_NONE;
                    n += 1;
                }
            }
            if n == n0 && !over && ed.interface_type != NODE_NONE {
                let iface = self.mod_ast_ref(e.module).resolution_def(ed.interface_type);
                let d = if iface.node == NODE_NONE {
                    DefId { module: 0, node: NODE_NONE }
                } else {
                    self.find_interface_method(iface.module, iface.node, nm, 0)
                };
                if d.node != NODE_NONE && d.module == iface.module && self.enclosing(
                    d.module,
                    d.node,
                    NodeKind::NODE_INTERFACE,
                ) == iface.node && self.mod_ast_ref(d.module).ext(d.node).function.body != NODE_NONE {
                    if n == TC_MAX_CANDIDATES {
                        over = true;
                    } else {
                        cm[n] = d;
                        cx[n] = e;
                        cc[n] = self.tc_ext_conf(e, iface, &ea[0], eg);
                        n += 1;
                    }
                }
            }
            if over {
                self.err_candidate_budget(name, "");
                break;
            }
        }
        if n == 0 {
            return DefId { module: 0, node: NODE_NONE };
        }
        let mut nh: usize = 0;
        let mut hold = Array::<bool, 32> {};
        for i in 0..n {
            hold[i] = self.ext_bounds_hold_for(rs, cx[i]);
            nh += hold[i] as usize;
        }
        if nh != 0 && nh != n {
            let mut w: usize = 0;
            for i in 0..n {
                if hold[i] {
                    cm[w] = cm[i];
                    cx[w] = cx[i];
                    cc[w] = cc[i];
                    w += 1;
                }
            }
            n = w;
        }
        let k = if n == 1 {
            0
        } else if call {
            self.tc_pick_conf_cand(rs, name, want, dot, &cm, &cx, &cc, n)
        } else {
            self.tc_pick_value_cand(rs, name, want, &cm, &cx, &cc, n)
        };
        if k == TC_MAX_CANDIDATES {
            *conf = TYPE_ERROR;
            return cm[0];
        }
        if nh == 0 && self.enclosing(cm[k].module, cm[k].node, NodeKind::NODE_INTERFACE) != NODE_NONE {
            self.err_method_extend_bounds(name, rs, cm[k]);
            *conf = TYPE_ERROR;
            return cm[k];
        }
        *conf = cc[k];
        if cc[k] == TYPE_NONE && self.enclosing(cm[k].module, cm[k].node, NodeKind::NODE_INTERFACE) == NODE_NONE {
            self.mark(rs);
            self.tc_mark_method_used(cm[k]);
        }
        return cm[k];
    }

    fn tc_pick_conf_cand(
        self: &mut Self,
        recv: TypeId,
        name: tok::Span,
        want: TypeId,
        dot: i32,
        cm: &Cands,
        cx: &Cands,
        cc: &CandTys,
        n: usize,
    ) usize {
        let ca = self.icx.call_args;
        let nargs = ca.len as i32;
        let npeek = pick(ca.len <= 8, ca.len, 8);
        let mut at_ = Tys8 {};
        let mut lc = Lits8 {};
        let mut open: u8 = 0;
        for i in 0..npeek {
            let aid = self.ast_ref().list(ca)[i as usize];
            at_[i as usize] = self.tc_peek_arg_type(aid);
            let an = self.ast_ref().at_const(aid);
            if at_[i as usize] == TYPE_NONE && an.kind == NodeKind::NODE_LITERAL && (an.as_literal().token_type == TokenType::True || an.as_literal().token_type == TokenType::False) {
                at_[i as usize] = Ast::builtin(BuiltinType::BT_BOOL);
            }
            if at_[i as usize] == TYPE_NONE {
                lc[i as usize] = self.tc_peek_lit_class(aid);
                if lc[i as usize] == 0 && self.tc_arg_self_typed(aid) {
                    open = open | 1u8 << i as u8;
                }
            }
        }
        for round in 0..2u32 {
            let mut tied: u32 = 0;
            let mut bs = CandScore {};
            for i in 0..n {
                let c = cm[i];
                let skip = self.mod_ast_ref(c.module).ext(c.node).function.params.len as i32 - nargs;
                if skip != 0 && skip != 1 || skip == 1 && !self.pkg().self_first(c) || dot == 1 && skip != 1 || dot == 0 && skip != 0 {
                    continue;
                }
                let sc = self.tc_score_candidate(recv, c, cc[i], skip, &at_[0], &lc[0], npeek as i32);
                if !sc.viable {
                    continue;
                }
                if tied == 0 || score_better(&sc, &bs) {
                    tied = 1u32 << i as u32;
                    bs = sc;
                } else if !score_better(&bs, &sc) {
                    tied = tied | 1u32 << i as u32;
                }
            }
            if tied == 0 {
                return 0;
            }
            let first = tied.trailing_zeros();
            if (tied & tied - 1) == 0 {
                return first;
            }
            if round == 0 && open != 0 {
                let cta = self.icx.call_targs;
                self.icx.call_args = NodeList { start: 0, len: 0 };
                self.icx.call_targs = NodeList { start: 0, len: 0 };
                let mut bad = false;
                for i in 0..npeek {
                    if (open >> i as u8 & 1) != 0 {
                        let aid = self.ast_ref().list(ca)[i as usize];
                        let t = self.check_expr_w(aid, TYPE_NONE);
                        bad = bad || t == TYPE_ERROR;
                        at_[i as usize] = pick(t == TYPE_ERROR, TYPE_NONE, t);
                    }
                }
                self.icx.call_args = ca;
                self.icx.call_targs = cta;
                self.icx.args_pre = open;
                open = 0;
                if bad {
                    return TC_MAX_CANDIDATES;
                }
                continue;
            }
            if want != TYPE_NONE {
                let mut fit: u32 = 0;
                for i in 0..n {
                    if (tied >> i as u32 & 1) != 0 && self.tc_method_sig(recv, cm[i], cc[i], -1) == want {
                        fit = fit | 1u32 << i as u32;
                    }
                }
                if fit != 0 && (fit & fit - 1) == 0 {
                    return fit.trailing_zeros();
                }
            }
            return self.tc_resolve_tie(recv, name, cm, cx, cc, tied, n);
        }
        panic("a candidate pick decides in its second round");
    }

    fn tc_resolve_tie(
        self: &mut Self,
        recv: TypeId,
        name: tok::Span,
        cm: &Cands,
        cx: &Cands,
        cc: &CandTys,
        tied: u32,
        n: usize,
    ) usize {
        let plain = self.tc_only_plain(cx, tied, n);
        if plain >= 0 {
            return plain as usize;
        }
        let first = tied.trailing_zeros();
        let second = (tied & tied - 1).trailing_zeros();
        if self.tc_dup_conf(cx[first], cx[second]) || self.tc_dup_defs(cx[first], cx[second]) {
            return first;
        }
        self.err_tied_cands(recv, name, cm, cx, cc, first, second);
        return TC_MAX_CANDIDATES;
    }

    fn tc_only_plain(self: &Self, cx: &Cands, tied: u32, n: usize) i32 {
        let mut found: i32 = -1;
        for i in 0..n {
            if (tied >> i as u32 & 1) == 0 {
                continue;
            }
            if self.mod_ast_ref(cx[i].module).ext(cx[i].node).extend_def.interface_type == NODE_NONE {
                if found >= 0 {
                    return -1;
                }
                found = i as i32;
            }
        }
        return found;
    }

    fn tc_pick_value_cand(
        self: &mut Self,
        recv: TypeId,
        name: tok::Span,
        want: TypeId,
        cm: &Cands,
        cx: &Cands,
        cc: &CandTys,
        n: usize,
    ) usize {
        let mut fit: u32 = 0;
        for i in 0..n {
            if want != TYPE_NONE && self.tc_method_fn_type(recv, cm[i], cc[i]) == want {
                fit = fit | 1u32 << i as u32;
            }
        }
        if fit != 0 && (fit & fit - 1) == 0 {
            return fit.trailing_zeros();
        }
        let all = if n >= 32 {
            0xFFFFFFFFu32
        } else {
            (1u32 << n as u32) - 1
        };
        let tied = pick(fit == 0, all, fit);
        return self.tc_resolve_tie(recv, name, cm, cx, cc, tied, n);
    }

    fn tc_dup_conf(self: &Self, e1: DefId, e2: DefId) bool {
        let k1 = dup_conf_key(self.mod_ast_ref(e1.module), e1.node);
        let k2 = dup_conf_key(self.mod_ast_ref(e2.module), e2.node);
        return k1.iface.node != NODE_NONE && k1.iface.module == k2.iface.module && k1.iface.node == k2.iface.node && k1.tgt.module == k2.tgt.module && k1.tgt.node == k2.tgt.node;
    }

    fn tc_method_fn_type(self: &mut Self, recv: TypeId, c: DefId, conf: TypeId) TypeId {
        let f = self.mod_ast_ref(c.module).ext(c.node).function;
        if f.returns.len > 1 || f.returns.len + f.params.len > 8 {
            return TYPE_NONE;
        }
        let mut slots = Tys8 {};
        if f.returns.len == 1 {
            slots[0] = self.tc_method_sig(recv, c, conf, -1);
        }
        for i in 0..f.params.len {
            slots[(f.returns.len + i) as usize] = self.tc_method_sig(recv, c, conf, i as i32);
        }
        return self.ast_mut().intern_fn_sig(&slots, f.returns.len, f.params.len, false, 0);
    }

    @cold
    fn err_tied_cands(
        self: &mut Self,
        recv: TypeId,
        name: tok::Span,
        cm: &Cands,
        cx: &Cands,
        cc: &CandTys,
        first: usize,
        second: usize,
    ) {
        if cc[first] != TYPE_NONE && cm[first].node == cm[second].node && cm[first].module == cm[second].module {
            let iface = self.enclosing(cm[first].module, cm[first].node, NodeKind::NODE_INTERFACE);
            let isp = self.mod_ast_ref(cm[first].module).at_const(self.mod_ast_ref(cm[first].module).ext_name(iface)).as_data.name.text;
            let tb = self.type_str(recv);
            self.errors.emit_span(
                dc::AMBIGUOUS_CALL_CONFORMS_SEVERAL_ARGUMENTS_FIT,
                name,
                format(
                    "ambiguous call to '{}': '{}' conforms to '{}' with several arguments that fit",
                    diag::span_str(self.source, name.start, name.end),
                    tb.as_str(),
                    diag::span_str(self.mod_src(cm[first].module), isp.start, isp.end),
                ),
            );
            if cx[first].node == cm[first].node && cx[first].module == cm[first].module {
                self.note_conformances(recv, DefId { module: cm[first].module, node: iface });
            } else {
                self.note_decl_site("the first candidate conformance is declared here", cx[first]);
                self.note_decl_site("the second candidate conformance is declared here", cx[second]);
            }
            return;
        }
        self.err_ambiguous_candidates(
            name,
            "",
            pick(cc[first] == TYPE_NONE && self.tc_is_own(cm[first]), cm[first], cx[first]),
            pick(cc[second] == TYPE_NONE && self.tc_is_own(cm[second]), cm[second], cx[second]),
        );
    }

    pub(module) fn tc_dflt_subst(self: &mut Self, id: NodeId, callee_id: NodeId, sp: &mut Defs8, sv: &mut Tys8, n: i32) i32 {
        let dc = switch self.dflt_conf.get(&self.ast_ref().at_const(callee_id).as_data.member.member) {
            Some(v) => *v,
            None => TYPE_NONE,
        };
        if dc == TYPE_NONE {
            return n;
        }
        let di = *self.ast_ref().instance(self.type_at(dc).as_data.inst);
        let iface = DefId { module: di.module, node: di.decl };
        let mut k: u32 = 0;
        let mut ns = n;
        while k < di.n as u32 && ns < 8 {
            let gid = self.tc_gen_slot(iface, k);
            if gid == NODE_NONE {
                break;
            }
            sp[ns as usize] = DefId { module: iface.module, node: gid };
            sv[ns as usize] = di.args[k as usize];
            ns += 1;
            k += 1;
        }
        self.ast_mut().set_bound_call(id, dc);
        return ns;
    }

    pub(module) const fn tc_is_callee(self: &Self, id: NodeId) bool {
        let c = self.icx.callee_node;
        if c == id || c == NODE_NONE {
            return c == id;
        }
        let cn = self.ast_ref().at_const(c);
        return cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION && cn.as_data.specialization.expression == id;
    }

    pub(module) fn tc_iface_path_impl(self: &mut Self, mem: NodeId, iface: DefId, mname: tok::Span, expected: TypeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let nm = self.source.slice(mname.start as usize, mname.end as usize);
        let im = self.find_interface_method(iface.module, iface.node, nm, 0);
        if im.node == NODE_NONE || !self.tc_takes_self(im) {
            return none;
        }
        let ca = self.icx.call_args;
        let a0 = self.ast_ref().list(ca)[0];
        let mut at = self.ast_ref().type_of(a0);
        if (self.icx.args_pre & 1) == 0 {
            let cta = self.icx.call_targs;
            self.icx.call_args = NodeList { start: 0, len: 0 };
            self.icx.call_targs = NodeList { start: 0, len: 0 };
            at = self.check_expr_w(a0, TYPE_NONE);
            self.icx.call_args = ca;
            self.icx.call_targs = cta;
            self.icx.args_pre = self.icx.args_pre | 1;
        }
        let rt = self.strip(at);
        if untyped(rt) {
            return none;
        }
        let y = *self.type_at(rt);
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut bi = DefId { module: 0, node: NODE_NONE };
            let bm = self.find_bound_method(y.module, y.as_data.decl, mname, &mut bi);
            if bm.node != NODE_NONE {
                return bm;
            }
            return self.tc_blanket_iface_method(rt, iface, nm);
        }
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        let mut ta = Tys8 {};
        let mut tn: i32 = 0;
        let mut gp = Defs8 {};
        if y.kind == TypeKind::TYPE_BUILTIN {
            tmod = self.pkg().core_module;
            tdecl = self.pkg().builtin_decl(y.builtin());
        } else if !self.aggregate_of(rt, &mut tmod, &mut tdecl, &mut gp, &mut ta, &mut tn) {
            return none;
        }
        let mut pick_m = none;
        let mut pick_c = TYPE_NONE;
        let mut hits: u32 = 0;
        let mut matched = false;
        let mut c = self.ext_begin(tmod, tdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let itn = self.mod_ast_ref(e.module).ext(e.node).extend_def.interface_type;
            if itn == NODE_NONE {
                continue;
            }
            let tr = self.mod_ast_ref(e.module).resolution_def(itn);
            let mut ea = Tys8 {};
            let en = if tr.module == iface.module && tr.node == iface.node {
                self.tc_ext_args_for(e.module, e.node, rt, &ta, tn, &mut ea)
            } else {
                -1
            };
            if en < 0 {
                continue;
            }
            let own = self.tc_ext_method(e, nm);
            if own.node == NODE_NONE && self.mod_ast_ref(im.module).ext(im.node).function.body == NODE_NONE {
                continue;
            }
            let conf = self.tc_ext_conf(e, iface, &ea[0], en);
            let ret = if own.node != NODE_NONE {
                self.tc_method_ret(rt, own)
            } else {
                self.tc_method_sig(rt, im, conf, -1)
            };
            let fits = expected != TYPE_NONE && ret == self.strip(expected);
            if hits == 0 || fits && !matched {
                pick_m = pick(own.node != NODE_NONE, own, im);
                pick_c = pick(own.node != NODE_NONE, TYPE_NONE, conf);
            }
            matched = matched || fits;
            hits += 1;
        }
        if pick_m.node == NODE_NONE {
            return none;
        }
        if hits > 1 && !matched {
            let tb = self.type_str(rt);
            let isp = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(iface.node)).as_data.name.text;
            self.errors.emit_span(
                dc::AMBIGUOUS_CALL_CONFORMS_SEVERAL_ARGUMENTS_FIT,
                mname,
                format(
                    "ambiguous call to '{}': '{}' conforms to '{}' with several arguments that fit",
                    nm,
                    tb.as_str(),
                    diag::span_str(self.mod_src(iface.module), isp.start, isp.end),
                ),
            );
            self.errors.note(format("annotate the expected result type to choose the conformance"));
            return none;
        }
        if pick_m.module != im.module || pick_m.node != im.node {
            self.tc_mark_method_used(pick_m);
        } else if pick_c != TYPE_NONE {
            self.dflt_conf.insert(mem, pick_c);
        }
        return pick_m;
    }

    pub(module) const fn tc_takes_self(self: &Self, md: DefId) bool {
        return self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION && self.pkg().self_first(
            md,
        );
    }

    pub(module) const fn tc_self_path(self: &Self, id: NodeId) bool {
        let a = self.ast_ref();
        let o = a.at_const(id).as_data.member.object;
        return a.at_const(o).kind == NodeKind::NODE_IDENTIFIER && span_is(
            self.source,
            a.at_const(o).as_data.name.text,
            "Self",
        );
    }

    pub(module) fn tc_overloaded(self: &mut Self, m: ModuleId, decl: NodeId, name: tok::Span) bool {
        if self.find_default_method(m, decl, name).node != NODE_NONE {
            return true;
        }
        let mut cands = Cands {};
        return self.find_method_all(m, decl, name, "", &mut cands) > 1;
    }

    pub(module) fn tc_is_own(self: &Self, d: DefId) bool {
        return self.enclosing(d.module, d.node, NodeKind::NODE_INTERFACE) == NODE_NONE;
    }

    fn tc_ext_conf(self: &mut Self, e: DefId, iface: DefId, ea: *const TypeId, eg: i32) TypeId {
        let ig = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.generics.len;
        if ig == 0 || ig > 8 {
            return TYPE_NONE;
        }
        let ed = self.mod_ast_ref(e.module).ext_extend(e.node);
        let mut ita = Tys8 {};
        if self.tc_path_args(e.module, ed.interface_type, iface, &mut ita) as u32 < ig {
            return TYPE_NONE;
        }
        let mut sp = Defs8 {};
        for k in 0..eg {
            sp[k as usize] = DefId { module: e.module, node: self.mod_ast_ref(e.module).list(ed.generics)[k as usize] };
        }
        for k in 0..ig {
            ita[k as usize] = self.subst_type(ita[k as usize], &sp[0], ea, eg);
        }
        return self.ast_mut().intern_dyn(
            iface.module,
            iface.node,
            ita.as_slice()[0..ig as usize],
            TypeQualifier::TYPE_QUAL_NONE as u8,
        );
    }

    fn tc_conf_subst(self: &mut Self, conf: TypeId, t: TypeId) TypeId {
        if conf == TYPE_NONE || t == TYPE_NONE {
            return t;
        }
        let di = *self.ast_ref().instance(self.type_at(conf).as_data.inst);
        let iface = DefId { module: di.module, node: di.decl };
        let mut sp = Defs8 {};
        let mut sv = Tys8 {};
        let mut k: u32 = 0;
        while k < di.n as u32 && k < 8 {
            sp[k as usize] = DefId { module: iface.module, node: self.tc_gen_slot(iface, k) };
            sv[k as usize] = di.args[k as usize];
            k += 1;
        }
        return self.subst_type(t, &sp[0], &sv[0], k as i32);
    }

    const fn op_iface_name(m: str) str<'static> {
        return switch m {
            "add" => "Add",
            "sub" => "Sub",
            "mul" => "Mul",
            "div" => "Div",
            "rem" => "Rem",
            "bit_and" => "BitAnd",
            "bit_or" => "BitOr",
            "bit_xor" => "BitXor",
            "shl" => "Shl",
            "shr" => "Shr",
            "bit_not" => "BitNot",
            "neg" => "Neg",
            _ => "",
        };
    }

    fn tc_op_conf(self: &Self, c: DefId, m: str) bool {
        let ifn = TypeChecker::op_iface_name(m);
        if ifn.len() == 0 {
            return false;
        }
        let ext = self.enclosing(c.module, c.node, NodeKind::NODE_EXTEND);
        if ext == NODE_NONE {
            return false;
        }
        let it = self.mod_ast_ref(c.module).ext(ext).extend_def.interface_type;
        return it != NODE_NONE && self.is_prelude_iface(self.mod_ast_ref(c.module).resolution_def(it), ifn);
    }

    fn tc_op_conf_among(self: &Self, cands: &Cands, n: i32, m: str) bool {
        for i in 0..n {
            if self.tc_op_conf(cands[i as usize], m) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn tc_op_method_cstr(self: &mut Self, m0: ModuleId, decl: NodeId, m: str) DefId {
        let mut cands = Cands {};
        let n = self.find_method_all(m0, decl, tok::Span::empty(), m, &mut cands);
        if n as usize <= TC_MAX_CANDIDATES {
            for i in 0..n {
                if self.tc_op_conf(cands[i as usize], m) {
                    return cands[i as usize];
                }
            }
        }
        return self.find_method_cstr(m0, decl, m);
    }

    pub(module) fn tc_pick_by_args(
        self: &mut Self,
        m: ModuleId,
        decl: NodeId,
        name: tok::Span,
        lit: str,
        recv: TypeId,
        first: DefId,
        args: *const TypeId,
        lits: *const u8,
        nargs: i32,
        report: bool,
        tie: &mut bool,
    ) DefId {
        let mut cands = Cands {};
        let n = self.find_method_all(m, decl, name, lit, &mut cands);
        if n < 2 {
            return first;
        }
        if n as usize > TC_MAX_CANDIDATES {
            self.err_candidate_budget(name, lit);
            return first;
        }
        let mut best = DefId { module: 0, node: NODE_NONE };
        let mut best2 = DefId { module: 0, node: NODE_NONE };
        let mut bs = CandScore {};
        let mut have = false;
        let op_only = self.tc_op_conf_among(&cands, n, lit);
        for i in 0..n {
            let c = cands[i as usize];
            if op_only && !self.tc_op_conf(c, lit) {
                continue;
            }
            if !self.tc_method_applies(recv, c) || recv != TYPE_NONE && !self.method_extend_bounds_hold(
                self.strip(recv),
                c,
            ) {
                continue;
            }
            let np = self.mod_ast_ref(c.module).ext(c.node).function.params.len as i32;
            let skip = np - nargs;
            if skip != 0 && skip != 1 || skip == 1 && !self.pkg().self_first(c) {
                continue;
            }
            let sc = self.tc_score_candidate(recv, c, TYPE_NONE, skip, args, lits, nargs);
            if !sc.viable {
                continue;
            }
            if !have || score_better(&sc, &bs) {
                best = c;
                best2 = DefId { module: 0, node: NODE_NONE };
                bs = sc;
                have = true;
            } else if !score_better(&bs, &sc) && (c.module != best.module || c.node != best.node) {
                best2 = c;
            }
        }
        if have && best2.node != NODE_NONE && !self.tc_dup_defs(
            DefId { module: best.module, node: self.enclosing(best.module, best.node, NodeKind::NODE_EXTEND) },
            DefId { module: best2.module, node: self.enclosing(best2.module, best2.node, NodeKind::NODE_EXTEND) },
        ) {
            *tie = true;
            if report {
                self.err_ambiguous_candidates(name, lit, best, best2);
            }
            return first;
        }
        if have && best.node != NODE_NONE {
            self.mark(recv);
            self.tc_mark_method_used(best);
            return best;
        }
        return first;
    }

    fn tc_score_candidate(
        self: &mut Self,
        recv: TypeId,
        c: DefId,
        conf: TypeId,
        skip: i32,
        args: *const TypeId,
        lits: *const u8,
        nargs: i32,
    ) CandScore {
        let gens = self.mod_ast_ref(c.module).ext(c.node).function.generics;
        let mut sc = CandScore { viable: true };
        let tas = self.icx.call_targs;
        let nt = self.tc_targ_count(tas);
        if nt > gens.len {
            sc.viable = false;
            return sc;
        }
        let mut prm = Defs8 {};
        let mut g: i32 = 0;
        while g < 8 && g as u32 < gens.len {
            prm[g as usize] = DefId { module: c.module, node: self.mod_ast_ref(c.module).list(gens)[g as usize] };
            g += 1;
        }
        let ext = self.enclosing(c.module, c.node, NodeKind::NODE_EXTEND);
        if recv == TYPE_NONE && ext != NODE_NONE {
            let eg = self.mod_ast_ref(c.module).ext(ext).extend_def.generics;
            let mut k: u32 = 0;
            while g < 8 && k < eg.len {
                prm[g as usize] = DefId { module: c.module, node: self.mod_ast_ref(c.module).list(eg)[k as usize] };
                g += 1;
                k += 1;
            }
        } else if ext != NODE_NONE && self.tc_ext_keyed(c.module, ext) {
            let eg = self.mod_ast_ref(c.module).ext(ext).extend_def.generics;
            let epat = self.tc_ext_pattern(c.module, ext);
            let free = ext_free_params(self.ast_ref(), epat, self.mod_ast_ref(c.module), c.module, ext);
            let mut k: u32 = 0;
            while g < 8 && k < eg.len {
                if k < 64 && (free >> k as u64 & 1u64) != 0 {
                    prm[g as usize] = DefId { module: c.module, node: self.mod_ast_ref(c.module).list(eg)[k as usize] };
                    g += 1;
                }
                k += 1;
            }
        }
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if g > 0 {
            let mark = self.icx.sv.probe_begin();
            for k in 0..g {
                let _ = self.icx.sv.map_param(
                    prm[k as usize],
                    self.mod_ast_ref(c.module).ext_gparam(prm[k as usize].node).is_const,
                );
            }
            let mut k: u32 = 0;
            let mut i: u32 = 0;
            while i < tas.len && k < gens.len && k < 8 {
                let tid = self.ast_ref().list(tas)[i as usize];
                i += 1;
                if self.ast_ref().at_const(tid).kind == NodeKind::NODE_LIFETIME {
                    continue;
                }
                let at = self.tc_slot_const(mark.base + k, self.ast_ref().type_of(tid));
                if at != TYPE_NONE {
                    self.icx.sv.s_explicit(mark.base + k, at);
                }
                k += 1;
            }
            for j in 0..nargs {
                let at = unsafe args[j as usize];
                if at != TYPE_NONE {
                    let mut pt0 = self.tc_method_sig(recv, c, conf, j + skip);
                    if pt0 != TYPE_NONE && self.type_at(pt0).kind == TypeKind::TYPE_REFERENCE && self.type_at(at).kind != TypeKind::TYPE_REFERENCE {
                        pt0 = self.type_at(pt0).as_data.elem;
                    }
                    self.tc_infer_ev(pt0, at, true);
                }
            }
            for k in 0..g {
                ga[k as usize] = self.icx.sv.s_resolve(mark.base + k as u32, it_conv_join);
                if ga[k as usize] == TYPE_NONE {
                    sc.gdef += 1;
                }
                gn += 1;
            }
            self.icx.sv.probe_end(&mark);
        }
        for j in 0..nargs {
            let mut pt = self.tc_method_sig(recv, c, conf, j + skip);
            if gn > 0 && pt != TYPE_NONE {
                pt = self.subst_type(pt, &prm[0], &ga[0], gn);
            }
            self.tc_score_param(&mut sc, pt, unsafe args[j as usize], unsafe lits[j as usize]);
        }
        return sc;
    }

    const fn tc_heads_meet(self: &Self, p: TypeId, a: TypeId) bool {
        let py = *self.type_at(p);
        let ay = *self.type_at(a);
        if py.kind != ay.kind {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE || py.kind == TypeKind::TYPE_DYN {
            let pi = *self.ast_ref().instance(py.as_data.inst);
            let ai = *self.ast_ref().instance(ay.as_data.inst);
            return pi.module == ai.module && pi.decl == ai.decl;
        }
        if py.kind == TypeKind::TYPE_STRUCT || py.kind == TypeKind::TYPE_ENUM {
            return py.module == ay.module && py.as_data.decl == ay.as_data.decl;
        }
        return true;
    }

    fn tc_open_types_meet(self: &Self, p: TypeId, a: TypeId, depth: i32) bool {
        if p == a {
            return true;
        }
        if depth > BOUND_MAX_DEPTH {
            return true;
        }
        let py = *self.type_at(p);
        let ay = *self.type_at(a);
        if py.kind == TypeKind::TYPE_GENERIC || ay.kind == TypeKind::TYPE_GENERIC || py.kind == TypeKind::TYPE_CONST_EXPR || ay.kind == TypeKind::TYPE_CONST_EXPR {
            return true;
        }
        if !self.tc_heads_meet(p, a) {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE {
            let pi = *self.ast_ref().instance(py.as_data.inst);
            let ai = *self.ast_ref().instance(ay.as_data.inst);
            if pi.n != ai.n {
                return false;
            }
            for i in 0..pi.n {
                if !self.tc_open_types_meet(pi.args[i as usize], ai.args[i as usize], depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER || py.kind == TypeKind::TYPE_SLICE {
            return py.qualifier == ay.qualifier && self.tc_open_types_meet(py.as_data.elem, ay.as_data.elem, depth + 1);
        }
        if py.kind == TypeKind::TYPE_CONST {
            return false;
        }
        return !self.ast_ref().type_concrete(p) || !self.ast_ref().type_concrete(a);
    }

    const fn tc_peel_ref(self: &Self, t: TypeId) TypeId {
        let y = self.type_at(t);
        return pick(y.kind == TypeKind::TYPE_REFERENCE, y.as_data.elem, t);
    }

    fn tc_score_param(self: &mut Self, sc: &mut CandScore, pt0: TypeId, at: TypeId, lc: u8) {
        let mut pt = pt0;
        if pt == TYPE_NONE {
            return;
        }
        if self.tc_infer_ty_open(pt) {
            if at == TYPE_NONE {
                if lc != 0 && self.type_at(self.tc_peel_ref(pt)).kind != TypeKind::TYPE_GENERIC {
                    sc.viable = false;
                }
                return;
            }
            let pe = self.tc_peel_ref(pt);
            let ae = self.tc_peel_ref(at);
            if pt == at {
                sc.exact += 1;
            } else if pe == ae {
                sc.radj += 1;
            } else if self.type_at(pe).kind == TypeKind::TYPE_GENERIC != (self.type_at(ae).kind == TypeKind::TYPE_GENERIC) {
                sc.viable = false;
            } else if self.type_at(pe).kind != TypeKind::TYPE_GENERIC && !self.tc_open_types_meet(pe, ae, 0) {
                sc.viable = false;
            }
            return;
        }
        if at != TYPE_NONE {
            if pt == at {
                sc.exact += 1;
                return;
            }
            let p = *self.type_at(pt);
            let v = *self.type_at(at);
            if p.kind == TypeKind::TYPE_REFERENCE && p.as_data.elem == at {
                sc.radj += 1;
                return;
            }
            if v.kind == TypeKind::TYPE_REFERENCE && v.as_data.elem == pt {
                sc.radj += 1;
                return;
            }
            if p.kind == TypeKind::TYPE_REFERENCE && v.kind == TypeKind::TYPE_REFERENCE && p.as_data.elem == v.as_data.elem {
                sc.radj += 1;
                return;
            }
            if it_conv_join(self.ast, at, pt) || self.tc_view_method(at, pt).node != NODE_NONE {
                sc.conv += 1;
                return;
            }
            sc.viable = false;
            return;
        }
        if lc != 0 && self.type_at(pt).kind == TypeKind::TYPE_REFERENCE {
            pt = self.type_at(pt).as_data.elem;
            sc.radj += 1;
        }
        if lc == 1 {
            let p = *self.type_at(pt);
            if p.kind == TypeKind::TYPE_BUILTIN && bt_is_int(p.builtin()) {
                if p.builtin() == BuiltinType::BT_I32 {
                    sc.exact += 1;
                } else {
                    sc.litd += 1;
                }
                return;
            }
            if p.kind == TypeKind::TYPE_BUILTIN && (bt_is_float(p.builtin()) || bt_is_complex(p.builtin())) {
                sc.litd += 1;
                return;
            }
            sc.viable = false;
            return;
        }
        if lc == 2 {
            let p = *self.type_at(pt);
            if p.kind == TypeKind::TYPE_BUILTIN && (bt_is_float(p.builtin()) || bt_is_complex(p.builtin())) {
                if p.builtin() == BuiltinType::BT_F32 {
                    sc.exact += 1;
                } else {
                    sc.litd += 1;
                }
                return;
            }
            sc.viable = false;
            return;
        }
    }

    @cold
    fn err_ambiguous_candidates(self: &mut Self, name: tok::Span, lit: str, a1: DefId, a2: DefId) {
        let nm = if lit.len() != 0 {
            lit
        } else {
            self.source.slice(name.start as usize, name.end as usize)
        };
        self.errors.emit_span(
            dc::AMBIGUOUS_CALL_TWO_CANDIDATES_FIT_EQUALLY,
            name,
            format("ambiguous call: two candidates for '{}' fit equally well", nm),
        );
        self.note_decl_site("the first candidate is declared here", a1);
        self.note_decl_site("the second candidate is declared here", a2);
        self.errors.note(format("qualify the call or adjust an argument so one candidate is a strictly better fit"));
    }

    @cold
    pub(module) fn note_decl_site(self: &mut Self, what: str, d: DefId) {
        let sp = self.tc_decl_site(d);
        let site = diag::render_site(
            self.mod_src(d.module),
            &self.pkg().modules[d.module as usize].file,
            sp.start,
            sp.end - sp.start,
        );
        self.errors.note(format("{}\n{}", what, site.as_str()));
    }

    fn tc_decl_site(self: &Self, d: DefId) tok::Span {
        let n = self.mod_ast_ref(d.module).at_const(d.node);
        let mut sp = n.span;
        if n.kind == NodeKind::NODE_FUNCTION && self.mod_ast_ref(d.module).ext(d.node).function.body != NODE_NONE {
            sp.end = self.mod_ast_ref(d.module).at_const(self.mod_ast_ref(d.module).ext(d.node).function.body).span.start;
        } else if n.kind == NodeKind::NODE_EXTEND && self.mod_ast_ref(d.module).ext(d.node).extend_def.interface_type != NODE_NONE {
            sp.end = self.mod_ast_ref(d.module).at_const(
                self.mod_ast_ref(d.module).ext(d.node).extend_def.interface_type,
            ).span.end;
        }
        let src = self.mod_src(d.module);
        let mut e = sp.start;
        while e < sp.end && src[e as usize] != b'\n' {
            e += 1;
        }
        while e > sp.start && (src[(e - 1) as usize] <= b' ' || src[(e - 1) as usize] == b'{') {
            e -= 1;
        }
        sp.end = e;
        return sp;
    }

    @cold
    pub(module) fn note_conformances(self: &mut Self, self_ty: TypeId, iface: DefId) {
        let y = *self.type_at(self_ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            self.note_decl_site("the bounds are declared here", DefId { module: y.module, node: y.as_data.decl });
            return;
        }
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        if y.kind == TypeKind::TYPE_BUILTIN {
            tm = self.pkg().core_module;
            td = self.pkg().builtin_decl(y.builtin());
        } else if !self.aggregate_decl(self_ty, &mut tm, &mut td) {
            return;
        }
        let mut c = self.ext_begin(tm, td);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                return;
            }
            let it = self.mod_ast_ref(e.module).ext(e.node).extend_def.interface_type;
            if it == NODE_NONE {
                continue;
            }
            let d = self.mod_ast_ref(e.module).resolution_def(it);
            if d.module == iface.module && d.node == iface.node {
                self.note_decl_site("a conformance is declared here", e);
            }
        }
    }

    @cold
    fn err_candidate_budget(self: &mut Self, name: tok::Span, lit: str) {
        let nm = if lit.len() != 0 {
            lit
        } else {
            self.source.slice(name.start as usize, name.end as usize)
        };
        self.errors.emit_span(
            dc::CANDIDATE_LIMIT_WAS_EXCEEDED_QUALIFY_CALL,
            name,
            format("the candidate limit ({}) for '{}' was exceeded; qualify the call explicitly", TC_MAX_CANDIDATES, nm),
        );
    }

    pub(module) fn find_method_cstr(self: &mut Self, m: ModuleId, decl: NodeId, lit: str) DefId {
        return self.find_method_impl(m, decl, tok::Span::empty(), lit);
    }

    pub(module) fn find_assoc_const(
        self: &mut Self,
        m: ModuleId,
        decl: NodeId,
        name: tok::Span,
        inst: TypeId,
        want: TypeId,
        amb: &mut bool,
    ) DefId {
        *amb = false;
        let mut cs = Defs8 {};
        let n = self.tc_assoc_consts(
            self.cur_module(),
            m,
            decl,
            self.source.slice(name.start as usize, name.end as usize),
            &mut cs,
        );
        if n > cs.len() {
            self.err_candidate_budget(name, "");
            *amb = true;
            return DefId { module: 0, node: NODE_NONE };
        }
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if inst != TYPE_NONE && self.aggregate_of(inst, &mut tm, &mut td, &mut gp, &mut ga, &mut gn) {
            for i in 0..n {
                let ext = self.enclosing(cs[i].module, cs[i].node, NodeKind::NODE_EXTEND);
                let mut ea = Tys8 {};
                if self.tc_ext_args(cs[i].module, ext, &ga, gn, &mut ea) >= 0 {
                    return cs[i];
                }
            }
            return DefId { module: 0, node: NODE_NONE };
        }
        let mut fit: u32 = 0;
        for i in 0..n {
            if want != TYPE_NONE && self.decl_type_in(cs[i].module, cs[i].node) == want {
                fit = fit | 1u32 << i as u32;
            }
        }
        if n > 1 && fit != 0 && (fit & fit - 1) == 0 {
            return cs[fit.trailing_zeros()];
        }
        let x0 = DefId { module: cs[0].module, node: self.enclosing(cs[0].module, cs[0].node, NodeKind::NODE_EXTEND) };
        for i in 1..n {
            let xi = DefId {
                module: cs[i].module,
                node: self.enclosing(cs[i].module, cs[i].node, NodeKind::NODE_EXTEND),
            };
            if !self.tc_dup_defs(x0, xi) {
                *amb = true;
            }
        }
        return cs[0];
    }

    pub(module) fn tc_assoc_consts(self: &mut Self, wm: ModuleId, m: ModuleId, decl: NodeId, name: str, out: &mut Defs8) usize {
        let mut n: usize = 0;
        let mut c = self.ext_begin(m, decl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE || n > out.len() {
                break;
            }
            let sm = e.module;
            let ms = self.mod_ast_ref(sm).ext(e.node).extend_def.items;
            for j in 0..ms.len {
                let cid = self.mod_ast_ref(sm).list(ms)[j as usize];
                let cn = self.mod_ast_ref(sm).at_const(cid);
                if cn.kind != NodeKind::NODE_CONST {
                    continue;
                }
                let cs = self.mod_ast_ref(sm).at_const(cn.as_data.const_def.name).as_data.name.text;
                if n <= out.len() && self.mod_src(sm).slice(cs.start as usize, cs.end as usize) == name && (sm == wm || self.member_seen(
                    sm,
                    e.node,
                    cn.as_data.const_def.vis,
                )) {
                    if n < out.len() {
                        out[n] = DefId { module: sm, node: cid };
                    }
                    n += 1;
                }
            }
        }
        return n;
    }

    pub(module) fn tc_ext_iface(self: &Self, m: ModuleId, ext: NodeId) DefId {
        let a = self.mod_ast_ref(m);
        let itn = a.ext(ext).extend_def.interface_type;
        if itn == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.resolution_def(itn);
    }

    pub(module) fn find_extend_as(self: &mut Self, tmod: ModuleId, tdecl: NodeId, iface: DefId, imod: &mut ModuleId) NodeId {
        let mut c = self.ext_begin(tmod, tdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let tr = self.tc_ext_iface(e.module, e.node);
            if tr.node != NODE_NONE && tr.module == iface.module && tr.node == iface.node {
                *imod = e.module;
                return e.node;
            }
        }
        return NODE_NONE;
    }

    pub(module) fn tc_conform_ext(
        self: &mut Self,
        tmod: ModuleId,
        tdecl: NodeId,
        iface: DefId,
        self_ty: TypeId,
        ta: &Tys8,
        tn: i32,
        imod: &mut ModuleId,
        ea: &mut Tys8,
        en: &mut i32,
    ) NodeId {
        return self.tc_conform_ext_args(
            tmod,
            tdecl,
            iface,
            ta,
            tn,
            self_ty,
            EMPTY_TYS.as_slice()[0..0],
            0,
            imod,
            ea,
            en,
        );
    }

    pub(module) fn tc_conform_ext_args(
        self: &mut Self,
        tmod: ModuleId,
        tdecl: NodeId,
        iface: DefId,
        ta: &Tys8,
        tn: i32,
        self_ty: TypeId,
        wa: []TypeId,
        skip: i32,
        imod: &mut ModuleId,
        ea: &mut Tys8,
        en: &mut i32,
    ) NodeId {
        let mut left = skip;
        let mut c = self.ext_begin(tmod, tdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let tr = self.tc_ext_iface(e.module, e.node);
            if tr.node == NODE_NONE || tr.module != iface.module || tr.node != iface.node {
                continue;
            }
            let g = self.tc_ext_args_for(e.module, e.node, self_ty, ta, tn, ea);
            if g >= 0 && (wa.len() == 0 || self.tc_conf_args_match(e.module, e.node, iface, ea, g, self_ty, wa)) {
                if left > 0 {
                    left -= 1;
                    continue;
                }
                *imod = e.module;
                *en = g;
                return e.node;
            }
        }
        return NODE_NONE;
    }

    pub(module) fn tc_find_iface_item(
        self: &Self,
        m: ModuleId,
        iface: NodeId,
        name: str,
        assoc: bool,
        depth: i32,
        max_depth: i32,
    ) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if iface == NODE_NONE || depth > max_depth {
            return none;
        }
        let a = self.mod_ast_ref(m);
        if a.at_const(iface).kind != NodeKind::NODE_INTERFACE {
            return none;
        }
        let items = a.ext(iface).interface_def.items;
        for i in 0..items.len {
            let mid = a.list(items)[i as usize];
            let mn = a.at_const(mid);
            let nnode = if assoc {
                if mn.kind != NodeKind::NODE_TYPE_ALIAS || mn.as_data.type_alias.ty != NODE_NONE {
                    continue;
                }
                mn.as_data.type_alias.name
            } else {
                if mn.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                a.ext_name(mid)
            };
            let nt = a.at_const(nnode).as_data.name.text;
            if self.mod_src(m).slice(nt.start as usize, nt.end as usize) == name {
                return DefId { module: m, node: mid };
            }
        }
        let bounds = a.ext(iface).interface_def.bounds;
        for i in 0..bounds.len {
            let sb = a.resolution_def(a.list(bounds)[i as usize]);
            if sb.node != NODE_NONE {
                let r = self.tc_find_iface_item(sb.module, sb.node, name, assoc, depth + 1, max_depth);
                if r.node != NODE_NONE {
                    return r;
                }
            }
        }
        return none;
    }

    pub(module) fn find_interface_method(self: &Self, m: ModuleId, iface: NodeId, name: str, depth: i32) DefId {
        return self.tc_find_iface_item(m, iface, name, false, depth, 8);
    }

    pub(module) fn tc_default_applies(self: &mut Self, recv: TypeId, tmod: ModuleId, tdecl: NodeId, dm: DefId) bool {
        let mut gm: ModuleId = 0;
        let mut gd = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(recv), &mut gm, &mut gd, &mut gp, &mut ga, &mut gn) {
            return true;
        }
        let nsp = self.mod_ast_ref(dm.module).at_const(self.mod_ast_ref(dm.module).ext_name(dm.node)).as_data.name.text;
        let mname = self.mod_src(dm.module).slice(nsp.start as usize, nsp.end as usize);
        let mut ea = Tys8 {};
        let mut c = self.ext_begin(tmod, tdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let iff = self.tc_ext_iface(e.module, e.node);
            if iff.node == NODE_NONE {
                continue;
            }
            let mth = self.find_interface_method(iff.module, iff.node, mname, 0);
            if mth.module == dm.module && mth.node == dm.node && self.tc_ext_args_for(
                e.module,
                e.node,
                self.strip(recv),
                &ga,
                gn,
                &mut ea,
            ) >= 0 {
                return true;
            }
        }
        return false;
    }

    pub(module) fn find_default_method(self: &mut Self, tmod: ModuleId, tdecl: NodeId, name: tok::Span) DefId {
        return self.find_default_method_cstr(tmod, tdecl, self.source.slice(name.start as usize, name.end as usize));
    }
    pub(module) fn find_default_method_cstr(self: &mut Self, tmod: ModuleId, tdecl: NodeId, mname: str<'a>) DefId {
        let mq = MQKey { m: tmod, decl: tdecl, kind: 2, name: mname };
        switch self.method_memo.get(&mq) {
            Some(v) => {
                return DefId { module: (*v >> 32) as ModuleId, node: (*v) as NodeId };
            },
            None => {},
        }
        let mut r = DefId { module: 0, node: NODE_NONE };
        let mut c = self.ext_begin(tmod, tdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let iff = self.tc_ext_iface(e.module, e.node);
            if iff.node != NODE_NONE {
                let mth = self.find_interface_method(iff.module, iff.node, mname, 0);
                if mth.node != NODE_NONE && self.mod_ast_ref(mth.module).ext(mth.node).function.body != NODE_NONE {
                    r = mth;
                    break;
                }
            }
        }
        self.method_memo.insert(mq, r.module as u64 << 32 | r.node as u64);
        return r;
    }

    pub(module) fn add_bound_ifaces_full(
        self: &mut Self,
        m: ModuleId,
        bounds: NodeList,
        self_ty: TypeId,
        out: &mut BoundArr8,
        n: &mut i32,
    ) {
        let mut i: u32 = 0;
        while i < bounds.len && *n < 8 {
            let bid = self.mod_ast_ref(m).list(bounds)[i as usize];
            let d = self.mod_ast_ref(m).resolution_def(bid);
            if d.node != NODE_NONE {
                let mut b = BoundIface { iface: d, n: 0 };
                b.n = self.tc_bound_args(m, bid, d, self_ty, &mut b.args) as u8;
                let idx = *n;
                out[idx as usize] = b;
                *n = idx + 1;
            }
            i = i + 1;
        }
    }

    pub(module) fn tc_bound_args(
        self: &mut Self,
        m: ModuleId,
        bid: NodeId,
        iface: DefId,
        self_ty: TypeId,
        out: &mut Tys8,
    ) i32 {
        if self.mod_ast_ref(m).at_const(bid).kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let dn = self.mod_ast_ref(iface.module).at_const(iface.node);
        if dn.kind != NodeKind::NODE_INTERFACE || self.mod_ast_ref(iface.module).ext(iface.node).interface_def.generics.len == 0 {
            return 0;
        }
        let n = self.tc_path_args(m, bid, iface, out) as i32;
        if self_ty != TYPE_NONE {
            for k in 0..n {
                out[k as usize] = self.subst_type(out[k as usize], &iface, &self_ty, 1);
            }
        }
        return n;
    }

    pub(module) fn collect_param_bounds_full(self: &mut Self, pmod: ModuleId, pdecl: NodeId, out: &mut BoundArr8) i32 {
        let pk = self.mod_ast_ref(pmod).at_const(pdecl).kind;
        let self_ty = self.named_type_of(pmod, pdecl);
        if pk == NodeKind::NODE_INTERFACE {
            let d = DefId { module: pmod, node: pdecl };
            let mut b = BoundIface { iface: d, n: 0 };
            for _ in 0..self.tc_gen_list(d).len {
                let gid = self.tc_gen_slot(d, b.n);
                if gid == NODE_NONE || b.n >= 8 {
                    break;
                }
                b.args[b.n as usize] = self.named_type_of(pmod, gid);
                b.n += 1;
            }
            out[0] = b;
            return 1;
        }
        if pk != NodeKind::NODE_GENERIC_PARAM {
            return 0;
        }
        let mut n: i32 = 0;
        self.add_bound_ifaces_full(pmod, self.mod_ast_ref(pmod).ext(pdecl).generic_param.bounds, self_ty, out, &mut n);
        let at = if pmod == self.cur_module() {
            self.icx.current_fn
        } else {
            NODE_NONE
        };
        for w in 0..self.mod_ast_ref(pmod).where_bounds.len() {
            let sc = self.mod_ast_ref(pmod).where_scope(w, pdecl, at);
            if sc == WHERE_OWN || sc == WHERE_IN {
                let pred = self.mod_ast_ref(pmod).at_const(self.mod_ast_ref(pmod).where_bounds.at(w).pred).as_data.where_predicate;
                self.add_bound_ifaces_full(pmod, pred.bounds, self_ty, out, &mut n);
            }
        }
        return n;
    }

    pub(module) fn tc_super_args(
        self: &mut Self,
        from: DefId,
        fa: []TypeId,
        self_ty: TypeId,
        to: DefId,
        out: &mut Tys8,
        depth: i32,
    ) i32 {
        let fnum = fa.len() as i32;
        if from.module == to.module && from.node == to.node {
            for k in 0..fnum {
                out[k as usize] = fa[k as usize];
            }
            return fnum;
        }
        if depth > BOUND_MAX_DEPTH {
            return -1;
        }
        let idn = *self.mod_ast_ref(from.module).at_const(from.node);
        if idn.kind != NodeKind::NODE_INTERFACE {
            return -1;
        }
        let mut sp = Defs8 {};
        let mut sa = Tys8 {};
        let mut ns: i32 = 0;
        let mut k: i32 = 0;
        while k < fnum && ns < 8 {
            let gid = self.tc_gen_slot(from, k as u32);
            if gid == NODE_NONE {
                break;
            }
            sp[ns as usize] = DefId { module: from.module, node: gid };
            sa[ns as usize] = fa[k as usize];
            ns += 1;
            k += 1;
        }
        let bounds = self.mod_ast_ref(from.module).ext(from.node).interface_def.bounds;
        for i in 0..bounds.len {
            let bid = self.mod_ast_ref(from.module).list(bounds)[i as usize];
            let sb = self.mod_ast_ref(from.module).resolution_def(bid);
            if sb.node == NODE_NONE {
                continue;
            }
            let mut ba = Tys8 {};
            let bn = self.tc_bound_args(from.module, bid, sb, self_ty, &mut ba);
            for j in 0..bn {
                let t = self.subst_type(ba[j as usize], &sp[0], &sa[0], ns);
                ba[j as usize] = pick(self_ty != TYPE_NONE, self.subst_type(t, &from, &self_ty, 1), t);
            }
            let r = self.tc_super_args(sb, ba.as_slice()[0..bn as usize], self_ty, to, out, depth + 1);
            if r >= 0 {
                return r;
            }
        }
        return -1;
    }

    pub(module) const fn tc_args_match(self: &Self, have: []TypeId, want: []TypeId) bool {
        if want.len() == 0 || have.len() == 0 {
            return true;
        }
        if have.len() != want.len() {
            return false;
        }
        for k in 0..want.len() {
            let w = want[k];
            let h = have[k];
            if w != h && w != TYPE_NONE && w != TYPE_ERROR && h != TYPE_ERROR {
                return false;
            }
        }
        return true;
    }

    pub(module) fn tc_param_entails(self: &mut Self, pmod: ModuleId, pdecl: NodeId, iface: DefId, wa: []TypeId) bool {
        let mut bs = BoundArr8 {};
        let nb = self.collect_param_bounds_full(pmod, pdecl, &mut bs);
        let pty = self.named_type_of(pmod, pdecl);
        for b in 0..nb {
            let mut ga = Tys8 {};
            let gn = self.tc_super_args(
                bs[b as usize].iface,
                bs[b as usize].args.as_slice()[0..bs[b as usize].n as usize],
                pty,
                iface,
                &mut ga,
                0,
            );
            if gn >= 0 && self.tc_args_match(ga.as_slice()[0..gn as usize], wa) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn bound_method_subst(
        self: &mut Self,
        pmod: ModuleId,
        pdecl: NodeId,
        method: DefId,
        outp: []mut DefId,
        outa: []mut TypeId,
        want_disp: bool,
        disp: &mut TypeId,
    ) i32 {
        let mi = self.enclosing(method.module, method.node, NodeKind::NODE_INTERFACE);
        if mi == NODE_NONE {
            return 0;
        }
        let md = DefId { module: method.module, node: mi };
        let mut ifaces = BoundArr8 {};
        let ni = self.collect_param_bounds_full(pmod, pdecl, &mut ifaces);
        let pty = self.named_type_of(pmod, pdecl);
        let cap = pick(outp.len() < outa.len(), outp.len(), outa.len()) as i32;
        for i in 0..ni {
            let mut ga = Tys8 {};
            let gn = self.tc_super_args(
                ifaces[i as usize].iface,
                ifaces[i as usize].args.as_slice()[0..ifaces[i as usize].n as usize],
                pty,
                md,
                &mut ga,
                0,
            );
            if gn < 0 {
                continue;
            }
            let mut n: i32 = 0;
            while n < gn && n < cap {
                let gid = self.tc_gen_slot(md, n as u32);
                if gid == NODE_NONE {
                    break;
                }
                outp[n as usize] = DefId { module: md.module, node: gid };
                outa[n as usize] = ga[n as usize];
                n += 1;
            }
            if want_disp && gn > 0 {
                *disp = self.ast_mut().intern_dyn(
                    md.module,
                    md.node,
                    ga.as_slice()[0..gn as usize],
                    TypeQualifier::TYPE_QUAL_NONE as u8,
                );
            }
            return n;
        }
        return 0;
    }
    pub(module) fn find_bound_method(self: &mut Self, pmod: ModuleId, pdecl: NodeId, name: tok::Span, iface: &mut DefId) DefId {
        let mut ifaces = BoundArr8 {};
        let ni = self.collect_param_bounds_full(pmod, pdecl, &mut ifaces);
        for b in 0..ni {
            let id = ifaces[b as usize].iface;
            let m = self.find_interface_method(
                id.module,
                id.node,
                self.source.slice(name.start as usize, name.end as usize),
                0,
            );
            if m.node != NODE_NONE {
                *iface = id;
                return m;
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn tc_pick_bound_conf(
        self: &mut Self,
        pmod: ModuleId,
        pdecl: NodeId,
        m: DefId,
        name: tok::Span,
        want: TypeId,
    ) TypeId {
        let iface = DefId { module: m.module, node: self.enclosing(m.module, m.node, NodeKind::NODE_INTERFACE) };
        if iface.node == NODE_NONE || self.mod_ast_ref(iface.module).ext(iface.node).interface_def.generics.len == 0 {
            return TYPE_NONE;
        }
        let mut bs = BoundArr8 {};
        let nb = self.collect_param_bounds_full(pmod, pdecl, &mut bs);
        let pty = self.named_type_of(pmod, pdecl);
        let mut cm = Cands {};
        let mut cc = CandTys {};
        let mut n: usize = 0;
        for b in 0..nb {
            let mut ga = Tys8 {};
            let gn = self.tc_super_args(
                bs[b as usize].iface,
                bs[b as usize].args.as_slice()[0..bs[b as usize].n as usize],
                pty,
                iface,
                &mut ga,
                0,
            );
            if gn <= 0 {
                continue;
            }
            let conf = self.ast_mut().intern_dyn(
                iface.module,
                iface.node,
                ga.as_slice()[0..gn as usize],
                TypeQualifier::TYPE_QUAL_NONE as u8,
            );
            let mut dup = false;
            for k in 0..n {
                dup = dup || cc[k] == conf;
            }
            if !dup {
                cm[n] = m;
                cc[n] = conf;
                n += 1;
            }
        }
        if n < 2 {
            return TYPE_NONE;
        }
        let k = self.tc_pick_conf_cand(pty, name, want, -1, &cm, &cm, &cc, n);
        return if k == TC_MAX_CANDIDATES {
            TYPE_ERROR
        } else {
            cc[k]
        };
    }

    fn method_recv_subst(self: &mut Self, recv: TypeId, md: DefId, rsubp: &mut Defs8, rsuba: &mut Tys8) i32 {
        let mut nrsub: i32 = 0;
        let rvy = *self.type_at(self.strip(recv));
        if rvy.kind == TypeKind::TYPE_DYN {
            let dinst = *self.ast_ref().instance(rvy.as_data.inst);
            if dinst.decl != NODE_NONE && self.mod_ast_ref(dinst.module).at_const(dinst.decl).kind == NodeKind::NODE_INTERFACE {
                nrsub = self.tc_dyn_method_args(&rvy, md, rsubp, rsuba, 0);
                if nrsub > 0 {
                    return nrsub;
                }
            }
        }
        let ienc = self.enclosing(md.module, md.node, NodeKind::NODE_INTERFACE);
        if ienc != NODE_NONE && nrsub < 8 {
            rsubp[nrsub as usize] = DefId { module: md.module, node: ienc };
            rsuba[nrsub as usize] = self.strip(recv);
            nrsub = nrsub + 1;
            let ry = *self.type_at(self.strip(recv));
            if ry.kind == TypeKind::TYPE_GENERIC && nrsub < 8 {
                let mut disp = TYPE_NONE;
                nrsub = nrsub + self.bound_method_subst(
                    ry.module,
                    ry.as_data.decl,
                    md,
                    rsubp.as_mut_slice()[nrsub as usize..],
                    rsuba.as_mut_slice()[nrsub as usize..],
                    false,
                    &mut disp,
                );
            }
        }
        let mut rmod: ModuleId = 0;
        let mut rdecl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut sn: i32 = 0;
        let agok = self.aggregate_of(self.strip(recv), &mut rmod, &mut rdecl, &mut gp, &mut ga, &mut sn);
        let extnode = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        if extnode != NODE_NONE && (agok && sn > 0 || self.tc_ext_keyed(md.module, extnode)) {
            self.frame_ext_recv(md.module, extnode, recv, rsubp, rsuba, &mut nrsub);
        }
        return nrsub;
    }
    pub(package) fn tc_method_ret(self: &mut Self, recv: TypeId, md: DefId) TypeId {
        return self.tc_method_sig(recv, md, TYPE_NONE, -1);
    }
    pub(package) fn tc_method_param(self: &mut Self, recv: TypeId, md: DefId, idx: i32) TypeId {
        return self.tc_method_sig(recv, md, TYPE_NONE, idx);
    }
    fn tc_method_sig(self: &mut Self, recv: TypeId, md: DefId, conf: TypeId, idx: i32) TypeId {
        let fnn = self.mod_ast_ref(md.module).at_const(md.node);
        if fnn.kind != NodeKind::NODE_FUNCTION {
            return TYPE_NONE;
        }
        let tl = if idx < 0 {
            self.mod_ast_ref(md.module).ext(md.node).function.returns
        } else {
            self.mod_ast_ref(md.module).ext(md.node).function.params
        };
        let at = if idx < 0 {
            0
        } else {
            idx
        };
        if idx < 0 && tl.len == 0 {
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        if idx < 0 && tl.len > 1 || tl.len as i32 <= at {
            return TYPE_NONE;
        }
        let t = self.tc_conf_subst(
            conf,
            self.node_type_in(md.module, self.mod_ast_ref(md.module).list(tl)[at as usize]),
        );
        let mut rsubp = Defs8 {};
        let mut rsuba = Tys8 {};
        let nrsub = self.method_recv_subst(recv, md, &mut rsubp, &mut rsuba);
        return self.subst_type(t, &rsubp[0], &rsuba[0], nrsub);
    }
    pub(module) fn method_self_kind(self: &mut Self, md: DefId) i32 {
        let fnn = self.mod_ast_ref(md.module).at_const(md.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(md.module).ext(md.node).function.params.len == 0 {
            return 0;
        }
        let pt = self.decl_type_in(
            md.module,
            self.mod_ast_ref(md.module).list(self.mod_ast_ref(md.module).ext(md.node).function.params)[0],
        );
        let y = self.type_at(pt);
        if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
            return 0;
        }
        if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
            return 2;
        }
        return 1;
    }
    pub(module) fn operand_fits_param(self: &mut Self, pt: TypeId, operand: NodeId) bool {
        if pt == TYPE_NONE || self.compatible(pt, operand) {
            return true;
        }
        let p = *self.type_at(pt);
        if p.kind != TypeKind::TYPE_REFERENCE || !self.compatible(p.as_data.elem, operand) {
            return false;
        }
        let e = p.as_data.elem;
        let ot = self.ast_ref().type_of(operand);
        let eb = self.bt_of(e);
        let ob = pick(ot == TYPE_NONE, BuiltinType::BT_COUNT, self.bt_of(ot));
        let num = |b: BuiltinType| bt_is_int(b) || b == BuiltinType::BT_F32 || b == BuiltinType::BT_F64;
        if ot != e && num(eb) && num(ob) {
            self.ast_mut().set_coerce(operand, e, DefId { module: 0, node: NODE_NONE });
        }
        return true;
    }
}
