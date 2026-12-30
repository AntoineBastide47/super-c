// Projection proofs (`ProofCopy`), deferred obligation discharge (`discharge_*`),
// extend conformance and interface requirement verification, and duplicate-item checks.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import pattern::pattern as pat;
import ir::interp as iri;
import target::table as tgt;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

const DMD_USES_MAX: usize = 65536;

const fn same_ob(a: &ProjOb, b: &ProjOb) bool {
    if a.owner != b.owner || a.iface.module != b.iface.module || a.iface.node != b.iface.node || a.demand != b.demand || a.n != b.n || a.mode != b.mode {
        return false;
    }
    if a.guard.m != b.guard.m || a.guard.binder != b.guard.binder || a.guard.chain != b.guard.chain {
        return false;
    }
    for k in 0..a.n {
        if a.args[k] != b.args[k] {
            return false;
        }
    }
    return true;
}

// Witness record identifying the first non-`Copy` field or enum variant that blocks `Copy`
// conformance on an aggregate type (used to attach field/variant cause notes on diagnostics).
struct ProofCopy {
    pub(package) idx: i64,
    pub(package) fdm: ModuleId,
    pub(package) own: NodeId,
    pub(package) fid: NodeId,
    pub(package) vidx: i64,
    pub(package) vid: NodeId,
}

extend<'a> TypeChecker<'a> {
    fn interface_declares_cstr(self: &Self, iface: DefId, m: str, depth: i32) bool {
        return iface.node != NODE_NONE && self.find_interface_method(iface.module, iface.node, m, depth).node != NODE_NONE;
    }
    pub(module) fn tc_op_result_ok(self: &mut Self, recv: TypeId, md: DefId, ord: bool) bool {
        let rt = self.tc_method_ret(recv, md);
        if rt == TYPE_NONE || untyped(rt) {
            return true;
        }
        let y = *self.type_at(rt);
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == pick(ord, BuiltinType::BT_I32, BuiltinType::BT_BOOL);
    }

    pub(module) fn tc_param_bound_provides(self: &mut Self, pmod: ModuleId, pdecl: NodeId, m: str) bool {
        let mut ifaces = BoundArr8 {};
        let ni = self.collect_param_bounds_full(pmod, pdecl, &mut ifaces);
        for b in 0..ni {
            if self.interface_declares_cstr(ifaces[b as usize].iface, m, 0) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn proj_fields_satisfy(
        self: &mut Self,
        owner: TypeId,
        iface: DefId,
        depth: i32,
        notes: bool,
        g: ObGuard,
        mode: u8,
    ) bool {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(owner, &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return true;
        }
        let dk = self.mod_ast_ref(om).at_const(od).kind;
        if dk != pick(mode == 0, NodeKind::NODE_STRUCT, NodeKind::NODE_ENUM) {
            return true;
        }
        let ag = self.mod_ast_ref(om).ext_agg(od);
        let mut ok = true;
        if mode != 0 {
            for vi in 0..ag.members.len {
                let vid = self.mod_ast_ref(om).list(ag.members)[vi as usize];
                if self.mod_ast_ref(om).at_const(vid).kind != NodeKind::NODE_VARIANT {
                    continue;
                }
                let pls = self.mod_ast_ref(om).at_const(vid).as_data.variant.payload;
                let np = pick(mode == 1 && pls.len > 1, 1, pls.len);
                for k in 0..np {
                    let pid = self.mod_ast_ref(om).list(pls)[k as usize];
                    let c = if mode == 1 {
                        ProofCopy { idx: vi, fdm: om, own: od, fid: vid, vidx: 0, vid: NODE_NONE }
                    } else {
                        ProofCopy { idx: k, fdm: om, own: od, fid: pid, vidx: vi, vid: vid }
                    };
                    let pt = self.subst_type(self.node_type_in(om, pid), &gp[0], &ga[0], gn);
                    if self.tc_guard_skips(g, &c) || self.type_satisfies(pt, iface, depth + 1) {
                        continue;
                    }
                    if !notes {
                        return false;
                    }
                    let on = self.type_str(owner);
                    let pn = self.type_str(pt);
                    let vsp = self.mod_ast_ref(om).at_const(self.mod_ast_ref(om).at_const(vid).as_data.variant.name).as_data.name.text;
                    let mut which = format("{}", k);
                    if self.mod_ast_ref(om).at_const(pid).kind == NodeKind::NODE_FIELD {
                        let psp = self.mod_ast_ref(om).at_const(self.mod_ast_ref(om).at_const(pid).as_data.field.name).as_data.name.text;
                        which = format("'{}'", diag::span_str(self.mod_src(om), psp.start, psp.end));
                    }
                    self.errors.note(
                        format(
                            "payload {} of variant '{}' of '{}' is '{}', which does not satisfy the bound",
                            which.as_str(),
                            diag::span_str(self.mod_src(om), vsp.start, vsp.end),
                            on.as_str(),
                            pn.as_str(),
                        ),
                    );
                    ok = false;
                }
            }
            return ok;
        }
        let mut idx: i64 = 0;
        for i in 0..ag.members.len {
            let fid = self.mod_ast_ref(om).list(ag.members)[i as usize];
            if !ag.is_tuple && self.mod_ast_ref(om).at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let ft = self.subst_type(self.node_type_in(om, fid), &gp[0], &ga[0], gn);
            let c = ProofCopy { idx: idx, fdm: om, own: od, fid: fid, vidx: 0, vid: NODE_NONE };
            if !self.tc_guard_skips(g, &c) && !self.type_satisfies(ft, iface, depth + 1) {
                if !notes {
                    return false;
                }
                let on = self.type_str(owner);
                let fn2 = self.type_str(ft);
                if ag.is_tuple {
                    self.errors.note(
                        format(
                            "field {} of '{}' is '{}', which does not satisfy the bound",
                            idx,
                            on.as_str(),
                            fn2.as_str(),
                        ),
                    );
                } else {
                    let fsp3 = self.mod_ast_ref(om).at_const(self.mod_ast_ref(om).at_const(fid).as_data.field.name).as_data.name.text;
                    self.errors.note(
                        format(
                            "field '{}' of '{}' is '{}', which does not satisfy the bound",
                            diag::span_str(self.mod_src(om), fsp3.start, fsp3.end),
                            on.as_str(),
                            fn2.as_str(),
                        ),
                    );
                }
                ok = false;
            }
            idx = idx + 1;
        }
        return ok;
    }

    pub(module) fn tc_cur_guard(self: &Self, proj: TypeId) ObGuard {
        let y = self.type_at(proj);
        if self.guard_top == 0 || y.module != self.cur_module() {
            return ObGuard { m: 0, binder: NODE_NONE, chain: 0 };
        }
        return ObGuard { m: y.module, binder: y.as_data.proj.binder, chain: self.guard_top };
    }

    fn tc_guard_skips(self: &mut Self, g: ObGuard, c: &ProofCopy) bool {
        let mut ch = g.chain;
        for _ in 0..self.mod_ast_ref(g.m).ob_guards.len() {
            if ch == 0 {
                return false;
            }
            let e = *self.mod_ast_ref(g.m).ob_guards.at((ch - 1) as usize);
            let v = self.tc_binder_cond(g, e.cond, c);
            if v >= 0 && v == 1 != e.taken {
                return true;
            }
            ch = e.parent;
        }
        return false;
    }

    fn tc_binder_mode(self: &Self, m: ModuleId, binder: NodeId) u8 {
        let a = self.mod_ast_ref(m);
        let it = a.ext(binder).for_stmt.iterable;
        let mut cl = a.at_const(it).as_data.call.callee;
        if a.at_const(cl).kind == NodeKind::NODE_MEMBER {
            cl = a.at_const(cl).as_data.member.member;
        }
        let nm = a.at_const(cl).as_data.name.text;
        if span_is(self.mod_src(m), nm, "variants") {
            return 1;
        }
        return pick(span_is(self.mod_src(m), nm, "payloads"), 2, 0);
    }

    pub(module) fn tc_proj_mode(self: &Self, proj: TypeId) u8 {
        let y = self.type_at(proj);
        return self.tc_binder_mode(y.module, y.as_data.proj.binder);
    }

    fn tc_copy_of(
        self: &Self,
        g: ObGuard,
        obj: NodeId,
        c: &ProofCopy,
        idx: &mut i64,
        fid: &mut NodeId,
        vmode: &mut bool,
    ) bool {
        let a = self.mod_ast_ref(g.m);
        if a.at_const(obj).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let r = a.resolution(obj);
        if r == g.binder {
            *idx = c.idx;
            *fid = c.fid;
            *vmode = self.tc_binder_mode(g.m, g.binder) == 1;
            return true;
        }
        if c.vid == NODE_NONE {
            return false;
        }
        let it = a.ext(g.binder).for_stmt.iterable;
        if r != a.resolution(a.list(a.at_const(it).as_data.call.args)[0]) {
            return false;
        }
        *idx = c.vidx;
        *fid = c.vid;
        *vmode = true;
        return true;
    }

    fn tc_binder_meta(self: &Self, g: ObGuard, id: NodeId, c: &ProofCopy, out: &mut i64) i32 {
        let a = self.mod_ast_ref(g.m);
        let n = a.at_const(id);
        if n.kind != NodeKind::NODE_CALL || n.as_data.call.args.len != 1 {
            return -1;
        }
        let cn = a.at_const(n.as_data.call.callee);
        if cn.kind != NodeKind::NODE_MEMBER || cn.as_member().path || cn.as_data.member.object == NODE_NONE {
            return -1;
        }
        let mut ci: i64 = 0;
        let mut fid = NODE_NONE;
        let mut vmode = false;
        if !self.tc_copy_of(g, cn.as_data.member.object, c, &mut ci, &mut fid, &mut vmode) {
            return -1;
        }
        let fdm = c.fdm;
        let src = self.mod_src(g.m);
        let nsp = a.at_const(cn.as_data.member.member).as_data.name.text;
        let name = src.slice(nsp.start as usize, nsp.end as usize);
        let a0 = a.list(n.as_data.call.args)[0];
        if a.at_const(a0).kind != NodeKind::NODE_LITERAL {
            return -1;
        }
        let ksp = a.at_const(a0).span;
        let key = src.slice((ksp.start + 1) as usize, (ksp.end - 1) as usize);
        let da = self.mod_ast_ref(fdm);
        let dsrc = self.mod_src(fdm);
        let mut mi: i64 = -1;
        for i in 0..da.metas.len() {
            let m2 = *da.metas.at(i);
            if m2.owner == fid && dsrc.slice(m2.key.start as usize, m2.key.end as usize) == key {
                mi = i as i64;
                break;
            }
        }
        let ma = if mi >= 0 {
            *da.metas.at(mi as usize)
        } else {
            MetaAttr { owner: NODE_NONE, vkind: 0, ival: 0, key: tok::Span::empty(), vspan: tok::Span::empty() }
        };
        if name == "meta_str" {
            *out = mi;
            return 2;
        }
        if name == "has_meta" {
            *out = (mi >= 0) as i64;
            return 0;
        }
        if name == "meta_bool" {
            *out = (mi >= 0 && ma.vkind == 0 && ma.ival != 0) as i64;
            return 0;
        }
        if name == "meta_int" {
            *out = pick(mi >= 0 && ma.vkind == 1, ma.ival, 0);
            return 1;
        }
        return -1;
    }

    fn tc_binder_cond(self: &mut Self, g: ObGuard, cond: NodeId, c: &ProofCopy) i32 {
        let n = *self.mod_ast_ref(g.m).at_const(cond);
        let mut mv: i64 = 0;
        if n.kind == NodeKind::NODE_CALL {
            if self.tc_binder_meta(g, cond, c, &mut mv) == 0 {
                return mv as i32;
            }
            return -1;
        }
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Bang {
            let inner = self.tc_binder_cond(g, n.as_data.unary.operand, c);
            return pick(inner >= 0, 1 - inner, -1);
        }
        if n.kind != NodeKind::NODE_BINARY {
            return -1;
        }
        let b = n.as_binary();
        let mut side = b.left;
        let mut mk = self.tc_binder_meta(g, side, c, &mut mv);
        if mk < 0 {
            side = b.right;
            mk = self.tc_binder_meta(g, side, c, &mut mv);
        }
        let lit = pick(side == b.left, b.right, b.left);
        if mk == 2 {
            let ln = *self.mod_ast_ref(g.m).at_const(lit);
            if b.op != TokenType::EqualEqual && b.op != TokenType::BangEqual || ln.kind != NodeKind::NODE_LITERAL || ln.as_literal().token_type != TokenType::StringLiteral {
                return -1;
            }
            let want = self.mod_src(g.m).slice((ln.span.start + 1) as usize, (ln.span.end - 1) as usize);
            let mut eqv = want.len() == 0;
            if mv >= 0 {
                let ma = *self.mod_ast_ref(c.fdm).metas.at(mv as usize);
                eqv = ma.vkind == 2 && self.mod_src(c.fdm).slice(ma.vspan.start as usize, ma.vspan.end as usize) == want;
            }
            return (eqv != (b.op == TokenType::BangEqual)) as i32;
        }
        if mk < 0 {
            side = pick(self.mod_ast_ref(g.m).at_const(b.left).kind == NodeKind::NODE_MEMBER, b.left, b.right);
            let mn = self.mod_ast_ref(g.m).at_const(side);
            let mut ci: i64 = 0;
            let mut fid = NODE_NONE;
            let mut vmode = false;
            if mn.kind != NodeKind::NODE_MEMBER || mn.as_member().path || !self.tc_copy_of(
                g,
                mn.as_data.member.object,
                c,
                &mut ci,
                &mut fid,
                &mut vmode,
            ) {
                return -1;
            }
            let msp = self.mod_ast_ref(g.m).at_const(mn.as_data.member.member).as_data.name.text;
            let src = self.mod_src(g.m);
            if span_is(src, msp, "index") {
                mv = ci;
            } else if vmode && span_is(src, msp, "payload") {
                mv = self.mod_ast_ref(c.fdm).at_const(fid).as_data.variant.payload.len;
            } else if !vmode || !span_is(src, msp, "tag") {
                return -1;
            } else if !self.tc_variant_tag(c.fdm, c.own, ci, &mut mv) {
                return -1;
            }
        }
        let other = pick(side == b.left, b.right, b.left);
        let cv = self.ev(g.m, other);
        if cv.kind != iri::IV_INT {
            return -1;
        }
        let l = pick(side == b.left, mv, cv.i);
        let r = pick(side == b.left, cv.i, mv);
        return switch b.op {
            EqualEqual => (l == r) as i32,
            BangEqual => (l != r) as i32,
            LessThan => (l < r) as i32,
            GreaterThan => (l > r) as i32,
            LessThanEqual => (l <= r) as i32,
            GreaterThanEqual => (l >= r) as i32,
            _ => -1,
        };
    }

    fn tc_variant_tag(self: &mut Self, m: ModuleId, own: NodeId, idx: i64, out: &mut i64) bool {
        if self.cir() == null {
            return false;
        }
        let ms = self.mod_ast_ref(m).ext(own).aggregate.members;
        let mut cur: i64 = 0 - 1;
        let mut i: i64 = 0;
        while i <= idx && i < ms.len as i64 {
            let mi = self.mod_ast_ref(m).list(ms)[i as usize];
            if !self.cir_mut().discr(m, mi, cur, &mut cur) {
                return false;
            }
            i += 1;
        }
        *out = cur;
        return true;
    }

    fn tc_enclosing_fn(self: &Self, node: NodeId) NodeId {
        let a = self.ast_ref();
        let sp = a.at_const(node).span;
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            let ik = a.at_const(iid).kind;
            if ik == NodeKind::NODE_FUNCTION {
                let isp = a.at_const(iid).span;
                if isp.start <= sp.start && sp.end <= isp.end {
                    return iid;
                }
            } else if ik == NodeKind::NODE_EXTEND || ik == NodeKind::NODE_INTERFACE {
                let esp = a.at_const(iid).span;
                if esp.start <= sp.start && sp.end <= esp.end {
                    let ms = if ik == NodeKind::NODE_EXTEND {
                        a.ext(iid).extend_def.items
                    } else {
                        a.ext(iid).interface_def.items
                    };
                    for k2 in 0..ms.len {
                        let mid2 = a.list(ms)[k2 as usize];
                        if a.at_const(mid2).kind == NodeKind::NODE_FUNCTION {
                            let msp = a.at_const(mid2).span;
                            if msp.start <= sp.start && sp.end <= msp.end {
                                return mid2;
                            }
                        }
                    }
                }
            }
        }
        return NODE_NONE;
    }

    const fn tc_has_proj_ob(self: &Self, ob: ProjOb) bool {
        let obs = &self.ast_ref().proj_obs;
        for i in 0..obs.len() {
            let o = obs.at(i);
            if o.fnd == ob.fnd && same_ob(o, &ob) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn tc_add_proj_ob(self: &mut Self, ob: ProjOb) {
        if !self.tc_has_proj_ob(ob) {
            self.ast_mut().proj_obs.push(ob);
        }
    }

    pub(module) fn frame_params(self: &Self, fmod: ModuleId, fdecl: NodeId, out: &mut Defs8) i32 {
        let fa = self.mod_ast_ref(fmod);
        let fd = fa.at_const(fdecl);
        if fd.kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let c = fa.container_of(fdecl);
        if c == NODE_NONE {
            return 0;
        }
        let ck = fa.at_const(c).kind;
        let mut n: i32 = 0;
        let mut gens = NodeList { start: 0, len: 0 };
        if ck == NodeKind::NODE_INTERFACE {
            if fa.ext(fdecl).function.body == NODE_NONE || fa.ext(fdecl).function.generics.len == 0 {
                return 0;
            }
            out[0] = DefId { module: fmod, node: c };
            n = 1;
            gens = fa.ext(c).interface_def.generics;
        } else if ck == NodeKind::NODE_EXTEND {
            gens = fa.ext(c).extend_def.generics;
        }
        for i in 0..gens.len {
            if n < 8 {
                out[n as usize] = DefId { module: fmod, node: fa.list(gens)[i as usize] };
                n += 1;
            }
        }
        return n;
    }

    fn dmd_params(self: &Self, f: DefId, out: &mut Array<DefId, 16>) i32 {
        let mut fp = Defs8 {};
        let n = self.frame_params(f.module, f.node, &mut fp);
        for k in 0..n {
            out[k as usize] = fp[k as usize];
        }
        let gens = self.mod_ast_ref(f.module).ext(f.node).function.generics;
        let mut m = n;
        for i in 0..gens.len {
            if m < 16 {
                out[m as usize] = DefId { module: f.module, node: self.mod_ast_ref(f.module).list(gens)[i as usize] };
                m += 1;
            }
        }
        return m;
    }

    pub(module) fn tc_note_frame(
        self: &mut Self,
        id: NodeId,
        fmod: ModuleId,
        fdecl: NodeId,
        rsubp: *const DefId,
        rsuba: *const TypeId,
        nrsub: i32,
    ) {
        let mut fp = Defs8 {};
        let n = self.frame_params(fmod, fdecl, &mut fp);
        if n == 0 {
            return;
        }
        let mut fu = FrameUse { node: id, n: n as u8 };
        for k in 0..n {
            fu.args[k as usize] = TYPE_NONE;
            for j in 0..nrsub {
                let p = unsafe rsubp[j as usize];
                if p.module == fp[k as usize].module && p.node == fp[k as usize].node {
                    unsafe fu.args[k as usize] = unsafe rsuba[j as usize];
                }
            }
        }
        switch self.ast_ref().frame_at.get(&id) {
            Some(k) => {
                self.ast_mut().frame_uses.set((*k - 1) as usize, fu);
            },
            None => {
                self.ast_mut().frame_uses.push(fu);
                let fu_len = self.ast_ref().frame_uses.len() as u32;
                self.ast_mut().frame_at.insert(id, fu_len);
            },
        }
    }

    fn tc_ob_subst(self: &mut Self, t: TypeId, params: *const DefId, args: *const TypeId, n: i32) TypeId {
        if t == TYPE_NONE || n == 0 || self.type_at(t).kind != TypeKind::TYPE_FIELD_PROJECTION {
            return self.subst_type(t, params, args, n);
        }
        let mut y = *self.type_at(t);
        let o = self.subst_type(y.as_data.proj.owner, params, args, n);
        if o == y.as_data.proj.owner {
            return t;
        }
        y.as_data.proj.owner = o;
        return self.ast_mut().intern_type(y);
    }

    fn tc_ob_ready(self: &Self, t: TypeId) bool {
        if self.ast_ref().type_concrete(t) {
            return true;
        }
        return self.type_at(t).kind == TypeKind::TYPE_FIELD_PROJECTION && self.ast_ref().type_concrete(
            self.type_at(t).as_data.proj.owner,
        );
    }

    pub(module) fn tc_field_types(self: &mut Self, owner: TypeId, mode: u8, out: &mut Vector<TypeId>) {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(owner, &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return;
        }
        if self.mod_ast_ref(om).at_const(od).kind != pick(mode == 0, NodeKind::NODE_STRUCT, NodeKind::NODE_ENUM) {
            return;
        }
        let ag = self.mod_ast_ref(om).ext_agg(od);
        if mode != 0 {
            for vi in 0..ag.members.len {
                let vid = self.mod_ast_ref(om).list(ag.members)[vi as usize];
                if self.mod_ast_ref(om).at_const(vid).kind != NodeKind::NODE_VARIANT {
                    continue;
                }
                let pls = self.mod_ast_ref(om).at_const(vid).as_data.variant.payload;
                for k in 0..pick(mode == 1 && pls.len > 1, 1, pls.len) {
                    out.push(
                        self.subst_type(
                            self.node_type_in(om, self.mod_ast_ref(om).list(pls)[k as usize]),
                            &gp[0],
                            &ga[0],
                            gn,
                        ),
                    );
                }
            }
            return;
        }
        for i in 0..ag.members.len {
            let fid = self.mod_ast_ref(om).list(ag.members)[i as usize];
            if ag.is_tuple || self.mod_ast_ref(om).at_const(fid).kind == NodeKind::NODE_FIELD {
                out.push(self.subst_type(self.node_type_in(om, fid), &gp[0], &ga[0], gn));
            }
        }
    }

    fn tc_ob_fields_ok(self: &mut Self, owner: TypeId, iface: DefId, notes: bool, g: ObGuard, mode: u8) bool {
        if self.type_at(owner).kind != TypeKind::TYPE_FIELD_PROJECTION {
            return self.proj_fields_satisfy(owner, iface, 0, notes, g, mode);
        }
        let mut fts = Vector::<TypeId>::new();
        self.tc_field_types(self.type_at(owner).as_data.proj.owner, self.tc_proj_mode(owner), &mut fts);
        let mut ok = true;
        for i in 0..fts.len() {
            if !self.proj_fields_satisfy(fts[i], iface, 0, notes, g, mode) {
                ok = false;
                if !notes {
                    return false;
                }
            }
        }
        return ok;
    }

    pub(module) fn tc_ob_bind(
        self: &mut Self,
        ob: ProjOb,
        fa: *mut Ast,
        params: *const DefId,
        args: *const TypeId,
        n: i32,
        site: NodeId,
        up: &mut ProjOb,
    ) bool {
        *up = ob;
        if ob.demand {
            let mut ready = true;
            for k in 0..ob.n {
                let t = self.tc_ob_subst(self.ast_mut().reintern(unsafe &*fa, ob.args[k]), params, args, n);
                up.args[k] = t;
                ready = ready && (t == TYPE_NONE || self.ast_ref().type_concrete(t) || t == up.args[0] && self.tc_ob_ready(
                    t,
                ));
            }
            if ready {
                up.fnd = site;
                self.tc_add_dmd_use(*up);
            }
            return !ready;
        }
        up.owner = self.tc_ob_subst(self.ast_mut().reintern(unsafe &*fa, ob.owner), params, args, n);
        if !self.tc_ob_ready(up.owner) {
            return true;
        }
        if !self.tc_ob_fields_ok(up.owner, ob.iface, false, ob.guard, ob.mode) {
            let on2 = self.type_str(up.owner);
            let sp2 = self.ast_ref().at_const(site).span;
            self.errors.emit_span(
                dc::DOES_NOT_SATISFY_BOUND_CALLEE_S,
                sp2,
                format(
                    "a {} of '{}' does not satisfy a bound the callee's reflection loop requires",
                    pick(ob.mode == 0, "field", "payload"),
                    on2.as_str(),
                ),
            );
            let _ = self.tc_ob_fields_ok(up.owner, ob.iface, true, ob.guard, ob.mode);
        }
        return false;
    }

    fn tc_add_dmd_use(self: &mut Self, d: ProjOb) {
        let ds = &mut self.ast_mut().dmd_uses;
        for i in 0..ds.len() {
            if same_ob(ds.at(i), &d) {
                return;
            }
        }
        ds.push(d);
    }

    fn tc_hand_up(self: &mut Self, up: ProjOb, site: NodeId) i32 {
        let mut u = up;
        u.fnd = self.tc_enclosing_fn(site);
        if u.fnd == NODE_NONE || self.tc_has_proj_ob(u) {
            return 0;
        }
        if self.ast_ref().proj_obs.len() >= PROJ_OBS_MAX {
            let sp3 = self.ast_ref().at_const(site).span;
            self.errors.emit_span(
                dc::CALL_HANDS_MORE_THAN_REFLECTION_BOUNDS,
                sp3,
                format(
                    "this call hands more than {} reflection bounds up to its callers: a generic function reaches itself with a growing type argument",
                    PROJ_OBS_MAX,
                ),
            );
            return -1;
        }
        self.ast_mut().proj_obs.push(u);
        return 1;
    }

    pub(module) fn tc_call_callee(self: &Self, call: NodeId) DefId {
        let a = self.ast_ref();
        let mut callee = a.at_const(call).as_data.call.callee;
        if a.at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            callee = a.at_const(callee).as_data.specialization.expression;
        }
        let mut cd = a.resolution_def(callee);
        if cd.node == NODE_NONE && a.at_const(callee).kind == NodeKind::NODE_MEMBER {
            cd = a.resolution_def(a.at_const(callee).as_data.member.member);
        }
        return cd;
    }

    fn tc_bind_callee_obs(
        self: &mut Self,
        site: NodeId,
        cd: DefId,
        params: *const DefId,
        args: *const TypeId,
        n: i32,
        ostart: usize,
        hand: bool,
    ) i32 {
        let mut grew: i32 = 0;
        let nob = self.mod_ast_ref(cd.module).proj_obs.len();
        for oi in ostart..nob {
            let ob = *self.mod_ast_ref(cd.module).proj_obs.at(oi);
            if ob.fnd != cd.node {
                continue;
            }
            let mut up = ProjOb {};
            if self.tc_ob_bind(ob, self.mod_ast(cd.module), params, args, n, site, &mut up) && hand {
                let r = self.tc_hand_up(up, site);
                if r < 0 {
                    return -1;
                }
                grew = grew | r;
            }
        }
        return grew;
    }

    pub(package) fn discharge_foreign_obligations(self: &mut Self, starts: []u32) bool {
        let mut grew = false;
        let nmu = self.ast_ref().mono.len();
        for i in 0..nmu {
            let mu = *self.ast_ref().mono.at(i);
            if self.ast_ref().mono_slot(mu.node) != i as u32 + 1 {
                continue;
            }
            if self.ast_ref().at_const(mu.node).kind != NodeKind::NODE_CALL || self.ast_ref().frame_at.contains_key(
                &mu.node,
            ) {
                continue;
            }
            let cd = self.tc_call_callee(mu.node);
            if cd.node == NODE_NONE || cd.module as usize >= self.pkg_count() {
                continue;
            }
            let ostart0 = starts[cd.module as usize] as usize;
            if self.mod_ast_ref(cd.module).at_const(cd.node).kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(
                cd.module,
            ).proj_obs.len() <= ostart0 {
                continue;
            }
            let gens = self.mod_ast_ref(cd.module).ext(cd.node).function.generics;
            let mut gp = Defs8 {};
            let mut gn2: i32 = 0;
            while gn2 < gens.len as i32 && gn2 < 8 {
                gp[gn2 as usize] = DefId {
                    module: cd.module,
                    node: self.mod_ast_ref(cd.module).list(gens)[gn2 as usize],
                };
                gn2 = gn2 + 1;
            }
            let mut ga = Tys8 {};
            let mut i2: u8 = 0;
            while i2 < mu.n {
                ga[i2 as usize] = mu.args[i2 as usize];
                i2 = i2 + 1;
            }
            let mut ostart = starts[cd.module as usize] as usize;
            if cd.module == self.cur_module() {
                switch self.ast_ref().ob_seen.get(&mu.node) {
                    Some(k) => {
                        ostart = ostart.max((*k) as usize);
                    },
                    None => {},
                }
            }
            let r = self.tc_bind_callee_obs(mu.node, cd, &gp[0], &ga[0], gn2, ostart, true);
            if r < 0 {
                return false;
            }
            grew = grew || r != 0;
        }
        let nfu = self.ast_ref().frame_uses.len();
        for i in 0..nfu {
            let fu = *self.ast_ref().frame_uses.at(i);
            let cd = self.tc_call_callee(fu.node);
            if cd.node == NODE_NONE || cd.module as usize >= self.pkg_count() {
                continue;
            }
            if self.mod_ast_ref(cd.module).at_const(cd.node).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let is_dflt = self.mod_ast_ref(cd.module).at_const(self.mod_ast_ref(cd.module).container_of(cd.node)).kind == NodeKind::NODE_INTERFACE;
            let ostart = starts[cd.module as usize] as usize;
            if !is_dflt && self.mod_ast_ref(cd.module).proj_obs.len() <= ostart {
                continue;
            }
            let mut ps = Array::<DefId, 16> {};
            let np = self.dmd_params(cd, &mut ps);
            let mut d = ProjOb { iface: cd, demand: true, n: np as u8 };
            let mu = self.ast_ref().type_args_ref(fu.node);
            let nf = fu.n as i32;
            for k in 0..np {
                d.args[k as usize] = if k < nf {
                    fu.args[k as usize]
                } else {
                    switch mu {
                        Some(m) => pick(k - nf < m.n as i32, m.args[(k - nf) as usize], TYPE_NONE),
                        None => TYPE_NONE,
                    }
                };
            }
            let s0 = d.args[0];
            if is_dflt && (s0 == TYPE_NONE || !self.ast_ref().type_concrete(s0)) {
                if s0 == TYPE_NONE {
                    continue;
                }
                let mut up = ProjOb {};
                let none = DefId { module: 0, node: NODE_NONE };
                let nt = TYPE_NONE;
                if self.tc_ob_bind(d, self.ast, &none, &nt, 0, fu.node, &mut up) {
                    let r = self.tc_hand_up(up, fu.node);
                    if r < 0 {
                        return false;
                    }
                    grew = grew || r != 0;
                }
                continue;
            }
            if self.mod_ast_ref(cd.module).proj_obs.len() == 0 {
                continue;
            }
            let mut pp = Array::<DefId, 16> {};
            let mut pa = Array::<TypeId, 16> {};
            let mut pn: i32 = 0;
            for k in 0..np {
                if d.args[k as usize] != TYPE_NONE {
                    pp[pn as usize] = ps[k as usize];
                    pa[pn as usize] = d.args[k as usize];
                    pn += 1;
                }
            }
            let r = self.tc_bind_callee_obs(fu.node, cd, &pp[0], &pa[0], pn, starts[cd.module as usize] as usize, true);
            if r < 0 {
                return false;
            }
            grew = grew || r != 0;
        }
        return grew;
    }

    fn tc_inherits_default(self: &mut Self, ty: TypeId, f: DefId) bool {
        let iface = DefId { module: f.module, node: self.mod_ast_ref(f.module).container_of(f.node) };
        let name = self.mod_ast_ref(f.module).at_const(self.mod_ast_ref(f.module).ext_name(f.node)).as_data.name.text;
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        let mut iargs = Tys8 {};
        let in2 = self.tc_conf_subject(ty, &mut tmod, &mut tdecl, &mut iargs);
        if in2 < 0 {
            return false;
        }
        for k in 0..TC_MAX_CANDIDATES as i32 {
            let mut imod: ModuleId = 0;
            let mut ea = Tys8 {};
            let mut en: i32 = 0;
            let ext = self.tc_conform_ext_args(
                tmod,
                tdecl,
                iface,
                &iargs,
                in2,
                ty,
                EMPTY_TYS.as_slice()[0..0],
                k,
                &mut imod,
                &mut ea,
                &mut en,
            );
            if ext == NODE_NONE {
                return false;
            }
            if self.ext_bounds_hold(imod, ext, &ea, en, 0) && self.tc_ext_item_named(
                DefId { module: imod, node: ext },
                self.mod_src(f.module),
                name,
            ) == NODE_NONE {
                return true;
            }
        }
        return false;
    }

    pub(package) fn run_dmd_uses(self: &mut Self) {
        let mut i: usize = 0;
        while i < self.ast_ref().dmd_uses.len() && i < DMD_USES_MAX {
            let d = *self.ast_ref().dmd_uses.at(i);
            i += 1;
            let s0 = d.args[0];
            if self.type_at(s0).kind == TypeKind::TYPE_FIELD_PROJECTION {
                let mut fts = Vector::<TypeId>::new();
                self.tc_field_types(self.type_at(s0).as_data.proj.owner, self.tc_proj_mode(s0), &mut fts);
                for j in 0..fts.len() {
                    let mut d2 = d;
                    for k in 0..d.n {
                        if d.args[k] == s0 {
                            d2.args[k] = fts[j];
                        }
                    }
                    self.tc_add_dmd_use(d2);
                }
                continue;
            }
            if !self.tc_inherits_default(s0, d.iface) {
                continue;
            }
            let mut ps = Array::<DefId, 16> {};
            let np = self.dmd_params(d.iface, &mut ps);
            let mut pp = Array::<DefId, 16> {};
            let mut pa = Array::<TypeId, 16> {};
            let mut pn: i32 = 0;
            for k in 0..np {
                if k < d.n as i32 && d.args[k as usize] != TYPE_NONE {
                    pp[pn as usize] = ps[k as usize];
                    pa[pn as usize] = d.args[k as usize];
                    pn += 1;
                }
            }
            let _ = self.tc_bind_callee_obs(d.fnd, d.iface, &pp[0], &pa[0], pn, 0, false);
        }
    }

    pub(package) fn check_cross_module_dup_conformances(self: &mut Self, idx: &Map<ConfKey, u64>) {
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        for i in 0..items.len {
            let id = self.ast_ref().list(items)[i as usize];
            let key = dup_conf_key(self.ast_ref(), id);
            if key.iface.node == NODE_NONE {
                continue;
            }
            let first = switch idx.get(&key) {
                Some(v) => *v,
                None => 0xFFFFFFFFFFFFFFFFu64,
            };
            let j = (first >> 32) as usize;
            if j >= self.cur_module() as usize {
                continue;
            }
            let pit = self.mod_ast_ref(j as ModuleId).ext((first & 0xFFFFFFFFu64) as NodeId).extend_def.interface_type;
            let itype = self.ast_ref().ext(id).extend_def.interface_type;
            let sp = self.ast_ref().at_const(itype).span;
            let psp = self.mod_ast_ref(j as ModuleId).at_const(pit).span;
            self.errors.emit_span(
                dc::DUPLICATE_CONFORMANCE_MODULE_ALSO_DECLARES_CONFORMANCE,
                sp,
                format(
                    "duplicate conformance: module '{}' also declares this conformance for the type",
                    self.pkg().modules[j].path.as_str(),
                ),
            );
            let site = diag::render_site(
                self.mod_src(j as ModuleId),
                &self.pkg().modules[j].file,
                psp.start,
                psp.end - psp.start,
            );
            self.errors.note(format("the other conformance is declared here\n{}", site.as_str()));
            self.errors.note(
                format("a type conforms to an interface once across the whole package; remove one of the two"),
            );
        }
    }

    fn tc_conf_ob_check(self: &mut Self, owner: TypeId, ob: &ProjOb, itype: NodeId, rn: tok::Span, imod: ModuleId) {
        let ob_iface = ob.iface;
        if self.tc_ob_fields_ok(owner, ob_iface, false, ob.guard, ob.mode) {
            return;
        }
        let on2 = self.type_str(owner);
        let sp2 = self.ast_ref().at_const(itype).span;
        self.errors.emit_span(
            dc::DOES_NOT_SATISFY_BOUND_REQUIRED_INTERFACE,
            sp2,
            format(
                "a {} of '{}' does not satisfy a bound required by the interface's default method '{}'",
                pick(ob.mode == 0, "field", "payload"),
                on2.as_str(),
                diag::span_str(self.mod_src(imod), rn.start, rn.end),
            ),
        );
        let _ = self.tc_ob_fields_ok(owner, ob_iface, true, ob.guard, ob.mode);
    }

    fn tc_conf_inst_rows(self: &mut Self, id: NodeId, tgt: DefId, pp: &mut Defs8, rows: &mut Vector<Tys8>) i32 {
        let xd = self.ast_ref().ext_extend(id);
        if xd.generics.len == 0 || self.ast_ref().at_const(xd.target_type).kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let targs = self.ast_ref().at_const(xd.target_type).as_data.type_path.args;
        let mut np: i32 = 0;
        for j in 0..self.pkg_count() {
            let ninst = self.mod_ast_ref(j as ModuleId).ninstances();
            for q in 0..ninst {
                let it2 = *self.mod_ast_ref(j as ModuleId).used_instance(q);
                if it2.decl != tgt.node || it2.module != tgt.module {
                    continue;
                }
                let mut pa = Tys8 {};
                let mut n: i32 = 0;
                let mut usable = true;
                let mut kk: u32 = 0;
                let mut ka: u32 = 0;
                while kk < targs.len && ka < it2.n as u32 && n < 8 {
                    let an = self.ast_ref().list(targs)[kk as usize];
                    kk = kk + 1;
                    if self.ast_ref().at_const(an).kind == NodeKind::NODE_LIFETIME {
                        continue;
                    }
                    let pd = self.ast_ref().resolution_def(an);
                    let ca = self.reintern_from(j as ModuleId, it2.args[ka as usize]);
                    ka = ka + 1;
                    if pd.node == NODE_NONE || !self.ast_ref().type_concrete(ca) {
                        usable = false;
                    }
                    pp[n as usize] = pd;
                    pa[n as usize] = ca;
                    n = n + 1;
                }
                if usable {
                    let mut all = Tys8 {};
                    let na = pick(it2.n < 8, it2.n, 8);
                    for k in 0..na {
                        all[k as usize] = self.reintern_from(j as ModuleId, it2.args[k as usize]);
                    }
                    let ity = self.ast_mut().intern_instance(tgt.module, tgt.node, all.as_slice()[0..na as usize]);
                    usable = self.ext_bounds_hold_for(ity, DefId { module: self.cur_module(), node: id });
                }
                let mut dup = !usable;
                for z in 0..rows.len() {
                    let mut same = true;
                    for k in 0..n {
                        same = same && rows[z][k as usize] == pa[k as usize];
                    }
                    dup = dup || same;
                }
                if !dup {
                    np = n;
                    rows.push(pa);
                }
            }
        }
        return np;
    }

    pub(package) fn discharge_conformance_obligations(self: &mut Self, starts: []u32, ends: []u32) {
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        for i in 0..items.len {
            let id = self.ast_ref().list(items)[i as usize];
            if self.ast_ref().at_const(id).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let itype = self.ast_ref().ext(id).extend_def.interface_type;
            if itype == NODE_NONE {
                continue;
            }
            let iface = self.ast_ref().resolution_def(itype);
            if iface.node == NODE_NONE || iface.module as usize >= self.pkg_count() {
                continue;
            }
            let ostart = starts[iface.module as usize] as usize;
            let oend = ends[iface.module as usize] as usize;
            if ostart >= oend {
                continue;
            }
            let tgt = self.ast_ref().resolution_def(self.ast_ref().ext(id).extend_def.target_type);
            if tgt.node == NODE_NONE {
                continue;
            }
            if self.mod_ast_ref(iface.module).at_const(iface.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let mut subp = Defs8 {};
            let mut suba = Tys8 {};
            let nsub = self.tc_extend_self_frame(id, iface, &mut subp, &mut suba);
            let mut rows = Vector::<Tys8>::new();
            let mut rp = Defs8 {};
            let mut nrp: i32 = -1;
            let req = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.items;
            for r in 0..req.len {
                let rid = self.mod_ast_ref(iface.module).list(req)[r as usize];
                let rm = self.mod_ast_ref(iface.module).at_const(rid);
                if rm.kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(iface.module).ext(rid).function.body == NODE_NONE || self.mod_ast_ref(
                    iface.module,
                ).ext(rid).function.generics.len != 0 {
                    continue;
                }
                let rn = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(rid)).as_data.name.text;
                if self.find_extend_item_named(id, rn, iface.module) != NODE_NONE {
                    continue;
                }
                let mut seen = Defs8 {};
                let mut smode = Array::<u8, 8> {};
                let mut nseen: i32 = 0;
                for oi in ostart..oend {
                    let ob = *self.mod_ast_ref(iface.module).proj_obs.at(oi);
                    if ob.fnd != rid {
                        continue;
                    }
                    let mut dup = false;
                    for si in 0..nseen {
                        if !ob.demand && seen[si as usize].module == ob.iface.module && seen[si as usize].node == ob.iface.node && smode[si as usize] == ob.mode {
                            dup = true;
                        }
                    }
                    if dup {
                        continue;
                    }
                    if !ob.demand && nseen < 8 {
                        seen[nseen as usize] = ob.iface;
                        smode[nseen as usize] = ob.mode;
                        nseen = nseen + 1;
                    }
                    let mut up = ProjOb {};
                    if ob.demand {
                        if !self.tc_ob_bind(ob, self.mod_ast(iface.module), &subp[0], &suba[0], nsub, itype, &mut up) {
                            continue;
                        }
                    } else {
                        up = ob;
                        up.owner = self.tc_ob_subst(
                            self.reintern_from(iface.module, ob.owner),
                            &subp[0],
                            &suba[0],
                            nsub,
                        );
                        if self.tc_ob_ready(up.owner) {
                            self.tc_conf_ob_check(up.owner, &ob, itype, rn, iface.module);
                            continue;
                        }
                    }
                    if nrp < 0 {
                        nrp = self.tc_conf_inst_rows(id, tgt, &mut rp, &mut rows);
                    }
                    let mut seen3 = Vector::<TypeId>::new();
                    for z in 0..rows.len() {
                        if up.demand {
                            let mut up3 = ProjOb {};
                            let _ = self.tc_ob_bind(up, self.ast, &rp[0], &rows[z][0], nrp, itype, &mut up3);
                            continue;
                        }
                        let owner3 = self.tc_ob_subst(up.owner, &rp[0], &rows[z][0], nrp);
                        if !self.tc_ob_ready(owner3) {
                            continue;
                        }
                        let mut dup3 = false;
                        for q in 0..seen3.len() {
                            if seen3[q] == owner3 {
                                dup3 = true;
                            }
                        }
                        if dup3 {
                            continue;
                        }
                        seen3.push(owner3);
                        self.tc_conf_ob_check(owner3, &ob, itype, rn, iface.module);
                    }
                }
            }
        }
    }

    // Bounded AST walk (`depth <= 64`) checking whether subtree `id` in module `im` references
    // identifier `name` (used to detect recursive or self-referential default/contract expressions).
    fn ast_mentions_name(self: &Self, ia: &Ast, im: ModuleId, id: NodeId, name: str, depth: u32) bool {
        if id == NODE_NONE || depth > 64 {
            return false;
        }
        let n = *ia.at_const(id);
        switch n.kind {
            NODE_IDENTIFIER => {
                let sp = n.as_data.name.text;
                return diag::span_str(self.mod_src(im), sp.start, sp.end) == name;
            },
            NODE_MEMBER => {
                let md = n.as_member();
                if self.ast_mentions_name(ia, im, md.member, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    md.object,
                    name,
                    depth + 1,
                ) {
                    return true;
                }
                return self.ast_list_mentions_name(ia, im, md.targs, name, depth + 1);
            },
            NODE_CALL => {
                let cd = n.as_data.call;
                return self.ast_mentions_name(ia, im, cd.callee, name, depth + 1) || self.ast_list_mentions_name(
                    ia,
                    im,
                    cd.args,
                    name,
                    depth + 1,
                );
            },
            NODE_UNARY => {
                return self.ast_mentions_name(ia, im, n.as_data.unary.operand, name, depth + 1);
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let bd = n.as_binary();
                return self.ast_mentions_name(ia, im, bd.left, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    bd.right,
                    name,
                    depth + 1,
                );
            },
            NODE_RANGE => {
                let pr = n.as_pattern_range();
                return self.ast_mentions_name(ia, im, pr.start, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    pr.end,
                    name,
                    depth + 1,
                );
            },
            NODE_BLOCK | NODE_INTERP | NODE_SELECT => {
                if self.ast_contracts_mention_name(ia, im, id, name, depth + 1) {
                    return true;
                }
                return self.ast_list_mentions_name(ia, im, n.as_data.block.statements, name, depth + 1);
            },
            NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_OLD | NODE_LAUNCH => {
                return self.ast_mentions_name(ia, im, n.as_data.single.value, name, depth + 1);
            },
            NODE_LET => {
                return self.ast_mentions_name(ia, im, n.as_data.let_stmt.value, name, depth + 1);
            },
            NODE_RETURN => {
                return self.ast_list_mentions_name(ia, im, n.as_data.return_stmt.values, name, depth + 1);
            },
            NODE_BREAK | NODE_CONTINUE => {
                return self.ast_mentions_name(ia, im, n.as_data.flow.value, name, depth + 1);
            },
            NODE_IF => {
                let fi = n.as_data.if_stmt;
                return self.ast_mentions_name(ia, im, fi.condition, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    fi.then_branch,
                    name,
                    depth + 1,
                ) || self.ast_mentions_name(ia, im, fi.else_branch, name, depth + 1);
            },
            NODE_WHILE => {
                let w = n.as_while();
                return self.ast_contracts_mention_name(ia, im, id, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    w.condition,
                    name,
                    depth + 1,
                ) || self.ast_mentions_name(ia, im, w.body, name, depth + 1);
            },
            NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR | NODE_FORALL | NODE_EXISTS => {
                let fd = ia.ext_for(id);
                return self.ast_contracts_mention_name(ia, im, id, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    fd.iterable,
                    name,
                    depth + 1,
                ) || self.ast_mentions_name(ia, im, fd.body, name, depth + 1);
            },
            NODE_INDEX => {
                let ix = n.as_data.index;
                return self.ast_mentions_name(ia, im, ix.object, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    ix.index,
                    name,
                    depth + 1,
                );
            },
            NODE_CAST => {
                return self.ast_mentions_name(ia, im, n.as_data.cast.expression, name, depth + 1);
            },
            NODE_GENERIC_SPECIALIZATION => {
                return self.ast_mentions_name(ia, im, n.as_data.specialization.expression, name, depth + 1);
            },
            NODE_MATCH => {
                let mx = n.as_data.match_expr;
                return self.ast_mentions_name(ia, im, mx.value, name, depth + 1) || self.ast_list_mentions_name(
                    ia,
                    im,
                    mx.arms,
                    name,
                    depth + 1,
                );
            },
            NODE_MATCH_ARM => {
                let ma = n.as_data.match_arm;
                return self.ast_mentions_name(ia, im, ma.guard, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    ma.body,
                    name,
                    depth + 1,
                );
            },
            NODE_SELECT_ARM => {
                let sa = n.as_select_arm();
                return self.ast_mentions_name(ia, im, sa.op, name, depth + 1) || self.ast_mentions_name(
                    ia,
                    im,
                    sa.value,
                    name,
                    depth + 1,
                ) || self.ast_mentions_name(ia, im, sa.body, name, depth + 1);
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                return self.ast_list_mentions_name(ia, im, n.as_data.array_literal.elements, name, depth + 1);
            },
            NODE_STRUCT_INITIALIZER => {
                let si = n.as_data.struct_initializer;
                return self.ast_list_mentions_name(ia, im, si.fields, name, depth + 1) || si.base != NODE_NONE && self.ast_mentions_name(
                    ia,
                    im,
                    si.base,
                    name,
                    depth + 1,
                );
            },
            NODE_FIELD_INITIALIZER => {
                return self.ast_mentions_name(ia, im, n.as_data.field_initializer.value, name, depth + 1);
            },
            NODE_CLOSURE => {
                return self.ast_mentions_name(ia, im, ia.ext(id).closure.body, name, depth + 1);
            },
            NODE_STATIC_ASSERT => {
                return self.ast_mentions_name(ia, im, n.as_data.binary.left, name, depth + 1);
            },
            NODE_VA_EXPR => {
                let vo = n.as_data.va_op;
                return self.ast_mentions_name(ia, im, vo.ap, name, depth + 1) || vo.op == VA_START && self.ast_mentions_name(
                    ia,
                    im,
                    vo.extra,
                    name,
                    depth + 1,
                );
            },
            NODE_CONST => {
                return self.ast_mentions_name(ia, im, n.as_data.const_def.value, name, depth + 1);
            },
            _ => {
                return false;
            },
        }
    }

    fn ast_list_mentions_name(self: &Self, ia: &Ast, im: ModuleId, l: NodeList, name: str, depth: u32) bool {
        for i in 0..l.len {
            if self.ast_mentions_name(ia, im, ia.list(l)[i as usize], name, depth) {
                return true;
            }
        }
        return false;
    }

    fn ast_contracts_mention_name(self: &Self, ia: &Ast, im: ModuleId, owner: NodeId, name: str, depth: u32) bool {
        let (cs, ce) = ia.contracts_of(owner);
        for i in cs..ce {
            let c = ia.contracts.at(i as usize);
            if self.ast_mentions_name(ia, im, c.expr, name, depth) {
                return true;
            }
        }
        return false;
    }

    fn default_delegates_only(self: &Self, ia: &Ast, im: ModuleId, req: NodeList, f: NodeId, sn: str) bool {
        let fd = ia.ext(f).function;
        if fd.is_ghost() || fd.body == NODE_NONE {
            return false;
        }
        let body = *ia.at_const(fd.body);
        if body.kind != NodeKind::NODE_BLOCK || body.as_data.block.statements.len != 1 {
            return false;
        }
        let st = *ia.at_const(ia.list(body.as_data.block.statements)[0]);
        let mut expr = NODE_NONE;
        if st.kind == NodeKind::NODE_RETURN {
            if st.as_data.return_stmt.values.len != 1 {
                return false;
            }
            expr = ia.list(st.as_data.return_stmt.values)[0];
        } else if st.kind == NodeKind::NODE_EXPRESSION_STATEMENT && !st.as_single().semi {
            expr = st.as_data.single.value;
        } else {
            return false;
        }
        let mut en = *ia.at_const(expr);
        if en.kind == NodeKind::NODE_UNARY && en.as_unary().op == TokenType::Bang {
            expr = en.as_data.unary.operand;
            en = *ia.at_const(expr);
        }
        if en.kind != NodeKind::NODE_CALL {
            return false;
        }
        let cd = en.as_data.call;
        let cn = *ia.at_const(cd.callee);
        if cn.kind != NodeKind::NODE_MEMBER {
            return false;
        }
        let md = cn.as_member();
        let ob = *ia.at_const(md.object);
        if ob.kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        for i in 0..cd.args.len {
            let mut an = *ia.at_const(ia.list(cd.args)[i as usize]);
            if an.kind == NodeKind::NODE_UNARY && (an.as_unary().op == TokenType::Ampersand || an.as_unary().op == TokenType::Star) {
                an = *ia.at_const(an.as_data.unary.operand);
            }
            if an.kind != NodeKind::NODE_IDENTIFIER {
                return false;
            }
        }
        let mn = *ia.at_const(md.member);
        if mn.kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let src = self.mod_src(im);
        let mname = diag::span_str(src, mn.as_data.name.text.start, mn.as_data.name.text.end);
        for k in 0..req.len {
            let t = ia.list(req)[k as usize];
            if t == f || ia.at_const(t).kind != NodeKind::NODE_FUNCTION || ia.ext(t).function.is_ghost() {
                continue;
            }
            let tn = ia.at_const(ia.ext_name(t)).as_data.name.text;
            if diag::span_str(src, tn.start, tn.end) == mname {
                return self.ast_contracts_mention_name(ia, im, t, sn, 0);
            }
        }
        return false;
    }

    fn default_relies_on_i(
        self: &Self,
        ia: &Ast,
        im: ModuleId,
        req: NodeList,
        f: NodeId,
        sn: str,
        depth: u32,
        vis: &mut Array<NodeId, 16>,
        nvis: &mut usize,
    ) bool {
        for i in 0..*nvis {
            if vis[i] == f {
                return false;
            }
        }
        if *nvis < 16 {
            vis[*nvis] = f;
            *nvis += 1;
        }
        let fd = ia.ext(f).function;
        let in_body = self.ast_mentions_name(ia, im, fd.body, sn, 0);
        if in_body {
            return true;
        }
        let in_ct = self.ast_contracts_mention_name(ia, im, f, sn, 0);
        if in_ct && !self.default_delegates_only(ia, im, req, f, sn) {
            return true;
        }
        if depth >= 4 {
            return false;
        }
        let src = self.mod_src(im);
        for k in 0..req.len {
            let t = ia.list(req)[k as usize];
            if t == f || ia.at_const(t).kind != NodeKind::NODE_FUNCTION || !ia.ext(t).function.is_spec() || ia.ext(t).function.body == NODE_NONE {
                continue;
            }
            let tn = ia.at_const(ia.ext_name(t)).as_data.name.text;
            let tname = diag::span_str(src, tn.start, tn.end);
            let tb = self.ast_mentions_name(ia, im, fd.body, tname, 0);
            let tc = !tb && self.ast_contracts_mention_name(ia, im, f, tname, 0) && !self.default_delegates_only(
                ia,
                im,
                req,
                f,
                tname,
            );
            if (tb || tc) && self.default_relies_on_i(ia, im, req, t, sn, depth + 1, vis, nvis) {
                return true;
            }
        }
        return false;
    }

    fn default_relies_on(self: &Self, ia: &Ast, im: ModuleId, req: NodeList, f: NodeId, sn: str, depth: u32) bool {
        let mut vis = Array::<NodeId, 16> {};
        let mut nvis: usize = 0;
        return self.default_relies_on_i(ia, im, req, f, sn, depth, &mut vis, &mut nvis);
    }

    fn super_relied(self: &mut Self, iface: DefId, req: NodeList, rid: NodeId, self_ty: TypeId) (DefId, tok::Span) {
        let none = (DefId { module: 0, node: NODE_NONE }, tok::Span { start: 0, end: 0 });
        if self_ty == TYPE_NONE || self_ty == TYPE_ERROR {
            return none;
        }
        let y = *self.type_at(self_ty);
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            tm = y.module;
            td = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE || y.is_vec() {
            let mut inst = TyInstance {};
            let _ = self.ast_ref().targs_of(self_ty, &mut inst);
            tm = inst.module;
            td = inst.decl;
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            tm = self.pkg().core_module;
            td = self.pkg().builtin_decl(y.builtin());
        }
        if td == NODE_NONE {
            return none;
        }
        let mut clo = Array::<DefId, 32> {};
        let nclo = self.dyn_super_closure(iface, &mut clo);
        let lim = pick(nclo < 0, 32, nclo);
        for i in 1..lim {
            let sb = clo[i as usize];
            if sb.node == NODE_NONE || self.mod_ast_ref(sb.module).at_const(sb.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let mut em: ModuleId = 0;
            let e = self.find_extend_as(tm, td, sb, &mut em);
            if e == NODE_NONE {
                continue;
            }
            let sreq = self.mod_ast_ref(sb.module).ext(sb.node).interface_def.items;
            for k in 0..sreq.len {
                let sid = self.mod_ast_ref(sb.module).list(sreq)[k as usize];
                if self.mod_ast_ref(sb.module).at_const(sid).kind != NodeKind::NODE_FUNCTION || !self.mod_ast_ref(
                    sb.module,
                ).ext(sid).function.is_spec() || self.mod_ast_ref(sb.module).ext(sid).function.body == NODE_NONE {
                    continue;
                }
                let sn = self.mod_ast_ref(sb.module).at_const(self.mod_ast_ref(sb.module).ext_name(sid)).as_data.name.text;
                let name = diag::span_str(self.mod_src(sb.module), sn.start, sn.end);
                if !self.default_relies_on(self.mod_ast_ref(iface.module), iface.module, req, rid, name, 0) {
                    continue;
                }
                let items = self.mod_ast_ref(em).ext(e).extend_def.items;
                for j in 0..items.len {
                    let hid = self.mod_ast_ref(em).list(items)[j as usize];
                    let hn = self.mod_ast_ref(em).at_const(self.mod_ast_ref(em).ext_name(hid)).as_data.name.text;
                    if self.mod_ast_ref(em).at_const(hid).kind == NodeKind::NODE_FUNCTION && diag::span_str(
                        self.mod_src(em),
                        hn.start,
                        hn.end,
                    ) == name {
                        return (sb, sn);
                    }
                }
            }
        }
        return none;
    }
    fn find_extend_member(self: &Self, extnode: NodeId, kind: NodeKind, name: tok::Span, nmod: ModuleId) NodeId {
        let a = self.ast_ref();
        let have = a.ext(extnode).extend_def.items;
        for j in 0..have.len {
            let hid = a.list(have)[j as usize];
            let hm = a.at_const(hid);
            if hm.kind == kind {
                let nnode = if kind == NodeKind::NODE_FUNCTION {
                    a.ext_name(hid)
                } else {
                    hm.as_data.type_alias.name
                };
                if spans_eq2(self.mod_src(nmod), name, self.source, a.at_const(nnode).as_data.name.text) {
                    return hid;
                }
            }
        }
        return NODE_NONE;
    }

    fn find_extend_item_named(self: &Self, extnode: NodeId, name: tok::Span, nmod: ModuleId) NodeId {
        return self.find_extend_member(extnode, NodeKind::NODE_FUNCTION, name, nmod);
    }
    fn tc_project_self_assoc(self: &mut Self, m: ModuleId, tynode: NodeId, ext: NodeId) TypeId {
        if tynode == NODE_NONE || ext == NODE_NONE {
            return TYPE_NONE;
        }
        let n = self.mod_ast_ref(m).at_const(tynode);
        if n.kind != NodeKind::NODE_TYPE_PATH || self.mod_ast_ref(m).at_const(tynode).as_data.type_path.parts.len < 2 {
            return TYPE_NONE;
        }
        let p0 = self.mod_ast_ref(m).list(self.mod_ast_ref(m).at_const(tynode).as_data.type_path.parts)[0];
        if !span_is(self.mod_src(m), self.mod_ast_ref(m).at_const(p0).as_data.name.text, "Self") {
            return TYPE_NONE;
        }
        let assoc = self.mod_ast_ref(m).at_const(
            self.mod_ast_ref(m).list(self.mod_ast_ref(m).at_const(tynode).as_data.type_path.parts)[1],
        ).as_data.name.text;
        let hm = self.tc_find_extend_alias(ext, assoc, m);
        if hm == NODE_NONE {
            return TYPE_NONE;
        }
        let aliased = self.ast_ref().at_const(hm).as_data.type_alias.ty;
        if aliased == NODE_NONE {
            return TYPE_NONE;
        }
        return self.lower_type_in(self.cur_module(), aliased);
    }

    fn tc_iface_cmp_type(
        self: &mut Self,
        m: ModuleId,
        tynode: NodeId,
        ext: NodeId,
        subp: *const DefId,
        suba: *const TypeId,
        nsub: i32,
    ) TypeId {
        let proj = self.tc_project_self_assoc(m, tynode, ext);
        if proj != TYPE_NONE {
            return proj;
        }
        return self.subst_type(self.lower_type_in(m, tynode), subp, suba, nsub);
    }

    fn extend_method_signature_matches(
        self: &mut Self,
        req: DefId,
        have: NodeId,
        ext: NodeId,
        subp0: *const DefId,
        suba0: *const TypeId,
        nsub0: i32,
    ) bool {
        let rf = self.mod_ast_ref(req.module).ext(req.node).function;
        let hf = self.ast_ref().ext(have).function;
        if rf.params.len != hf.params.len {
            return false;
        }
        let mut fp = Array::<DefId, 16> {};
        let mut fa = Array::<TypeId, 16> {};
        for k in 0..nsub0 {
            fp[k as usize] = unsafe subp0[k as usize];
            fa[k as usize] = unsafe suba0[k as usize];
        }
        let nsub = self.tc_method_gen_frame(
            req,
            DefId { module: self.cur_module(), node: have },
            &mut fp,
            &mut fa,
            nsub0,
        );
        if nsub < 0 {
            return false;
        }
        let subp = (&fp[0]) as *const DefId;
        let suba = (&fa[0]) as *const TypeId;
        for i in 0..rf.params.len {
            let rp = self.mod_ast_ref(req.module).list(rf.params)[i as usize];
            let hp = self.ast_ref().list(hf.params)[i as usize];
            let rt = self.tc_iface_cmp_type(
                req.module,
                self.mod_ast_ref(req.module).at_const(rp).as_data.parameter.ty,
                ext,
                subp,
                suba,
                nsub,
            );
            let ht = self.lower_type_in(self.cur_module(), self.ast_ref().at_const(hp).as_data.parameter.ty);
            if rt != ht && rt != TYPE_ERROR && ht != TYPE_ERROR && (i != 0 || !self.receiver_type_eq(rt, ht)) {
                return false;
            }
        }
        if rf.returns.len != hf.returns.len && (rf.returns.len > 1 || hf.returns.len > 1) {
            return false;
        }
        let nr = rf.returns.len | hf.returns.len;
        for k in 0..nr {
            let mut rt = TYPE_NONE;
            let mut ht = TYPE_NONE;
            if k < rf.returns.len {
                let rn = self.mod_ast_ref(req.module).slot_type_node(
                    self.mod_ast_ref(req.module).list(rf.returns)[k as usize],
                );
                rt = self.tc_iface_cmp_type(req.module, rn, ext, subp, suba, nsub);
            }
            if k < hf.returns.len {
                let hn = self.ast_ref().slot_type_node(self.ast_ref().list(hf.returns)[k as usize]);
                ht = self.lower_type_in(self.cur_module(), hn);
            }
            if rt != TYPE_ERROR && ht != TYPE_ERROR && !self.ret_eq(rt, ht) {
                return false;
            }
        }
        return true;
    }
    pub(module) fn tc_method_gen_frame(
        self: &mut Self,
        req: DefId,
        have: DefId,
        fp: &mut Array<DefId, 16>,
        fa: &mut Array<TypeId, 16>,
        n: i32,
    ) i32 {
        let mut out = n;
        for k in 0..self.tc_gen_list(req).len + 1 {
            let rg = self.tc_gen_slot(req, k);
            let hg = self.tc_gen_slot(have, k);
            if rg == NODE_NONE || hg == NODE_NONE {
                if rg != hg {
                    return -1;
                }
                break;
            }
            if out >= 16 {
                return -1;
            }
            fp[out as usize] = DefId { module: req.module, node: rg };
            fa[out as usize] = self.named_type_of(have.module, hg);
            out += 1;
        }
        for j in n..out {
            let rg = fp[j as usize].node;
            let hg = self.type_at(fa[j as usize]).as_data.decl;
            let rgp = self.mod_ast_ref(req.module).ext_gparam(rg);
            let hgp = self.mod_ast_ref(have.module).ext_gparam(hg);
            if rgp.is_const != hgp.is_const {
                return -1;
            }
            if rgp.is_const && self.subst_type(self.lower_type_in(req.module, rgp.const_type), &fp[0], &fa[0], out) != self.lower_type_in(
                have.module,
                hgp.const_type,
            ) {
                return -1;
            }
            if !self.tc_gen_bounds_cover(req, rg, have, hg, fp, fa, out, true) || !self.tc_gen_bounds_cover(
                have,
                hg,
                req,
                rg,
                fp,
                fa,
                out,
                false,
            ) {
                return -1;
            }
        }
        return out;
    }

    fn tc_gen_bound_at(self: &Self, f: DefId, g: NodeId, i: u32) NodeId {
        let a = self.mod_ast_ref(f.module);
        let inl = a.ext(g).generic_param.bounds;
        if i < inl.len {
            return a.list(inl)[i as usize];
        }
        let mut k = i - inl.len;
        let wc = a.ext(f.node).function.where_clause;
        for w in 0..wc.len {
            let wp = a.at_const(a.list(wc)[w as usize]).as_data.where_predicate;
            if a.resolution(wp.ty) != g {
                continue;
            }
            if k < wp.bounds.len {
                return a.list(wp.bounds)[k as usize];
            }
            k -= wp.bounds.len;
        }
        return NODE_NONE;
    }

    fn tc_gen_bound_count(self: &Self, f: DefId, g: NodeId) u32 {
        let a = self.mod_ast_ref(f.module);
        let mut k = a.ext(g).generic_param.bounds.len;
        let wc = a.ext(f.node).function.where_clause;
        for w in 0..wc.len {
            let wp = a.at_const(a.list(wc)[w as usize]).as_data.where_predicate;
            if a.resolution(wp.ty) == g {
                k += wp.bounds.len;
            }
        }
        return k;
    }

    fn tc_gen_bounds_cover(
        self: &mut Self,
        f: DefId,
        g: NodeId,
        of: DefId,
        og: NodeId,
        fp: &Array<DefId, 16>,
        fa: &Array<TypeId, 16>,
        n: i32,
        f_req: bool,
    ) bool {
        let on = self.tc_gen_bound_count(of, og);
        for i in 0..self.tc_gen_bound_count(f, g) {
            let b = self.tc_gen_bound_at(f, g, i);
            let mut found = false;
            for j in 0..on {
                let ob = self.tc_gen_bound_at(of, og, j);
                found = if f_req {
                    self.tc_bound_node_eq(f.module, b, g, of.module, ob, og, fp, fa, n)
                } else {
                    self.tc_bound_node_eq(of.module, ob, og, f.module, b, g, fp, fa, n)
                };
                if found {
                    break;
                }
            }
            if !found {
                return false;
            }
        }
        return true;
    }

    fn tc_bound_node_eq(
        self: &mut Self,
        rm: ModuleId,
        rb: NodeId,
        rg: NodeId,
        hm: ModuleId,
        hb: NodeId,
        hg: NodeId,
        fp: &Array<DefId, 16>,
        fa: &Array<TypeId, 16>,
        n: i32,
    ) bool {
        let rn = *self.mod_ast_ref(rm).at_const(rb);
        let hn = *self.mod_ast_ref(hm).at_const(hb);
        if rn.kind != hn.kind {
            return false;
        }
        if rn.kind == NodeKind::NODE_FUNCTION_TYPE {
            return rn.as_fn_type().is_move == hn.as_fn_type().is_move && self.subst_type(
                self.lower_type_in(rm, rb),
                &fp[0],
                &fa[0],
                n,
            ) == self.lower_type_in(hm, hb);
        }
        let ri = self.mod_ast_ref(rm).resolution_def(rb);
        let hi = self.mod_ast_ref(hm).resolution_def(hb);
        if ri.node == NODE_NONE || ri.module != hi.module || ri.node != hi.node {
            return false;
        }
        let mut rx = Tys8 {};
        let mut hx = Tys8 {};
        let rself = self.named_type_of(rm, rg);
        let hself = self.named_type_of(hm, hg);
        let rc = self.tc_bound_args(rm, rb, ri, rself, &mut rx);
        let hc = self.tc_bound_args(hm, hb, hi, hself, &mut hx);
        if rc != hc {
            return false;
        }
        for k in 0..rc {
            if self.subst_type(rx[k as usize], &fp[0], &fa[0], n) != hx[k as usize] {
                return false;
            }
        }
        if rn.kind != NodeKind::NODE_TYPE_PATH {
            return true;
        }
        let rbs = self.mod_ast_ref(rm).type_bindings(rb);
        let hbs = self.mod_ast_ref(hm).type_bindings(hb);
        if rbs.len != hbs.len {
            return false;
        }
        for k in 0..rbs.len {
            let rj = *self.mod_ast_ref(rm).at_const(self.mod_ast_ref(rm).list(rbs)[k as usize]);
            let rnm = self.mod_ast_ref(rm).at_const(rj.as_data.type_alias.name).as_data.name.text;
            let mut ok = false;
            for q in 0..hbs.len {
                let hj = *self.mod_ast_ref(hm).at_const(self.mod_ast_ref(hm).list(hbs)[q as usize]);
                let hnm = self.mod_ast_ref(hm).at_const(hj.as_data.type_alias.name).as_data.name.text;
                if spans_eq2(self.mod_src(rm), rnm, self.mod_src(hm), hnm) && self.subst_type(
                    self.lower_type_in(rm, rj.as_data.type_alias.ty),
                    &fp[0],
                    &fa[0],
                    n,
                ) == self.lower_type_in(hm, hj.as_data.type_alias.ty) {
                    ok = true;
                }
            }
            if !ok {
                return false;
            }
        }
        return true;
    }

    fn tc_find_extend_alias(self: &Self, extnode: NodeId, name: tok::Span, nmod: ModuleId) NodeId {
        return self.find_extend_member(extnode, NodeKind::NODE_TYPE_ALIAS, name, nmod);
    }

    fn tc_iface_declares_fn(self: &mut Self, iface: DefId, name: tok::Span) bool {
        if self.mod_ast_ref(iface.module).at_const(iface.node).kind != NodeKind::NODE_INTERFACE {
            return false;
        }
        let req = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.items;
        for i in 0..req.len {
            let rm = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).list(req)[i as usize]);
            if rm.kind == NodeKind::NODE_FUNCTION && spans_eq2(
                self.mod_src(iface.module),
                self.mod_ast_ref(iface.module).at_const(
                    self.mod_ast_ref(iface.module).ext(self.mod_ast_ref(iface.module).list(req)[i as usize]).function.name,
                ).as_data.name.text,
                self.source,
                name,
            ) {
                return true;
            }
        }
        return false;
    }

    // Verify that `extend` block `extnode` implements every required method, associated type, and
    // associated const of `iface` (and its super-interfaces up to `depth <= 8`), checking signatures
    // under `(subp, suba)[0..nsub]` and rejecting unrequested extra items on `depth == 0`.
    fn check_interface_requirements(
        self: &mut Self,
        extnode: NodeId,
        iface: DefId,
        self_ty: TypeId,
        subp: *const DefId,
        suba: *const TypeId,
        nsub: i32,
        depth: i32,
    ) {
        if iface.node == NODE_NONE || depth > 8 {
            return;
        }
        if self.mod_ast_ref(iface.module).at_const(iface.node).kind != NodeKind::NODE_INTERFACE {
            return;
        }
        let req = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.items;
        if depth == 0 {
            let items = self.ast_ref().ext(extnode).extend_def.items;
            for k in 0..items.len {
                let mid = self.ast_ref().list(items)[k as usize];
                let mn = self.ast_ref().at_const(mid);
                if mn.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let nsp = self.ast_ref().at_const(self.ast_ref().ext_name(mid)).as_data.name.text;
                if !self.tc_iface_declares_fn(iface, nsp) {
                    let isp = self.mod_ast_ref(iface.module).at_const(
                        self.mod_ast_ref(iface.module).ext_name(iface.node),
                    ).as_data.name.text;
                    self.errors.emit_span(
                        dc::NOT_MEMBER_INTERFACE_DEFINE_PLAIN_EXTEND,
                        self.ast_ref().at_const(self.ast_ref().ext_name(mid)).span,
                        format(
                            "'{}' is not a member of interface '{}': define it in a plain 'extend' of the type",
                            diag::span_str(self.source, nsp.start, nsp.end),
                            diag::span_str(self.mod_src(iface.module), isp.start, isp.end),
                        ),
                    );
                }
            }
        }
        let reflect_m = if depth == 0 {
            self.reflect_default_refused(iface, self_ty)
        } else {
            ""
        };
        for i in 0..req.len {
            let rid = self.mod_ast_ref(iface.module).list(req)[i as usize];
            let rm = *self.mod_ast_ref(iface.module).at_const(rid);
            if reflect_m.len() != 0 && rm.kind == NodeKind::NODE_FUNCTION && self.mod_ast_ref(iface.module).ext(rid).function.body != NODE_NONE {
                let rn = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(rid)).as_data.name.text;
                if diag::span_str(self.mod_src(iface.module), rn.start, rn.end) == reflect_m && self.find_extend_item_named(
                    extnode,
                    rn,
                    iface.module,
                ) == NODE_NONE {
                    let at = self.ast_ref().at_const(self.ast_ref().ext(extnode).extend_def.interface_type).span;
                    let tn = self.type_str(self_ty);
                    let kind = pick(self.tc_type_is_union(self_ty), "a union", "an enum");
                    self.errors.emit_span(
                        dc::WHICH_DEFAULT_DOES_NOT_SUPPORT,
                        at,
                        format("'{}' is {}, which the default '{}' does not support", tn.as_str(), kind, reflect_m),
                    );
                    self.errors.note(format("define '{}' in an 'extend' of the type", reflect_m));
                }
            }
            if rm.kind == NodeKind::NODE_TYPE_ALIAS && rm.as_data.type_alias.ty == NODE_NONE {
                let rn = self.mod_ast_ref(iface.module).at_const(rm.as_data.type_alias.name).as_data.name.text;
                let hm = self.tc_find_extend_alias(extnode, rn, iface.module);
                let at = self.ast_ref().at_const(self.ast_ref().ext(extnode).extend_def.interface_type).span;
                if hm == NODE_NONE {
                    self.errors.emit_span(
                        dc::MISSING_ASSOCIATED_TYPE_REQUIRED_INTERFACE,
                        at,
                        format(
                            "missing associated type '{}' required by this interface",
                            diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                        ),
                    );
                } else {
                    self.resolve_type(self.ast_ref().at_const(hm).as_data.type_alias.ty);
                    let want_lt = self.mod_ast_ref(iface.module).lifetimes_of(rid).len;
                    let have_lt = self.ast_ref().lifetimes_of(hm).len;
                    let want_g = rm.as_data.type_alias.generics.len;
                    let have_g = self.ast_ref().at_const(hm).as_data.type_alias.generics.len;
                    if want_lt != have_lt || want_g != have_g {
                        let hat = self.ast_ref().at_const(hm).span;
                        self.errors.emit_span(
                            dc::ASSOCIATED_TYPE_DOES_NOT_MATCH_INTERFACE,
                            hat,
                            format(
                                "associated type '{}' does not match the interface: it declares {} lifetime and {} type parameter(s)",
                                diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                                want_lt,
                                want_g,
                            ),
                        );
                    }
                }
                continue;
            }
            if rm.kind == NodeKind::NODE_FUNCTION {
                let rn = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(rid)).as_data.name.text;
                let hm = self.find_extend_item_named(extnode, rn, iface.module);
                let reqdef = DefId { module: iface.module, node: rid };
                if hm == NODE_NONE && self.mod_ast_ref(iface.module).ext(rid).function.body != NODE_NONE {
                    for k in 0..req.len {
                        let sid = self.mod_ast_ref(iface.module).list(req)[k as usize];
                        if sid == rid || self.mod_ast_ref(iface.module).at_const(sid).kind != NodeKind::NODE_FUNCTION || !self.mod_ast_ref(
                            iface.module,
                        ).ext(sid).function.is_spec() || self.mod_ast_ref(iface.module).ext(sid).function.body == NODE_NONE {
                            continue;
                        }
                        let sn = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(sid)).as_data.name.text;
                        if self.find_extend_item_named(extnode, sn, iface.module) == NODE_NONE || !self.default_relies_on(
                            self.mod_ast_ref(iface.module),
                            iface.module,
                            req,
                            rid,
                            diag::span_str(self.mod_src(iface.module), sn.start, sn.end),
                            0,
                        ) {
                            continue;
                        }
                        let at = self.ast_ref().at_const(self.ast_ref().ext(extnode).extend_def.interface_type).span;
                        self.errors.emit_span(
                            dc::MISSING_METHOD_REQUIRED_INTERFACE,
                            at,
                            format(
                                "missing '{}': this conformance defines '{}', which the interface's default body of '{}' relies on",
                                diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                                diag::span_str(self.mod_src(iface.module), sn.start, sn.end),
                                diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                            ),
                        );
                        break;
                    }
                    let (sb, ssn) = self.super_relied(iface, req, rid, self_ty);
                    if sb.node != NODE_NONE {
                        let at = self.ast_ref().at_const(self.ast_ref().ext(extnode).extend_def.interface_type).span;
                        let sbn = self.mod_ast_ref(sb.module).at_const(self.mod_ast_ref(sb.module).ext_name(sb.node)).as_data.name.text;
                        self.errors.emit_span(
                            dc::MISSING_METHOD_REQUIRED_INTERFACE,
                            at,
                            format(
                                "missing '{}': the conformance to '{}' defines '{}', which the interface's default body of '{}' relies on",
                                diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                                diag::span_str(self.mod_src(sb.module), sbn.start, sbn.end),
                                diag::span_str(self.mod_src(sb.module), ssn.start, ssn.end),
                                diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                            ),
                        );
                    }
                    continue;
                }
                if hm == NODE_NONE {
                    let at = self.ast_ref().at_const(self.ast_ref().ext(extnode).extend_def.interface_type).span;
                    self.errors.emit_span(
                        dc::MISSING_METHOD_REQUIRED_INTERFACE,
                        at,
                        format(
                            "missing method '{}' required by this interface",
                            diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                        ),
                    );
                } else if !self.extend_method_signature_matches(reqdef, hm, extnode, subp, suba, nsub) {
                    let at = self.ast_ref().at_const(hm).span;
                    self.errors.emit_span(
                        dc::METHOD_DOES_NOT_MATCH_INTERFACE_SIGNATURE,
                        at,
                        format(
                            "method '{}' does not match interface signature",
                            diag::span_str(self.mod_src(iface.module), rn.start, rn.end),
                        ),
                    );
                } else {
                    self.check_method_qualifiers(reqdef, hm, rn);
                }
            }
        }
        let bounds = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.bounds;
        for i in 0..bounds.len {
            let sbid = self.mod_ast_ref(iface.module).list(bounds)[i as usize];
            let sb = self.mod_ast_ref(iface.module).resolution_def(sbid);
            if sb.node == NODE_NONE {
                continue;
            }
            let mut wa = Tys8 {};
            let wn = self.tc_bound_want(iface.module, sbid, sb, self_ty, subp, suba, nsub, null, null, 0, &mut wa);
            if !self.type_satisfies_in(self_ty, sb, wa.as_slice()[0..wn as usize], 0) {
                let at = self.ast_ref().at_const(self.ast_ref().ext(extnode).extend_def.interface_type).span;
                self.errors.emit_span(
                    dc::TYPE_DOES_NOT_SATISFY_REQUIRED_SUPERINTERFACE,
                    at,
                    format("type does not satisfy required superinterface"),
                );
            }
        }
    }
    fn check_copy_conformance(self: &mut Self, id: NodeId, iface: DefId, self_ty: TypeId) {
        if self.in_gen_extend || !self.is_copy_iface(iface) || self_ty == TYPE_NONE || self.tc_copy_marker(self_ty, 0) {
            return;
        }
        let itype = self.ast_ref().ext(id).extend_def.interface_type;
        let sp = self.ast_ref().at_const(itype).span;
        let ty = self.type_str(self_ty);
        let why = if self.tc_type_is_free(self_ty) {
            "it owns memory, and a bitwise copy would free that memory twice"
        } else {
            "a member is not 'Copy'"
        };
        self.errors.emit_span(
            dc::COPY_CANNOT_DECLARED,
            sp,
            format("'Copy' cannot be declared for '{}': {}", ty.as_str(), why),
        );
    }
    fn check_hash_conformance(self: &mut Self, id: NodeId, iface: DefId, self_ty: TypeId) {
        if self.in_gen_extend {
            return;
        }
        let bh = is_ph(iface, self.ph_bhash);
        let ord = is_ph(iface, self.ph_ord);
        if !is_ph(iface, self.ph_hash) && !bh && !ord || self_ty == TYPE_NONE || self.tc_cell_free(self_ty, 0) {
            return;
        }
        let itype = self.ast_ref().ext(id).extend_def.interface_type;
        let sp = self.ast_ref().at_const(itype).span;
        let ty = self.type_str(self_ty);
        self.errors.emit_span(
            dc::HASH_HOLDS_CELL,
            sp,
            format(
                "'{}' cannot conform to '{}': it may hold an 'UnsafeCell', so its value may change in place",
                ty.as_str(),
                pick(bh, "BuildHasher", pick(ord, "Ord", "Hash")),
            ),
        );
    }

    pub(module) fn tc_param_cell_free(self: &mut Self, pmod: ModuleId, pdecl: NodeId) bool {
        let mut bs = BoundArr8 {};
        let nb = self.collect_param_bounds_full(pmod, pdecl, &mut bs);
        for i in 0..nb {
            let d = bs[i as usize].iface;
            if is_ph(d, self.ph_hash) || is_ph(d, self.ph_bhash) || is_ph(d, self.ph_ord) {
                return true;
            }
            if d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let mut clo = Array::<DefId, 32> {};
            let n = self.dyn_super_closure(d, &mut clo);
            let lim = pick(n < 0, 32, n);
            for k in 1..lim {
                let s = clo[k as usize];
                if is_ph(s, self.ph_hash) || is_ph(s, self.ph_bhash) || is_ph(s, self.ph_ord) {
                    return true;
                }
            }
        }
        return false;
    }
    pub(module) fn tc_cell_free(self: &mut Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || ty == TYPE_ERROR {
            return true;
        }
        if depth > BOUND_MAX_DEPTH {
            return false;
        }
        let y = *self.type_at(ty);
        let k = y.kind;
        if k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC || k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_NEVER || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_OPAQUE || y.is_vec() {
            return true;
        }
        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            return self.tc_cell_free(y.as_data.elem, depth + 1);
        }
        if k == TypeKind::TYPE_ARRAY {
            return self.tc_cell_free(y.as_data.arr.elem, depth + 1);
        }
        if k == TypeKind::TYPE_DYN {
            return false;
        }
        let key = SatKey { ty: ty, depth: depth, kind: 9, iface: DefId { module: 0, node: NODE_NONE }, args: TYPE_NONE };
        let mut f = SatFrame { fx: 0, mark_n: 0, on: false };
        let hit = self.sat_open(&key, &mut f);
        if hit >= 0 {
            return hit != 0;
        }
        let r = self.tc_cell_free_aggregate(ty, depth);
        self.sat_close(key, &f, r);
        return r;
    }
    fn tc_cell_free_aggregate(self: &mut Self, ty: TypeId, depth: i32) bool {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(ty, &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return true;
        }
        if self.is_unsafe_cell_decl(om, od) {
            return false;
        }
        let dn = *self.mod_ast_ref(om).at_const(od);
        let is_enum = dn.kind == NodeKind::NODE_ENUM;
        if dn.kind != NodeKind::NODE_STRUCT && !is_enum {
            return true;
        }
        let is_tuple = self.mod_ast_ref(om).ext_agg(od).is_tuple;
        let ms = self.mod_ast_ref(om).ext(od).aggregate.members;
        for i in 0..ms.len {
            let mid = self.mod_ast_ref(om).list(ms)[i as usize];
            let mn = *self.mod_ast_ref(om).at_const(mid);
            if !is_enum && (mn.kind == NodeKind::NODE_FIELD || is_tuple) {
                let tn = pick(mn.kind == NodeKind::NODE_FIELD, mn.as_data.field.ty, mid);
                let ft = self.tc_member_type(self.lower_type_in(om, tn), &gp[0], &ga[0], gn);
                if !self.tc_cell_free(ft, depth + 1) {
                    return false;
                }
            } else if is_enum && mn.kind == NodeKind::NODE_VARIANT {
                for p in 0..mn.as_data.variant.payload.len {
                    let pid = self.mod_ast_ref(om).list(mn.as_data.variant.payload)[p as usize];
                    let pe = *self.mod_ast_ref(om).at_const(pid);
                    let tn = pick(pe.kind == NodeKind::NODE_FIELD, pe.as_data.field.ty, pid);
                    let ft = self.tc_member_type(self.lower_type_in(om, tn), &gp[0], &ga[0], gn);
                    if !self.tc_cell_free(ft, depth + 1) {
                        return false;
                    }
                }
            }
        }
        return true;
    }
    fn check_marker_is_unsafe(self: &mut Self, id: NodeId, iface: DefId) {
        let send = self.is_send_iface(iface);
        let zero = iface.module == self.ph_zeroable.mid && iface.node == self.ph_zeroable.node && iface.node != NODE_NONE;
        if !send && !zero && !self.is_sync_iface(iface) {
            return;
        }
        if self.ast_ref().ext_extend(id).is_unsafe {
            return;
        }
        let itype = self.ast_ref().ext(id).extend_def.interface_type;
        let sp = self.ast_ref().at_const(itype).span;
        let name = if send {
            "Send"
        } else if zero {
            "Zeroable"
        } else {
            "Sync"
        };
        self.errors.emit_span(
            dc::ASSERTING_REQUIRES_UNSAFE_EXTEND,
            sp,
            format("asserting '{}' requires 'unsafe extend'", name),
        );
        self.errors.note(
            format(
                "{}",
                "nothing verifies this: write 'unsafe extend' to take responsibility for it, or let the compiler derive the marker from the fields",
            ),
        );
    }

    fn check_method_qualifiers(self: &mut Self, req: DefId, hm: NodeId, rn: tok::Span) {
        let rf = self.mod_ast_ref(req.module).ext(req.node).function;
        let hf = self.ast_ref().ext(hm).function;
        let at = self.ast_ref().at_const(hm).span;
        let name = diag::span_str(self.mod_src(req.module), rn.start, rn.end);
        if rf.is_unsafe() != hf.is_unsafe() {
            let what = if rf.is_unsafe() {
                "is declared 'unsafe fn' by this interface"
            } else {
                "is not declared 'unsafe fn' by this interface, so a caller through the bound makes no promise"
            };
            self.errors.emit_span(dc::METHOD_QUALIFIER_MISMATCH, at, format("method '{}' {}", name, what));
        }
        if rf.is_const() && !hf.is_const() {
            self.errors.emit_span(
                dc::METHOD_DECLARED_CONST_FN_INTERFACE,
                at,
                format("method '{}' is declared 'const fn' by this interface", name),
            );
        }
        if rf.is_spec() != hf.is_spec() {
            let what = if rf.is_spec() {
                "is declared 'spec fn' by this interface"
            } else {
                "is not declared 'spec fn' by this interface"
            };
            self.errors.emit_span(dc::METHOD_QUALIFIER_MISMATCH, at, format("method '{}' {}", name, what));
        }
    }

    pub(module) fn tc_extend_self_frame(self: &mut Self, id: NodeId, iface: DefId, subp: &mut Defs8, suba: &mut Tys8) i32 {
        let target = self.ast_ref().ext(id).extend_def.target_type;
        subp[0] = DefId { module: iface.module, node: iface.node };
        suba[0] = self.resolve_type(target);
        let mut nsub: i32 = 1;
        let itype = self.ast_ref().ext(id).extend_def.interface_type;
        if self.mod_ast_ref(iface.module).at_const(iface.node).kind == NodeKind::NODE_INTERFACE && self.ast_ref().at_const(
            itype,
        ).kind == NodeKind::NODE_TYPE_PATH {
            let gens = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.generics;
            let targs = self.ast_ref().at_const(itype).as_data.type_path.args;
            let mut i: u32 = 0;
            while i < gens.len && i < targs.len && nsub < 8 {
                let gid = self.mod_ast_ref(iface.module).list(gens)[i as usize];
                let aid = self.ast_ref().list(targs)[i as usize];
                let m = self.cur_module();
                let want = self.tc_gen_bt(iface, i);
                let is_c = self.tc_arg_is_const(m, aid);
                let t = if is_c {
                    self.tc_const_arg(m, aid, want)
                } else {
                    self.tc_const_pos(self.tc_arg_type(m, aid, iface, i), want, m, aid)
                };
                subp[nsub as usize] = DefId { module: iface.module, node: gid };
                suba[nsub as usize] = self.tc_const_enum_arg(
                    self.tc_arg_kind(t, m, aid, iface, i, is_c),
                    m,
                    aid,
                    iface.module,
                    self.tc_gen_param(iface, i),
                );
                nsub = nsub + 1;
                i = i + 1;
            }
            while i < gens.len && nsub < 8 {
                let gid = self.mod_ast_ref(iface.module).list(gens)[i as usize];
                let dft = self.mod_ast_ref(iface.module).ext(gid).generic_param.default_type;
                if dft == NODE_NONE {
                    break;
                }
                let d = self.lower_type_in(iface.module, dft);
                subp[nsub as usize] = DefId { module: iface.module, node: gid };
                suba[nsub as usize] = self.subst_type(d, &subp[0], &suba[0], nsub);
                nsub = nsub + 1;
                i = i + 1;
            }
        }
        return nsub;
    }

    const fn tc_gp_index(self: &Self, ext: NodeId, p: NodeId) i32 {
        let gens = self.ast_ref().ext(ext).extend_def.generics;
        for i in 0..gens.len {
            if self.ast_ref().list(gens)[i as usize] == p {
                return i as i32;
            }
        }
        return -1;
    }

    fn tc_dup_ty_eq(self: &Self, ta: TypeId, tb: TypeId, ea: NodeId, eb: NodeId) bool {
        if ta == tb {
            return true;
        }
        let ya = *self.type_at(ta);
        let yb = *self.type_at(tb);
        if ya.kind != yb.kind {
            return false;
        }
        if ya.kind == TypeKind::TYPE_GENERIC {
            let pa = self.tc_gp_index(ea, ya.as_data.decl);
            return pa >= 0 && pa == self.tc_gp_index(eb, yb.as_data.decl);
        }
        if ya.kind == TypeKind::TYPE_INSTANCE {
            let ia = *self.ast_ref().instance(ya.as_data.inst);
            let ib = *self.ast_ref().instance(yb.as_data.inst);
            if ia.module != ib.module || ia.decl != ib.decl || ia.n != ib.n {
                return false;
            }
            for k in 0..ia.n {
                if !self.tc_dup_ty_eq(ia.args[k as usize], ib.args[k as usize], ea, eb) {
                    return false;
                }
            }
            return true;
        }
        if ya.kind == TypeKind::TYPE_POINTER || ya.kind == TypeKind::TYPE_REFERENCE || ya.kind == TypeKind::TYPE_SLICE {
            return ya.qualifier == yb.qualifier && self.tc_dup_ty_eq(ya.as_data.elem, yb.as_data.elem, ea, eb);
        }
        return false;
    }

    fn dup_index_build(self: &mut Self) {
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        for _ in 0..items.len {
            self.dup_next.push(EXT_END);
        }
        let mut i = items.len;
        while i > 0 {
            i = i - 1;
            let id = self.ast_ref().list(items)[i as usize];
            let n = self.ast_ref().at_const(id);
            if n.kind != NodeKind::NODE_EXTEND || self.ast_ref().ext(id).extend_def.interface_type == NODE_NONE || self.pkg().is_gen_tmpl_ext(
                self.cur_module(),
                id,
            ) {
                continue;
            }
            let key = ConfKey {
                iface: self.ast_ref().resolution_def(self.ast_ref().ext(id).extend_def.interface_type),
                tgt: self.ast_ref().resolution_def(self.ast_ref().ext(id).extend_def.target_type),
            };
            switch self.dup_heads.entry(key) {
                Occupied(mut o) => {
                    self.dup_next[i as usize] = *o.get();
                    *o.get_mut() = i;
                },
                Vacant(v) => {
                    v.insert(i);
                },
            }
        }
        self.dup_built = true;
    }

    const fn tc_item_name(self: &Self, m: ModuleId, it: NodeId) tok::Span {
        let n = self.mod_ast_ref(m).at_const(it);
        if n.kind == NodeKind::NODE_FUNCTION {
            let fnm = self.mod_ast_ref(m).ext_name(it);
            if fnm == NODE_NONE || self.mod_ast_ref(m).at_const(fnm).kind != NodeKind::NODE_IDENTIFIER {
                return tok::Span::empty();
            }
            return self.mod_ast_ref(m).at_const(fnm).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_CONST {
            return self.mod_ast_ref(m).at_const(n.as_data.const_def.name).as_data.name.text;
        }
        return tok::Span::empty();
    }

    fn tc_ext_item_named(self: &Self, e: DefId, src: str, name: tok::Span) NodeId {
        let items = self.mod_ast_ref(e.module).ext(e.node).extend_def.items;
        for k in 0..items.len {
            let it = self.mod_ast_ref(e.module).list(items)[k as usize];
            let nm = self.tc_item_name(e.module, it);
            if nm.end != nm.start && spans_eq2(src, name, self.mod_src(e.module), nm) {
                return it;
            }
        }
        return NODE_NONE;
    }

    pub(module) fn tc_dup_defs(self: &mut Self, x1: DefId, x2: DefId) bool {
        if x1.node == NODE_NONE || x2.node == NODE_NONE {
            return false;
        }
        let n1 = self.mod_ast_ref(x1.module).at_const(x1.node);
        let n2 = self.mod_ast_ref(x2.module).at_const(x2.node);
        if n1.kind != NodeKind::NODE_EXTEND || n2.kind != NodeKind::NODE_EXTEND || self.mod_ast_ref(x1.module).ext(
            x1.node,
        ).extend_def.interface_type != NODE_NONE || self.mod_ast_ref(x2.module).ext(x2.node).extend_def.interface_type != NODE_NONE {
            return false;
        }
        return x1.module == x2.module && x1.node == x2.node || self.tc_exts_overlap(x1, x2);
    }

    pub(module) fn check_dup_items(self: &mut Self, id: NodeId) {
        let m = self.cur_module();
        let ed = self.ast_ref().ext_extend(id);
        if ed.is_generative {
            return;
        }
        let tg = self.tc_peel_target(self.ast_ref().resolution_def(ed.target_type));
        if tg.node == NODE_NONE {
            return;
        }
        let mut prior = Vector::<NodeId>::new();
        let mut c = self.ext_begin(tg.module, tg.node);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE || e.module == m && e.node == id {
                break;
            }
            if e.module == m && !self.pkg().is_gen_tmpl_ext(e.module, e.node) && self.tc_dup_defs(
                e,
                DefId { module: m, node: id },
            ) {
                prior.push(e.node);
            }
        }
        let use_ht = ed.items.len >= 8;
        let mut ht = Vector::<u32>::new();
        let mut hmask: usize = 0;
        let mut names = Vector::<tok::Span>::new();
        if use_ht {
            let mut cap: usize = 16;
            while cap < ed.items.len as usize * 2 {
                cap *= 2;
            }
            ht.resize_default(cap);
            hmask = cap - 1;
            names.reserve(ed.items.len as usize);
        }
        for j in 0..ed.items.len {
            let it = self.ast_ref().list(ed.items)[j as usize];
            let nm = self.tc_item_name(m, it);
            if use_ht {
                names.push(nm);
            }
            if nm.end == nm.start {
                continue;
            }
            let mut first = NODE_NONE;
            for k in 0..prior.len() {
                first = self.tc_ext_item_named(DefId { module: m, node: prior[k] }, self.source, nm);
                if first != NODE_NONE {
                    break;
                }
            }
            if use_ht {
                let mut h: u64 = 0xCBF29CE484222325u64;
                for bi in nm.start..nm.end {
                    h = (h ^ self.source[bi as usize] as u64).wrapping_mul(0x100000001B3u64);
                }
                let mut slot = h as usize & hmask;
                loop {
                    let e = ht[slot];
                    if e == 0 {
                        ht[slot] = j + 1;
                        break;
                    }
                    if spans_eq2(self.source, nm, self.source, names[(e - 1) as usize]) {
                        if first == NODE_NONE {
                            first = self.ast_ref().list(ed.items)[(e - 1) as usize];
                        }
                        break;
                    }
                    slot = slot + 1 & hmask;
                }
            } else {
                for k in 0..j {
                    let pk = self.ast_ref().list(ed.items)[k as usize];
                    let pn = self.tc_item_name(m, pk);
                    if first == NODE_NONE && pn.end != pn.start && spans_eq2(self.source, nm, self.source, pn) {
                        first = pk;
                    }
                }
            }
            if first != NODE_NONE {
                let tsp = self.ast_ref().at_const(ed.target_type).span;
                self.errors.emit_span(
                    dc::DUPLICATE_DEFINITION,
                    nm,
                    format(
                        "duplicate definition of '{}' for '{}'",
                        diag::span_str(self.source, nm.start, nm.end),
                        diag::span_str(self.source, tsp.start, tsp.end),
                    ),
                );
                let fsp = self.tc_item_name(m, first);
                let pf = self.pkg().modules[m as usize].file.as_str();
                let site = diag::render_site(self.source, pf, fsp.start, fsp.end - fsp.start);
                self.errors.note(format("the first definition is here\n{}", site.as_str()));
                self.errors.note(
                    format(
                        "a name is defined once for any one instance: only extends that apply to no common instance, or distinct conformances, may each define it",
                    ),
                );
            }
        }
    }

    const fn tc_module_before(self: &Self, a: ModuleId, b: ModuleId, home: ModuleId) bool {
        let ra = pick(self.pkg().modules[a as usize].prelude, 0, pick(a == home, 1, 2));
        let rb = pick(self.pkg().modules[b as usize].prelude, 0, pick(b == home, 1, 2));
        return ra < rb || ra == rb && a < b;
    }

    pub(package) fn check_cross_module_dup_items(self: &mut Self) {
        let m = self.cur_module();
        let mut mine = Vector::<NodeId>::new();
        let mut tgs = Vector::<DefId>::new();
        for i in 0..self.ext_count(m) {
            let id = self.ext_at(m, i);
            let ed = self.ast_ref().ext_extend(id);
            if ed.interface_type != NODE_NONE || ed.target_type == NODE_NONE {
                continue;
            }
            let tg = self.tc_peel_target(self.ast_ref().resolution_def(ed.target_type));
            if tg.node != NODE_NONE {
                mine.push(id);
                tgs.push(tg);
            }
        }
        if mine.len() == 0 {
            return;
        }
        let mut others = Vector::<DefId>::new();
        let mut owner = Vector::<usize>::new();
        for oi in 0..self.pkg_count() {
            let om = oi as ModuleId;
            if om == m {
                continue;
            }
            for i in 0..self.ext_count(om) {
                let e = DefId { module: om, node: self.ext_at(om, i) };
                let oed = self.mod_ast_ref(om).ext_extend(e.node);
                if oed.interface_type != NODE_NONE || oed.target_type == NODE_NONE {
                    continue;
                }
                let otg = self.tc_peel_target(self.mod_ast_ref(om).resolution_def(oed.target_type));
                for k in 0..tgs.len() {
                    if tgs[k].module != otg.module || tgs[k].node != otg.node || !self.tc_module_before(
                        om,
                        m,
                        otg.module,
                    ) {
                        continue;
                    }
                    others.push(e);
                    owner.push(k);
                }
            }
        }
        for k in 0..mine.len() {
            let id = mine[k];
            let ed = self.ast_ref().ext_extend(id);
            for j in 0..ed.items.len {
                let it = self.ast_ref().list(ed.items)[j as usize];
                let nm = self.tc_item_name(m, it);
                if nm.end == nm.start {
                    continue;
                }
                let mut first = DefId { module: 0, node: NODE_NONE };
                for o in 0..others.len() {
                    if owner[o] != k {
                        continue;
                    }
                    if first.node != NODE_NONE && !self.tc_module_before(others[o].module, first.module, tgs[k].module) {
                        continue;
                    }
                    let pk = self.tc_ext_item_named(others[o], self.source, nm);
                    if pk != NODE_NONE && self.tc_exts_overlap(others[o], DefId { module: m, node: id }) {
                        first = DefId { module: others[o].module, node: pk };
                    }
                }
                if first.node == NODE_NONE {
                    continue;
                }
                let tsp = self.ast_ref().at_const(ed.target_type).span;
                self.errors.emit_span(
                    dc::DUPLICATE_DEFINITION_MODULE_ALSO_DEFINES,
                    nm,
                    format(
                        "duplicate definition of '{}' for '{}': module '{}' also defines it",
                        diag::span_str(self.source, nm.start, nm.end),
                        diag::span_str(self.source, tsp.start, tsp.end),
                        self.pkg().modules[first.module as usize].path.as_str(),
                    ),
                );
                let fsp = self.tc_item_name(first.module, first.node);
                let site = diag::render_site(
                    self.mod_src(first.module),
                    &self.pkg().modules[first.module as usize].file,
                    fsp.start,
                    fsp.end - fsp.start,
                );
                self.errors.note(format("the other definition is here\n{}", site.as_str()));
                self.errors.note(
                    format(
                        "a name is defined once for any one instance across the whole package: rename or remove one of the two",
                    ),
                );
            }
        }
    }

    pub(module) fn check_extend_conformance(self: &mut Self, id: NodeId) {
        let itype = self.ast_ref().ext(id).extend_def.interface_type;
        let iface = self.ast_ref().resolution_def(itype);
        if iface.node == NODE_NONE {
            return;
        }
        if self.mod_ast_ref(iface.module).at_const(iface.node).kind == NodeKind::NODE_INTERFACE && self.mod_ast_ref(
            iface.module,
        ).ext(iface.node).interface_def.is_sealed != 0 {
            let cm_pkg = self.pkg().modules.at(self.cur_module() as usize).pkg;
            let im_pkg = self.pkg().modules.at(iface.module as usize).pkg;
            if cm_pkg != im_pkg {
                let sp = self.ast_ref().at_const(itype).span;
                self.errors.emit_span(
                    dc::SEALED_INTERFACE_EXTEND,
                    sp,
                    format("cannot implement sealed interface outside its declaring package"),
                );
            }
        }
        self.check_marker_is_unsafe(id, iface);
        let mut subp = Defs8 {};
        let mut suba = Tys8 {};
        let nsub = self.tc_extend_self_frame(id, iface, &mut subp, &mut suba);
        let itn = self.ast_ref().ext(id).extend_def.interface_type;
        if self.ast_ref().at_const(itn).kind == NodeKind::NODE_TYPE_PATH {
            let targs = self.ast_ref().at_const(itn).as_data.type_path.args;
            let mut i: u32 = 0;
            while i < targs.len && (i + 1) as i32 < nsub {
                let an = self.ast_ref().list(targs)[i as usize];
                if self.ast_ref().type_of(an) == TYPE_NONE {
                    self.ast_mut().set_type(an, suba[(i + 1) as usize]);
                }
                i += 1;
            }
        }
        if nsub > 0 && self.ast_ref().type_of(itn) == TYPE_NONE {
            let dt = self.ast_mut().intern_dyn(
                iface.module,
                iface.node,
                suba.as_slice()[1..nsub as usize],
                TypeQualifier::TYPE_QUAL_NONE as u8,
            );
            self.ast_mut().set_type(itn, dt);
        }
        self.check_copy_conformance(id, iface, suba[0]);
        self.check_hash_conformance(id, iface, suba[0]);
        if self.is_free_iface(iface) && self.tc_extern_type(suba[0]) {
            let sp = self.ast_ref().at_const(itn).span;
            let tb = self.type_str(suba[0]);
            self.errors.emit_span(
                dc::TYPE_EXTERN_C_BLOCK_CANNOT_IMPLEMENT,
                sp,
                format("'{}' is a type of an 'extern \"C\"' block: it cannot implement 'Free'", tb.as_str()),
            );
            self.errors.note(
                format(
                    "a C type is a C value that copies and has no drop glue; wrap it in a struct that implements 'Free'",
                ),
            );
        }
        let lanes = self.iface_named(iface, "SimdElement") || self.iface_named(iface, "SimdInt") || self.iface_named(
            iface,
            "SimdSigned",
        ) || self.iface_named(iface, "SimdFloat");
        if !self.tc_in_std() && lanes && self.pkg().modules[iface.module as usize].prelude {
            let itype = self.ast_ref().ext(id).extend_def.interface_type;
            let isp = self.ast_ref().at_const(itype).span;
            self.errors.emit_span(
                dc::ONLY_SIMD_LANE_TYPES_STD_IMPLEMENT,
                isp,
                format(
                    "only the SIMD lane types in `std` implement `{}`",
                    diag::span_str(self.source, isp.start, isp.end),
                ),
            );
        }
        let tgt = self.ast_ref().resolution_def(self.ast_ref().ext(id).extend_def.target_type);
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        if !self.dup_built {
            self.dup_index_build();
        }
        let mut at = switch self.dup_heads.get(&ConfKey { iface: iface, tgt: tgt }) {
            Some(v) => *v,
            None => EXT_END,
        };
        while at != EXT_END {
            let prev = self.ast_ref().list(items)[at as usize];
            if prev == id {
                break;
            }
            at = self.dup_next[at as usize];
            let pit = self.ast_ref().ext(prev).extend_def.interface_type;
            let mut psubp = Defs8 {};
            let mut psuba = Tys8 {};
            let pnsub = self.tc_extend_self_frame(prev, iface, &mut psubp, &mut psuba);
            let mut same = pnsub == nsub;
            let mut k: i32 = 0;
            while same && k < nsub {
                same = self.tc_dup_ty_eq(psuba[k as usize], suba[k as usize], prev, id);
                k = k + 1;
            }
            if same {
                let sp = self.ast_ref().at_const(itype).span;
                self.errors.emit_span(
                    dc::DUPLICATE_CONFORMANCE_TYPE_ALREADY_DECLARES,
                    sp,
                    format(
                        "duplicate conformance: the type already declares 'as {}'",
                        diag::span_str(self.source, sp.start, sp.end),
                    ),
                );
                let pf = self.pkg().modules[self.cur_module() as usize].file.as_str();
                let psp = self.ast_ref().at_const(pit).span;
                let site = diag::render_site(self.source, pf, psp.start, psp.end - psp.start);
                self.errors.note(format("the first conformance is declared here\n{}", site.as_str()));
                self.errors.note(
                    format(
                        "a type conforms to an interface once; merge the items into the first 'extend', or remove one",
                    ),
                );
                return;
            }
        }
        if !self.tc_check_blanket_overlap(id, iface, &suba, nsub) {
            return;
        }
        if self.ast_ref().ext_extend(id).is_generative {
            return;
        }
        self.check_interface_requirements(id, iface, suba[0], &subp[0], &suba[0], nsub, 0);
    }

    fn tc_check_blanket_overlap(self: &mut Self, id: NodeId, iface: DefId, suba: &Tys8, nsub: i32) bool {
        let m = self.cur_module();
        let mine = self.tc_ext_is_blanket(m, id);
        let _ = self.ext_begin(m, NODE_NONE);
        for i in 0..self.ext_blankets.len() {
            let h = self.ext_blankets[i];
            if h.m == m && h.node >= id {
                continue;
            }
            let hd = self.mod_ast_ref(h.m).ext_extend(h.node);
            let hr = self.mod_ast_ref(h.m).resolution_def(hd.interface_type);
            if hr.module != iface.module || hr.node != iface.node {
                continue;
            }
            let mut ka = Tys8 {};
            let g = pick(hd.generics.len < 8, hd.generics.len, 8) as i32;
            let kn = if mine {
                for k in 0..g {
                    ka[k as usize] = TYPE_NONE;
                }
                let pat = self.tc_ext_pattern(h.m, h.node);
                ka[ext_blanket(self.ast_ref(), pat, self.mod_ast_ref(h.m), h.m, h.node) as usize] = suba[0];
                g
            } else {
                self.tc_ext_bind(h.m, h.node, suba[0], &mut ka)
            };
            let wn = pick(nsub > 0, nsub - 1, 0);
            if kn < 0 || !self.tc_conf_args_match(
                h.m,
                h.node,
                iface,
                &mut ka,
                kn,
                suba[0],
                suba.as_slice()[1..(1 + wn) as usize],
            ) {
                continue;
            }
            let mut kb = ka;
            if mine {
                let pat = self.tc_ext_pattern(h.m, h.node);
                kb[ext_blanket(self.ast_ref(), pat, self.mod_ast_ref(h.m), h.m, h.node) as usize] = TYPE_NONE;
            }
            if !self.ext_bounds_hold(h.m, h.node, &kb, kn, 0) {
                continue;
            }
            let sp = self.ast_ref().at_const(self.ast_ref().ext(id).extend_def.interface_type).span;
            self.errors.emit_span(
                dc::CONFLICTING_CONFORMANCES_GENERIC_CONFORMANCE_ALSO_APPLIES,
                sp,
                format(
                    "conflicting conformances to '{}': a generic conformance also applies to this type",
                    diag::span_str(self.source, sp.start, sp.end),
                ),
            );
            self.note_decl_site("the generic conformance is declared here", DefId { module: h.m, node: h.node });
            return false;
        }
        return true;
    }
}
