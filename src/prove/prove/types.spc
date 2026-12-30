// Prover type resolution, generic unification, `frozen`/`no_borrow` queries, interface
// conformance (`Eq`/`Ord`/`Clone`/`Allocator`), fresh/zero/pattern terms, and call arg typing.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import ir::capture as cap;
import ir::layout as lay;
import module::loader as loader;
import build_system::manifest as bman;
import utils::diag_codes as dc;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

// Resolved field-index and discriminant layout of `std::reflect::TypeInfo` cached on `Prover`
// so `type_info_of::<T>()` terms and `infer_type_id_subst` match the stdlib definition directly.
struct TypeInfoLayout {
    ok: bool,
    dmod: ModuleId,
    ni: i64, // `name` field index
    ki: i64, // `kind` field index
    si: i64, // `size` field index
    kty: TypeId, // `TypeKind` enum type
    ob: i64, // bool tag discriminant
    oi: i64, // signed int tag discriminant
    ou: i64, // unsigned int tag discriminant
    of: i64, // float tag discriminant
}

extend Prover {
    pub(module) fn is_const_fn(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || !a.ext(d.node).function.is_const() && !a.ext(d.node).function.is_spec() {
            return false;
        }
        if self.sh == null {
            return true;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        let sh = self.shared();
        self.note_read(d);
        if let Some(v) = sh.deps.get(&key) {
            for j in 0..v.len() {
                self.note_read(DefId { module: (v[j] >> 32) as ModuleId, node: v[j] as NodeId });
            }
        }
        return !sh.impure.contains_key(&key);
    }

    const fn has_const_subst(self: &Self, k: u64) bool {
        let mut j: usize = 0;
        while j < self.const_subst.len() {
            if self.const_subst[j] == k {
                return true;
            }
            j += 2;
        }
        return false;
    }

    fn lookup_const_param(self: &Self, m0: ModuleId, d0: NodeId) (bool, i64) {
        let (mut cm, mut cd) = (m0, d0);
        for _step in 0..8 {
            let k = cm as u64 << 32 | cd as u64;
            let mut hit = false;
            let mut j: usize = 0;
            while j < self.subst.len() {
                if self.subst[j] == k {
                    let (nm, nt) = (
                        (self.subst[j + 1] >> 32) as ModuleId,
                        (self.subst[j + 1] & 0xFFFFFFFFu64) as TypeId
                    );
                    let ny = self.ast_of(nm).type_at(nt);
                    if ny.kind == TypeKind::TYPE_CONST {
                        return true, ny.as_data.value;
                    }
                    if ny.kind == TypeKind::TYPE_GENERIC && (ny.module != cm || ny.as_data.decl != cd) {
                        cm = ny.module;
                        cd = ny.as_data.decl;
                        hit = true;
                    }
                    break;
                }
                j += 2;
            }
            if hit {
                continue;
            }
            j = 0;
            while j < self.const_subst.len() {
                if self.const_subst[j] == k {
                    return true, self.const_subst[j + 1] as i64;
                }
                j += 2;
            }
            return false, 0;
        }
        return false, 0;
    }

    pub(module) fn eval_const_ty(self: &Self, m0: ModuleId, ty0: TypeId) (bool, i64) {
        if ty0 == TYPE_NONE {
            return false, 0;
        }
        let (m, ty) = self.resolve(m0, ty0);
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        if y.kind == TypeKind::TYPE_CONST {
            return true, y.as_data.value;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            return self.lookup_const_param(y.module, y.as_data.decl);
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let lin = a.const_lin_at(y.as_data.inst);
            let mut acc: i128 = lin.k;
            for i in 0..lin.n {
                let p = lin.p[i as usize];
                let (ok, pv) = self.lookup_const_param(p.module, p.node);
                if !ok {
                    return false, 0;
                }
                let ci = lin.c[i as usize];
                acc = acc + ci * i128::from_i64(pv);
            }
            let dv = lin.div_of();
            if dv == i128::zero() {
                return false, 0;
            }
            if dv != i128::one() {
                acc = acc / dv;
            }
            return true, acc.to_i64();
        }
        return false, 0;
    }

    pub(module) fn wide_bits(self: &Self, m: ModuleId, ty: TypeId) (i64, bool) {
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return 0, false;
        }
        let inst = a.instance(y.as_data.inst);
        let wu = inst.module == self.wuint.mid && inst.decl == self.wuint.node;
        if inst.n != 1 || inst.decl == NODE_NONE || !wu && (inst.module != self.wint.mid || inst.decl != self.wint.node) {
            return 0, false;
        }
        let (ok, nv) = self.eval_const_ty(m, inst.args[0]);
        if !ok || nv <= 0 {
            return 0, false;
        }
        return nv, !wu;
    }

    pub(module) fn ty_of(self: &Self, m0: ModuleId, ty0: TypeId) (u16, bool) {
        if ty0 == TYPE_NONE {
            return W_OTHER, false;
        }
        let (m, ty) = self.resolve(m0, ty0);
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let cacheable = self.subst.len() == 0 && self.const_subst.len() == 0;
            let ck = m as u64 << 32 | ty as u64;
            if cacheable {
                let ps = unsafe &mut *self.ps.get();
                if let Some(v) = ps.ty_inst_cache.get(&ck) {
                    let pv = *v;
                    return (pv >> 1) as u16, (pv & 1) != 0;
                }
            }
            let (n, sg) = self.wide_bits(m, ty);
            let (rw, rsg) = if n > 1 && n <= INT_LIMIT {
                (n as u16, sg)
            } else {
                let (fw, _fd) = self.soft_fmt(m, ty);
                if fw != 0 {
                    (fw, false)
                } else {
                    (W_OTHER, false)
                }
            };
            if cacheable {
                (unsafe &mut *self.ps.get()).ty_inst_cache.insert(ck, rw as u32 << 1 | rsg as u32);
            }
            return rw, rsg;
        }
        if y.kind != TypeKind::TYPE_BUILTIN {
            return W_OTHER, false;
        }
        let bt = y.builtin();
        if bt == BuiltinType::BT_BOOL {
            return W_BOOL, false;
        }
        if bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT {
            return pick(bt == BuiltinType::BT_INT, W_INT, W_NAT), bt == BuiltinType::BT_INT;
        }
        let sg = bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE;
        let w: u32 = switch bt {
            BT_I8 | BT_U8 => 8,
            BT_I16 | BT_U16 => 16,
            BT_I32 | BT_U32 => 32,
            BT_I64 | BT_U64 => 64,
            BT_ISIZE | BT_USIZE => self.pw,
            BT_CHAR | BT_F32 => 32,
            BT_F64 => 64,
            _ => 0,
        };
        return w as u16, sg;
    }

    pub(module) fn soft_fmt(self: &Self, m0: ModuleId, ty0: TypeId) (u16, u64) {
        if ty0 == TYPE_NONE || self.wflt.node == NODE_NONE {
            return 0, 0;
        }
        let (m, ty) = self.resolve(m0, ty0);
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return 0, 0;
        }
        let inst = a.instance(y.as_data.inst);
        if inst.module != self.wflt.mid || inst.decl != self.wflt.node || inst.n < 2 || inst.n > 3 {
            return 0, 0;
        }
        let mut v: [i64; 3] = [0, 0, 0];
        for j in 0..inst.n {
            let (ok, cv) = self.eval_const_ty(m, inst.args[j as usize]);
            if !ok {
                return 0, 0;
            }
            v[j as usize] = cv;
        }
        let w = 1 + v[0] + v[1];
        if v[0] < 2 || v[0] > 30 || v[1] < 1 || w > INT_LIMIT {
            return 0, 0;
        }
        return w as u16, v[1] as u64 | pick(v[2] != 0, FD_FINITE, 0u64);
    }

    pub(module) fn float_w(self: &Self, m0: ModuleId, ty0: TypeId) u16 {
        if ty0 == TYPE_NONE {
            return 0;
        }
        let (m, ty) = self.resolve(m0, ty0);
        let y = self.ast_of(m).type_at(ty);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return 0;
        }
        let bt = y.builtin();
        return pick(bt == BuiltinType::BT_F32, 32u16, pick(bt == BuiltinType::BT_F64, 64u16, 0u16));
    }

    pub(module) const fn fmath(self: &Self) u64 {
        return self.pkg().cg & bman::CG_FAST_MATH;
    }

    pub(module) fn float_sums_exact(self: &Self, cb: &ir::CoreBody) bool {
        let o = cb.owner;
        return (self.fmath() & bman::CG_ASSOC_MATH) == 0 && (o.node == NODE_NONE || self.ast_of(o.module).attr_of(
            o.node,
            AttrKind::ATTR_ASSOCIATIVE_MATH,
        ) == null);
    }

    pub(module) fn resolve(self: &Self, m: ModuleId, ty: TypeId) (ModuleId, TypeId) {
        if self.subst.len() == 0 || ty == TYPE_NONE {
            return m, ty;
        }
        let (mut cm, mut ct) = (m, ty);
        for _d in 0..8 {
            let y = self.ast_of(cm).type_at(ct);
            if y.kind != TypeKind::TYPE_GENERIC {
                return cm, ct;
            }
            let k = y.module as u64 << 32 | y.as_data.decl as u64;
            let mut j: usize = 0;
            let mut hit = false;
            while j < self.subst.len() {
                if self.subst[j] == k {
                    let (nm, nt) = (
                        (self.subst[j + 1] >> 32) as ModuleId,
                        (self.subst[j + 1] & 0xFFFFFFFFu64) as TypeId
                    );
                    hit = nm != cm || nt != ct;
                    cm = nm;
                    ct = nt;
                    break;
                }
                j += 2;
            }
            if !hit {
                return cm, ct;
            }
        }
        return cm, ct;
    }

    pub(module) fn resolve_at(self: &Self, m: ModuleId, ty: TypeId, subst_from: usize) (ModuleId, TypeId, usize) {
        if self.subst.len() <= subst_from || ty == TYPE_NONE {
            return m, ty, subst_from;
        }
        let (mut cm, mut ct, mut sf) = (m, ty, subst_from);
        for _d in 0..8 {
            let y = self.ast_of(cm).type_at(ct);
            if y.kind != TypeKind::TYPE_GENERIC {
                return cm, ct, sf;
            }
            let k = y.module as u64 << 32 | y.as_data.decl as u64;
            let mut j = sf;
            let mut hit = false;
            while j < self.subst.len() {
                if self.subst[j] == k {
                    let (nm, nt) = (
                        (self.subst[j + 1] >> 32) as ModuleId,
                        (self.subst[j + 1] & 0xFFFFFFFFu64) as TypeId
                    );
                    cm = nm;
                    ct = nt;
                    sf = j + 2;
                    hit = true;
                    break;
                }
                j += 2;
            }
            if !hit {
                return cm, ct, sf;
            }
        }
        return cm, ct, sf;
    }

    fn bind_params(self: &Self, cb: &ir::CoreBody, cm: ModuleId, t: &ir::Terminator, d: DefId, out: &mut Vector<u64>) bool {
        let callee = switch self.contract_body(d) {
            Some(b) => b,
            None => {
                return false;
            },
        };
        for j in 0..t.args_len {
            if callee.returns + j < callee.locals_len() as u32 {
                let oid = cb.oper_arg((t.args_start + j) as usize);
                self.unify(d.module, callee.local(callee.returns + j).ty, cm, cb.operand(oid).ty, out, 0);
            }
        }
        if callee.returns == 1 && t.dests_len == 1 {
            let dp = cb.place(cb.dest_arg(t.dests_start as usize));
            self.unify(d.module, callee.local(0).ty, cm, dp.ty, out, 0);
        }
        return true;
    }

    pub(module) fn contract_binds(
        self: &Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        t: &ir::Terminator,
        c: DefId,
        out: &mut Vector<u64>,
    ) {
        if !self.call_binds(cb, cm, t, out) {
            out.clear();
        }
        if c.module != t.callee.module || c.node != t.callee.node {
            let _ = self.bind_params(cb, cm, t, c, out);
        }
    }

    pub(module) fn call_binds(self: &Self, cb: &ir::CoreBody, cm: ModuleId, t: &ir::Terminator, out: &mut Vector<u64>) bool {
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return t.targs_len == 0;
        }
        let a = self.ast_of(d.module);
        let c = a.container_of(d.node);
        let eg = if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND {
            a.ext(c).extend_def.generics
        } else {
            NodeList { start: 0, len: 0 }
        };
        let fg = a.ext(d.node).function.generics;
        if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE {
            let _ = self.bind_params(cb, cm, t, d, out);
            if t.recv != TYPE_NONE {
                let sk = d.module as u64 << 32 | c as u64;
                let mut has_s = false;
                let mut sj: usize = 0;
                while sj < out.len() {
                    if out[sj] == sk {
                        has_s = true;
                        break;
                    }
                    sj += 2;
                }
                if !has_s {
                    let (rm, rt) = self.resolve(cm, t.recv);
                    out.push(sk);
                    out.push(rm as u64 << 32 | rt as u64);
                }
            }
            if eg.len + fg.len == 0 {
                return t.targs_len == 0 || t.recv != TYPE_NONE;
            }
        }
        if (t.targs_len == 0 || t.targs_len != eg.len + fg.len) && eg.len + fg.len != 0 {
            if !self.bind_params(cb, cm, t, d, out) {
                return false;
            }
            if self.soft_check_k != 0 && c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND && t.recv != TYPE_NONE {
                self.unify(d.module, a.type_of(a.ext(c).extend_def.target_type), cm, t.recv, out, 0);
            }
            if t.targs_len == fg.len && fg.len != 0 || self.soft_check_k != 0 && t.targs_len == eg.len && eg.len != 0 {
                let list = pick(t.targs_len == fg.len && fg.len != 0, fg, eg);
                for j in 0..list.len {
                    let pn = a.list(list)[j as usize];
                    let k = d.module as u64 << 32 | pn as u64;
                    let mut has = false;
                    let mut q: usize = 0;
                    while q < out.len() {
                        if out[q] == k {
                            has = true;
                        }
                        q += 2;
                    }
                    if has {
                        continue;
                    }
                    let t0 = cb.targ_pool[(t.targs_start + j) as usize];
                    let (m2, t2) = self.resolve(cm, t0);
                    if self.subst.len() != 0 && !self.bound_generic(cm, t0) && self.mentions_generic(m2, t2, 0) {
                        return false;
                    }
                    out.push(k);
                    out.push(m2 as u64 << 32 | t2 as u64);
                }
            }
            for j in 0..eg.len + fg.len {
                let pn = if j < eg.len {
                    a.list(eg)[j as usize]
                } else {
                    a.list(fg)[(j - eg.len) as usize]
                };
                if !out.contains(&(d.module as u64 << 32 | pn as u64)) {
                    return false;
                }
            }
            return true;
        }
        if t.targs_len != eg.len + fg.len {
            return false;
        }
        for j in 0..t.targs_len {
            let t0 = cb.targ_pool[(t.targs_start + j) as usize];
            let (m2, t2) = self.resolve(cm, t0);
            if self.subst.len() != 0 && !self.bound_generic(cm, t0) && self.mentions_generic(m2, t2, 0) {
                return false;
            }
            let pn = if j < eg.len {
                a.list(eg)[j as usize]
            } else {
                a.list(fg)[(j - eg.len) as usize]
            };
            out.push(d.module as u64 << 32 | pn as u64);
            out.push(m2 as u64 << 32 | t2 as u64);
        }
        return true;
    }

    pub(module) fn unify(
        self: &Self,
        pm: ModuleId,
        pt: TypeId,
        am: ModuleId,
        at: TypeId,
        out: &mut Vector<u64>,
        depth: u32,
    ) {
        if depth > 8 || pt == TYPE_NONE || at == TYPE_NONE {
            return;
        }
        let (xm, xt) = self.resolve(am, at);
        let p = *self.ast_of(pm).type_at(pt);
        let x = *self.ast_of(xm).type_at(xt);
        if p.kind == TypeKind::TYPE_GENERIC {
            let k = p.module as u64 << 32 | p.as_data.decl as u64;
            let mut j: usize = 0;
            while j < out.len() {
                if out[j] == k {
                    return;
                }
                j += 2;
            }
            out.push(k);
            out.push(xm as u64 << 32 | xt as u64);
            return;
        }
        if p.kind == TypeKind::TYPE_REFERENCE && x.kind != TypeKind::TYPE_REFERENCE {
            self.unify(pm, p.as_data.elem, xm, xt, out, depth + 1);
            return;
        }
        if p.kind != x.kind {
            return;
        }
        if p.kind == TypeKind::TYPE_REFERENCE || p.kind == TypeKind::TYPE_POINTER {
            self.unify(pm, p.as_data.elem, xm, x.as_data.elem, out, depth + 1);
        } else if p.kind == TypeKind::TYPE_ARRAY && !p.arr_sym() && !x.arr_sym() {
            self.unify(pm, p.as_data.arr.elem, xm, x.as_data.arr.elem, out, depth + 1);
        } else if (p.kind == TypeKind::TYPE_ARRAY || p.kind == TypeKind::TYPE_SIMD || p.kind == TypeKind::TYPE_MASK) && p.arr_sym() && x.arr_sym() {
            self.unify(pm, p.as_data.arr.elem, xm, x.as_data.arr.elem, out, depth + 1);
            self.unify(pm, p.as_data.arr.len as TypeId, xm, x.as_data.arr.len as TypeId, out, depth + 1);
        } else if p.kind == TypeKind::TYPE_INSTANCE {
            let pi = *self.ast_of(pm).instance(p.as_data.inst);
            let xi = *self.ast_of(xm).instance(x.as_data.inst);
            if pi.module == xi.module && pi.decl == xi.decl && pi.n == xi.n {
                for j in 0..pi.n {
                    self.unify(pm, pi.args[j as usize], xm, xi.args[j as usize], out, depth + 1);
                }
            }
        }
    }

    pub(module) fn bound_generic(self: &Self, m: ModuleId, ty: TypeId) bool {
        return (self.subst.len() != 0 || self.const_subst.len() != 0) && ty != TYPE_NONE && self.all_bound(m, ty, 0);
    }

    fn all_bound(self: &Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 6 {
            return false;
        }
        let y = *self.ast_of(m).type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            let k = y.module as u64 << 32 | y.as_data.decl as u64;
            if self.has_const_subst(k) {
                return true;
            }
            let mut j: usize = 0;
            while j < self.subst.len() {
                if self.subst[j] == k {
                    return true;
                }
                j += 2;
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = self.ast_of(m).const_lin_at(y.as_data.inst);
            for i in 0..l.n {
                let p = l.p[i as usize];
                if self.rigid(p.module, p.node) {
                    continue;
                }
                let k = p.module as u64 << 32 | p.node as u64;
                let mut found = self.has_const_subst(k);
                let mut j: usize = 0;
                while !found && j < self.subst.len() {
                    if self.subst[j] == k {
                        found = true;
                        break;
                    }
                    j += 2;
                }
                if !found {
                    return false;
                }
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(m).instance(y.as_data.inst);
            for i in 0..it.n {
                if self.mentions_generic(m, it.args[i as usize], 0) && !self.all_bound(
                    m,
                    it.args[i as usize],
                    depth + 1,
                ) {
                    return false;
                }
            }
            return true;
        }
        let e = if y.kind == TypeKind::TYPE_ARRAY {
            y.as_data.arr.elem
        } else if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            y.as_data.elem
        } else {
            TYPE_NONE
        };
        if e != TYPE_NONE {
            return !self.mentions_generic(m, e, 0) || self.all_bound(m, e, depth + 1);
        }
        return !self.mentions_generic(m, ty, 0);
    }

    pub(module) fn mentions_generic(self: &Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        if depth > 8 {
            return true;
        }
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_CONST {
            return false;
        }
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            return self.mentions_generic(m, y.as_data.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            return self.mentions_generic(m, y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            return self.mentions_generic(m, y.as_data.arr.elem, depth + 1) || self.mentions_generic(
                m,
                y.as_data.arr.len as TypeId,
                depth + 1,
            );
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = a.const_lin_at(y.as_data.inst);
            for i in 0..l.n {
                let p = l.p[i as usize];
                if !self.rigid(p.module, p.node) {
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let inst = a.instance(y.as_data.inst);
            for j in 0..inst.n {
                if self.mentions_generic(m, inst.args[j as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        return !(y.kind == TypeKind::TYPE_GENERIC && self.rigid(y.module, y.as_data.decl));
    }

    fn rigid(self: &Self, m: ModuleId, p: NodeId) bool {
        let d = self.owner;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || m != d.module || !self.pkg().modules.at(m as usize).has_ast {
            return false;
        }
        let a = self.ast_of(m);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let fg = a.ext(d.node).function.generics;
        for j in 0..fg.len {
            if a.list(fg)[j as usize] == p {
                return true;
            }
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        let eg = a.ext(c).extend_def.generics;
        for j in 0..eg.len {
            if a.list(eg)[j as usize] == p {
                return true;
            }
        }
        return false;
    }

    pub(module) fn bounds_free(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let fg = a.ext(d.node).function.generics;
        for j in 0..fg.len {
            if a.ext(a.list(fg)[j as usize]).generic_param.bounds.len != 0 {
                return false;
            }
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE {
            return true;
        }
        if a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        let eg = a.ext(c).extend_def.generics;
        for j in 0..eg.len {
            if a.ext(a.list(eg)[j as usize]).generic_param.bounds.len != 0 {
                return false;
            }
        }
        return true;
    }

    pub(module) fn frozen(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.frozen_d(m, ty, 0, FZ_FROZEN);
    }

    pub(module) fn holds_no_borrow(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.frozen_d(m, ty, 0, FZ_NO_BORROW);
    }

    pub(module) fn spec_arg_value(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.frozen_d(m, ty, 0, FZ_SPEC_ARG);
    }

    pub(module) fn ghost_arg(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.frozen_d(m, ty, 0, FZ_GHOST_ARG);
    }

    pub(module) fn frozen_d(self: &Self, m0: ModuleId, ty0: TypeId, depth: u32, gen: u8) bool {
        if ty0 == TYPE_NONE {
            return false;
        }
        let (m, ty) = self.resolve(m0, ty0);
        let a = self.ast_of(m);
        let y = a.type_at(ty);
        if (gen == FZ_NO_BORROW || gen == FZ_SPEC_ARG) && y.kind == TypeKind::TYPE_GENERIC {
            return true;
        }
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK || self.is_simd_elem_param(
            m,
            ty,
        ) || gen == FZ_SPEC_ARG && y.kind == TypeKind::TYPE_POINTER {
            return true;
        }
        let cache_fz = depth == 0 && self.subst.len() == 0;
        let fz_ck = gen as u64 << 60 | m as u64 << 32 | ty as u64;
        if cache_fz {
            let ps = unsafe &mut *self.ps.get();
            if let Some(v) = ps.frozen_cache.get(&fz_ck) {
                return *v != 0;
            }
        }
        let res = if (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE) && depth < FROZEN_DEPTH && self.frozen_struct(
            m,
            ty,
            depth,
            gen,
        ) {
            true
        } else if y.kind == TypeKind::TYPE_ARRAY && depth < FROZEN_DEPTH {
            self.frozen_d(m, y.as_data.arr.elem, depth + 1, gen)
        } else if (y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE) && depth < FROZEN_DEPTH && self.frozen_enum(
            m,
            ty,
            depth,
            gen,
        ) {
            true
        } else if y.kind != TypeKind::TYPE_INSTANCE {
            false
        } else {
            let (w, _sg) = self.ty_of(m, ty);
            if w > W_BOOL {
                true
            } else {
                let inst = a.instance(y.as_data.inst);
                if self.seqd != NODE_NONE && inst.module == self.seqm as ModuleId && inst.decl == self.seqd {
                    true
                } else if self.dictd != NODE_NONE && inst.module == self.dictm as ModuleId && inst.decl == self.dictd {
                    true
                } else if self.slice.node == NODE_NONE {
                    false
                } else {
                    inst.module == self.slice.mid && inst.decl == self.slice.node
                }
            }
        };
        if cache_fz {
            (unsafe &mut *self.ps.get()).frozen_cache.insert(fz_ck, res as u32);
        }
        return res;
    }

    fn frozen_agg(
        self: &Self,
        m: ModuleId,
        ty: TypeId,
        want: NodeKind,
        out_dm: &mut ModuleId,
        out_dn: &mut NodeId,
        out_inst: &mut TyInstance,
    ) bool {
        let y = self.ast_of(m).type_at(ty);
        let direct = pick(want == NodeKind::NODE_ENUM, TypeKind::TYPE_ENUM, TypeKind::TYPE_STRUCT);
        if y.kind == direct {
            *out_dm = y.module;
            *out_dn = y.as_data.decl;
            *out_inst = TyInstance { module: 0, decl: NODE_NONE, n: 0, args: [TYPE_NONE; 8], lts: 0 };
        } else {
            let it = *self.ast_of(m).instance(y.as_data.inst);
            *out_dm = it.module;
            *out_dn = it.decl;
            *out_inst = it;
        }
        return *out_dn != NODE_NONE && (*out_dm) as usize < self.pkg().modules.len() && self.pkg().modules.at(
            (*out_dm) as usize,
        ).has_ast && self.ast_of(*out_dm).at_const(*out_dn).kind == want;
    }

    fn frozen_enum(self: &Self, m: ModuleId, ty: TypeId, depth: u32, gen: u8) bool {
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let mut inst = TyInstance {};
        if !self.frozen_agg(m, ty, NodeKind::NODE_ENUM, &mut dm, &mut dn, &mut inst) {
            return false;
        }
        let da = self.ast_of(dm);
        let ag = da.ext_agg(dn);
        for j in 0..ag.members.len {
            let vn = *da.at_const(da.list(ag.members)[j as usize]);
            if vn.kind != NodeKind::NODE_VARIANT {
                continue;
            }
            for k in 0..vn.as_data.variant.payload.len {
                let pid = da.list(vn.as_data.variant.payload)[k as usize];
                let pt = da.type_of(da.member_type_node(pid, true));
                if pt == TYPE_NONE || !self.frozen_member(m, dm, pt, ag.generics, &inst, depth + 1, gen) {
                    return false;
                }
            }
        }
        return true;
    }

    fn frozen_struct(self: &Self, m: ModuleId, ty: TypeId, depth: u32, gen: u8) bool {
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let mut inst = TyInstance {};
        if !self.frozen_agg(m, ty, NodeKind::NODE_STRUCT, &mut dm, &mut dn, &mut inst) {
            return false;
        }
        let da = self.ast_of(dm);
        let ag = da.ext_agg(dn);
        let gs = if gen == FZ_GHOST_ARG {
            da.ghosts_of(dn)
        } else {
            NodeList { start: 0, len: 0 }
        };
        if ag.is_union || ag.is_extern || ag.members.len == 0 && gs.len == 0 {
            return false;
        }
        for j in 0..ag.members.len + gs.len {
            let f = if j < ag.members.len {
                da.list(ag.members)[j as usize]
            } else {
                da.list(gs)[(j - ag.members.len) as usize]
            };
            let mt = da.member_ty(f);
            if mt == TYPE_NONE || !self.frozen_member(m, dm, mt, ag.generics, &inst, depth + 1, gen) {
                return false;
            }
        }
        return true;
    }

    fn frozen_member(
        self: &Self,
        m: ModuleId,
        dm: ModuleId,
        mt: TypeId,
        gs: NodeList,
        inst: &TyInstance,
        depth: u32,
        gen: u8,
    ) bool {
        let da = self.ast_of(dm);
        let my = *da.type_at(mt);
        if my.kind == TypeKind::TYPE_ARRAY && depth < FROZEN_DEPTH {
            return self.frozen_member(m, dm, my.as_data.arr.elem, gs, inst, depth + 1, gen);
        }
        if my.kind != TypeKind::TYPE_GENERIC {
            return self.frozen_d(dm, mt, depth, gen);
        }
        for i in 0..gs.len {
            if my.module == dm && da.list(gs)[i as usize] == my.as_data.decl && i as u8 < inst.n {
                return self.frozen_d(m, inst.args[i as usize], depth, gen);
            }
        }
        return false;
    }

    pub(module) fn array_len(self: &Self, m: ModuleId, ty: TypeId) i64 {
        if ty == TYPE_NONE {
            return -1;
        }
        let y = self.ast_of(m).type_at(ty);
        if y.kind != TypeKind::TYPE_ARRAY || y.qualifier == ARR_SYM {
            return -1;
        }
        return y.as_data.arr.len;
    }

    pub(module) fn fresh(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        return self.fresh_in(m, ty, false);
    }

    pub(module) fn fresh_in(self: &mut Self, m: ModuleId, ty: TypeId, in_union: bool) u32 {
        let (w, sg) = self.ty_of(m, ty);
        let v = self.tm.var(w, sg);
        self.pat_fact(m, ty, v);
        self.len_cap(m, ty, v);
        return pick(in_union, v, self.eta(m, ty, v, 0));
    }

    pub(module) const fn union_below(self: &Self, cb: &ir::CoreBody, p: &ir::Place, from: u32) bool {
        for j in from..p.proj_len {
            let pj = cb.proj(p.proj_start + j);
            if pj.kind == ir::PJ_FIELD && pj.data == ir::PJ_UNION_FIELD {
                return true;
            }
        }
        return false;
    }

    pub(module) fn pref_union(self: &Self, r: u32) bool {
        let e = self.tm.at(r).a as usize;
        for q in 0..self.pref_n[e] {
            let (cm, cty) = self.pref_cty(e, q);
            if self.is_union_ty(cm, cty) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn len_cap(self: &mut Self, m: ModuleId, ty: TypeId, v: u32) {
        if ty == TYPE_NONE {
            return;
        }
        let (m0, t0) = self.resolve(m, ty);
        let y0 = *self.ast_of(m0).type_at(t0);
        let (m1, t1) = if y0.kind == TypeKind::TYPE_REFERENCE {
            self.resolve(m0, y0.as_data.elem)
        } else {
            (m0, t0)
        };
        let y = *self.ast_of(m1).type_at(t1);
        let (view, et) = if y.kind == TypeKind::TYPE_SLICE {
            (true, y.as_data.elem)
        } else if y.kind == TypeKind::TYPE_STRUCT {
            let (dm, dn) = self.decl_of(m1, t1);
            if dn == NODE_NONE || !(dm == self.strv.mid && dn == self.strv.node || dm == self.strl.mid && dn == self.strl.node) {
                return;
            }
            (false, Ast::builtin(BuiltinType::BT_U8))
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(m1).instance(y.as_data.inst);
            let view = it.module == self.slice.mid && it.decl == self.slice.node || it.module == self.smut.mid && it.decl == self.smut.node;
            let vec = it.module == self.vecl.mid && it.decl == self.vecl.node;
            if !view && !vec || it.decl == NODE_NONE || it.n < 1 {
                return;
            }
            (view, it.args[0])
        } else {
            return;
        };
        let l = self.lsv.layout(m1, et);
        if l.ok && l.size == 0 {
            return;
        }
        let n = self.sq1(pick(view, SQ_SLEN, SQ_VLEN), v, self.pw, false);
        if self.tflag(n, TF_CAPD) {
            return;
        }
        self.tflag_set(n, TF_CAPD);
        let imax = self.tm.int(wide(((1u64 << self.pw - 1) - 1) as i64), self.pw, false);
        let f = if l.ok {
            let cap = self.tm.int(wide((((1u64 << self.pw - 1) - 1) / l.size) as i64), self.pw, false);
            self.tm.cmp(T_LE, n, cap)
        } else {
            let sz = self.size_term(m1, et);
            let z = self.tm.int(Num::zero(), self.pw, false);
            let zs = self.tm.cmp(T_EQ, sz, z);
            let cap = self.tm.arith(T_DIV, imax, sz, self.pw, false);
            let le = self.tm.cmp(T_LE, n, cap);
            let bytes = self.tm.arith(T_MUL, n, sz, self.pw, false);
            let lb = self.tm.cmp(T_LE, bytes, imax);
            let z0 = self.tm.cmp(T_LE, z, bytes);
            let lb2 = self.tm.and(z0, lb);
            let both = self.tm.and(le, lb2);
            self.tm.or(zs, both)
        };
        self.anchor(n, f);
    }

    pub(module) fn arg_of(self: &Self, m: ModuleId, ty: TypeId, em: ModuleId, et: TypeId) (ModuleId, TypeId) {
        let ey = *self.ast_of(em).type_at(et);
        if ey.kind != TypeKind::TYPE_GENERIC {
            return em, et;
        }
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return em, et;
        }
        let it = *self.ast_of(m1).instance(y.as_data.inst);
        let da = self.ast_of(it.module);
        if da.at_const(it.decl).kind != NodeKind::NODE_STRUCT && da.at_const(it.decl).kind != NodeKind::NODE_ENUM {
            return em, et;
        }
        let gs = da.ext(it.decl).aggregate.generics;
        for i in 0..gs.len {
            if da.list(gs)[i as usize] == ey.as_data.decl && i as u8 < it.n {
                return m1, it.args[i as usize];
            }
        }
        return em, et;
    }

    pub(module) fn member_types(self: &Self, m: ModuleId, ty: TypeId, out: &mut Vector<u64>) {
        if ty == TYPE_NONE {
            return;
        }
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return;
        }
        let (dm, dn, inst) = if y.kind == TypeKind::TYPE_STRUCT {
            (y.module, y.as_data.decl, TyInstance { module: 0, decl: NODE_NONE, n: 0, args: [TYPE_NONE; 8], lts: 0 })
        } else {
            let it = *self.ast_of(m1).instance(y.as_data.inst);
            (it.module, it.decl, it)
        };
        let da = self.ast_of(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return;
        }
        let ag = da.ext_agg(dn);
        for j in 0..ag.members.len {
            let mt = da.member_ty(da.list(ag.members)[j as usize]);
            let my = da.type_at(mt);
            if my.kind != TypeKind::TYPE_GENERIC {
                out.push(dm as u64 << 32 | mt as u64);
                continue;
            }
            let mut at = TYPE_NONE;
            for i in 0..ag.generics.len {
                if da.list(ag.generics)[i as usize] == my.as_data.decl && i as u8 < inst.n {
                    at = inst.args[i as usize];
                }
            }
            out.push(m1 as u64 << 32 | at as u64);
        }
    }

    pub(module) fn zero_value(self: &mut Self, m: ModuleId, ty: TypeId, depth: u32) u32 {
        if depth >= ETA_DEPTH || ty == TYPE_NONE {
            return NONE;
        }
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        if y.kind == TypeKind::TYPE_POINTER {
            return self.null_ptr();
        }
        let (w, sg) = self.ty_of(m1, t1);
        if w == W_BOOL {
            return self.tm.boolean(false);
        }
        if w > W_BOOL {
            return self.tm.int(Num::zero(), w, sg);
        }
        let mut xs = Vector::<u32>::new();
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len as u64 <= ETA_MAX {
            let z = self.zero_value(m1, y.as_data.arr.elem, depth + 1);
            if z == NONE {
                return NONE;
            }
            for _k in 0..y.as_data.arr.len {
                xs.push(z);
            }
            return self.tm.pool(T_AGG, &xs, Num::zero());
        }
        let mut mtys = Vector::<u64>::new();
        self.member_types(m1, t1, &mut mtys);
        if mtys.len() == 0 || mtys.len() as u64 > ETA_MAX {
            return NONE;
        }
        for j in 0..mtys.len() {
            let z = self.zero_value((mtys[j] >> 32) as ModuleId, (mtys[j] & 0xFFFFFFFFu64) as TypeId, depth + 1);
            if z == NONE {
                return NONE;
            }
            xs.push(z);
        }
        return self.tm.pool(T_AGG, &xs, Num::zero());
    }

    pub(module) fn zeroed_value(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        let z = self.zero_value(m, ty, 0);
        if z != NONE {
            return z;
        }
        let (m1, t1) = self.resolve(m, ty);
        let mut mtys = Vector::<u64>::new();
        self.member_types(m1, t1, &mut mtys);
        if mtys.len() == 0 || mtys.len() as u64 > ETA_MAX {
            return NONE;
        }
        let mut xs = Vector::<u32>::new();
        for j in 0..mtys.len() {
            let (mm, mt) = ((mtys[j] >> 32) as ModuleId, (mtys[j] & 0xFFFFFFFFu64) as TypeId);
            let zj = self.zero_value(mm, mt, 1);
            xs.push(
                if zj != NONE {
                    zj
                } else {
                    let (w, sg) = self.ty_of(mm, mt);
                    self.tm.var(w, sg)
                },
            );
        }
        return self.tm.pool(T_AGG, &xs, Num::zero());
    }

    pub(module) fn is_tuple_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.ast_of(m1).instance(y.as_data.inst);
        return self.pkg().modules.at(it.module as usize).path.as_str() == "__std::tuple";
    }

    pub(module) fn eta(self: &mut Self, m: ModuleId, ty: TypeId, v: u32, depth: u32) u32 {
        let vx = self.tm.at(v);
        if depth >= ETA_DEPTH || ty == TYPE_NONE || vx.op == T_AGG || vx.w != W_OTHER || vx.op == T_CALL && self.tm.num(
            &vx,
        ) == u64_val(skey_mix(19, 0)) || vx.op == T_CALL && (self.tm.num(&vx) == u64_val(ARR_OF_KEY) || self.tm.num(&vx) == u64_val(
            ARR_REP_KEY,
        ) || (self.tm.k0(&vx) & SIMD_SYM_MASK) == SIMD_SYM_BASE) {
            return v;
        }
        let tup = self.is_tuple_ty(m, ty);
        if !self.frozen(m, ty) && !(tup && self.holds_no_borrow(m, ty)) {
            return v;
        }
        let (m1, t1) = self.resolve(m, ty);
        let y = *self.ast_of(m1).type_at(t1);
        let mut tys: [u64; 32] = [0; 32];
        let mut tn: usize = 0;
        let mut alen: [u64; 32] = [0; 32];
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len >= 1 && y.as_data.arr.len as u64 <= ETA_MAX {
            let et = m1 as u64 << 32 | y.as_data.arr.elem as u64;
            for _k in 0..y.as_data.arr.len {
                tys[tn] = et;
                tn += 1;
            }
        } else if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE {
            let (dm, dn, inst) = if y.kind == TypeKind::TYPE_STRUCT {
                (
                    y.module,
                    y.as_data.decl,
                    TyInstance { module: 0, decl: NODE_NONE, n: 0, args: [TYPE_NONE; 8], lts: 0 }
                )
            } else {
                let it = *self.ast_of(m1).instance(y.as_data.inst);
                (it.module, it.decl, it)
            };
            let da = self.ast_of(dm);
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
                return v;
            }
            let ag = da.ext_agg(dn);
            // Unions are byte-addressed (`union_coherence`) and structs with ghost fields cannot
            // be eta-expanded without losing ghost state that distinguishes otherwise-equal values.
            if ag.is_tuple || ag.is_union || ag.members.len as u64 > ETA_MAX || da.ghosts_of(dn).len != 0 {
                return v;
            }
            for j in 0..ag.members.len {
                let mt = da.member_ty(da.list(ag.members)[j as usize]);
                let my = *da.type_at(mt);
                if my.kind == TypeKind::TYPE_POINTER || my.kind == TypeKind::TYPE_REFERENCE {
                    return v;
                }
                let el = if my.kind == TypeKind::TYPE_ARRAY && inst.n != 0 {
                    self.inst_ty(m1, dm, my.as_data.arr.elem, ag.generics, &inst)
                } else {
                    0
                };
                let mut len: u64 = 0;
                if el != 0 && !my.arr_sym() {
                    len = my.as_data.arr.len;
                } else if el != 0 {
                    let n = self.inst_ty(m1, dm, my.as_data.arr.len as TypeId, ag.generics, &inst);
                    let ny = *self.ast_of((n >> 32) as ModuleId).type_at((n & 0xFFFFFFFFu64) as TypeId);
                    if n != 0 && ny.kind == TypeKind::TYPE_CONST && ny.cval().limb(1) == 0 {
                        len = ny.cval().limb(0);
                    }
                }
                if len >= 1 && len <= ETA_MAX {
                    let ak = self.ast_of((el >> 32) as ModuleId).type_at((el & 0xFFFFFFFFu64) as TypeId).kind;
                    if ak == TypeKind::TYPE_POINTER || ak == TypeKind::TYPE_REFERENCE {
                        return v;
                    }
                    tys[tn] = el;
                    alen[j as usize] = len;
                    tn += 1;
                    continue;
                }
                if my.kind != TypeKind::TYPE_GENERIC {
                    tys[tn] = dm as u64 << 32 | mt as u64;
                    tn += 1;
                    continue;
                }
                let mut at = TYPE_NONE;
                for i in 0..ag.generics.len {
                    if da.list(ag.generics)[i as usize] == my.as_data.decl && i as u8 < inst.n {
                        at = inst.args[i as usize];
                    }
                }
                let ak = pick(at == TYPE_NONE, TypeKind::TYPE_POINTER, self.ast_of(m1).type_at(at).kind);
                if ak == TypeKind::TYPE_POINTER || ak == TypeKind::TYPE_REFERENCE {
                    return v;
                }
                tys[tn] = m1 as u64 << 32 | at as u64;
                tn += 1;
            }
        } else {
            return v;
        }
        let mut xs: [u32; 32] = [0; 32];
        for j in 0..tn {
            let (em, et) = self.resolve((tys[j] >> 32) as ModuleId, (tys[j] & 0xFFFFFFFFu64) as TypeId);
            let (ew, esg) = self.ty_of(em, et);
            let key = self.tm.int(wide(j as i64), 64, false);
            if alen[j] != 0 {
                let e = self.tm.sel(v, key, W_OTHER, false);
                let mut es: [u32; 32] = [0; 32];
                let en = alen[j] as usize;
                for k in 0..en {
                    let kk = self.tm.int(wide(k as i64), 64, false);
                    let x = self.tm.sel(e, kk, ew, esg);
                    es[k] = self.eta(em, et, x, depth + 2);
                }
                let ea = self.tm.pool_s(T_AGG, es[0..en], Num::zero());
                self.eta_src.insert(ea, e);
                xs[j] = ea;
                continue;
            }
            let e = self.tm.sel(v, key, ew, esg);
            xs[j] = self.eta(em, et, e, depth + 1);
        }
        let agg = self.tm.pool_s(T_AGG, xs[0..tn], Num::zero());
        self.eta_src.insert(agg, v);
        return agg;
    }

    fn inst_ty(self: &Self, m: ModuleId, dm: ModuleId, t: TypeId, gs: NodeList, inst: &TyInstance) u64 {
        let da = self.ast_of(dm);
        let y = da.type_at(t);
        if y.kind != TypeKind::TYPE_GENERIC {
            return pick(self.mentions_generic(dm, t, 0), 0, dm as u64 << 32 | t as u64);
        }
        for i in 0..gs.len {
            if y.module == dm && da.list(gs)[i as usize] == y.as_data.decl && i as u8 < inst.n && inst.args[i as usize] != TYPE_NONE {
                return m as u64 << 32 | inst.args[i as usize] as u64;
            }
        }
        return 0;
    }

    pub(module) fn const_arg(self: &mut Self, d: DefId, m: ModuleId, ty: TypeId) u32 {
        return self.const_arg_from(d, m, ty, 0);
    }

    fn const_arg_from(self: &mut Self, d: DefId, m: ModuleId, ty: TypeId, subst_from: usize) u32 {
        let key = d.module as u64 << 32 | d.node as u64;
        let mut j = subst_from;
        while j < self.subst.len() {
            if self.subst[j] == key {
                let (m2, t2) = ((self.subst[j + 1] >> 32) as ModuleId, (self.subst[j + 1] & 0xFFFFFFFFu64) as TypeId);
                let y = *self.ast_of(m2).type_at(t2);
                if y.kind == TypeKind::TYPE_GENERIC {
                    let d2 = DefId { module: y.module, node: y.as_data.decl };
                    let c = self.const_arg_from(d2, m, ty, j + 2);
                    return pick(c != NONE, c, self.param_var(d2, m, ty));
                }
                if y.kind == TypeKind::TYPE_CONST_EXPR {
                    let (w, sg) = self.ty_of(m, ty);
                    if w == W_OTHER {
                        return NONE;
                    }
                    return self.const_expr_term(m2, y.as_data.inst, w, sg, j + 2);
                }
                if y.kind != TypeKind::TYPE_CONST {
                    return NONE;
                }
                let (w, sg) = self.ty_of(m, ty);
                if w == W_OTHER {
                    let (rm, rt) = self.resolve(m, ty);
                    if self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_ENUM {
                        let empty: []u32 = [];
                        return self.tm.pool_s(T_AGG, empty, wide(y.as_data.value + 1));
                    }
                    return NONE;
                }
                let c = y.cval();
                let n = Num::from_u128_limbs(c.limb(0), c.limb(1));
                return self.tm.int(Terms::wrap(n, 128, true), w, sg);
            }
            j += 2;
        }
        let mut cj: usize = 0;
        while cj < self.const_subst.len() {
            if self.const_subst[cj] == key {
                let cv = self.const_subst[cj + 1] as i64;
                let (w, sg) = self.ty_of(m, ty);
                if w != W_OTHER {
                    return self.tm.int(wide(cv), w, sg);
                }
                let (rm, rt) = self.resolve(m, ty);
                if self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_ENUM {
                    let empty: []u32 = [];
                    return self.tm.pool_s(T_AGG, empty, wide(cv + 1));
                }
            }
            cj += 2;
        }
        return NONE;
    }

    fn const_expr_term(self: &mut Self, lm: ModuleId, inst: u32, w: u16, sg: bool, subst_from: usize) u32 {
        let us = Ast::builtin(BuiltinType::BT_USIZE);
        let lin = *self.ast_of(lm).const_lin_at(inst);
        let mut sum = NONE;
        for i in 0..lin.n {
            let d = lin.p[i as usize];
            let c0 = self.const_arg_from(d, lm, us, subst_from);
            let pv = pick(c0 != NONE, c0, self.param_var(d, lm, us));
            let wv = self.widened(pv, W_INT, true);
            let pi = if wv != NONE {
                wv
            } else {
                self.tm.unary(T_CAST, pv, W_INT, true)
            };
            let ci = lin.c[i as usize];
            let t = if ci == i128::one() {
                pi
            } else {
                let cn = Num::from_u128_limbs(ci.limb(0), ci.limb(1));
                let ct = self.tm.int(Terms::wrap(cn, 128, true), W_INT, true);
                self.tm.arith(T_MUL, ct, pi, W_INT, true)
            };
            sum = if sum == NONE {
                t
            } else {
                self.tm.arith(T_ADD, sum, t, W_INT, true)
            };
        }
        let kk = Num::from_u128_limbs(lin.k.limb(0), lin.k.limb(1));
        let kt = self.tm.int(Terms::wrap(kk, 128, true), W_INT, true);
        if sum == NONE {
            sum = kt;
        } else if !lin.k.is_zero() {
            sum = self.tm.arith(T_ADD, sum, kt, W_INT, true);
        }
        let dv = lin.div_of();
        if dv != i128::one() {
            let dn = Num::from_u128_limbs(dv.limb(0), dv.limb(1));
            sum = self.tm.arith(T_DIV, sum, self.tm.int(Terms::wrap(dn, 128, true), W_INT, true), W_INT, true);
        }
        let c = self.tm.unary(T_CAST, sum, w, sg);
        if !self.tflag(c, TF_SELD) {
            self.tflag_set(c, TF_SELD);
            let e = self.tm.cmp(T_EQ, c, sum);
            self.anchor(c, e);
        }
        return c;
    }

    pub(module) fn param_var(self: &mut Self, d: DefId, m: ModuleId, ty: TypeId) u32 {
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(v) = self.pvars.get(&key) {
            return *v;
        }
        let (w, sg) = self.ty_of(m, ty);
        let v = self.tm.var(w, sg);
        self.pvars.insert(key, v);
        return v;
    }

    pub(module) fn pat_fact(self: &mut Self, m: ModuleId, ty: TypeId, v: u32) {
        if ty == TYPE_NONE {
            return;
        }
        self.inv_fact(m, ty, v);
        let a = self.ast_of(m);
        let y = *a.type_at(ty);
        if !y.has_pat() {
            return;
        }
        let p = *a.type_at(y.pat());
        let mut f = NONE;
        if (p.qualifier & PK_VARIANT) != 0 {
            let mut dm = y.module;
            let mut dn = y.as_data.decl;
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *a.instance(y.as_data.inst);
                dm = it.module;
                dn = it.decl;
            }
            let mut k = a.type_at(p.as_data.arr.elem).as_data.value;
            let mut neg = false;
            if self.enum_explicit_cached(dm, dn) && !lay::variant_tag(self.pkg(), dm, dn, k, &mut k, &mut neg) {
                return;
            }
            let t = self.tm.make0(T_TAG, v, 0, 32, neg);
            let kt = self.tm.int(wide(k), 32, neg);
            f = self.tm.cmp(T_EQ, t, kt);
        } else {
            if !self.tm.is_int(v) {
                return;
            }
            let (xw, xsg) = (self.tm.at(v).w, self.tm.at(v).sg);
            let base = self.pat_base_of(m, ty);
            for j in 0..2 {
                let bt = pick(j == 0, p.as_data.arr.elem, p.as_data.arr.len);
                if bt == TYPE_NONE {
                    continue;
                }
                let by = *self.ast_of(m).type_at(bt);
                let bv = if by.kind == TypeKind::TYPE_CONST {
                    let c = by.cval();
                    let n = Num::from_u128_limbs(c.limb(0), c.limb(1));
                    self.tm.int(Terms::wrap(n, 128, true), xw, xsg)
                } else if by.kind == TypeKind::TYPE_GENERIC {
                    self.param_var(DefId { module: by.module, node: by.as_data.decl }, m, base)
                } else {
                    NONE
                };
                if bv == NONE {
                    continue;
                }
                let c = if j == 0 {
                    self.tm.cmp(T_LE, bv, v)
                } else if (p.qualifier & PK_HI_EXCL) != 0 {
                    self.tm.cmp(T_LT, v, bv)
                } else {
                    self.tm.cmp(T_LE, v, bv)
                };
                f = if f == NONE {
                    c
                } else {
                    self.tm.and(f, c)
                };
            }
        }
        if f == NONE {
            return;
        }
        if let Some(d) = self.def_of.get(&v) {
            let i = (*d) as usize;
            let g = self.tm.and(self.defs[i], f);
            self.defs.set(i, g);
            return;
        }
        self.def_of.insert(v, self.defs.len() as u32);
        self.tflag_set(v, TF_HAS_DEF);
        self.defs.push(f);
    }

    fn pat_base_of(self: &Self, m: ModuleId, ty: TypeId) TypeId {
        let y = *self.ast_of(m).type_at(ty);
        return if y.kind == TypeKind::TYPE_BUILTIN {
            Ast::builtin(y.builtin())
        } else {
            ty
        };
    }

    pub(module) fn iface_method(self: &Self, d: DefId, hit: &loader::LookupHit) str {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || hit.node == NODE_NONE || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return "";
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return "";
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE {
            return "";
        }
        let mut ours = d.module == hit.mid && c == hit.node;
        if !ours && a.at_const(c).kind == NodeKind::NODE_EXTEND {
            let it = a.ext(c).extend_def.interface_type;
            if it != NODE_NONE {
                let r = a.resolution_def(it);
                ours = r.module == hit.mid && r.node == hit.node;
            }
        }
        if !ours {
            return "";
        }
        return self.text(d.module, a.at_const(a.ext_name(d.node)).span);
    }

    pub(module) fn spec_conf(self: &mut Self, d: DefId, m: ModuleId, t: TypeId, binds: &mut Vector<u64>) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return none;
        }
        let ia = self.ast_of(d.module);
        let ic = ia.container_of(d.node);
        if ic == NODE_NONE || ia.at_const(ic).kind != NodeKind::NODE_INTERFACE || ia.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return none;
        }
        let (dm, dn) = self.decl_of(m, t);
        let (rm, rt) = self.resolve(m, t);
        let ry = *self.ast_of(rm).type_at(rt);
        let bt = ry.kind == TypeKind::TYPE_BUILTIN;
        let gt = ry.kind == TypeKind::TYPE_GENERIC;
        if dn == NODE_NONE && !bt && !gt {
            return none;
        }
        let tk = if dn != NODE_NONE {
            dm as u64 << 32 | dn as u64
        } else if bt {
            1u64 << 63 | rt as u64
        } else {
            skey_mix(1u64 << 62, ry.module as u64 << 32 | ry.as_data.decl as u64)
        };
        let mk = skey_mix(skey_mix(0, d.module as u64 << 32 | d.node as u64), tk);
        let found = if let Some(v) = self.conf_memo.get(&mk) {
            DefId { module: (*v >> 32) as ModuleId, node: (*v & 0xFFFFFFFFu64) as NodeId }
        } else {
            let f = self.find_conf(d, ic, dm, dn, rm, rt);
            self.conf_memo.insert(mk, f.module as u64 << 32 | f.node as u64);
            f
        };
        if found.node == NODE_NONE {
            return none;
        }
        if found.module == d.module && found.node == d.node {
            binds.push(d.module as u64 << 32 | ic as u64);
            binds.push(m as u64 << 32 | t as u64);
            return found;
        }
        let fa = self.ast_of(found.module);
        let e = fa.container_of(found.node);
        let eg = fa.ext(e).extend_def.generics;
        if eg.len != 0 {
            let tt = fa.type_of(fa.ext(e).extend_def.target_type);
            if tt == TYPE_NONE {
                return none;
            }
            self.unify(found.module, tt, m, t, binds, 0);
            for j in 0..eg.len {
                if !binds.contains(&(found.module as u64 << 32 | fa.list(eg)[j as usize] as u64)) {
                    return none;
                }
            }
        }
        return found;
    }

    pub(module) fn conf_unique(self: &mut Self, d: DefId, m: ModuleId, t: TypeId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let ic = self.ast_of(d.module).container_of(d.node);
        let (dm, dn) = self.decl_of(m, t);
        let (rm, rt) = self.resolve(m, t);
        let ry = *self.ast_of(rm).type_at(rt);
        let gt = dn == NODE_NONE && ry.kind == TypeKind::TYPE_GENERIC;
        if ic == NODE_NONE || dn == NODE_NONE && !gt {
            return false;
        }
        let tk = if gt {
            skey_mix(1u64 << 62, ry.module as u64 << 32 | ry.as_data.decl as u64)
        } else {
            dm as u64 << 32 | dn as u64
        };
        let mk = skey_mix(d.module as u64 << 32 | ic as u64, tk);
        if let Some(v) = self.conf_one.get(&mk) {
            return *v;
        }
        let mut n: u32 = 0;
        {
            let map = self.ensure_iface_extends();
            let ikey = d.module as u64 << 32 | ic as u64;
            if let Some(es) = map.get(&ikey) {
                for j in 0..es.len() {
                    let em = (es[j] >> 32) as ModuleId;
                    let e = es[j] as NodeId;
                    if self.extend_targets(em, e, dm, dn, rm, rt, 0) {
                        n += 1;
                        if n > 1 {
                            break;
                        }
                    }
                }
            }
        }
        self.conf_one.insert(mk, n == 1);
        return n == 1;
    }

    pub(module) fn ensure_iface_extends(self: &Self) &Map<u64, Vector<u64>> {
        if self.sh != null && self.shared().iface_extends != null {
            return unsafe &*self.shared().iface_extends;
        }
        let ie = unsafe &mut *self.iface_extends.get();
        if !ie.built {
            let p = self.pkg();
            for mi in 0..p.modules.len() {
                if !p.modules.at(mi).has_ast {
                    continue;
                }
                let a = self.ast_of(mi as ModuleId);
                for k in p.idx().mod_items[mi]..p.idx().mod_items[mi + 1] {
                    let it = *p.idx().items.at(k as usize);
                    if it.owner != loader::ITEM_NONE || a.at_const(it.node).kind != NodeKind::NODE_EXTEND || a.ext(
                        it.node,
                    ).extend_def.interface_type == NODE_NONE {
                        continue;
                    }
                    let idef = a.resolution_def(a.ext(it.node).extend_def.interface_type);
                    let ikey = idef.module as u64 << 32 | idef.node as u64;
                    let entry = mi as u64 << 32 | it.node as u64;
                    if let Some(v) = ie.by_iface.get_mut(&ikey) {
                        v.push(entry);
                    } else {
                        let mut v = Vector::<u64>::new();
                        v.push(entry);
                        ie.by_iface.insert(ikey, v);
                    }
                }
            }
            ie.built = true;
        }
        return unsafe &(*self.iface_extends.get()).by_iface;
    }

    fn find_extend(self: &Self, iface: DefId, dm: ModuleId, dn: NodeId, rm: ModuleId, rt: TypeId, depth: u32) (
        ModuleId,
        NodeId
    ) {
        let map = self.ensure_iface_extends();
        let ikey = iface.module as u64 << 32 | iface.node as u64;
        if let Some(es) = map.get(&ikey) {
            for j in 0..es.len() {
                let em = (es[j] >> 32) as ModuleId;
                let e = es[j] as NodeId;
                if self.extend_targets(em, e, dm, dn, rm, rt, depth) {
                    return em, e;
                }
            }
        }
        return 0, NODE_NONE;
    }

    pub(module) fn find_conf(self: &Self, d: DefId, ic: NodeId, dm: ModuleId, dn: NodeId, rm: ModuleId, rt: TypeId) DefId {
        let mut conforms = false;
        let ia = self.ast_of(d.module);
        let name = self.text(d.module, ia.at_const(ia.ext_name(d.node)).span);
        let map = self.ensure_iface_extends();
        let ikey = d.module as u64 << 32 | ic as u64;
        if let Some(es) = map.get(&ikey) {
            for j in 0..es.len() {
                let em = (es[j] >> 32) as ModuleId;
                let e = es[j] as NodeId;
                if !self.extend_targets(em, e, dm, dn, rm, rt, 0) {
                    continue;
                }
                conforms = true;
                let a = self.ast_of(em);
                let items = a.ext(e).extend_def.items;
                for q in 0..items.len {
                    let f = a.list(items)[q as usize];
                    if a.at_const(f).kind == NodeKind::NODE_FUNCTION && self.text(em, a.at_const(a.ext_name(f)).span) == name {
                        return DefId { module: em, node: f };
                    }
                }
            }
        }
        if conforms && ia.ext(d.node).function.body != NODE_NONE {
            return d;
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn fields_equiv(self: &mut Self, m: ModuleId, ty: TypeId, x: u32, y: u32, depth: u32) u32 {
        let (m2, t2) = self.resolve(m, ty);
        let y2 = *self.ast_of(m2).type_at(t2);
        if depth > 3 || y2.kind != TypeKind::TYPE_STRUCT || !self.pkg().modules.at(y2.module as usize).has_ast || self.ast_of(
            y2.module,
        ).at_const(y2.as_data.decl).kind != NodeKind::NODE_STRUCT {
            return NONE;
        }
        let sm = y2.module;
        let ag = self.ast_of(sm).ext_agg(y2.as_data.decl);
        if ag.is_union {
            return NONE;
        }
        let mut f = self.tm.boolean(true);
        for k in 0..ag.members.len {
            let mt = self.ast_of(sm).member_ty(self.ast_of(sm).list(ag.members)[k as usize]);
            let (mw, msg) = self.ty_of(sm, mt);
            let mk = self.ast_of(sm).type_at(mt).kind;
            let key = self.tm.int(wide(k), 64, false);
            let a = self.sel(x, key, mw, msg);
            let b = self.sel(y, key, mw, msg);
            let e = if mw != W_OTHER && (mk == TypeKind::TYPE_BUILTIN || mk == TypeKind::TYPE_INSTANCE) {
                self.tm.cmp(T_EQ, a, b)
            } else if mk == TypeKind::TYPE_STRUCT && self.own_eq(sm, mt) == 0 {
                self.fields_equiv(sm, mt, a, b, depth + 1)
            } else if !self.mentions_generic(sm, mt, 0) && self.own_eq(sm, mt) == 1 {
                self.equiv_term(sm, mt, a, b)
            } else {
                NONE
            };
            if e == NONE {
                return NONE;
            }
            f = self.tm.and(f, e);
        }
        return f;
    }

    pub(module) fn fields_less(self: &mut Self, m: ModuleId, ty: TypeId, x: u32, y: u32) u32 {
        let (m2, t2) = self.resolve(m, ty);
        let y2 = *self.ast_of(m2).type_at(t2);
        if y2.kind != TypeKind::TYPE_STRUCT || !self.pkg().modules.at(y2.module as usize).has_ast || self.ast_of(
            y2.module,
        ).at_const(y2.as_data.decl).kind != NodeKind::NODE_STRUCT {
            return NONE;
        }
        let sm = y2.module;
        let ag = self.ast_of(sm).ext_agg(y2.as_data.decl);
        if ag.is_union {
            return NONE;
        }
        let mut f = self.tm.boolean(false);
        let mut k = ag.members.len;
        while k > 0 {
            k -= 1;
            let mt = self.ast_of(sm).member_ty(self.ast_of(sm).list(ag.members)[k as usize]);
            let (mw, msg) = self.ty_of(sm, mt);
            let my = *self.ast_of(sm).type_at(mt);
            let bt = if my.kind == TypeKind::TYPE_BUILTIN && !my.has_pat() {
                my.builtin()
            } else {
                BuiltinType::BT_VOID
            };
            let int_like = bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt as u32 >= BuiltinType::BT_I8 as u32 && bt as u32 <= BuiltinType::BT_USIZE as u32;
            if mw == W_OTHER || !int_like && self.wide_bits(sm, mt).0 == 0 {
                return NONE;
            }
            let key = self.tm.int(wide(k), 64, false);
            let a = self.sel(x, key, mw, msg);
            let b = self.sel(y, key, mw, msg);
            let lt = if bt == BuiltinType::BT_BOOL {
                let na = self.tm.not(a);
                self.tm.and(na, b)
            } else {
                self.tm.cmp(T_LT, a, b)
            };
            let eq = self.tm.cmp(T_EQ, a, b);
            let rest = self.tm.and(eq, f);
            f = self.tm.or(lt, rest);
        }
        return f;
    }

    fn own_eq(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        let a = self.ast_of(self.weq.mid);
        let items = a.ext(self.weq.node).interface_def.items;
        let mut d = NODE_NONE;
        for j in 0..items.len {
            let f = a.list(items)[j as usize];
            if a.at_const(f).kind == NodeKind::NODE_FUNCTION && self.text(self.weq.mid, a.at_const(a.ext_name(f)).span) == "eq" {
                d = f;
            }
        }
        let ed = DefId { module: self.weq.mid, node: d };
        let mut binds = Vector::<u64>::new();
        let c = self.spec_conf(ed, m, ty, &mut binds);
        return pick(c.node == NODE_NONE || c.module == ed.module && c.node == ed.node, 0u32, 1u32);
    }

    fn is_param_within(self: &Self, m: ModuleId, ty: TypeId, iface: loader::LookupHit) bool {
        if ty == TYPE_NONE || iface.node == NODE_NONE {
            return false;
        }
        let (rm, rt) = self.resolve(m, ty);
        if rt == TYPE_NONE || !self.pkg().modules.at(rm as usize).has_ast {
            return false;
        }
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_GENERIC || y.as_data.decl == NODE_NONE {
            return false;
        }
        if !self.pkg().modules.at(y.module as usize).has_ast {
            return false;
        }
        let ga = self.ast_of(y.module);
        if ga.at_const(y.as_data.decl).kind != NodeKind::NODE_GENERIC_PARAM {
            return false;
        }
        let sup = iface.mid as u64 << 32 | iface.node as u64;
        let bs = ga.ext(y.as_data.decl).generic_param.bounds;
        for k in 0..bs.len {
            let bd = ga.resolution_def(ga.list(bs)[k as usize]);
            if bd.node != NODE_NONE && self.iface_within(bd.module as u64 << 32 | bd.node as u64, sup, 0) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn is_simd_int_param(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.is_param_within(m, ty, self.wsimdi);
    }

    fn is_simd_elem_param(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.is_param_within(m, ty, self.wsimde);
    }

    pub(module) fn is_simd_float_param(self: &Self, m: ModuleId, ty: TypeId) bool {
        return self.is_param_within(m, ty, self.wsimdf);
    }

    pub(module) fn less_term(self: &mut Self, m: ModuleId, ty: TypeId, x: u32, y: u32) u32 {
        if x == y {
            return self.tm.boolean(false);
        }
        if self.word.node == NODE_NONE {
            return self.tm.var(W_BOOL, false);
        }
        let a = self.ast_of(self.word.mid);
        let items = a.ext(self.word.node).interface_def.items;
        let mut d = NODE_NONE;
        for j in 0..items.len {
            let f = a.list(items)[j as usize];
            if a.at_const(f).kind == NodeKind::NODE_FUNCTION && self.text(self.word.mid, a.at_const(a.ext_name(f)).span) == "less" {
                d = f;
            }
        }
        if d == NODE_NONE {
            return self.tm.var(W_BOOL, false);
        }
        let key = skey_mix(skey_mix(0, self.word.mid as u64 << 32 | d as u64), self.type_key(m, ty, 0));
        let mut xs = Vector::<u32>::new();
        xs.push(self.tm.unary(T_REF, x, W_OTHER, false));
        xs.push(self.tm.unary(T_REF, y, W_OTHER, false));
        return self.tm.call(key, &xs, W_BOOL, false);
    }

    pub(module) fn equiv_term(self: &mut Self, m: ModuleId, ty: TypeId, x: u32, y: u32) u32 {
        if x == y {
            return self.tm.boolean(true);
        }
        let a = self.ast_of(self.weq.mid);
        let items = a.ext(self.weq.node).interface_def.items;
        let mut d = NODE_NONE;
        for j in 0..items.len {
            let f = a.list(items)[j as usize];
            if a.at_const(f).kind == NodeKind::NODE_FUNCTION && self.text(self.weq.mid, a.at_const(a.ext_name(f)).span) == "equiv" {
                d = f;
            }
        }
        if d == NODE_NONE {
            return self.tm.var(W_BOOL, false);
        }
        let key = skey_mix(skey_mix(0, self.weq.mid as u64 << 32 | d as u64), self.type_key(m, ty, 0));
        let mut xs = Vector::<u32>::new();
        xs.push(self.tm.unary(T_REF, x, W_OTHER, false));
        xs.push(self.tm.unary(T_REF, y, W_OTHER, false));
        let r = self.tm.call(key, &xs, W_BOOL, false);
        self.tflag_set(r, TF_EQV);
        let ed0 = DefId { module: self.weq.mid, node: d };
        if self.param_ty(m, ty) {
            if !self.tflag(r, TF_DEFINED) {
                self.tflag_set(r, TF_DEFINED);
                let u = self.uenc(m, ty);
                self.ueq_fact(r, u, x, y);
            }
        } else if !self.tflag(r, TF_DEFINED) && (!self.mentions_generic(m, ty, 0) || self.conf_unique(ed0, m, ty)) {
            let ed = ed0;
            let mut binds = Vector::<u64>::new();
            let d2 = self.spec_conf(ed, m, ty, &mut binds);
            let ck = d2.module as u64 << 32 | d2.node as u64;
            let (rm, rt) = self.resolve(m, ty);
            let ry = *self.ast_of(rm).type_at(rt);
            let bt = if ry.kind == TypeKind::TYPE_BUILTIN && !ry.has_pat() {
                ry.builtin()
            } else {
                BuiltinType::BT_VOID
            };
            let scalar = bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt as u32 >= BuiltinType::BT_I8 as u32 && bt as u32 <= BuiltinType::BT_USIZE as u32;
            if d2.node != NODE_NONE && d2.module == ed.module && d2.node == ed.node && scalar {
                self.tflag_set(r, TF_DEFINED);
                let e = self.tm.cmp(T_EQ, x, y);
                let f = self.tm.cmp(T_EQ, r, e);
                self.anchor(r, f);
            } else if d2.node != NODE_NONE && (d2.module != ed.module || d2.node != ed.node) && self.unfold < NEST_MAX && !self.unfolding.contains(
                &ck,
            ) {
                let mut st = self.take_u32();
                st.push(self.tm.var(W_OTHER, false));
                binds.extend_copy(&self.subst);
                let outer = replace(&mut self.subst, binds);
                self.unfolding.push(ck);
                self.define(r, d2, &xs, &st, false);
                let _ = self.unfolding.pop();
                self.subst = outer;
                self.put_u32(st);
            }
        }
        return r;
    }

    pub(module) fn ueq_fact(self: &mut Self, r: u32, u: u32, a: u32, b: u32) {
        let e = self.tm.cmp(T_EQ, a, b);
        let f = self.tm.cmp(T_EQ, r, e);
        let g = self.imp(u, f);
        self.anchor(r, g);
        let k = self.tm.num_at(r);
        for q in 0..self.ueq_k.len() {
            if self.ueq_k[q] == k {
                return;
            }
        }
        self.ueq_k.push(k);
        self.ueq_u.push(u);
    }

    pub(module) fn ueq_of(self: &mut Self, t: u32) {
        let x = self.tm.at(t);
        if x.op != T_CALL || x.b != 2 {
            return;
        }
        let (ra, rb) = (self.tm.args[x.a as usize], self.tm.args[(x.a + 1) as usize]);
        if self.tm.at(ra).op != T_REF || self.tm.at(rb).op != T_REF {
            return;
        }
        for q in 0..self.ueq_k.len() {
            if self.ueq_k[q] == self.tm.num(&x) {
                let (va, vb) = (self.tm.at(ra).a, self.tm.at(rb).a);
                self.ueq_fact(t, self.ueq_u[q], va, vb);
                return;
            }
        }
    }

    pub(module) fn ueq_into(self: &mut Self, f: u32, hyps: &mut Vector<u32>) {
        if self.ueq_k.len() == 0 {
            return;
        }
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), f);
        let mut left = (LIN_MAX * 4) as usize;
        for _s in 0..LIN_MAX * 4 {
            let t = w.step(&mut left);
            if t == NONE {
                return;
            }
            let x = self.tm.at(t);
            if x.op == T_CALL && x.b == 2 && self.ueq_k.contains(self.tm.num_ref(&x)) {
                if !self.def_of.contains_key(&t) {
                    self.ueq_of(t);
                }
                if let Some(d) = self.def_of.get(&t) {
                    let g = self.defs[(*d) as usize];
                    if !hyps.contains(&g) {
                        hyps.push(g);
                    }
                }
                continue;
            }
            w.push_ops(&self.tm, t);
        }
    }

    pub(module) fn is_eq(self: &mut Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        if depth > 6 || ty == TYPE_NONE || self.weq.node == NODE_NONE {
            return false;
        }
        let eqk = self.weq.mid as u64 << 32 | self.weq.node as u64;
        let (rm, rt) = self.resolve(m, ty);
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_GENERIC {
            let k = y.module as u64 << 32 | y.as_data.decl as u64;
            if self.eq_assumed.contains(&k) {
                return true;
            }
            let ga = self.ast_of(y.module);
            if ga.at_const(y.as_data.decl).kind != NodeKind::NODE_GENERIC_PARAM {
                return false;
            }
            let bs = ga.ext(y.as_data.decl).generic_param.bounds;
            for j in 0..bs.len {
                let bd = ga.resolution_def(ga.list(bs)[j as usize]);
                if bd.node != NODE_NONE && self.iface_within(bd.module as u64 << 32 | bd.node as u64, eqk, 0) {
                    return true;
                }
            }
            return false;
        }
        if y.kind != TypeKind::TYPE_BUILTIN && y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let (dm, dn) = self.decl_of(rm, rt);
        let eqd = DefId { module: self.weq.mid, node: self.weq.node };
        if dn == NODE_NONE {
            return y.kind == TypeKind::TYPE_BUILTIN && self.conforms(eqd, dm, dn, rm, rt, 0);
        }
        let (em, e) = self.eq_extend(dm, dn, rm, rt);
        if e == NODE_NONE {
            return false;
        }
        let needs = self.eq_needs(em, e, rm, rt);
        for q in 0..needs.len() {
            if !self.is_eq((needs[q] >> 32) as ModuleId, (needs[q] & 0xFFFFFFFFu64) as TypeId, depth + 1) {
                return false;
            }
        }
        return true;
    }

    fn eq_extend(self: &Self, dm: ModuleId, dn: NodeId, rm: ModuleId, rt: TypeId) (ModuleId, NodeId) {
        return self.find_extend(DefId { module: self.weq.mid, node: self.weq.node }, dm, dn, rm, rt, 0);
    }

    fn eq_needs(self: &Self, em: ModuleId, e: NodeId, rm: ModuleId, rt: TypeId) Vector<u64> {
        let eqk = self.weq.mid as u64 << 32 | self.weq.node as u64;
        let mut binds = Vector::<u64>::new();
        let a = self.ast_of(em);
        let tt = a.type_of(a.ext(e).extend_def.target_type);
        self.unify(em, tt, rm, rt, &mut binds, 0);
        let mut out = Vector::<u64>::new();
        let gs = a.ext(e).extend_def.generics;
        for j in 0..gs.len {
            let g = a.list(gs)[j as usize];
            if a.at_const(g).kind != NodeKind::NODE_GENERIC_PARAM {
                continue;
            }
            let mut needs = false;
            let bs = a.ext(g).generic_param.bounds;
            for q in 0..bs.len {
                let bd = a.resolution_def(a.list(bs)[q as usize]);
                needs = needs || bd.node != NODE_NONE && self.iface_within(
                    bd.module as u64 << 32 | bd.node as u64,
                    eqk,
                    0,
                );
            }
            if !needs {
                continue;
            }
            let gk = em as u64 << 32 | g as u64;
            let mut arg: u64 = u64::MAX;
            let mut q: usize = 0;
            while q < binds.len() {
                if binds[q] == gk {
                    arg = binds[q + 1];
                }
                q += 2;
            }
            out.push(arg);
        }
        return out;
    }

    pub(module) fn clone_eq_params(self: &mut Self, d: DefId) Vector<u64> {
        let mut out = Vector::<u64>::new();
        let st = self.clone_target(d);
        if st == TYPE_NONE || self.is_eq(d.module, st, 0) && self.cell_free_of(d.module, st, NODE_NONE) {
            return out;
        }
        let (rm, rt) = self.resolve(d.module, st);
        let (dm, dn) = self.decl_of(rm, rt);
        if dn == NODE_NONE {
            return out;
        }
        let (xm, x) = self.eq_extend(dm, dn, rm, rt);
        if x == NODE_NONE {
            return out;
        }
        let needs = self.eq_needs(xm, x, rm, rt);
        for q in 0..needs.len() {
            if needs[q] == u64::MAX {
                return Vector::<u64>::new();
            }
            let (nm, nt) = ((needs[q] >> 32) as ModuleId, (needs[q] & 0xFFFFFFFFu64) as TypeId);
            let ny = *self.ast_of(nm).type_at(nt);
            if ny.kind == TypeKind::TYPE_GENERIC {
                out.push(ny.module as u64 << 32 | ny.as_data.decl as u64);
            } else if !self.is_eq(nm, nt, 0) {
                return Vector::<u64>::new();
            }
        }
        return out;
    }

    pub(module) fn names_param(self: &Self, m: ModuleId, ty: TypeId, depth: u32) bool {
        let y = *self.ast_of(m).type_at(ty);
        if depth > 8 || y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_ASSOC {
            return true;
        }
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            return self.names_param(m, y.as_data.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            return self.names_param(m, y.as_data.arr.elem, depth + 1) || y.arr_sym() && self.names_param(
                m,
                y.as_data.arr.len as TypeId,
                depth + 1,
            );
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let inst = *self.ast_of(m).instance(y.as_data.inst);
            for j in 0..inst.n {
                if self.names_param(m, inst.args[j as usize], depth + 1) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn clone_target(self: &Self, d: DefId) TypeId {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return TYPE_NONE;
        }
        let a = self.ast_of(d.module);
        let e = a.container_of(d.node);
        if e == NODE_NONE || a.at_const(e).kind != NodeKind::NODE_EXTEND || a.ext(e).extend_def.interface_type == NODE_NONE {
            return TYPE_NONE;
        }
        let idef = a.resolution_def(a.ext(e).extend_def.interface_type);
        if idef.module != self.wclone.mid || idef.node != self.wclone.node {
            return TYPE_NONE;
        }
        return a.type_of(a.ext(e).extend_def.target_type);
    }

    pub(module) fn clone_params(self: &Self, d: DefId) Vector<u64> {
        let mut out = Vector::<u64>::new();
        let a = self.ast_of(d.module);
        let e = a.container_of(d.node);
        let gs = a.ext(e).extend_def.generics;
        for j in 0..gs.len {
            let g = a.list(gs)[j as usize];
            if a.at_const(g).kind == NodeKind::NODE_GENERIC_PARAM {
                out.push(d.module as u64 << 32 | g as u64);
            }
        }
        return out;
    }

    pub(module) const fn load_pair(self: &Self, x: u32, y: u32) (u32, u32) {
        let (mut a, mut b) = (x, y);
        for _ in 0..8 {
            let (ta, tb) = (self.tm.at(a), self.tm.at(b));
            if ta.op == T_LOAD && tb.op == T_LOAD {
                let one = ta.b == tb.b && ta.a != tb.a && self.tm.num(&ta) == self.tm.num(&tb);
                return pick(one, ta.a, NONE), pick(one, tb.a, NONE);
            }
            if ta.op != T_SEL || tb.op != T_SEL || ta.b != tb.b {
                return NONE, NONE;
            }
            a = ta.a;
            b = tb.a;
        }
        return NONE, NONE;
    }

    pub(module) fn is_eq_equiv(self: &Self, d: DefId) bool {
        if d.module != self.weq.mid || d.node == NODE_NONE || (d.node & NODE_BODY) != 0 {
            return false;
        }
        let a = self.ast_of(d.module);
        return a.container_of(d.node) == self.weq.node && a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && self.text(
            d.module,
            a.at_const(a.ext_name(d.node)).span,
        ) == "equiv";
    }

    pub(module) fn param_ty(self: &Self, m: ModuleId, ty: TypeId) bool {
        let (rm, rt) = self.resolve(m, ty);
        let k = self.ast_of(rm).type_at(rt).kind;
        return k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC;
    }

    pub(module) fn uenc(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        let (rm, rt) = self.resolve(m, ty);
        let ry = *self.ast_of(rm).type_at(rt);
        if ry.kind == TypeKind::TYPE_BUILTIN && !ry.has_pat() {
            let bt = ry.builtin();
            return self.tm.boolean(
                bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt as u32 >= BuiltinType::BT_I8 as u32 && bt as u32 <= BuiltinType::BT_USIZE as u32,
            );
        }
        if !self.param_ty(rm, rt) {
            return self.tm.boolean(false);
        }
        let none = Vector::<u32>::new();
        return self.tm.call(skey_mix(14, self.type_key(rm, rt, 0)), &none, W_BOOL, false);
    }

    fn type_info_layout(self: &Self, dm: ModuleId, dty: TypeId) TypeInfoLayout {
        let bad = TypeInfoLayout {
            ok: false,
            dmod: 0,
            ni: -1,
            ki: -1,
            si: -1,
            kty: TYPE_NONE,
            ob: 0,
            oi: 0,
            ou: 0,
            of: 0,
        };
        let (ddm, ddt) = self.resolve(dm, dty);
        let dy = *self.ast_of(ddm).type_at(ddt);
        let tag = self.pkg().prelude_lookup("TypeTag", true);
        if dy.kind != TypeKind::TYPE_STRUCT || tag.node == NODE_NONE {
            return bad;
        }
        let mut ni: i64 = -1;
        let mut ki: i64 = -1;
        let mut si: i64 = -1;
        let mut kty = TYPE_NONE;
        {
            let da = self.ast_of(dy.module);
            let ag = da.ext_agg(dy.as_data.decl);
            for j in 0..ag.members.len {
                let mb = da.list(ag.members)[j as usize];
                let nm = self.text(dy.module, da.at_const(da.at_const(mb).as_data.field.name).span);
                if nm == "name" {
                    ni = j;
                } else if nm == "kind" {
                    ki = j;
                    kty = da.member_ty(mb);
                } else if nm == "size" {
                    si = j;
                }
            }
        }
        let mut ob: i64 = 0;
        let mut oi: i64 = 0;
        let mut ou: i64 = 0;
        let mut of: i64 = 0;
        {
            let ta = self.ast_of(tag.mid);
            let vs = ta.ext(tag.node).aggregate.members;
            let mut ord: i64 = 0;
            for v in 0..vs.len {
                let vn = ta.list(vs)[v as usize];
                if ta.at_const(vn).kind != NodeKind::NODE_VARIANT {
                    continue;
                }
                ord += 1;
                let nm = self.text(tag.mid, ta.at_const(ta.at_const(vn).as_data.variant.name).span);
                if nm == "Bool" {
                    ob = ord;
                } else if nm == "Int" {
                    oi = ord;
                } else if nm == "Uint" {
                    ou = ord;
                } else if nm == "Float" {
                    of = ord;
                }
            }
        }
        if ki < 0 || kty == TYPE_NONE {
            return bad;
        }
        return TypeInfoLayout {
            ok: true,
            dmod: dy.module,
            ni: ni,
            ki: ki,
            si: si,
            kty: kty,
            ob: ob,
            oi: oi,
            ou: ou,
            of: of,
        };
    }

    pub(module) fn type_info_term(self: &mut Self, m: ModuleId, ty: TypeId, dm: ModuleId, dty: TypeId) u32 {
        let (rm, rt) = self.resolve(m, ty);
        let none = Vector::<u32>::new();
        let t = self.tm.call(skey_mix(13, self.type_key(rm, rt, 0)), &none, W_OTHER, false);
        if self.tflag(t, TF_SELD) {
            return t;
        }
        let ry = *self.ast_of(rm).type_at(rt);
        let is_param = self.param_ty(rm, rt);
        let is_bt = ry.kind == TypeKind::TYPE_BUILTIN && !ry.has_pat();
        if !is_param && !is_bt {
            return t;
        }
        self.tflag_set(t, TF_SELD);
        let lo = self.type_info_layout(dm, dty);
        if !lo.ok {
            return t;
        }
        let (w, sg) = self.ty_of(lo.dmod, lo.kty);
        let k = self.tm.sel(t, self.tm.int(wide(lo.ki), 64, false), w, sg);
        if lo.si >= 0 {
            let sz_f = self.tm.sel(t, self.tm.int(wide(lo.si), 64, false), self.pw, false);
            let sz_t = self.size_term(rm, rt);
            if sz_t != NONE {
                self.anchor(t, self.tm.cmp(T_EQ, sz_f, sz_t));
            }
        }
        if is_param {
            let u = self.uenc(rm, rt);
            let ords: [i64; 3] = [lo.ob, lo.oi, lo.ou];
            for q in 0..3 {
                if ords[q] != 0 {
                    let c = self.tm.pool(T_AGG, &none, wide(ords[q]));
                    let e = self.tm.cmp(T_EQ, k, c);
                    self.anchor(t, self.imp(e, u));
                }
            }
            return t;
        }
        let bt = ry.builtin();
        let (ord, nlen) = switch bt {
            BuiltinType::BT_BOOL => (lo.ob, 4i64),
            BuiltinType::BT_I8 => (lo.oi, 2i64),
            BuiltinType::BT_I16 => (lo.oi, 3i64),
            BuiltinType::BT_I32 => (lo.oi, 3i64),
            BuiltinType::BT_I64 => (lo.oi, 3i64),
            BuiltinType::BT_ISIZE => (lo.oi, 5i64),
            BuiltinType::BT_U8 => (lo.ou, 2i64),
            BuiltinType::BT_U16 => (lo.ou, 3i64),
            BuiltinType::BT_U32 => (lo.ou, 3i64),
            BuiltinType::BT_U64 => (lo.ou, 3i64),
            BuiltinType::BT_USIZE => (lo.ou, 5i64),
            BuiltinType::BT_F32 => (lo.of, 3i64),
            BuiltinType::BT_F64 => (lo.of, 3i64),
            _ => (0i64, -1i64),
        };
        if ord != 0 {
            let c = self.tm.pool(T_AGG, &none, wide(ord));
            self.anchor(t, self.tm.cmp(T_EQ, k, c));
        }
        if lo.ni >= 0 && nlen >= 0 {
            let nm_v = self.tm.sel(t, self.tm.int(wide(lo.ni), 64, false), W_OTHER, false);
            let nl_v = self.vlen(nm_v, self.pw, false);
            self.anchor(t, self.tm.cmp(T_EQ, nl_v, self.tm.int(wide(nlen), self.pw, false)));
        }
        return t;
    }

    pub(module) fn eq_method(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || self.text(
            d.module,
            a.at_const(a.ext_name(d.node)).span,
        ) != "eq" {
            return false;
        }
        let c = a.container_of(d.node);
        if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE {
            return d.module == self.weq.mid && c == self.weq.node;
        }
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND || a.ext(c).extend_def.interface_type == NODE_NONE {
            return false;
        }
        let idef = a.resolution_def(a.ext(c).extend_def.interface_type);
        return idef.module == self.weq.mid && idef.node == self.weq.node;
    }

    pub(module) fn iface_fn(self: &Self, d: DefId) bool {
        if (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        let c = a.container_of(d.node);
        return c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE;
    }

    fn extend_targets(
        self: &Self,
        em: ModuleId,
        e: NodeId,
        dm: ModuleId,
        dn: NodeId,
        rm: ModuleId,
        rt: TypeId,
        depth: u32,
    ) bool {
        let a = self.ast_of(em);
        let tn = a.ext(e).extend_def.target_type;
        if dn != NODE_NONE {
            let tdef = a.resolution_def(tn);
            if tdef.module == dm && tdef.node == dn {
                return true;
            }
        }
        let tt = a.type_of(tn);
        if tt == TYPE_NONE {
            return false;
        }
        let y = *a.type_at(tt);
        if y.kind == TypeKind::TYPE_BUILTIN {
            return dn == NODE_NONE && tt == rt && self.ast_of(rm).type_at(rt).kind == TypeKind::TYPE_BUILTIN;
        }
        if y.kind != TypeKind::TYPE_GENERIC || y.module != em || depth >= CONF_DEPTH {
            return false;
        }
        let gs = a.ext(e).extend_def.generics;
        for j in 0..gs.len {
            let g = a.list(gs)[j as usize];
            if g != y.as_data.decl {
                continue;
            }
            let bs = a.ext(g).generic_param.bounds;
            for k in 0..bs.len {
                let bd = a.resolution_def(a.list(bs)[k as usize]);
                if bd.node == NODE_NONE || !self.conforms(bd, dm, dn, rm, rt, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        return false;
    }

    pub(module) fn iface_within(self: &Self, sub: u64, sup: u64, depth: u32) bool {
        if sub == sup {
            return true;
        }
        let (m, n) = ((sub >> 32) as ModuleId, (sub & 0xFFFFFFFFu64) as NodeId);
        if depth >= CONF_DEPTH || n == NODE_NONE || !self.pkg().modules.at(m as usize).has_ast {
            return false;
        }
        let a = self.ast_of(m);
        if a.at_const(n).kind != NodeKind::NODE_INTERFACE {
            return false;
        }
        let bs = a.ext(n).interface_def.bounds;
        for k in 0..bs.len {
            let bd = a.resolution_def(a.list(bs)[k as usize]);
            if bd.node != NODE_NONE && self.iface_within(bd.module as u64 << 32 | bd.node as u64, sup, depth + 1) {
                return true;
            }
        }
        return false;
    }

    fn conforms(self: &Self, i: DefId, dm: ModuleId, dn: NodeId, rm: ModuleId, rt: TypeId, depth: u32) bool {
        if dn == NODE_NONE {
            let ry = *self.ast_of(rm).type_at(rt);
            if ry.kind == TypeKind::TYPE_GENERIC && self.pkg().modules.at(ry.module as usize).has_ast {
                let ga = self.ast_of(ry.module);
                let gn = ry.as_data.decl;
                if gn != NODE_NONE && ga.at_const(gn).kind == NodeKind::NODE_GENERIC_PARAM {
                    let ikey = i.module as u64 << 32 | i.node as u64;
                    let bs = ga.ext(gn).generic_param.bounds;
                    for j in 0..bs.len {
                        let bd = ga.resolution_def(ga.list(bs)[j as usize]);
                        if bd.node != NODE_NONE && self.iface_within(bd.module as u64 << 32 | bd.node as u64, ikey, 0) {
                            return true;
                        }
                    }
                }
            }
        }
        return self.find_extend(i, dm, dn, rm, rt, depth).1 != NODE_NONE;
    }

    pub(module) fn variant_index(self: &Self, d: DefId) i64 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return -1;
        }
        if self.ast_of(d.module).at_const(d.node).kind != NodeKind::NODE_VARIANT {
            return -1;
        }
        let mut ord: i64 = 0;
        return pick(self.pkg().variant_enum(d, &mut ord) != NODE_NONE, ord, -1);
    }

    pub(module) fn decl_of(self: &Self, m: ModuleId, ty: TypeId) (ModuleId, NodeId) {
        if ty == TYPE_NONE || ty <= BuiltinType::BT_COUNT as u32 {
            return 0, NODE_NONE;
        }
        let a = self.ast_of(m);
        let mut t = ty;
        let mut y = a.type_at(t);
        for _k in 0..4 {
            if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
                break;
            }
            t = y.as_data.elem;
            if t == TYPE_NONE || t <= BuiltinType::BT_COUNT as u32 {
                return 0, NODE_NONE;
            }
            y = a.type_at(t);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let inst = a.instance(y.as_data.inst);
            return inst.module, inst.decl;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return y.module, y.as_data.decl;
        }
        if y.kind == TypeKind::TYPE_MASK {
            return self.wmask.mid, self.wmask.node;
        }
        if y.kind == TypeKind::TYPE_SIMD {
            return self.wsimd.mid, self.wsimd.node;
        }
        return 0, NODE_NONE;
    }

    pub(module) fn container(self: &Self, m: ModuleId, ty: TypeId) bool {
        let (dm, dd) = self.decl_of(m, ty);
        return dd != NODE_NONE && self.ast_of(m).type_at(ty).kind != TypeKind::TYPE_REFERENCE && (dm == self.vecl.mid && dd == self.vecl.node || dm == self.strl.mid && dd == self.strl.node);
    }

    pub(module) fn const_type_term(self: &mut Self, m: ModuleId, ty: TypeId) u32 {
        return self.const_type_term_from(m, ty, 0);
    }

    pub(module) fn const_type_term_from(self: &mut Self, m: ModuleId, ty: TypeId, subst_from: usize) u32 {
        let us = Ast::builtin(BuiltinType::BT_USIZE);
        let (lm, lt, sf) = self.resolve_at(m, ty, subst_from);
        let ly = *self.ast_of(lm).type_at(lt);
        if ly.kind == TypeKind::TYPE_CONST {
            let c = ly.cval();
            let k = Num::from_u128_limbs(c.limb(0), c.limb(1));
            return self.tm.int(Terms::wrap(k, 128, true), self.pw, false);
        }
        if ly.kind == TypeKind::TYPE_GENERIC {
            let d = DefId { module: ly.module, node: ly.as_data.decl };
            let c = self.const_arg_from(d, lm, us, sf);
            return pick(c != NONE, c, self.param_var(d, lm, us));
        }
        if ly.kind == TypeKind::TYPE_CONST_EXPR {
            return self.const_expr_term(lm, ly.as_data.inst, self.pw, false, sf);
        }
        return NONE;
    }

    pub(module) fn contracted(self: &Self, d: DefId) bool {
        return self.has_clause(d, CT_REQUIRES) || self.has_clause(d, CT_ENSURES) || self.has_clause(d, CT_PANICS);
    }

    pub(module) fn refines_target(self: &Self, d: DefId) DefId {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return DefId { module: 0, node: NODE_NONE };
        }
        let a = self.ast_of(d.module);
        if a.attr_of(d.node, AttrKind::ATTR_REFINES) == null {
            return DefId { module: 0, node: NODE_NONE };
        }
        let av = a.attr_value(d.node, AttrKind::ATTR_REFINES);
        if !av.ok {
            return DefId { module: 0, node: NODE_NONE };
        }
        return DefId { module: (av.v >> 32) as ModuleId, node: (av.v & 0xFFFFFFFFu64) as NodeId };
    }

    pub(module) fn is_spec_body(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let f = a.ext(d.node).function;
        return f.is_spec() && f.body != NODE_NONE;
    }

    pub(module) fn contract_of(self: &Self, d: DefId) DefId {
        if d.node == NODE_NONE || self.contracted(d) {
            return d;
        }
        let im = self.iface_member(d);
        if im.node != NODE_NONE && self.contracted(im) {
            return im;
        }
        let rt = self.refines_target(d);
        if rt.node != NODE_NONE && self.contracted(rt) {
            return rt;
        }
        return d;
    }

    pub(module) fn has_ptr_cast(self: &Self, m: ModuleId, b: &ir::CoreBody) bool {
        let a = self.ast_of(m);
        for r in 0..b.rvalues_len() {
            let rv = b.rvalue(r as u32);
            if rv.kind == ir::RV_CAST && rv.target != TYPE_NONE && a.type_at(rv.target).kind == TypeKind::TYPE_POINTER {
                let st = b.operand(rv.a).ty;
                if st == TYPE_NONE || a.type_at(st).kind != TypeKind::TYPE_POINTER {
                    return true;
                }
            }
        }
        return false;
    }

    fn call_param_ty(self: &Self, cb: &ir::CoreBody, cm: ModuleId, t: &ir::Terminator, j: u32, arg_ty: &mut TypeId) (
        bool,
        TypeId
    ) {
        let op = cb.operand(cb.oper_arg((t.args_start + j) as usize));
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
            return (true, TYPE_NONE);
        }
        let ok = self.ast_of(cm).type_at(op.ty).kind;
        if ok == TypeKind::TYPE_REFERENCE || ok == TypeKind::TYPE_POINTER {
            return (true, TYPE_NONE);
        }
        *arg_ty = op.ty;
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return (false, TYPE_NONE);
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return (false, TYPE_NONE);
        }
        let ps = a.ext(d.node).function.params;
        if j >= ps.len {
            return (true, TYPE_NONE);
        }
        let pt = a.type_of(a.list(ps)[j as usize]);
        return (pt != TYPE_NONE, pt);
    }

    pub(module) fn implicit_ref(self: &mut Self, cb: &ir::CoreBody, t: &ir::Terminator, j: u32, x: u32) u32 {
        let xo = self.tm.at(x).op;
        if xo == T_REF || xo == T_MREF || xo == T_PREF {
            return x;
        }
        let mut aty = TYPE_NONE;
        let (known, pt) = self.call_param_ty(cb, cb.module, t, j, &mut aty);
        if !known || pt == TYPE_NONE || self.ast_of(t.callee.module).type_at(pt).kind != TypeKind::TYPE_REFERENCE {
            return x;
        }
        return self.tm.unary(T_REF, x, W_OTHER, false);
    }

    pub(module) fn autoref(self: &Self, cb: &ir::CoreBody, cm: ModuleId, t: &ir::Terminator, j: u32) bool {
        let mut aty = TYPE_NONE;
        let (known, pt) = self.call_param_ty(cb, cm, t, j, &mut aty);
        if !known {
            return true;
        }
        if pt == TYPE_NONE {
            return false;
        }
        let py = self.ast_of(t.callee.module).type_at(pt);
        if py.kind == TypeKind::TYPE_REFERENCE && py.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && !self.ptr_cast && self.frozen(
            cm,
            aty,
        ) {
            return false;
        }
        return py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER;
    }

    pub(module) fn float_op(self: &Self, d: DefId) bool {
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
        let tt = a.ext(c).extend_def.target_type;
        if tt == NODE_NONE || self.float_w(d.module, a.type_of(tt)) == 0 {
            return false;
        }
        let n = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        return n == "sqrt" || n == "abs" || n == "round" || n == "round_ties_even" || n == "floor" || n == "ceil" || n == "trunc" || n == "copysign" || n == "mul_add" || n == "recip" || n == "fract" || n == "to_bits" || n == "from_bits" || n == "to_int_unchecked" || class_of(
            n,
        ) != 0;
    }

    fn check_const_iface(self: &Self, d: DefId, require_mut_self: bool) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.is_const_fn(d) || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.ext(d.node).function.is_spec() {
            return false;
        }
        let ic = a.container_of(d.node);
        if ic == NODE_NONE || a.at_const(ic).kind != NodeKind::NODE_INTERFACE {
            return false;
        }
        let ps = a.ext(d.node).function.params;
        let start: u32 = if require_mut_self {
            if ps.len == 0 {
                return false;
            }
            let p0 = a.type_of(a.list(ps)[0]);
            if p0 == TYPE_NONE {
                return false;
            }
            let y0 = *a.type_at(p0);
            if y0.kind != TypeKind::TYPE_REFERENCE || y0.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                return false;
            }
            1
        } else {
            0
        };
        for j in start..ps.len {
            let pt = a.type_of(a.list(ps)[j as usize]);
            if pt == TYPE_NONE {
                return false;
            }
            let y = *a.type_at(pt);
            if y.kind == TypeKind::TYPE_POINTER {
                return false;
            }
            if (y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE) && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                return false;
            }
        }
        return true;
    }

    pub(module) fn pure_const_iface(self: &Self, d: DefId) bool {
        return self.check_const_iface(d, false);
    }

    pub(module) fn mut_self_const_iface(self: &Self, d: DefId) bool {
        return self.check_const_iface(d, true);
    }

    pub(module) fn cmp_member(self: &Self, d: DefId) bool {
        let a = self.ast_of(d.module);
        if d.module != self.word.mid || a.container_of(d.node) != self.word.node {
            return false;
        }
        return self.text(d.module, a.at_const(a.ext_name(d.node)).span) == "cmp";
    }

    pub(module) fn cmp_foot(self: &mut Self, d: DefId, im: DefId) {
        let is_cmp = im.node != NODE_NONE && self.cmp_member(im);
        let is_pc = im.node != NODE_NONE && !is_cmp && self.pure_const_iface(im);
        let is_ms = im.node != NODE_NONE && !is_cmp && !is_pc && self.mut_self_const_iface(im);
        if !is_cmp && !is_pc && !is_ms {
            return;
        }
        let binds = Vector::<u64>::new();
        let f = self.foot_of(d, &binds);
        if is_ms {
            let mut ok = f != FP_ALL && (f & FP_STATIC) == 0;
            if ok {
                let off = (f >> 32) as usize;
                let n = (f & FP_LEN) as usize;
                for q in 0..n {
                    let idx = off + q;
                    if self.fp_par[idx] != 0 {
                        ok = false;
                        break;
                    }
                    let st = self.fp_at[idx] as usize;
                    let sn = self.fp_n[idx] as usize;
                    for s in 0..sn {
                        if self.fp_steps[st + s] == FP_DEREF {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                }
            }
            if ok {
                return;
            }
            let a = self.ast_of(d.module);
            let sp = a.at_const(a.ext_name(d.node)).span;
            let msg = format("cannot prove that this '{}' writes only 'self'", self.text(d.module, sp));
            let m0 = replace(&mut self.m, d.module);
            self.report(
                OB_TYPE_INV << 56 | INV_SUB_CMP_PURE << INV_SUB_SHIFT | sp.start as u64,
                dc::CANNOT_PROVE_CONTRACT,
                sp,
                msg,
                String::from_str(
                    "a const interface mutator writes only 'self': a generic call keeps heap and other memory across it",
                ),
            );
            self.m = m0;
            return;
        }
        if f != FP_ALL && (f & FP_LEN) == 0 && (!is_pc || (f & FP_STATIC) == 0) {
            return;
        }
        let a = self.ast_of(d.module);
        let sp = a.at_const(a.ext_name(d.node)).span;
        let msg = format("cannot prove that this '{}' writes no memory", self.text(d.module, sp));
        let m0 = replace(&mut self.m, d.module);
        self.report(
            OB_TYPE_INV << 56 | INV_SUB_CMP_PURE << INV_SUB_SHIFT | sp.start as u64,
            dc::CANNOT_PROVE_CONTRACT,
            sp,
            msg,
            String::from_str(
                "an order's comparison writes only locals or statics: a generic call keeps heap and parameter memory across it; call only functions that do the same",
            ),
        );
        self.m = m0;
    }

    pub(module) fn iface_member(self: &Self, d: DefId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return none;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return none;
        }
        let e = switch a.member_of.get(&d.node) {
            Some(c) => *c,
            None => NODE_NONE,
        };
        if e == NODE_NONE || a.at_const(e).kind != NodeKind::NODE_EXTEND || a.ext(e).extend_def.interface_type == NODE_NONE {
            return none;
        }
        let idef = a.resolution_def(a.ext(e).extend_def.interface_type);
        if idef.node == NODE_NONE || !self.pkg().modules.at(idef.module as usize).has_ast {
            return none;
        }
        let ia = self.ast_of(idef.module);
        if ia.at_const(idef.node).kind != NodeKind::NODE_INTERFACE {
            return none;
        }
        let name = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        let items = ia.ext(idef.node).interface_def.items;
        for j in 0..items.len {
            let mid = ia.list(items)[j as usize];
            if ia.at_const(mid).kind == NodeKind::NODE_FUNCTION && self.text(
                idef.module,
                ia.at_const(ia.ext_name(mid)).span,
            ) == name {
                return DefId { module: idef.module, node: mid };
            }
        }
        return none;
    }

    fn gparam_bounds_subset(self: &Self, dm: ModuleId, gt: NodeId, ge: NodeId) bool {
        let a = self.ast_of(dm);
        let bt = a.ext(gt).generic_param.bounds;
        let be = a.ext(ge).generic_param.bounds;
        for j in 0..bt.len {
            let dt = a.resolution_def(a.list(bt)[j as usize]);
            if dt.node == NODE_NONE {
                return false;
            }
            let dtk = dt.module as u64 << 32 | dt.node as u64;
            let mut ok = false;
            for q in 0..be.len {
                let de = a.resolution_def(a.list(be)[q as usize]);
                if de.node != NODE_NONE && self.iface_within(de.module as u64 << 32 | de.node as u64, dtk, 0) {
                    ok = true;
                    break;
                }
            }
            if !ok {
                return false;
            }
        }
        return true;
    }

    // Infers concrete primitive type substitutions for generic type parameters constrained by
    // `type_info_of::<T>()` / `sizeof::<T>()` preconditions (`requires`), enabling generic bodies
    // gated on runtime reflection predicates to prove width-specific arithmetic obligations.
    pub(module) fn infer_type_id_subst(self: &mut Self, b: &ir::CoreBody) Vector<u64> {
        let mut out = Vector::<u64>::new();
        if self.subst.len() != 0 || b.owner.node == NODE_NONE || (b.owner.node & NODE_BODY) != 0 || !self.pkg().modules.at(
            b.owner.module as usize,
        ).has_ast {
            return out;
        }
        let mut has_req = false;
        for j in 0..b.contracts.len() {
            if b.contracts[j].kind == CT_REQUIRES {
                has_req = true;
                break;
            }
        }
        if !has_req {
            return out;
        }
        let mut ti_tys = Vector::<TypeId>::new();
        // Phase 1: scan rvalues for `IN_TYPE_INFO` queries on generic type parameters.
        let mut dty = TYPE_NONE;
        for j in 0..b.rvalues_len() {
            let rv = b.rvalue(j as u32);
            if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_TYPE_INFO && rv.b as TypeId != TYPE_NONE {
                dty = rv.target;
                let tt = rv.b as TypeId;
                if !ti_tys.contains(&tt) {
                    ti_tys.push(tt);
                }
            }
        }
        if dty == TYPE_NONE || ti_tys.len() == 0 {
            return out;
        }
        let mut gp_tys = Vector::<TypeId>::new();
        let mut gp_nodes = Vector::<NodeId>::new();
        let mut gp_mods = Vector::<ModuleId>::new();
        for j in 0..ti_tys.len() {
            let (rm, rt) = self.resolve(b.module, ti_tys[j]);
            let ry = *self.ast_of(rm).type_at(rt);
            if ry.kind == TypeKind::TYPE_GENERIC && ry.as_data.decl != NODE_NONE && self.pkg().modules.at(
                ry.module as usize,
            ).has_ast {
                let gn = ry.as_data.decl;
                if self.ast_of(ry.module).at_const(gn).kind == NodeKind::NODE_GENERIC_PARAM && !self.ast_of(ry.module).ext_gparam(
                    gn,
                ).is_const {
                    gp_tys.push(ti_tys[j]);
                    gp_nodes.push(gn);
                    gp_mods.push(ry.module);
                }
            }
        }
        if gp_tys.len() == 0 {
            return out;
        }
        let lo = self.type_info_layout(b.module, dty);
        if !lo.ok || lo.ni < 0 || lo.ki < 0 || lo.oi == 0 || lo.ou == 0 || lo.of == 0 {
            return out;
        }
        self.m = b.module;
        self.owner = b.owner;
        self.b = b;
        self.clear_terms();
        self.set_budget(b.module);
        self.sv.steps = 0;
        self.steps = 0;
        let mut st = Vector::<u32>::new();
        fill(&mut st, b.locals_len() + 1);
        // Phase 2: symbolically evaluate `requires` clauses to test whether each parameter uniquely matches a primitive.
        st.set(b.locals_len(), self.tm.var(W_OTHER, false));
        for l in b.returns..b.returns + b.args {
            st.set(l as usize, self.fresh(b.module, b.local(l).ty));
        }
        let mut req_pc = Vector::<u32>::new();
        let none_sp = tok::Span { start: 0, end: 0 };
        for j in 0..b.contracts.len() {
            if b.contracts[j].kind == CT_REQUIRES {
                let (f, _v) = self.chain(b, b.module, b.contracts[j], &st, &req_pc, true, none_sp);
                req_pc.push(f);
            }
        }
        let (kw, ksg) = self.ty_of(lo.dmod, lo.kty);
        let none = Vector::<u32>::new();
        let c_int = self.tm.pool(T_AGG, &none, wide(lo.oi));
        let c_uint = self.tm.pool(T_AGG, &none, wide(lo.ou));
        let c_flt = self.tm.pool(T_AGG, &none, wide(lo.of));
        let three = self.tm.int(wide(3), self.pw, false);
        let k_ki = self.tm.int(wide(lo.ki), 64, false);
        let k_ni = self.tm.int(wide(lo.ni), 64, false);
        let mut t_kind = Vector::<u32>::with_capacity(gp_tys.len());
        let mut t_sz = Vector::<u32>::with_capacity(gp_tys.len());
        let mut t_short = Vector::<bool>::with_capacity(gp_tys.len());
        for i in 0..gp_tys.len() {
            let ti = self.type_info_term(b.module, gp_tys[i], b.module, dty);
            let kv = self.tm.sel(ti, k_ki, kw, ksg);
            let nm_v = self.tm.sel(ti, k_ni, W_OTHER, false);
            let nl_v = self.vlen(nm_v, self.pw, false);
            let sz_v = self.size_term(b.module, gp_tys[i]);
            let sh = self.holds_within(&req_pc, self.tm.cmp(T_LE, nl_v, three), FACT_STEPS);
            t_kind.push(kv);
            t_sz.push(sz_v);
            t_short.push(sh);
        }
        let prim_bts: [BuiltinType; 10] = [
            BuiltinType::BT_I8,
            BuiltinType::BT_I16,
            BuiltinType::BT_I32,
            BuiltinType::BT_I64,
            BuiltinType::BT_U8,
            BuiltinType::BT_U16,
            BuiltinType::BT_U32,
            BuiltinType::BT_U64,
            BuiltinType::BT_F32,
            BuiltinType::BT_F64,
        ];
        let prim_szs: [i64; 10] = [1, 2, 4, 8, 1, 2, 4, 8, 4, 8];
        let prim_ks: [u32; 10] = [c_int, c_int, c_int, c_int, c_uint, c_uint, c_uint, c_uint, c_flt, c_flt];
        let mut mapped = Vector::<bool>::with_capacity(gp_tys.len());
        for _i in 0..gp_tys.len() {
            mapped.push(false);
        }
        // Phase 3: probe `(size, kind)` entailment against the 10 primitive scalar types to record unique bindings.
        for i in 0..gp_tys.len() {
            if !t_short[i] || t_sz[i] == NONE {
                continue;
            }
            let gk = gp_mods[i] as u64 << 32 | gp_nodes[i] as u64;
            for q in 0..10 {
                let c_sz = self.tm.int(wide(prim_szs[q]), self.pw, false);
                let g = self.tm.and(self.tm.cmp(T_EQ, t_kind[i], prim_ks[q]), self.tm.cmp(T_EQ, t_sz[i], c_sz));
                if self.holds_within(&req_pc, g, FACT_STEPS) {
                    out.push(gk);
                    out.push(b.module as u64 << 32 | Ast::builtin(prim_bts[q]) as u64);
                    mapped.set(i, true);
                    break;
                }
            }
            if mapped[i] {
                continue;
            }
            for j in 0..gp_tys.len() {
                if i == j || mapped[j] || !t_short[j] || t_sz[j] == NONE {
                    continue;
                }
                if gp_mods[i] != gp_mods[j] || !self.gparam_bounds_subset(gp_mods[i], gp_nodes[i], gp_nodes[j]) {
                    continue;
                }
                let is_num = self.tm.or(
                    self.tm.cmp(T_EQ, t_kind[j], c_int),
                    self.tm.or(self.tm.cmp(T_EQ, t_kind[j], c_uint), self.tm.cmp(T_EQ, t_kind[j], c_flt)),
                );
                let same_k = self.tm.cmp(T_EQ, t_kind[i], t_kind[j]);
                let same_sz = self.tm.cmp(T_EQ, t_sz[i], t_sz[j]);
                let g = self.tm.and(is_num, self.tm.and(same_k, same_sz));
                if self.holds_within(&req_pc, g, FACT_STEPS) {
                    out.push(gk);
                    out.push(b.module as u64 << 32 | gp_tys[j] as u64);
                    mapped.set(i, true);
                    break;
                }
            }
        }
        return out;
    }

    pub(module) fn is_inv_method(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 {
            return false;
        }
        let sp = self.ast_of(d.module).at_const(d.node).span;
        return sp.end >= sp.start + 9 && self.text(d.module, tok::Span::new(sp.start, sp.start + 9)) == "invariant";
    }
}
