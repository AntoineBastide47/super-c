// Generic type substitution (`subst_*`), named/decl/node type resolution, prelude builders,
// pattern/range/variant/array/dyn lowering, alias expansion, and associated types.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::gen_reflect as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import module::loader as loader;
import pattern::pattern as pat;
import ir::interp as iri;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend<'a> TypeChecker<'a> {
    pub(module) fn subst_type(self: &mut Self, ty: TypeId, params: *const DefId, args: *const TypeId, n: i32) TypeId {
        if ty == TYPE_NONE || n == 0 {
            return ty;
        }
        let y0 = *self.type_at(ty);
        if y0.concrete && !y0.has_pat() {
            return ty;
        }
        let r = self.subst_rec(ty, params, args, n, true);
        if self.subst_memo.len() > 64 {
            self.subst_memo = Map::<TypeId, TypeId>::new();
        } else if self.subst_memo.len() != 0 {
            self.subst_memo.clear();
        }
        return r;
    }

    // Recursively substitute generic parameters `params[0..n]` with `args[0..n]` inside `ty`.
    // Re-interns compound types, pattern refinements, const-generic linear expressions, and
    // associated-type projections; short-circuits immediately on concrete non-pattern types.
    fn subst_rec(self: &mut Self, ty: TypeId, params: *const DefId, args: *const TypeId, n: i32, top: bool) TypeId {
        if ty == TYPE_NONE {
            return ty;
        }
        let y = *self.type_at(ty);
        if y.concrete && !y.has_pat() {
            return ty;
        }
        if y.has_pat() {
            let b0 = self.ast_mut().pat_base(ty);
            let b = self.subst_rec(b0, params, args, n, top);
            let p = *self.type_at(y.pat());
            let mut np = p;
            if (p.qualifier & PK_VARIANT) == 0 {
                if p.as_data.arr.elem != TYPE_NONE {
                    np.as_data.arr.elem = self.subst_rec(p.as_data.arr.elem, params, args, n, false);
                }
                if p.as_data.arr.len != TYPE_NONE {
                    np.as_data.arr.len = self.subst_rec(p.as_data.arr.len, params, args, n, false);
                }
                if np.as_data.arr.len != TYPE_NONE {
                    let hy = *self.type_at(np.as_data.arr.len);
                    if let Some(v) = pat_hi_incl(&np, &hy, self.tc_ptr32()) {
                        np.as_data.arr.len = self.ast_mut().const_value(cval_bits(v), hy.cbt());
                        np.qualifier = np.qualifier & ~PK_HI_EXCL;
                    }
                }
            }
            if b == b0 && np.as_data.arr.elem == p.as_data.arr.elem && np.as_data.arr.len == p.as_data.arr.len {
                return ty;
            }
            let pt = self.ast_mut().intern_type(np);
            return self.ast_mut().with_pat(b, pt);
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let f = self.ast_ref().const_lin_at(y.as_data.inst);
            let mut out = ConstLin::new(f.ty);
            out.to = f.to;
            let mut v = i128::zero();
            if self.tc_lin_subst(y.as_data.inst, params, args, n, &mut out) && (!out.is_concrete() || out.finish(
                out.k,
                self.tc_ptr32(),
                &mut v,
            )) {
                return self.tc_intern_form(&out);
            }
            return ty;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..n {
                if unsafe params[i as usize].module == y.module && unsafe params[i as usize].node == y.as_data.decl {
                    return unsafe args[i as usize];
                }
            }
            return ty;
        }
        if y.arr_sym() {
            let e = self.subst_rec(y.as_data.arr.elem, params, args, n, false);
            let mut lt = self.subst_rec(y.as_data.arr.len, params, args, n, false);
            let ly = *self.type_at(lt);
            if ly.kind == TypeKind::TYPE_CONST_EXPR && y.kind == TypeKind::TYPE_ARRAY {
                let f = *self.ast_ref().const_lin_at(ly.as_data.inst);
                let mut out = ConstLin::new(f.ty);
                out.to = f.to;
                if self.tc_lin_subst(ly.as_data.inst, params, args, n, &mut out) && out.is_concrete() {
                    let v = out.value();
                    let bt = pick(bt_holds(BuiltinType::BT_I64, v, false), BuiltinType::BT_I64, BuiltinType::BT_U64);
                    if bt_holds(bt, v, false) {
                        lt = self.ast_mut().const_value(cval_bits(v), bt);
                    }
                }
            }
            if e == y.as_data.arr.elem && lt == y.as_data.arr.len {
                return ty;
            }
            return self.ast_mut().intern_array(y.kind, e, lt);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY {
            let e = self.subst_rec(y.as_data.elem, params, args, n, false);
            if e == y.as_data.elem {
                return ty;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            return self.ast_mut().intern_type(nt);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let src = *self.ast_ref().instance(y.as_data.inst);
            let mut memo = false;
            if !top {
                for i in 0..src.n {
                    let ak = self.type_at(src.args[i as usize]).kind;
                    if ak == TypeKind::TYPE_INSTANCE || ak == TypeKind::TYPE_POINTER || ak == TypeKind::TYPE_REFERENCE || ak == TypeKind::TYPE_SLICE || ak == TypeKind::TYPE_ARRAY {
                        memo = true;
                    }
                }
            }
            if memo {
                switch self.subst_memo.get(&ty) {
                    Some(t) => {
                        return *t;
                    },
                    None => {},
                }
            }
            let mut na = Tys8 {};
            let mut changed = false;
            for i in 0..src.n {
                na[i as usize] = self.subst_rec(src.args[i as usize], params, args, n, false);
                if na[i as usize] != src.args[i as usize] {
                    changed = true;
                }
            }
            let r = if changed {
                self.ast_mut().intern_instance(src.module, src.decl, na.as_slice()[0..src.n as usize])
            } else {
                ty
            };
            if memo {
                self.subst_memo.insert(ty, r);
            }
            return r;
        }
        if y.kind == TypeKind::TYPE_ASSOC {
            let src = *self.ast_ref().instance(y.as_data.inst);
            let mut na = Tys8 {};
            let mut changed = false;
            for i in 0..src.n {
                na[i as usize] = self.subst_rec(src.args[i as usize], params, args, n, false);
                changed = changed || na[i as usize] != src.args[i as usize];
            }
            if !changed {
                return ty;
            }
            return self.tc_assoc_make(src.module, src.decl, na.as_slice()[0..src.n as usize]);
        }
        if y.fn_inst() {
            let src = *self.ast_ref().instance(y.as_data.fnp.sig);
            let mut na = Tys8 {};
            let mut changed = false;
            for i in 0..src.n {
                na[i as usize] = self.subst_rec(src.args[i as usize], params, args, n, false);
                changed = changed || na[i as usize] != src.args[i as usize];
            }
            if !changed {
                return ty;
            }
            return self.ast_mut().intern_closure_inst(
                y.module,
                y.as_data.fnp.decl,
                src.decl,
                na.as_slice()[0..src.n as usize],
            );
        }
        if y.fn_sig() || y.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&y) != TYPE_NONE {
            let mut it = *self.ast_ref().instance(y.rec());
            let mut changed = false;
            for i in 0..it.n {
                let o = it.args[i as usize];
                it.args[i as usize] = self.subst_rec(o, params, args, n, false);
                if it.args[i as usize] != o {
                    changed = true;
                }
            }
            if !changed {
                return ty;
            }
            if y.kind == TypeKind::TYPE_DYN {
                return self.ast_mut().intern_dyn_fn(it.args[0], y.qualifier);
            }
            let mut sl = Vector::<TypeId>::with_capacity(rec_len(&it) as usize);
            for i in 0..it.module as u32 + it.decl {
                sl.push(self.ast_ref().rec_slot(&it, i));
            }
            let lts = self.tc_lts_subst(&y, &it, &mut sl);
            return self.ast_mut().intern_fn_sig(&sl, it.module, it.decl, (y.qualifier & FN_MOVE) != 0, lts);
        }
        return ty;
    }

    pub(package) fn named_type_of(self: &mut Self, m: ModuleId, decl: NodeId) TypeId {
        let dk = self.mod_ast_ref(m).at_const(decl).kind;
        if dk == NodeKind::NODE_STRUCT {
            return self.ast_mut().intern_type(Ty { kind: TYPE_STRUCT, module: m, as_data: TyAs { decl: decl } });
        }
        if dk == NodeKind::NODE_ENUM {
            return self.ast_mut().intern_type(Ty { kind: TYPE_ENUM, module: m, as_data: TyAs { decl: decl } });
        }
        if dk == NodeKind::NODE_TYPE_ALIAS {
            let aliased_node = self.mod_ast_ref(m).at_const(decl).as_data.type_alias.ty;
            if aliased_node == NODE_NONE {
                return self.ast_mut().intern_type(Ty { kind: TYPE_OPAQUE, module: m, as_data: TyAs { decl: decl } });
            }
            if self.alias_depth >= TYPE_ALIAS_MAX_DEPTH {
                let sp = self.mod_ast_ref(m).at_const(decl).span;
                self.errors.emit_span(dc::TYPE_ALIAS_CYCLIC, sp, format("type alias is cyclic"));
                return TYPE_ERROR;
            }
            self.alias_depth = self.alias_depth + 1;
            let aliased = self.lower_type_in(m, aliased_node);
            self.alias_depth = self.alias_depth - 1;
            return aliased;
        }
        if dk == NodeKind::NODE_GENERIC_PARAM || dk == NodeKind::NODE_INTERFACE {
            return self.ast_mut().intern_type(Ty { kind: TYPE_GENERIC, module: m, as_data: TyAs { decl: decl } });
        }
        return TYPE_ERROR;
    }

    pub(module) const fn agg_has_default_at(self: &Self, dmod: ModuleId, dn: NodeId, from: u32) bool {
        let da = self.mod_ast_ref(dmod);
        let gens = da.ext(dn).aggregate.generics;
        if from >= gens.len {
            return false;
        }
        let gid = da.list(gens)[from as usize];
        return da.ext(gid).generic_param.default_type != NODE_NONE;
    }

    pub(module) fn apply_default_args(self: &mut Self, dmod: ModuleId, dn: NodeId, ta: &mut Tys8, tn: &mut u8) {
        let dk = self.mod_ast_ref(dmod).at_const(dn).kind;
        let gens = if dk == NodeKind::NODE_TYPE_ALIAS {
            self.mod_ast_ref(dmod).at_const(dn).as_data.type_alias.generics
        } else if dk == NodeKind::NODE_INTERFACE {
            self.mod_ast_ref(dmod).ext(dn).interface_def.generics
        } else {
            self.mod_ast_ref(dmod).ext(dn).aggregate.generics
        };
        if *tn >= gens.len as u8 {
            return;
        }
        while *tn < 8 {
            let d = self.tc_default_arg(dmod, gens, *tn, ta);
            if d == TYPE_NONE {
                break;
            }
            let k = *tn;
            ta[k as usize] = d;
            *tn = k + 1;
        }
    }

    pub(module) fn tc_default_arg(self: &mut Self, dmod: ModuleId, gens: NodeList, i: u8, ta: &Tys8) TypeId {
        if i as u32 >= gens.len {
            return TYPE_NONE;
        }
        let gid = self.mod_ast_ref(dmod).list(gens)[i as usize];
        let dft = self.mod_ast_ref(dmod).ext(gid).generic_param.default_type;
        if dft == NODE_NONE {
            return TYPE_NONE;
        }
        let d = if self.mod_ast_ref(dmod).ext_gparam(gid).is_const {
            self.tc_const_enum_arg(self.tc_const_arg(dmod, dft, self.tc_arg_bt(dmod, gid)), dmod, dft, dmod, gid)
        } else {
            self.lower_type_in(dmod, dft)
        };
        if i == 0 {
            return d;
        }
        let mut prm = Defs8 {};
        for j in 0..i {
            prm[j as usize] = DefId { module: dmod, node: self.mod_ast_ref(dmod).list(gens)[j as usize] };
        }
        return self.subst_type(d, &prm[0], &ta[0], i);
    }

    pub(module) fn prelude_str_type(self: &mut Self) TypeId {
        if self.ph_str.node != NODE_NONE {
            return self.named_type_of(self.ph_str.mid, self.ph_str.node);
        }
        return TYPE_ERROR;
    }
    pub(module) fn prelude_slice_type(self: &mut Self, elem: TypeId, mut2: bool) TypeId {
        let hit = pick(mut2, self.ph_slicemut, self.ph_slice);
        if hit.node != NODE_NONE {
            let a1 = [elem];
            return self.ast_mut().intern_instance(hit.mid, hit.node, a1[0..1]);
        }
        return TYPE_ERROR;
    }
    pub(module) fn prelude_range_type(self: &mut Self, elem: TypeId) TypeId {
        if self.ph_range.node != NODE_NONE {
            let rmid = self.ph_range.mid;
            let rnode = self.ph_range.node;
            let a1 = [elem];
            return self.ast_mut().intern_instance(rmid, rnode, a1[0..1]);
        }
        return TYPE_ERROR;
    }
    pub(module) fn prelude_tuple_type(self: &mut Self, args: []TypeId) TypeId {
        let n = args.len() as u32;
        if n < 2 || n > TUPLE_MAX {
            return TYPE_ERROR;
        }
        let hit = self.ph_tuple[n as usize];
        if hit.node != NODE_NONE {
            return self.ast_mut().intern_instance(hit.mid, hit.node, args);
        }
        return TYPE_ERROR;
    }

    pub(module) fn prelude_instance_args_hit(
        self: &Self,
        tid: TypeId,
        hit: loader::LookupHit,
        out: *mut TypeId,
        maxn: i32,
    ) i32 {
        if tid == TYPE_NONE || hit.node == NODE_NONE {
            return -1;
        }
        let ty = self.type_at(tid);
        if ty.kind != TypeKind::TYPE_INSTANCE {
            return -1;
        }
        let it = *self.ast_ref().instance(ty.as_data.inst);
        if it.module != hit.mid || it.decl != hit.node {
            return -1;
        }
        let mut i: i32 = 0;
        while i < it.n as i32 && i < maxn {
            unsafe out[i as usize] = unsafe it.args[i as usize];
            i = i + 1;
        }
        return it.n;
    }
    pub(module) fn tuple_args_of(self: &Self, tid: TypeId, out: *mut TypeId, maxn: i32) i32 {
        if tid == TYPE_NONE || self.type_at(tid).kind != TypeKind::TYPE_INSTANCE {
            return -1;
        }
        let n = self.ast_ref().instance(self.type_at(tid).as_data.inst).n as u32;
        if n < 2 || n > TUPLE_MAX {
            return -1;
        }
        return self.prelude_instance_args_hit(tid, self.ph_tuple[n as usize], out, maxn);
    }
    pub(module) const fn range_instance_elem(self: &Self, tid: TypeId) TypeId {
        let ty = self.type_at(tid);
        if ty.kind != TypeKind::TYPE_INSTANCE {
            return TYPE_NONE;
        }
        let it = *self.ast_ref().instance(ty.as_data.inst);
        if it.n == 1 && it.module == self.ph_range.mid && it.decl == self.ph_range.node {
            return it.args[0];
        }
        return TYPE_NONE;
    }
    pub(module) const fn tc_is_view_decl(self: &Self, m: ModuleId, d: NodeId) bool {
        return d != NODE_NONE && (m == self.ph_slice.mid && d == self.ph_slice.node || m == self.ph_slicemut.mid && d == self.ph_slicemut.node);
    }
    pub(module) const fn slice_kind(self: &Self, tid: TypeId, elem: *mut TypeId) i32 {
        let ty = self.type_at(tid);
        if ty.kind != TypeKind::TYPE_INSTANCE {
            return 0;
        }
        let it = *self.ast_ref().instance(ty.as_data.inst);
        if it.n != 1 {
            return 0;
        }
        let mut kind: i32 = 0;
        if it.module == self.ph_slice.mid && it.decl == self.ph_slice.node {
            kind = 1;
        } else if it.module == self.ph_slicemut.mid && it.decl == self.ph_slicemut.node {
            kind = 2;
        }
        if kind != 0 && elem != null {
            unsafe *elem = it.args[0];
        }
        return kind;
    }
    pub(module) const fn tc_box_of(self: &Self, y: &Ty, inner: &mut TypeId, global_alloc: &mut bool) bool {
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.ast_ref().instance(y.as_data.inst);
        if it.module != self.ph_box.mid || it.decl != self.ph_box.node || it.n < 1 {
            return false;
        }
        *inner = it.args[0];
        let mut ga = false;
        if it.n >= 2 {
            let ay = self.type_at(it.args[1]);
            ga = ay.kind == TypeKind::TYPE_STRUCT && ay.module == self.ph_global.mid && ay.as_data.decl == self.ph_global.node;
        }
        *global_alloc = ga;
        return true;
    }

    /// Return the `TypeId` of declaration `decl` in module `m`.
    /// Only the owning item (`decl_is_own`) writes `decl`'s node slot; foreign readers reuse a
    /// visible non-provisional (`TYPE_PROV == 0`) slot when present and otherwise lower privately
    /// into `fdecl_memo` without emitting diagnostics so each bad declaration reports once at home.
    pub(package) fn decl_type_in(self: &mut Self, m: ModuleId, decl: NodeId) TypeId {
        if decl == NODE_NONE {
            return TYPE_NONE;
        }
        let local = m == self.cur_module();
        let fkey = m as u64 << 32 | decl as u64;
        let mut own = local;
        if local {
            let cached = self.ast_ref().type_of(decl);
            if cached != TYPE_NONE {
                return cached;
            }
            own = self.decl_is_own(decl);
            if !own {
                switch self.fdecl_memo.get(&fkey) {
                    Some(t) => {
                        return (*t) as TypeId;
                    },
                    None => {},
                }
            }
        } else {
            if unlikely(unsafe TS_ON) {
                ts_add(TS_DECLIN, 1);
            }
            switch self.fdecl_memo.get(&fkey) {
                Some(t) => {
                    if *t >> 32 == 0 || self.cur_item != loader::ITEM_NONE && *t >> 32 == (self.cur_item + 1) as u64 {
                        return (*t) as TypeId;
                    }
                },
                None => {},
            }
            // Read a foreign owner's slot only once its item is visible and its id is final (not `TYPE_PROV`).
            if self.mod_ast_ref(m).gt.p != null && self.node_visible(m, decl) {
                let known = self.mod_ast_ref(m).type_of(decl);
                if known != TYPE_NONE && (known & TYPE_PROV) == 0 {
                    let dk0 = self.mod_ast_ref(m).at_const(decl).kind;
                    if dk0 == NodeKind::NODE_PARAMETER || dk0 == NodeKind::NODE_FIELD || dk0 == NodeKind::NODE_CONST {
                        if self.cur_item != loader::ITEM_NONE {
                            self.fdecl_memo.insert(fkey, (self.cur_item + 1) as u64 << 32 | known as u64);
                        }
                        return known;
                    }
                }
            }
        }
        let quiet = local && !own;
        let saved = if quiet {
            Some(replace(&mut self.errors, diag::Errors::new()))
        } else {
            Option::<diag::Errors>::None
        };
        let ne = self.errors.errors.len();
        let dk = self.mod_ast_ref(m).at_const(decl).kind;
        let mut result = TYPE_NONE;
        if dk == NodeKind::NODE_PARAMETER {
            result = self.lower_type_in(m, self.mod_ast_ref(m).at_const(decl).as_data.parameter.ty);
        } else if dk == NodeKind::NODE_FIELD {
            result = self.lower_type_in(m, self.mod_ast_ref(m).at_const(decl).as_data.field.ty);
        } else if dk == NodeKind::NODE_CONST {
            result = self.lower_type_in(m, self.mod_ast_ref(m).at_const(decl).as_data.const_def.ty);
        } else if dk == NodeKind::NODE_LET {
            result = self.lower_type_in(m, self.mod_ast_ref(m).at_const(decl).as_data.let_stmt.ty);
        } else if dk == NodeKind::NODE_FUNCTION {
            result = self.ast_mut().intern_type(Ty { kind: TYPE_FUNCTION, module: m, as_data: TyAs { decl: decl } });
        } else if dk == NodeKind::NODE_GENERIC_PARAM {
            let gp = self.mod_ast_ref(m).ext_gparam(decl);
            if gp.is_lifetime {
                result = TYPE_NONE;
            } else if gp.is_const {
                result = self.lower_type_in(m, gp.const_type);
            } else {
                result = self.named_type_of(m, decl);
            }
        } else if dk == NodeKind::NODE_STRUCT || dk == NodeKind::NODE_ENUM {
            result = self.named_type_of(m, decl);
        }
        let clean = self.errors.errors.len() == ne;
        if let Some(held) = saved {
            let _scratch = replace(&mut self.errors, held);
        }
        if own {
            self.ast_mut().set_type(decl, result);
        } else if result != TYPE_ERROR && clean {
            self.fdecl_memo.insert(fkey, result);
        }
        return result;
    }
    pub(module) fn decl_type(self: &mut Self, decl: NodeId) TypeId {
        return self.decl_type_in(self.cur_module(), decl);
    }

    pub(package) fn node_type_in(self: &mut Self, m: ModuleId, id: NodeId) TypeId {
        if id == NODE_NONE {
            return TYPE_NONE;
        }
        let k = self.mod_ast_ref(m).at_const(id).kind;
        if k == NodeKind::NODE_PARAMETER || k == NodeKind::NODE_FIELD || k == NodeKind::NODE_CONST {
            return self.decl_type_in(m, id);
        }
        if m == self.cur_module() {
            return self.lower_type_in(m, id);
        }
        let lk = m as u64 << 32 | id as u64;
        switch self.lower_memo.get(&lk) {
            Some(t) => {
                return *t;
            },
            None => {},
        }
        let ne = self.errors.errors.len();
        let r = self.lower_type_in(m, id);
        if r != TYPE_ERROR && self.errors.errors.len() == ne {
            self.lower_memo.insert(lk, r);
        }
        return r;
    }

    pub(module) fn type_of_type_node(self: &mut Self, id: NodeId) TypeId {
        if id == NODE_NONE {
            return TYPE_NONE;
        }
        if self.ast_ref().at_const(id).kind != NodeKind::NODE_IDENTIFIER {
            return self.resolve_type_at(id, true);
        }
        let d = self.ast_ref().resolution_def(id);
        if d.node != NODE_NONE {
            let dn = self.mod_ast_ref(d.module).at_const(d.node);
            if dn.kind == NodeKind::NODE_TYPE_ALIAS && dn.as_data.type_alias.generics.len > 0 {
                return self.tc_bare_alias(id, d);
            }
            if dn.kind == NodeKind::NODE_ENUM && self.mod_ast_ref(d.module).ext(d.node).aggregate.generics.len > 0 && self.agg_has_default_at(
                d.module,
                d.node,
                0,
            ) {
                let mut ta = Tys8 {};
                let mut tn: u8 = 0;
                self.apply_default_args(d.module, d.node, &mut ta, &mut tn);
                let it = self.ast_mut().intern_instance(d.module, d.node, ta.as_slice()[0..tn as usize]);
                self.ast_mut().set_type(id, it);
                return it;
            }
            return self.named_type_of(d.module, d.node);
        }
        let b = bt_of_name(self.source, self.name_span(id));
        if b >= 0 {
            return Ast::builtin(b as BuiltinType);
        }
        return TYPE_ERROR;
    }

    pub(module) fn tc_local_const_env(self: &mut Self, id: NodeId, d: DefId, ty: TypeId) {
        let f = self.icx.current_fn;
        if d.node == NODE_NONE || d.module != self.cur_module() || f == NODE_NONE || ty == TYPE_NONE {
            return;
        }
        let cn = self.ast_ref().at_const(d.node);
        if cn.kind != NodeKind::NODE_CONST || !cn.as_const_def().is_local {
            return;
        }
        let fg = self.ast_ref().ext(f).function.generics;
        let ext = self.enclosing(d.module, f, NodeKind::NODE_EXTEND);
        let xg = if ext != NODE_NONE {
            self.ast_ref().ext(ext).extend_def.generics
        } else {
            NodeList { start: 0, len: 0 }
        };
        let n = xg.len + fg.len;
        if !self.tc_local_const_per_inst(d.node, ty) {
            return;
        }
        let mut ga = Tys8 {};
        for i in 0..n {
            let gid = if i < xg.len {
                self.ast_ref().list(xg)[i as usize]
            } else {
                self.ast_ref().list(fg)[(i - xg.len) as usize]
            };
            ga[i as usize] = self.ast_mut().intern_type(
                Ty { kind: TYPE_GENERIC, module: d.module, as_data: TyAs { decl: gid } },
            );
        }
        self.ast_mut().set_type_args(id, ga.as_slice()[0..n as usize]);
    }

    pub(module) fn tc_init_fn_value(self: &mut Self, id: NodeId, d: DefId) {
        if self.ct_item == NODE_NONE || self.tc_is_callee(id) {
            return;
        }
        let (cs, ce) = self.mod_ast_ref(d.module).contracts_of(d.node);
        for c in cs..ce {
            if self.mod_ast_ref(d.module).contracts.at(c as usize).kind == CT_REQUIRES {
                let sp = self.ast_ref().at_const(id).span;
                self.errors.emit_span(
                    dc::CANNOT_PROVE_CONTRACT,
                    sp,
                    format("a function with a 'requires' clause cannot be used as a value"),
                );
                return;
            }
        }
    }

    pub(module) fn tc_const_init_read(self: &mut Self, id: NodeId, d: DefId) {
        if d.node == NODE_NONE || d.module != self.cur_module() {
            return;
        }
        let dn = self.ast_ref().at_const(d.node);
        let dk = dn.kind;
        let var = dk == NodeKind::NODE_PARAMETER || dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PATTERN_NAME || dk == NodeKind::NODE_IDENTIFIER || dk == NodeKind::NODE_FOR;
        let lo = (self.const_init >> 32) as u32;
        let hi = self.const_init as u32;
        if !var || dn.span.start >= lo && dn.span.end <= hi {
            return;
        }
        let sp = self.ast_ref().at_const(id).span;
        self.errors.emit_span(
            dc::CONSTANT_CANNOT_READ_VARIABLE_VALUE_EXISTS,
            sp,
            format(
                "a constant cannot read the variable '{}': its value exists only at run time",
                diag::span_str(self.source, sp.start, sp.end),
            ),
        );
        self.errors.note(format("use 'let' for a value computed at run time"));
    }

    pub(module) fn tc_local_const_per_inst(self: &mut Self, decl: NodeId, ty: TypeId) bool {
        let f = self.icx.current_fn;
        let fg = self.ast_ref().ext(f).function.generics;
        let ext = self.enclosing(self.cur_module(), f, NodeKind::NODE_EXTEND);
        let mut n = fg.len;
        if ext != NODE_NONE {
            n += self.ast_ref().ext(ext).extend_def.generics.len;
        }
        return n != 0 && n <= 8 && !(self.type_at(ty).concrete && !self.tc_mentions_generic(
            self.cur_module(),
            self.ast_ref().at_const(decl).as_data.const_def.value,
            0,
        ));
    }

    fn tc_pattern_type(self: &mut Self, id: NodeId) TypeId {
        let pt = self.ast_ref().at_const(id).as_data.pattern_type;
        let base = self.resolve_type(pt.base);
        if base == TYPE_ERROR || base == TYPE_NONE || pt.pattern == NODE_NONE {
            return TYPE_ERROR;
        }
        let by = *self.type_at(base);
        let sp = self.ast_ref().at_const(id).span;
        let pn = *self.ast_ref().at_const(pt.pattern);
        if by.has_pat() {
            self.errors.emit_span(
                dc::PATTERN_TYPE_BASE,
                sp,
                format("the base of a pattern type is not a pattern type: '{}'", self.type_str(base).as_str()),
            );
            return TYPE_ERROR;
        }
        if by.kind == TypeKind::TYPE_BUILTIN && bt_int_width(by.builtin(), false) != 0 {
            if pn.kind != NodeKind::NODE_PATTERN_RANGE {
                self.errors.emit_span(
                    dc::PATTERN_TYPE_PATTERN,
                    pn.span,
                    format(
                        "a pattern type of '{}' takes a range: 'a..b', 'a..=b', 'a..' or '..=b'",
                        self.type_str(base).as_str(),
                    ),
                );
                return TYPE_ERROR;
            }
            return self.tc_range_type(base, pn.as_pattern_range(), pn.span);
        }
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        if by.kind == TypeKind::TYPE_ENUM {
            dm = by.module;
            dn = by.as_data.decl;
        } else if by.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(by.as_data.inst);
            if self.mod_ast_ref(it.module).at_const(it.decl).kind == NodeKind::NODE_ENUM {
                dm = it.module;
                dn = it.decl;
            }
        }
        if dn == NODE_NONE {
            self.errors.emit_span(
                dc::PATTERN_TYPE_BASE,
                sp,
                format(
                    "the base of a pattern type is a built-in integer or an enum, not '{}'",
                    self.type_str(base).as_str(),
                ),
            );
            return TYPE_ERROR;
        }
        if self.tc_holds_ref(base, 0) {
            self.errors.emit_span(
                dc::PATTERN_TYPE_BASE,
                sp,
                format("the base of a pattern type holds no reference: '{}'", self.type_str(base).as_str()),
            );
            return TYPE_ERROR;
        }
        return self.tc_variant_type(base, dm, dn, pt.pattern);
    }

    fn tc_range_type(self: &mut Self, base: TypeId, pr: PatternRangeData, sp: tok::Span) TypeId {
        let bt = self.bt_of(base);
        let lo = self.tc_pat_bound(pr.start, base);
        let mut hi = self.tc_pat_bound(pr.end, base);
        if lo == TYPE_ERROR || hi == TYPE_ERROR {
            return TYPE_ERROR;
        }
        let mut q = PK_RANGE;
        let ptr32 = target_for(self.pkg().arch).ptr == 4;
        if hi != TYPE_NONE && !pr.inclusive {
            let hy = *self.type_at(hi);
            if hy.kind != TypeKind::TYPE_CONST {
                q = PK_HI_EXCL;
            } else if !bt_holds(bt, hy.cval() - i128::one(), ptr32) {
                self.errors.emit_span(dc::PATTERN_TYPE_PATTERN, sp, format("this pattern type has no value"));
                return TYPE_ERROR;
            } else {
                hi = self.ast_mut().const_value(cval_bits(hy.cval() - i128::one()), bt);
            }
        }
        let p = self.ast_mut().intern_type(
            Ty { kind: TYPE_PATTERN, qualifier: q, as_data: TyAs { arr: TyArr { elem: lo, len: hi } } },
        );
        let mut l = i128::zero();
        let mut h = i128::zero();
        let mut has_l = false;
        let mut has_h = false;
        if pat_range(self.ast_ref(), p, &mut l, &mut h, &mut has_l, &mut has_h) {
            if has_l && has_h && h < l {
                self.errors.emit_span(dc::PATTERN_TYPE_PATTERN, sp, format("this pattern type has no value"));
                return TYPE_ERROR;
            }
            let mut v = i128::zero();
            if !pat_free(self.ast_ref(), p, bt, ptr32, &mut v) && !pat_free(self.ast_ref(), p, bt, !ptr32, &mut v) {
                self.errors.emit_span(
                    dc::PATTERN_TYPE_PATTERN,
                    sp,
                    format("this pattern matches every value of '{}': write '{}'", bt_name(bt), bt_name(bt)),
                );
                return TYPE_ERROR;
            }
        }
        return self.ast_mut().with_pat(base, p);
    }

    fn tc_pat_bound(self: &mut Self, b: NodeId, base: TypeId) TypeId {
        if b == NODE_NONE {
            return TYPE_NONE;
        }
        let v = self.ast_ref().at_const(b).as_data.single.value;
        let ct0 = self.ct_n;
        let _ = self.check_expr_w(v, base);
        if self.ct_n != ct0 || !self.compatible(base, v) {
            if self.ct_n == ct0 {
                self.err_mismatch(v, base);
            }
            return TYPE_ERROR;
        }
        let m = self.cur_module();
        if self.tc_mentions_generic(m, v, 0) {
            let st = self.tc_sym_len(m, v);
            if st != TYPE_NONE && !self.lin_err && self.type_at(st).kind == TypeKind::TYPE_GENERIC {
                return st;
            }
            self.errors.emit_span(
                dc::PATTERN_TYPE_PATTERN,
                self.ast_ref().at_const(v).span,
                format("a bound of a pattern type is a constant or a const parameter"),
            );
            return TYPE_ERROR;
        }
        if self.cir() == null {
            return TYPE_ERROR;
        }
        self.ev_err = false;
        let lv = self.ev(m, v);
        if lv.kind != iri::IV_INT || self.ev_err {
            self.errors.emit_span(
                dc::PATTERN_TYPE_PATTERN,
                self.ast_ref().at_const(v).span,
                format("a bound of a pattern type is a constant or a const parameter"),
            );
            return TYPE_ERROR;
        }
        let base_bt = self.bt_of(base);
        return self.ast_mut().const_value(lv.i, base_bt);
    }

    fn tc_variant_type(self: &mut Self, base: TypeId, dm: ModuleId, dn: NodeId, pid: NodeId) TypeId {
        let pn = *self.ast_ref().at_const(pid);
        let mut name = NODE_NONE;
        let mut shape: u8 = 0;
        if pn.kind == NodeKind::NODE_PATTERN_TUPLE {
            name = pn.as_data.pattern.name;
            shape = 1;
        } else if pn.kind == NodeKind::NODE_PATTERN_STRUCT {
            name = pn.as_data.pattern.name;
            shape = 2;
        } else if pn.kind == NodeKind::NODE_PATTERN_NAME {
            name = pn.as_data.pattern.name;
        } else if pn.kind == NodeKind::NODE_PATTERN_LITERAL {
            let v = pn.as_data.single.value;
            if self.ast_ref().at_const(v).kind == NodeKind::NODE_MEMBER {
                name = self.ast_ref().at_const(v).as_data.member.member;
            }
        }
        let ms = self.mod_ast_ref(dm).ext(dn).aggregate.members;
        let mut k: u32 = 0;
        let mut found = false;
        if name != NODE_NONE {
            let ns = self.name_span(name);
            while k < ms.len {
                let vn = self.mod_ast_ref(dm).at_const(self.mod_ast_ref(dm).list(ms)[k as usize]).as_data.variant.name;
                let vs = self.mod_ast_ref(dm).at_const(vn).as_data.name.text;
                if self.source.slice(ns.start as usize, ns.end as usize) == self.mod_src(dm).slice(
                    vs.start as usize,
                    vs.end as usize,
                ) {
                    found = true;
                    break;
                }
                k += 1;
            }
        }
        if !found {
            self.errors.emit_span(
                dc::PATTERN_TYPE_PATTERN,
                pn.span,
                format("a pattern type of '{}' takes one of its variants", self.type_str(base).as_str()),
            );
            return TYPE_ERROR;
        }
        let vd = self.mod_ast_ref(dm).at_const(self.mod_ast_ref(dm).list(ms)[k as usize]).as_variant();
        let want: u8 = if vd.payload.len == 0 {
            0
        } else if vd.struct_payload {
            2
        } else {
            1
        };
        let mut fits = want == shape;
        if fits && shape == 1 {
            let ch = pn.as_data.pattern.children;
            let mut rest = false;
            for i in 0..ch.len {
                let c = self.ast_ref().list(ch)[i as usize];
                let cs = self.ast_ref().at_const(c).span;
                rest = rest || cs.end - cs.start == 2;
            }
            fits = rest || ch.len == vd.payload.len;
        }
        if !fits {
            self.errors.emit_span(
                dc::PATTERN_TYPE_PATTERN,
                pn.span,
                format(
                    "this pattern does not match the shape of variant '{}'",
                    diag::span_str(
                        self.mod_src(dm),
                        self.mod_ast_ref(dm).at_const(vd.name).as_data.name.text.start,
                        self.mod_ast_ref(dm).at_const(vd.name).as_data.name.text.end,
                    ),
                ),
            );
            return TYPE_ERROR;
        }
        let kv = self.ast_mut().const_value(k, BuiltinType::BT_I32);
        let p = self.ast_mut().intern_type(
            Ty { kind: TYPE_PATTERN, qualifier: PK_VARIANT, as_data: TyAs { arr: TyArr { elem: kv, len: TYPE_NONE } } },
        );
        return self.ast_mut().with_pat(base, p);
    }

    fn tc_holds_ref(self: &Self, t: TypeId, depth: u32) bool {
        return self.tc_ty_walk(t, depth, 3);
    }

    fn tc_array_type(self: &mut Self, m: ModuleId, len_node: NodeId, elem: TypeId) TypeId {
        self.eng_hold(true);
        let r9 = self.tc_array_type_i(m, len_node, elem);
        self.eng_hold(false);
        return r9;
    }

    fn tc_array_type_i(self: &mut Self, m: ModuleId, len_node: NodeId, elem: TypeId) TypeId {
        if self.cir() == null {
            return TYPE_ERROR;
        }
        self.ev_err = false;
        let lv = self.ev(m, len_node);
        if lv.kind == iri::IV_INT && lv.i >= 0 && lv.i <= 0xFFFFFFFFi64 {
            let at = self.ast_mut().intern_type(
                Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: lv.i as u32 } } },
            );
            if m == self.cur_module() && self.st_nocache == 0 {
                let _ = self.tc_size_limit(at, self.mod_ast_ref(m).at_const(len_node).span);
            }
            return at;
        }
        if lv.kind == iri::IV_NONE {
            let lt = self.tc_sym_len(m, len_node);
            if self.lin_err {
                return TYPE_ERROR;
            }
            if lt != TYPE_NONE {
                return self.ast_mut().intern_array(TypeKind::TYPE_ARRAY, elem, lt);
            }
        }
        if m != self.cur_module() || self.st_nocache != 0 {
            return TYPE_ERROR;
        }
        let key = m as u64 << 32 | len_node as u64;
        if self.ev_err || self.reported.contains(&key) {
            return TYPE_ERROR;
        }
        let sp = self.mod_ast_ref(m).at_const(len_node).span;
        if self.cir_mut().trap_get().len() != 0 {
            self.reported.insert(key);
            self.errors.emit_span(
                dc::ARRAY_LENGTH_CANNOT_EVALUATED,
                sp,
                format("array length cannot be evaluated: {}", self.cir_mut().trap_detail()),
            );
        } else if lv.kind == iri::IV_INT && lv.i > 0xFFFFFFFFi64 {
            self.reported.insert(key);
            self.errors.emit_span(
                dc::ARRAY_LENGTH_EXCEEDS_MAXIMUM_4294967295,
                sp,
                format("array length {} exceeds the maximum of 4294967295", lv.i),
            );
        } else if lv.kind != iri::IV_NONE {
            self.reported.insert(key);
            self.errors.emit_span(
                dc::ARRAY_LENGTH_MUST_NON_NEGATIVE_CONSTANT,
                sp,
                format("array length must be a non-negative constant expression"),
            );
        } else if self.tc_len_names_param(m, len_node, 0) {
            self.reported.insert(key);
            self.errors.emit_span(
                dc::ARRAY_LENGTH_MUST_LINEAR_EXPRESSION_OVER,
                sp,
                format("array length must be a linear expression over const generic parameters"),
            );
        } else if !self.tc_mentions_generic(m, len_node, 0) {
            self.reported.insert(key);
            self.errors.emit_span(
                dc::ARRAY_LENGTH_MUST_CONSTANT_EXPRESSION,
                sp,
                format("array length must be a constant expression"),
            );
        }
        return TYPE_ERROR;
    }

    pub(module) fn tc_sym_len(self: &mut Self, m: ModuleId, len_node: NodeId) TypeId {
        let mut lf = ConstLin::new(BuiltinType::BT_COUNT);
        self.lin_err = false;
        if !self.tc_mentions_generic(m, len_node, 0) || !self.tc_lin_top(m, len_node, BuiltinType::BT_COUNT, &mut lf) || lf.is_concrete() {
            return TYPE_NONE;
        }
        let p0 = lf.p[0];
        if lf.k.is_zero() && lf.n == 1 && lf.c[0] == i128::one() && lf.div_of() == i128::one() && self.mod_ast_ref(
            p0.module,
        ).at_const(p0.node).kind == NodeKind::NODE_GENERIC_PARAM {
            return self.ast_mut().intern_type(
                Ty { kind: TYPE_GENERIC, module: p0.module, as_data: TyAs { decl: p0.node } },
            );
        }
        return self.ast_mut().intern_const_lin(&lf);
    }

    fn tc_len_names_param(self: &Self, m: ModuleId, id: NodeId, depth: u32) bool {
        if id == NODE_NONE || depth > 32 {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = a.at_const(id);
        if n.kind == NodeKind::NODE_IDENTIFIER || n.kind == NodeKind::NODE_MEMBER && n.as_member().path {
            let d = a.resolution_def(id);
            return d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM;
        }
        if n.kind == NodeKind::NODE_UNARY {
            return self.tc_len_names_param(m, n.as_data.unary.operand, depth + 1);
        }
        if n.kind == NodeKind::NODE_CAST {
            return self.tc_len_names_param(m, n.as_data.cast.expression, depth + 1);
        }
        if n.kind == NodeKind::NODE_BINARY {
            return self.tc_len_names_param(m, n.as_data.binary.left, depth + 1) || self.tc_len_names_param(
                m,
                n.as_data.binary.right,
                depth + 1,
            );
        }
        return false;
    }

    fn tc_mentions_generic(self: &Self, m: ModuleId, id: NodeId, depth: u32) bool {
        if id == NODE_NONE || depth > 32 {
            return true;
        }
        let a = self.mod_ast_ref(m);
        let n = a.at_const(id);
        switch n.kind {
            NODE_SIZEOF | NODE_ALIGNOF => {
                return true;
            },
            NODE_IDENTIFIER => {
                let d = a.resolution_def(id);
                return d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM;
            },
            NODE_MEMBER => {
                if !n.as_member().path {
                    return self.tc_mentions_generic(m, n.as_data.member.object, depth + 1);
                }
                let d = a.resolution_def(id);
                return d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM;
            },
            NODE_UNARY => {
                return self.tc_mentions_generic(m, n.as_data.unary.operand, depth + 1);
            },
            NODE_BINARY => {
                return self.tc_mentions_generic(m, n.as_data.binary.left, depth + 1) || self.tc_mentions_generic(
                    m,
                    n.as_data.binary.right,
                    depth + 1,
                );
            },
            NODE_CAST => {
                return self.tc_mentions_generic(m, n.as_data.cast.expression, depth + 1);
            },
            NODE_CALL => {
                if self.tc_mentions_generic(m, n.as_data.call.callee, depth + 1) {
                    return true;
                }
                let args = n.as_data.call.args;
                for i in 0..args.len {
                    if self.tc_mentions_generic(m, a.list(args)[i as usize], depth + 1) {
                        return true;
                    }
                }
                return false;
            },
            NODE_GENERIC_SPECIALIZATION => {
                let tys = n.as_data.specialization.types;
                for i in 0..tys.len {
                    let t = a.type_of(a.list(tys)[i as usize]);
                    if t == TYPE_NONE || !a.type_concrete(t) {
                        return true;
                    }
                }
                return self.tc_mentions_generic(m, n.as_data.specialization.expression, depth + 1);
            },
            NODE_LITERAL => {
                return false;
            },
            _ => {},
        }
        return false;
    }

    pub(package) fn lower_type_in(self: &mut Self, m: ModuleId, id: NodeId) TypeId {
        if self.has_gen_syntax && self.gen_binders.len() != 0 {
            return self.lower_foreign_type(m, id);
        }
        if m == self.cur_module() {
            return self.resolve_type(id);
        }
        if id == NODE_NONE {
            return TYPE_NONE;
        }
        let mut t0: u64 = 0;
        if unsafe TS_ON {
            ts_add(TS_LOWER, 1);
            if self.icx.current_fn == NODE_NONE {
                ts_add(TS_LOWER_SIG, 1);
            }
            if unsafe TS_DEPTH == 0 {
                t0 = ts_now();
            }
            unsafe TS_DEPTH += 1;
        }
        let r = self.lower_type_in_f(m, id);
        if unsafe TS_ON {
            unsafe TS_DEPTH -= 1;
            if t0 != 0 {
                ts_add(TS_LOWER_NS, ts_now() - t0);
            }
        }
        return r;
    }

    fn lower_type_in_f(self: &mut Self, m: ModuleId, id: NodeId) TypeId {
        let hn = self.mod_ast_ref(m).at_const(id);
        if hn.kind != NodeKind::NODE_TYPE_PATH || self.mod_ast_ref(m).at_const(id).as_data.type_path.args.len == 0 {
            return self.lower_foreign_type(m, id);
        }
        let lk = m as u64 << 32 | id as u64;
        switch self.lower_memo.get(&lk) {
            Some(t) => {
                if self.st_nocache == 0 {
                    if unsafe TS_ON {
                        ts_add(TS_LOWER_HIT, 1);
                    }
                    return *t;
                }
            },
            None => {},
        }
        let ne = self.errors.errors.len();
        let r = self.lower_foreign_type(m, id);
        if r != TYPE_ERROR && self.errors.errors.len() == ne {
            self.lower_memo.insert(lk, r);
        }
        return r;
    }
    fn tc_path_instance(self: &mut Self, m: ModuleId, id: NodeId, d: DefId) TypeId {
        if !self.tc_targ_count_ok(m, self.mod_ast_ref(m).at_const(id).as_data.type_path.args, d, id) {
            return TYPE_ERROR;
        }
        let mut ta = Tys8 {};
        let tn = self.tc_path_args(m, id, d, &mut ta);
        let t = self.ast_mut().intern_instance(d.module, d.node, ta.as_slice()[0..tn as usize]);
        if m == self.cur_module() {
            self.tc_vec_valid(id, t);
        }
        return t;
    }

    fn tc_alias_instance(self: &mut Self, m: ModuleId, id: NodeId, d: DefId) TypeId {
        if !self.tc_targ_count_ok(m, self.mod_ast_ref(m).at_const(id).as_data.type_path.args, d, id) {
            return TYPE_ERROR;
        }
        let mut ta = Tys8 {};
        let tn = self.tc_path_args(m, id, d, &mut ta);
        return self.tc_alias_expand(m, id, d, &ta[0], tn);
    }
    pub(module) fn tc_bare_alias(self: &mut Self, id: NodeId, d: DefId) TypeId {
        if !self.tc_targ_count_ok(self.cur_module(), NodeList { start: 0, len: 0 }, d, id) {
            return TYPE_ERROR;
        }
        let mut ta = Tys8 {};
        let mut tn: u8 = 0;
        self.apply_default_args(d.module, d.node, &mut ta, &mut tn);
        return self.tc_alias_expand(self.cur_module(), id, d, &ta[0], tn);
    }
    pub(module) fn tc_alias_expand(self: &mut Self, m: ModuleId, id: NodeId, d: DefId, ta: *const TypeId, tn: u8) TypeId {
        let body = self.named_type_of(d.module, d.node);
        let mut prm = Defs8 {};
        let mut consts = false;
        for j in 0..tn {
            prm[j as usize] = DefId { module: d.module, node: self.tc_gen_slot(d, j) };
            consts = consts || self.mod_ast_ref(d.module).ext_gparam(prm[j as usize].node).is_const;
        }
        if consts && (self.st_capture != 0 || m == self.cur_module()) {
            self.tc_alias_use_steps(m, id, d, &prm[0], ta, tn);
        }
        return self.subst_type(body, &prm[0], ta, tn);
    }

    pub(module) fn tc_decl_name_of(self: &Self, d: DefId) String {
        let da = self.mod_ast_ref(d.module);
        let ns = da.at_const(da.item_name(d.node)).as_data.name.text;
        return String::from_str(self.mod_src(d.module).slice(ns.start as usize, ns.end as usize));
    }
    pub(module) fn tc_targ_count_ok(self: &mut Self, m: ModuleId, args: NodeList, d: DefId, at: NodeId) bool {
        let mut n: u32 = 0;
        let mut extra = NODE_NONE;
        let mut total: u32 = 0;
        let mut need: u32 = 0;
        while self.tc_gen_slot(d, total) != NODE_NONE {
            if need == total && self.mod_ast_ref(d.module).ext(self.tc_gen_slot(d, total)).generic_param.default_type == NODE_NONE {
                need += 1;
            }
            total += 1;
        }
        for i in 0..args.len {
            let aid = self.mod_ast_ref(m).list(args)[i as usize];
            if self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            if n == total && extra == NODE_NONE {
                extra = aid;
            }
            n += 1;
        }
        if n <= total && n >= need {
            return true;
        }
        if m != self.cur_module() {
            return false;
        }
        let nm = self.tc_decl_name_of(d);
        let bound = if need == total {
            ""
        } else if n > total {
            "at most "
        } else {
            "at least "
        };
        let want = pick(n > total, total, need);
        self.errors.emit_span(
            dc::TAKES_GENERIC_ARGUMENT_BUT_SUPPLIED,
            self.mod_ast_ref(m).at_const(pick(extra != NODE_NONE, extra, at)).span,
            format(
                "'{}' takes {}{} generic argument{} but {} {} supplied",
                nm.as_str(),
                bound,
                want,
                plural(want),
                n,
                pick(n == 1, "was", "were"),
            ),
        );
        return false;
    }

    pub(module) fn tc_path_args(self: &mut Self, m: ModuleId, id: NodeId, d: DefId, ta: &mut Tys8) u8 {
        let args = self.mod_ast_ref(m).at_const(id).as_data.type_path.args;
        if args.len > 8 {
            let sp = self.mod_ast_ref(m).at_const(id).span;
            self.errors.emit_span(
                dc::TOO_MANY_GENERIC_ARGUMENTS_MAXIMUM_8,
                sp,
                format("too many generic arguments ({}; the maximum is 8)", args.len),
            );
        }
        let mut tn: u8 = 0;
        let mut i: u32 = 0;
        while i < args.len && tn < 8 {
            let aid = self.mod_ast_ref(m).list(args)[i as usize];
            i = i + 1;
            if self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            let gid = self.tc_gen_param(d, tn);
            let want = self.tc_gen_bt(d, tn);
            let is_c = self.tc_arg_is_const(m, aid);
            let t = if is_c {
                self.tc_const_arg(m, aid, want)
            } else {
                self.tc_const_pos(self.tc_arg_type(m, aid, d, tn), want, m, aid)
            };
            ta[tn as usize] = self.tc_const_enum_arg(self.tc_arg_kind(t, m, aid, d, tn, is_c), m, aid, d.module, gid);
            if m == self.cur_module() {
                self.tc_no_reg(aid, ta[tn as usize]);
                self.tc_check_aosoa_width(d, tn, ta[tn as usize], m, aid);
            }
            tn = tn + 1;
        }
        self.apply_default_args(d.module, d.node, ta, &mut tn);
        return tn;
    }

    pub(module) fn lower_foreign_type(self: &mut Self, m: ModuleId, id: NodeId) TypeId {
        let nk = self.mod_ast_ref(m).at_const(id).kind;
        if nk == NodeKind::NODE_FIELD_TYPE {
            let b = self.mod_ast_ref(m).at_const(id).as_data.single.value;
            let bt = self.tc_gen_binder_ty(m, b);
            return pick(bt != TYPE_NONE, bt, TYPE_ERROR);
        }
        if nk == NodeKind::NODE_BOOL_TYPE {
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if nk == NodeKind::NODE_TYPE_PATH {
            let d = self.mod_ast_ref(m).resolution_def(id);
            let args = self.mod_ast_ref(m).at_const(id).as_data.type_path.args;
            let tp = self.mod_ast_ref(m).at_const(id).as_data.type_path;
            let assoc = self.tc_assoc_path(m, id, d);
            if assoc != TYPE_NONE {
                return assoc;
            }
            if tp.parts.len > tp.head + 1 {
                let mut hd = DefId { module: 0, node: NODE_NONE };
                let v = self.tc_value_member(
                    m,
                    d,
                    self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[tp.head as usize]).as_data.name.text,
                    self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[(tp.head + 1) as usize]).as_data.name.text,
                    TYPE_NONE,
                    &mut hd,
                );
                if tp.parts.len != tp.head + 2 || v.node == NODE_NONE || self.mod_ast_ref(v.module).at_const(v.node).kind != NodeKind::NODE_VARIANT {
                    return TYPE_ERROR;
                }
            }
            if d.node != NODE_NONE {
                let bb = self.pkg().builtin_of_decl(d.module, d.node);
                if bb >= 0 {
                    return Ast::builtin(bb as BuiltinType);
                }
                let dnk = self.mod_ast_ref(d.module).at_const(d.node).kind;
                if args.len == 1 {
                    let a0 = self.mod_ast_ref(m).list(args)[0];
                    let an = self.mod_ast_ref(m).at_const(a0);
                    if an.kind == NodeKind::NODE_DYN_TYPE && an.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_NONE {
                        if d.module == self.ph_box.mid && d.node == self.ph_box.node {
                            return self.lower_type_in(m, a0);
                        }
                    }
                }
                if dnk == NodeKind::NODE_TYPE_ALIAS && self.mod_ast_ref(d.module).at_const(d.node).as_data.type_alias.generics.len > 0 {
                    return self.tc_alias_instance(m, id, d);
                }
                if (dnk == NodeKind::NODE_STRUCT || dnk == NodeKind::NODE_ENUM) && args.len == 0 && self.mod_ast_ref(
                    d.module,
                ).ext(d.node).aggregate.generics.len > 0 {
                    let is_self = tp.parts.len == 1 && span_is(
                        self.mod_src(m),
                        self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[0]).as_data.name.text,
                        "Self",
                    );
                    let ext = if d.module == m || is_self {
                        self.self_extend_in(m, id, d, NODE_NONE)
                    } else {
                        NODE_NONE
                    };
                    if ext != NODE_NONE && self.mod_ast_ref(m).ext(ext).extend_def.target_type != id {
                        return self.lower_type_in(m, self.mod_ast_ref(m).ext(ext).extend_def.target_type);
                    }
                }
                if (dnk == NodeKind::NODE_STRUCT || dnk == NodeKind::NODE_ENUM) && self.mod_ast_ref(d.module).ext(
                    d.node,
                ).aggregate.generics.len > 0 && (args.len > 0 || self.agg_has_default_at(d.module, d.node, args.len)) {
                    return self.tc_path_instance(m, id, d);
                }
                return self.named_type_of(d.module, d.node);
            }
            let parts = self.mod_ast_ref(m).at_const(id).as_data.type_path.parts;
            let mut b: i32 = -1;
            if parts.len != 0 {
                let p0 = self.mod_ast_ref(m).list(parts)[0];
                b = bt_of_name(self.mod_src(m), self.mod_ast_ref(m).at_const(p0).as_data.name.text);
            }
            if b >= 0 {
                return Ast::builtin(b as BuiltinType);
            }
            return TYPE_ERROR;
        }
        if nk == NodeKind::NODE_SLICE_TYPE {
            let it = self.mod_ast_ref(m).at_const(id).as_indirect_type();
            return self.prelude_slice_type(self.lower_type_in(m, it.ty), it.qualifier == TypeQualifier::TYPE_QUAL_MUT);
        }
        if nk == NodeKind::NODE_TUPLE_TYPE {
            let elems = self.mod_ast_ref(m).at_const(id).as_data.array_literal.elements;
            if elems.len > TUPLE_MAX {
                return TYPE_ERROR;
            }
            let mut targs = Tys8 {};
            for i in 0..elems.len {
                targs[i as usize] = self.lower_type_in(m, self.mod_ast_ref(m).list(elems)[i as usize]);
            }
            return self.prelude_tuple_type(targs.as_slice()[0..elems.len as usize]);
        }
        if nk == NodeKind::NODE_POINTER_TYPE || nk == NodeKind::NODE_REFERENCE_TYPE {
            let it = self.mod_ast_ref(m).at_const(id).as_indirect_type();
            let mut k = TypeKind::TYPE_REFERENCE;
            let mut q = it.qualifier;
            if nk == NodeKind::NODE_POINTER_TYPE {
                k = TYPE_POINTER;
                q = ptr_qual(q);
            }
            let elem_ty = self.lower_type_in(m, it.ty);
            return self.ast_mut().intern_type(Ty { kind: k, qualifier: q as u8, as_data: TyAs { elem: elem_ty } });
        }
        if nk == NodeKind::NODE_ARRAY_TYPE {
            let at = self.mod_ast_ref(m).at_const(id).as_data.array_type;
            return self.tc_array_type(m, at.length, self.lower_type_in(m, at.element));
        }
        if nk == NodeKind::NODE_FUNCTION_TYPE {
            return self.tc_fn_type(m, id);
        }
        if nk == NodeKind::NODE_DYN_TYPE {
            let it = self.mod_ast_ref(m).at_const(id).as_indirect_type();
            let inner = it.ty;
            if self.mod_ast_ref(m).at_const(inner).kind == NodeKind::NODE_FUNCTION_TYPE {
                return self.tc_intern_dynfn(m, inner, it.qualifier);
            }
            let mut d = DefId { module: 0, node: NODE_NONE };
            if self.mod_ast_ref(m).at_const(inner).kind == NodeKind::NODE_TYPE_PATH {
                d = self.mod_ast_ref(m).resolution_def(inner);
            }
            if d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_INTERFACE {
                return TYPE_ERROR;
            }
            let mut na = Tys8 {};
            let nn = self.tc_path_args(m, inner, d, &mut na);
            return self.ast_mut().intern_dyn(d.module, d.node, na.as_slice()[0..nn as usize], it.qualifier as u8);
        }
        return TYPE_ERROR;
    }

    pub(module) fn resolve_type(self: &mut Self, id: NodeId) TypeId {
        return self.resolve_type_at(id, false);
    }

    // Lower a syntactic type AST node `id` into an interned `TypeId` (caching in `Ast.types` unless
    // `st_nocache != 0`). Handles wildcard inference holes (`_`), pointers/references/slices/arrays,
    // SIMD/Mask/tuple/pattern types, type-alias expansion (bounded by `TYPE_ALIAS_MAX_DEPTH`), and
    // `lit` mode for struct-literal heads.
    fn resolve_type_at(self: &mut Self, id: NodeId, lit: bool) TypeId {
        let behind = self.opq_target;
        self.opq_target = false;
        if id == NODE_NONE {
            return TYPE_NONE;
        }
        if self.tc_wild(id) {
            if self.dfr_wild != NODE_NONE && !self.dfr_again && self.icx.current_fn != NODE_NONE {
                return self.tc_dfr_hole(self.dfr_wild, DefId { module: 0, node: NODE_NONE });
            }
            self.errors.emit_span(
                dc::WILDCARD_TYPE_NOT_ALLOWED,
                self.ast_ref().at_const(id).span,
                format("'_' leaves a type to inference only in a local's annotation or a call's type arguments"),
            );
            return TYPE_ERROR;
        }
        let cached = self.ast_ref().type_of(id);
        if cached != TYPE_NONE && self.st_nocache == 0 {
            return cached;
        }
        let nk = self.ast_ref().at_const(id).kind;
        let mut result = TYPE_ERROR;
        switch nk {
            NODE_TYPE_PATH => {
                let parts = self.ast_ref().at_const(id).as_data.type_path.parts;
                let args = self.ast_ref().at_const(id).as_data.type_path.args;
                let tail = parts.len > self.ast_ref().at_const(id).as_data.type_path.head + 1;
                let mut i: u32 = 0;
                while i < args.len {
                    let aid = self.ast_ref().list(args)[i as usize];
                    let an = *self.ast_ref().at_const(aid);
                    if an.kind != NodeKind::NODE_DYN_TYPE || an.as_indirect_type().qualifier != TypeQualifier::TYPE_QUAL_NONE {
                        i = i + 1;
                        continue;
                    }
                    let bh = self.ph_box;
                    let hd = self.ast_ref().resolution_def(id);
                    if args.len == 1 && hd.module == bh.mid && hd.node == bh.node {
                        result = self.resolve_dyn_node(self.ast_ref().list(args)[0], TypeQualifier::TYPE_QUAL_NONE);
                    } else {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::BARE_DYN_TYPE_CAN_ONLY_GENERIC,
                            sp,
                            format("a bare 'dyn' type can only be the generic argument of 'Box'"),
                        );
                    }
                    self.ast_mut().set_type(id, result);
                    return result;
                }
                i = 0;
                while i < args.len {
                    let aid = self.ast_ref().list(args)[i as usize];
                    let an = *self.ast_ref().at_const(aid);
                    if an.kind != NodeKind::NODE_LIFETIME && !self.tc_arg_is_const(self.cur_module(), aid) && (an.kind != NodeKind::NODE_TYPE_PATH || self.ast_ref().at_const(
                        aid,
                    ).as_data.type_path.parts.len <= self.ast_ref().at_const(aid).as_data.type_path.head + 1) {
                        self.resolve_type(aid);
                    }
                    i = i + 1;
                }
                let d = self.ast_ref().resolution_def(id);
                let tbs = self.ast_ref().type_bindings(id);
                if tbs.len != 0 && Ast::in_body(id) && self.tc_report_once(id) {
                    self.errors.emit_span(
                        dc::ASSOCIATED_TYPE_BINDING_ONLY_ALLOWED_GENERIC,
                        self.ast_ref().at_const(self.ast_ref().list(tbs)[0]).span,
                        format("an associated type binding is only allowed in a generic bound"),
                    );
                }
                let assoc = self.tc_assoc_path(self.cur_module(), id, d);
                if assoc != TYPE_NONE {
                    self.ast_mut().set_type(id, assoc);
                    return assoc;
                }
                if d.node != NODE_NONE {
                    let bb = self.pkg().builtin_of_decl(d.module, d.node);
                    if bb >= 0 {
                        result = Ast::builtin(bb as BuiltinType);
                    } else {
                        let dnk = self.mod_ast_ref(d.module).at_const(d.node).kind;
                        let generic_agg = (dnk == NodeKind::NODE_STRUCT || dnk == NodeKind::NODE_ENUM) && self.mod_ast_ref(
                            d.module,
                        ).ext(d.node).aggregate.generics.len > 0;
                        let is_self = parts.len == 1 && span_is(
                            self.source,
                            self.name_span(self.ast_ref().list(parts)[0]),
                            "Self",
                        );
                        let sext = if generic_agg && args.len == 0 && (d.module == self.cur_module() || is_self) {
                            self.self_extend_of(id, d)
                        } else {
                            NODE_NONE
                        };
                        if dnk == NodeKind::NODE_TYPE_ALIAS && self.mod_ast_ref(d.module).at_const(d.node).as_data.type_alias.generics.len > 0 {
                            result = self.tc_alias_instance(self.cur_module(), id, d);
                        } else if sext != NODE_NONE {
                            let target = self.ast_ref().ext(sext).extend_def.target_type;
                            if target != id {
                                result = self.resolve_type(target);
                            } else {
                                result = self.named_type_of(d.module, d.node);
                            }
                        } else if generic_agg && (args.len > 0 || !lit && self.tc_gen_slot(d, 0) != NODE_NONE || self.agg_has_default_at(
                            d.module,
                            d.node,
                            args.len,
                        )) {
                            result = self.tc_path_instance(self.cur_module(), id, d);
                            if result != TYPE_ERROR {
                                self.tc_inst_bounds(id, result);
                            }
                        } else {
                            result = self.named_type_of(d.module, d.node);
                            if dnk == NodeKind::NODE_INTERFACE && parts.len != 0 && !span_is(
                                self.source,
                                self.name_span(self.ast_ref().list(parts)[0]),
                                "Self",
                            ) {
                                let isp = self.name_span(self.ast_ref().list(parts)[0]);
                                self.errors.emit_span(
                                    dc::INTERFACE_NOT_TYPE_USE_DYN_BOX,
                                    isp,
                                    format(
                                        "an interface is not a type; use '&dyn {}', 'Box<dyn {}>', or a generic bound",
                                        diag::span_str(self.source, isp.start, isp.end),
                                        diag::span_str(self.source, isp.start, isp.end),
                                    ),
                                );
                            }
                        }
                    }
                } else if parts.len > 0 {
                    let b = bt_of_name(self.source, self.name_span(self.ast_ref().list(parts)[0]));
                    if b >= 0 {
                        result = Ast::builtin(b as BuiltinType);
                    } else {
                        result = TYPE_ERROR;
                    }
                }
                if tail && result != TYPE_ERROR && !self.tc_type_tail(id, d, lit) {
                    result = TYPE_ERROR;
                }
            },
            NODE_SLICE_TYPE => {
                let it = self.ast_ref().at_const(id).as_indirect_type();
                let et = self.resolve_type(it.ty);
                self.tc_no_reg(it.ty, et);
                result = self.prelude_slice_type(et, it.qualifier == TypeQualifier::TYPE_QUAL_MUT);
            },
            NODE_TUPLE_TYPE => {
                let elems = self.ast_ref().at_const(id).as_data.array_literal.elements;
                if elems.len > TUPLE_MAX {
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::TUPLE_ARITY_LIMITED_4_ELEMENTS,
                        sp,
                        format("a tuple has at most {} elements: use a struct", TUPLE_MAX),
                    );
                } else {
                    let mut targs = Tys8 {};
                    for i in 0..elems.len {
                        targs[i as usize] = self.resolve_type(self.ast_ref().list(elems)[i as usize]);
                        self.tc_no_reg(self.ast_ref().list(elems)[i as usize], targs[i as usize]);
                    }
                    result = self.prelude_tuple_type(targs.as_slice()[0..elems.len as usize]);
                }
            },
            NODE_POINTER_TYPE | NODE_REFERENCE_TYPE => {
                let it = self.ast_ref().at_const(id).as_indirect_type();
                let mut k = TypeKind::TYPE_REFERENCE;
                let mut q = it.qualifier;
                if nk == NodeKind::NODE_POINTER_TYPE {
                    k = TYPE_POINTER;
                    q = ptr_qual(q);
                }
                self.opq_target = true;
                let et = self.resolve_type(it.ty);
                self.tc_no_reg(it.ty, et);
                result = self.ast_mut().intern_type(Ty { kind: k, qualifier: q as u8, as_data: TyAs { elem: et } });
            },
            NODE_ARRAY_TYPE => {
                let at = self.ast_ref().at_const(id).as_data.array_type;
                let ct0 = self.ct_n;
                let cx0 = self.ct_ctx;
                self.ct_ctx = "array length cannot be evaluated";
                self.check_expr(at.length);
                self.ct_ctx = cx0;
                let et = self.resolve_type(at.element);
                self.tc_no_reg(at.element, et);
                result = if self.ct_n != ct0 {
                    TYPE_ERROR
                } else {
                    self.tc_array_type(self.cur_module(), at.length, et)
                };
            },
            NODE_FUNCTION_TYPE => {
                result = self.tc_fn_type(self.cur_module(), id);
            },
            NODE_PATTERN_TYPE => {
                result = self.tc_pattern_type(id);
            },
            NODE_BOOL_TYPE => {
                result = Ast::builtin(BuiltinType::BT_BOOL);
            },
            NODE_FIELD_TYPE => {
                let b = self.ast_ref().at_const(id).as_data.single.value;
                let bt = self.tc_gen_binder_ty(self.cur_module(), b);
                if bt != TYPE_NONE {
                    result = bt;
                } else {
                    self.errors.emit_span(
                        dc::FIELD_BINDER_ONLY_USED_THROUGH_NAME,
                        self.ast_ref().at_const(id).span,
                        format("'.type' is only valid inside a struct 'inline for'"),
                    );
                    result = TYPE_ERROR;
                }
            },
            NODE_DYN_TYPE => {
                let q = self.ast_ref().at_const(id).as_indirect_type().qualifier;
                if q == TypeQualifier::TYPE_QUAL_NONE {
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::DYN_TYPE_MUST_DYN_I_MUT,
                        sp,
                        format("a 'dyn' type must be '&dyn I', '&mut dyn I', or 'Box<dyn I>'"),
                    );
                } else {
                    result = self.resolve_dyn_node(id, q);
                }
            },
            _ => {},
        }
        if !behind && nk == NodeKind::NODE_TYPE_PATH {
            self.tc_opaque_value(id, result);
        }
        self.ast_mut().set_type(id, result);
        return result;
    }

    fn tc_opaque_value(self: &mut Self, id: NodeId, t: TypeId) {
        if t == TYPE_ERROR || t == TYPE_NONE {
            return;
        }
        let y = *self.type_at(t);
        if y.kind != TypeKind::TYPE_OPAQUE {
            return;
        }
        if self.tc_attr(y.module, y.as_data.decl, AttrKind::ATTR_C_VALUE) != null || self.tc_attr(
            y.module,
            y.as_data.decl,
            AttrKind::ATTR_LAYOUT,
        ) != null {
            return;
        }
        let m = self.cur_module();
        for i in 0..self.ext_count(m) {
            if self.ast_ref().ext(self.ext_at(m, i)).extend_def.target_type == id {
                return;
            }
        }
        let tb = self.type_str(t);
        self.errors.emit_span(
            dc::OPAQUE_C_TYPE_NO_LAYOUT_VALUE,
            self.ast_ref().at_const(id).span,
            format("'{}' is an opaque C type with no layout: a value of it needs one", tb.as_str()),
        );
        self.errors.note(format("use it through a pointer, or state its C layout with '@layout(size, align)'"));
    }

    fn tc_fn_type(self: &mut Self, m: ModuleId, id: NodeId) TypeId {
        let ft = self.mod_ast_ref(m).at_const(id).as_fn_type();
        let mut slots = Vector::<TypeId>::with_capacity((ft.returns.len + ft.params.len) as usize);
        for i in 0..ft.returns.len {
            let r0 = self.mod_ast_ref(m).list(ft.returns)[i as usize];
            let rtn = self.mod_ast_ref(m).slot_type_node(r0);
            slots.push(self.lower_type_in(m, rtn));
        }
        for i in 0..ft.params.len {
            let pid = self.mod_ast_ref(m).list(ft.params)[i as usize];
            let pn = self.mod_ast_ref(m).at_const(pid);
            let mut anchor = pid;
            if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                anchor = pn.as_data.parameter.ty;
            }
            slots.push(self.lower_type_in(m, anchor));
        }
        let lts = self.tc_fn_type_lts(m, id, &mut slots, ft.returns.len);
        return self.ast_mut().intern_fn_sig(&slots, ft.returns.len, ft.params.len, ft.is_move, lts);
    }

    fn tc_intern_dynfn(self: &mut Self, m: ModuleId, sig: NodeId, qual: TypeQualifier) TypeId {
        let lt = self.lower_type_in(m, sig);
        return self.ast_mut().intern_dyn_fn(lt, qual as u8);
    }

    fn resolve_dyn_node(self: &mut Self, id: NodeId, qual: TypeQualifier) TypeId {
        let inner = self.ast_ref().at_const(id).as_data.indirect_type.ty;
        let mut result = TYPE_ERROR;
        if self.ast_ref().at_const(inner).kind == NodeKind::NODE_FUNCTION_TYPE {
            let sig = self.resolve_type(inner);
            if qual == TypeQualifier::TYPE_QUAL_MUT {
                let sp = self.ast_ref().at_const(id).span;
                self.errors.emit_span(
                    dc::DYN_FN_ALWAYS_CALLED_THROUGH_SHARED,
                    sp,
                    format("a 'dyn fn' is always called through a shared view; write '&dyn fn(..) ..'"),
                );
            } else {
                result = self.ast_mut().intern_dyn_fn(sig, qual as u8);
            }
            self.ast_mut().set_type(id, result);
            return result;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        if self.ast_ref().at_const(inner).kind == NodeKind::NODE_TYPE_PATH {
            d = self.ast_ref().resolution_def(inner);
        }
        let sp = self.ast_ref().at_const(id).span;
        if d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_INTERFACE {
            self.errors.emit_span(dc::DYN_REQUIRES_INTERFACE, sp, format("'dyn' requires an interface"));
        } else {
            let targs = self.ast_ref().at_const(inner).as_data.type_path.args;
            let ig = self.mod_ast_ref(d.module).ext(d.node).interface_def.generics;
            let mut na = Tys8 {};
            let nn = self.tc_path_args(self.cur_module(), inner, d, &mut na);
            if targs.len != ig.len {
                self.errors.emit_span(
                    dc::INTERFACE_EXPECTS_TYPE_ARGUMENT_S_GOT,
                    sp,
                    format("interface expects {} type argument(s), got {}", ig.len, targs.len),
                );
            } else if self.dyn_compatible(d, sp) {
                result = self.ast_mut().intern_dyn(d.module, d.node, na.as_slice()[0..nn as usize], qual as u8);
            }
        }
        self.ast_mut().set_type(id, result);
        return result;
    }

    fn tc_mentions_self(self: &Self, imod: ModuleId, tn: NodeId, iface: DefId) bool {
        if tn == NODE_NONE {
            return false;
        }
        let ia = self.mod_ast_ref(imod);
        let n = ia.at_const(tn);
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let d = ia.resolution_def(tn);
            if d.module == iface.module && d.node == iface.node {
                return true;
            }
            let args = ia.at_const(tn).as_data.type_path.args;
            for i in 0..args.len {
                if self.tc_mentions_self(imod, ia.list(args)[i as usize], iface) {
                    return true;
                }
            }
            return false;
        }
        if n.kind == NodeKind::NODE_DYN_TYPE && n.as_data.indirect_type.ty != NODE_NONE && ia.at_const(
            n.as_data.indirect_type.ty,
        ).kind == NodeKind::NODE_TYPE_PATH {
            let args = ia.at_const(n.as_data.indirect_type.ty).as_data.type_path.args;
            for i in 0..args.len {
                if self.tc_mentions_self(imod, ia.list(args)[i as usize], iface) {
                    return true;
                }
            }
            return false;
        }
        if n.kind == NodeKind::NODE_POINTER_TYPE || n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE || n.kind == NodeKind::NODE_DYN_TYPE {
            return self.tc_mentions_self(imod, n.as_data.indirect_type.ty, iface);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.tc_mentions_self(imod, n.as_data.array_type.element, iface);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let elems = n.as_data.array_literal.elements;
            for i in 0..elems.len {
                if self.tc_mentions_self(imod, ia.list(elems)[i as usize], iface) {
                    return true;
                }
            }
            return false;
        }
        if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            let ft = n.as_fn_type();
            for i in 0..ft.params.len {
                if self.tc_mentions_self(imod, ia.list(ft.params)[i as usize], iface) {
                    return true;
                }
            }
            for i in 0..ft.returns.len {
                if self.tc_mentions_self(imod, ia.list(ft.returns)[i as usize], iface) {
                    return true;
                }
            }
            return false;
        }
        return false;
    }

    pub(module) fn tc_dyn_method_args(self: &mut Self, dy: &Ty, md: DefId, sp: &mut Defs8, sv: &mut Tys8, n: i32) i32 {
        let di = *self.ast_ref().instance(dy.as_data.inst);
        let mi = self.enclosing(md.module, md.node, NodeKind::NODE_INTERFACE);
        let mut it = di;
        if mi != NODE_NONE && (mi != di.decl || md.module != di.module) {
            let mut clo = Tys8 {};
            let nc = self.tc_dyn_supers(
                DefId { module: di.module, node: di.decl },
                di.args[0..di.n as usize],
                TypeQualifier::TYPE_QUAL_NONE as u8,
                &mut clo,
            );
            it.n = 0;
            for k in 1..nc {
                let ki = *self.ast_ref().instance(self.type_at(clo[k as usize]).as_data.inst);
                if ki.module == md.module && ki.decl == mi {
                    it = ki;
                }
            }
        }
        let d = DefId { module: it.module, node: it.decl };
        let mut ns = n;
        let mut k: u8 = 0;
        while k < it.n && ns < 8 {
            sp[ns as usize] = DefId { module: it.module, node: self.tc_gen_slot(d, k) };
            sv[ns as usize] = it.args[k as usize];
            ns += 1;
            k += 1;
        }
        return ns;
    }

    pub(module) fn tc_record_supers(self: &mut Self, id: NodeId) {
        let m = self.cur_module();
        let bs = self.ast_ref().ext(id).interface_def.bounds;
        for b in 0..bs.len {
            let bid = self.ast_ref().list(bs)[b as usize];
            let bd = self.ast_ref().resolution_def(bid);
            if bd.node == NODE_NONE || self.mod_ast_ref(bd.module).at_const(bd.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let mut ba = Tys8 {};
            let bn = self.tc_bound_args(m, bid, bd, TYPE_NONE, &mut ba);
            let dt = self.ast_mut().intern_dyn(
                bd.module,
                bd.node,
                ba.as_slice()[0..bn as usize],
                TypeQualifier::TYPE_QUAL_NONE as u8,
            );
            self.ast_mut().set_type(bid, dt);
        }
    }

    pub(module) fn tc_dyn_supers(self: &mut Self, iface: DefId, args: []TypeId, qual: u8, out: &mut Tys8) i32 {
        out[0] = self.ast_mut().intern_dyn(iface.module, iface.node, args, qual);
        let mut cnt: i32 = 1;
        let mut scan: i32 = 0;
        while scan < cnt {
            let cy = *self.type_at(out[scan as usize]);
            let ci = *self.ast_ref().instance(cy.as_data.inst);
            let cur = DefId { module: ci.module, node: ci.decl };
            let mut sp = Defs8 {};
            let mut sv = Tys8 {};
            let mut ns: i32 = 0;
            while ns < ci.n as i32 {
                sp[ns as usize] = DefId { module: cur.module, node: self.tc_gen_slot(cur, ns as u32) };
                sv[ns as usize] = ci.args[ns as usize];
                ns += 1;
            }
            let bs = self.mod_ast_ref(cur.module).ext(cur.node).interface_def.bounds;
            for b in 0..bs.len {
                let bid = self.mod_ast_ref(cur.module).list(bs)[b as usize];
                let bd = self.mod_ast_ref(cur.module).resolution_def(bid);
                if bd.node == NODE_NONE || self.mod_ast_ref(bd.module).at_const(bd.node).kind != NodeKind::NODE_INTERFACE {
                    continue;
                }
                let mut ba = Tys8 {};
                let bn = self.tc_bound_args(cur.module, bid, bd, TYPE_NONE, &mut ba);
                for k in 0..bn {
                    ba[k as usize] = self.subst_type(ba[k as usize], &sp[0], &sv[0], ns);
                }
                let st = self.ast_mut().intern_dyn(bd.module, bd.node, ba.as_slice()[0..bn as usize], qual);
                let mut dup = false;
                for k in 0..cnt {
                    let ky = *self.type_at(out[k as usize]);
                    if ky.module == bd.module && self.ast_ref().dyn_decl_of(&ky) == bd.node {
                        if out[k as usize] != st {
                            return -2;
                        }
                        dup = true;
                    }
                }
                if !dup {
                    if cnt == 8 {
                        return -1;
                    }
                    out[cnt as usize] = st;
                    cnt += 1;
                }
            }
            scan += 1;
        }
        return cnt;
    }

    pub(module) fn dyn_super_closure(self: &mut Self, iface: DefId, out: []mut DefId) i32 {
        let cap = out.len() as i32;
        if cap == 0 {
            return -1;
        }
        out[0] = iface;
        let mut n: i32 = 1;
        let mut scan: i32 = 0;
        while scan < n {
            let cur = out[scan as usize];
            let bs = self.mod_ast_ref(cur.module).ext(cur.node).interface_def.bounds;
            for b in 0..bs.len {
                let bd = self.mod_ast_ref(cur.module).resolution_def(self.mod_ast_ref(cur.module).list(bs)[b as usize]);
                if bd.node == NODE_NONE || self.mod_ast_ref(bd.module).at_const(bd.node).kind != NodeKind::NODE_INTERFACE {
                    continue;
                }
                let mut dup = false;
                for k in 0..n {
                    if out[k as usize].module == bd.module && out[k as usize].node == bd.node {
                        dup = true;
                    }
                }
                if !dup {
                    if n == cap {
                        return -1;
                    }
                    out[n as usize] = bd;
                    n = n + 1;
                }
            }
            scan = scan + 1;
        }
        return n;
    }

    fn dyn_compatible(self: &mut Self, iface: DefId, at: tok::Span) bool {
        let isrc = self.mod_src(iface.module);
        let idn = self.mod_ast_ref(iface.module).ext(iface.node).interface_def;
        let mut why: str = "";
        let mut mn = tok::Span { start: 0, end: 0 };
        let mut mnm = iface.module;
        let mut ra = Tys8 {};
        let mut rn: i32 = 0;
        while rn < idn.generics.len as i32 && rn < 8 {
            ra[rn as usize] = self.named_type_of(
                iface.module,
                self.mod_ast_ref(iface.module).list(idn.generics)[rn as usize],
            );
            rn += 1;
        }
        let mut cty = Tys8 {};
        let nclo = self.tc_dyn_supers(
            iface,
            ra.as_slice()[0..rn as usize],
            TypeQualifier::TYPE_QUAL_NONE as u8,
            &mut cty,
        );
        let mut clo = Defs8 {};
        if nclo == -1 {
            why = "its superinterface hierarchy has more than 8 interfaces";
        } else if nclo == -2 {
            why = "a superinterface is reached with two different argument lists";
        }
        for k in 0..nclo {
            let ky = *self.type_at(cty[k as usize]);
            clo[k as usize] = DefId { module: ky.module, node: self.ast_ref().dyn_decl_of(&ky) };
        }
        for k in 1..nclo {
            let ki = *self.ast_ref().instance(self.type_at(cty[k as usize]).as_data.inst);
            for j in 0..ki.n {
                for c in 0..nclo {
                    if self.tc_ty_names_param(ki.args[j as usize], clo[c as usize].module, clo[c as usize].node, 0) {
                        why = "a superinterface argument names 'Self'";
                    }
                }
            }
        }
        let mut ci: i32 = 0;
        while why.len() == 0 && ci < nclo {
            let cd = clo[ci as usize];
            let cdn = self.mod_ast_ref(cd.module).ext(cd.node).interface_def;
            for mi in 0..cdn.items.len {
                let mid0 = self.mod_ast_ref(cd.module).list(cdn.items)[mi as usize];
                if !self.tc_takes_self(DefId { module: cd.module, node: mid0 }) {
                    continue;
                }
                let nm0 = self.mod_ast_ref(cd.module).at_const(self.mod_ast_ref(cd.module).ext_name(mid0)).as_data.name.text;
                let mut cj: i32 = 0;
                while why.len() == 0 && cj < ci {
                    let od = clo[cj as usize];
                    let odn = self.mod_ast_ref(od.module).ext(od.node).interface_def;
                    for oi in 0..odn.items.len {
                        let omid = self.mod_ast_ref(od.module).list(odn.items)[oi as usize];
                        if self.tc_takes_self(DefId { module: od.module, node: omid }) && spans_eq2(
                            self.mod_src(cd.module),
                            nm0,
                            self.mod_src(od.module),
                            self.mod_ast_ref(od.module).at_const(self.mod_ast_ref(od.module).ext_name(omid)).as_data.name.text,
                        ) {
                            why = "two methods in the superinterface hierarchy share a name";
                            mn = nm0;
                            mnm = cd.module;
                        }
                    }
                    cj = cj + 1;
                }
            }
            ci = ci + 1;
        }
        let mut cx: i32 = 0;
        while why.len() == 0 && cx < nclo {
            if !self.dyn_iface_methods_ok(clo[cx as usize], &mut why, &mut mn) {
                mnm = clo[cx as usize].module;
                break;
            }
            cx = cx + 1;
        }
        if why.len() == 0 {
            return true;
        }
        let inm = self.mod_ast_ref(iface.module).at_const(idn.name).as_data.name.text;
        self.errors.emit_span(
            dc::INTERFACE_NOT_DYN_COMPATIBLE,
            at,
            format("interface '{}' is not dyn-compatible: {}", diag::span_str(isrc, inm.start, inm.end), why),
        );
        if mn.end > mn.start {
            self.errors.note(format("offending method: '{}'", diag::span_str(self.mod_src(mnm), mn.start, mn.end)));
        }
        return false;
    }

    fn tc_is_direct_self(self: &Self, imod: ModuleId, tn: NodeId, iface: DefId) bool {
        if tn == NODE_NONE {
            return false;
        }
        let ia = self.mod_ast_ref(imod);
        if ia.at_const(tn).kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let d = ia.resolution_def(tn);
        return d.module == iface.module && d.node == iface.node;
    }

    fn tc_dyn_ret_self_ok(self: &mut Self, imod: ModuleId, tn: NodeId, iface: DefId) bool {
        if tn == NODE_NONE || !self.tc_mentions_self(imod, tn, iface) {
            return true;
        }
        let ia = self.mod_ast_ref(imod);
        let n = *ia.at_const(tn);
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let d = ia.resolution_def(tn);
            if d.module == iface.module && d.node == iface.node {
                return true;
            }
            let args = n.as_data.type_path.args;
            if d.module == self.ph_box.mid && d.node == self.ph_box.node {
                if args.len == 1 {
                    return self.tc_is_direct_self(imod, ia.list(args)[0], iface);
                }
                if args.len == 2 {
                    let a0 = ia.list(args)[0];
                    let a1 = ia.list(args)[1];
                    if !self.tc_is_direct_self(imod, a0, iface) || self.tc_mentions_self(imod, a1, iface) {
                        return false;
                    }
                    let aty = self.lower_type_in(imod, a1);
                    if aty == TYPE_NONE || aty == TYPE_ERROR {
                        return false;
                    }
                    let dh = self.pkg().prelude_lookup("Default", true);
                    return self.type_satisfies(aty, DefId { module: dh.mid, node: dh.node }, 0);
                }
                return false;
            }
            if d.module == self.ph_option.mid && d.node == self.ph_option.node && args.len == 1 {
                return self.tc_dyn_ret_self_ok(imod, ia.list(args)[0], iface);
            }
            if d.module == self.ph_result.mid && d.node == self.ph_result.node && args.len == 2 {
                let a0 = ia.list(args)[0];
                let a1 = ia.list(args)[1];
                return self.tc_dyn_ret_self_ok(imod, a0, iface) && self.tc_dyn_ret_self_ok(imod, a1, iface);
            }
            return false;
        }
        if n.kind == NodeKind::NODE_REFERENCE_TYPE {
            return self.tc_is_direct_self(imod, n.as_data.indirect_type.ty, iface);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let elems = n.as_data.array_literal.elements;
            for i in 0..elems.len {
                if !self.tc_dyn_ret_self_ok(imod, self.mod_ast_ref(imod).list(elems)[i as usize], iface) {
                    return false;
                }
            }
            return true;
        }
        return false;
    }

    pub(module) fn tc_dyn_erase_self(self: &mut Self, ty: TypeId, self_iface: DefId, recv_dyn: TypeId) TypeId {
        if ty == TYPE_NONE || ty == TYPE_ERROR || recv_dyn == TYPE_NONE {
            return ty;
        }
        let ry = *self.type_at(recv_dyn);
        if ry.kind != TypeKind::TYPE_DYN {
            return ty;
        }
        let di = *self.ast_ref().instance(ry.as_data.inst);
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC && y.module == self_iface.module && y.as_data.decl == self_iface.node {
            return self.ast_mut().intern_dyn(
                di.module,
                di.decl,
                di.args[0..di.n as usize],
                TypeQualifier::TYPE_QUAL_NONE as u8,
            );
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            let ey = *self.type_at(y.as_data.elem);
            if ey.kind == TypeKind::TYPE_GENERIC && ey.module == self_iface.module && ey.as_data.decl == self_iface.node {
                let dq = if (y.qualifier & 3) == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    TypeQualifier::TYPE_QUAL_MUT as u8
                } else {
                    TypeQualifier::TYPE_QUAL_CONST as u8
                };
                return self.ast_mut().intern_dyn(di.module, di.decl, di.args[0..di.n as usize], dq);
            }
            return ty;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            if it.module == self.ph_box.mid && it.decl == self.ph_box.node && it.n >= 1 {
                let a0 = *self.type_at(it.args[0]);
                if a0.kind == TypeKind::TYPE_GENERIC && a0.module == self_iface.module && a0.as_data.decl == self_iface.node {
                    return self.ast_mut().intern_dyn(
                        di.module,
                        di.decl,
                        di.args[0..di.n as usize],
                        TypeQualifier::TYPE_QUAL_NONE as u8,
                    );
                }
            }
            let mut wrap = it.module == self.ph_option.mid && it.decl == self.ph_option.node && it.n == 1 || it.module == self.ph_result.mid && it.decl == self.ph_result.node && it.n == 2;
            if !wrap && it.n >= 2 && it.n <= TUPLE_MAX as u8 {
                let th = self.ph_tuple[it.n as usize];
                wrap = th.node != NODE_NONE && it.module == th.mid && it.decl == th.node;
            }
            if wrap {
                let mut na = Tys8 {};
                let mut ch = false;
                for k in 0..it.n {
                    na[k as usize] = self.tc_dyn_erase_self(it.args[k as usize], self_iface, recv_dyn);
                    if na[k as usize] != it.args[k as usize] {
                        ch = true;
                    }
                }
                if ch {
                    return self.ast_mut().intern_instance(it.module, it.decl, na.as_slice()[0..it.n as usize]);
                }
            }
        }
        return ty;
    }

    fn dyn_iface_methods_ok(self: &mut Self, iface: DefId, why: &mut str, mnp: &mut tok::Span) bool {
        let idn = self.mod_ast_ref(iface.module).ext(iface.node).interface_def;
        let mut i: u32 = 0;
        while why.len() == 0 && i < idn.items.len {
            let mid = self.mod_ast_ref(iface.module).list(idn.items)[i as usize];
            if self.tc_takes_self(DefId { module: iface.module, node: mid }) {
                let m = self.mod_ast_ref(iface.module).ext(mid).function;
                *mnp = self.mod_ast_ref(iface.module).at_const(m.name).as_data.name.text;
                let mut g: u32 = 0;
                while why.len() == 0 && g < m.generics.len {
                    let gid = self.mod_ast_ref(iface.module).list(m.generics)[g as usize];
                    let bs = self.mod_ast_ref(iface.module).ext(gid).generic_param.bounds;
                    for b in 0..bs.len {
                        let bid = self.mod_ast_ref(iface.module).list(bs)[b as usize];
                        if self.tc_mentions_self(iface.module, bid, iface) {
                            *why = "a generic method bound mentions 'Self'";
                            break;
                        }
                    }
                    if why.len() == 0 {
                        for w in 0..self.mod_ast_ref(iface.module).where_bounds.len() {
                            let sc = self.mod_ast_ref(iface.module).where_scope(w, gid, mid);
                            if sc == WHERE_OWN || sc == WHERE_IN {
                                let pred = self.mod_ast_ref(iface.module).at_const(
                                    self.mod_ast_ref(iface.module).where_bounds.at(w).pred,
                                ).as_data.where_predicate;
                                for b in 0..pred.bounds.len {
                                    let bid = self.mod_ast_ref(iface.module).list(pred.bounds)[b as usize];
                                    if self.tc_mentions_self(iface.module, bid, iface) {
                                        *why = "a generic method bound mentions 'Self'";
                                        break;
                                    }
                                }
                            }
                            if why.len() != 0 {
                                break;
                            }
                        }
                    }
                    g = g + 1;
                }
                let mut p: u32 = 1;
                while why.len() == 0 && p < m.params.len {
                    let pid = self.mod_ast_ref(iface.module).list(m.params)[p as usize];
                    if self.tc_mentions_self(
                        iface.module,
                        self.mod_ast_ref(iface.module).at_const(pid).as_data.parameter.ty,
                        iface,
                    ) {
                        *why = "a method mentions 'Self' outside the receiver";
                    }
                    p = p + 1;
                }
                let mut r: u32 = 0;
                while why.len() == 0 && r < m.returns.len {
                    let rid = self.mod_ast_ref(iface.module).list(m.returns)[r as usize];
                    let tn = self.mod_ast_ref(iface.module).slot_type_node(rid);
                    if !self.tc_dyn_ret_self_ok(iface.module, tn, iface) {
                        *why = "a method returns 'Self' in a position that cannot erase to 'dyn'";
                    }
                    r = r + 1;
                }
            }
            i = i + 1;
        }
        return why.len() == 0;
    }

    pub(module) fn tc_find_assoc_decl(self: &Self, iface: DefId, name: str, depth: i32) DefId {
        return self.tc_find_iface_item(iface.module, iface.node, name, true, depth, BOUND_MAX_DEPTH);
    }

    fn tc_param_assoc(self: &mut Self, pmod: ModuleId, pdecl: NodeId, name: str, sp: tok::Span) TypeId {
        let mut bs = BoundArr8 {};
        let nb = self.collect_param_bounds_full(pmod, pdecl, &mut bs);
        let pty = self.named_type_of(pmod, pdecl);
        let mut found = TYPE_NONE;
        for b in 0..nb {
            let ad = self.tc_find_assoc_decl(bs[b as usize].iface, name, 0);
            if ad.node == NODE_NONE {
                continue;
            }
            let di = DefId { module: ad.module, node: self.enclosing(ad.module, ad.node, NodeKind::NODE_INTERFACE) };
            let mut ga = Tys8 {};
            let gn = self.tc_super_args(
                bs[b as usize].iface,
                bs[b as usize].args.as_slice()[0..bs[b as usize].n as usize],
                pty,
                di,
                &mut ga,
                0,
            );
            if gn < 0 || gn > 7 {
                continue;
            }
            let mut args = Tys8 {};
            args[0] = pty;
            for k in 0..gn {
                args[(k + 1) as usize] = ga[k as usize];
            }
            let t = self.tc_assoc_make(ad.module, ad.node, args.as_slice()[0..(gn + 1) as usize]);
            if found != TYPE_NONE && found != t {
                let pb = self.type_str(pty);
                self.errors.emit_span(
                    dc::AMBIGUOUS_ASSOCIATED_TYPE_SEVERAL_BOUNDS_DECLARE,
                    sp,
                    format("ambiguous associated type '{}': several bounds of '{}' declare it", name, pb.as_str()),
                );
                self.note_decl_site("the bounds are declared here", DefId { module: pmod, node: pdecl });
                return TYPE_ERROR;
            }
            found = t;
        }
        return found;
    }

    pub(module) fn tc_check_bindings(self: &mut Self, lo: NodeId, hi: NodeId) {
        let mut any = false;
        let mut id = lo + 1;
        while id <= hi {
            let n = *self.ast_ref().at_const(id);
            id += 1;
            if n.kind == NodeKind::NODE_TYPE_PATH && self.ast_ref().type_bindings(id - 1).len != 0 {
                any = true;
            }
            if n.kind == NodeKind::NODE_GENERIC_PARAM && !self.ast_ref().ext_gparam(id - 1).is_lifetime {
                self.tc_check_bound_kinds(self.ast_ref().ext(id - 1).generic_param.bounds);
            } else if n.kind == NodeKind::NODE_WHERE_PREDICATE {
                self.tc_check_bound_kinds(n.as_data.where_predicate.bounds);
            }
        }
        if !any {
            return;
        }
        let mut bounds = Set::<NodeId>::new();
        id = lo + 1;
        while id <= hi {
            let n = *self.ast_ref().at_const(id);
            id += 1;
            let bl = if n.kind == NodeKind::NODE_GENERIC_PARAM {
                self.ast_ref().ext(id - 1).generic_param.bounds
            } else if n.kind == NodeKind::NODE_WHERE_PREDICATE {
                n.as_data.where_predicate.bounds
            } else {
                NodeList { start: 0, len: 0 }
            };
            for i in 0..bl.len {
                bounds.insert(self.ast_ref().list(bl)[i as usize]);
            }
        }
        id = lo + 1;
        while id <= hi {
            let n = *self.ast_ref().at_const(id);
            id += 1;
            if n.kind != NodeKind::NODE_TYPE_PATH || self.ast_ref().type_bindings(id - 1).len == 0 {
                continue;
            }
            let bs = self.ast_ref().type_bindings(id - 1);
            let b0 = self.ast_ref().list(bs)[0];
            if !bounds.contains(&(id - 1)) {
                self.errors.emit_span(
                    dc::ASSOCIATED_TYPE_BINDING_ONLY_ALLOWED_GENERIC,
                    self.ast_ref().at_const(b0).span,
                    format("an associated type binding is only allowed in a generic bound"),
                );
                continue;
            }
            let bi = self.ast_ref().resolution_def(id - 1);
            for j in 0..bs.len {
                let bj = self.ast_ref().list(bs)[j as usize];
                let nt = self.name_span(self.ast_ref().at_const(bj).as_data.type_alias.name);
                let nm = self.source.slice(nt.start as usize, nt.end as usize);
                let mut dup = false;
                for k in 0..j {
                    let pk = self.name_span(
                        self.ast_ref().at_const(self.ast_ref().list(bs)[k as usize]).as_data.type_alias.name,
                    );
                    dup = dup || spans_eq2(self.source, pk, self.source, nt);
                }
                if dup {
                    self.errors.emit_span(
                        dc::ASSOCIATED_TYPE_BOUND_TWICE,
                        nt,
                        format("associated type '{}' is bound twice", nm),
                    );
                } else if bi.node != NODE_NONE && self.tc_find_assoc_decl(bi, nm, 0).node == NODE_NONE {
                    let isp = self.name_span(
                        self.ast_ref().list(self.ast_ref().at_const(id - 1).as_data.type_path.parts)[0],
                    );
                    self.errors.emit_span(
                        dc::NO_ASSOCIATED_TYPE,
                        nt,
                        format("no associated type '{}' in '{}'", nm, diag::span_str(self.source, isp.start, isp.end)),
                    );
                }
            }
        }
    }

    fn tc_check_bound_kinds(self: &mut Self, bounds: NodeList) {
        for i in 0..bounds.len {
            let bid = self.ast_ref().list(bounds)[i as usize];
            let bn = *self.ast_ref().at_const(bid);
            if bn.kind != NodeKind::NODE_TYPE_PATH || self.ast_ref().at_const(bid).as_data.type_path.parts.len == 0 {
                continue;
            }
            let d = self.ast_ref().resolution_def(bid);
            let bad = if d.node == NODE_NONE {
                bt_of_name(
                    self.source,
                    self.name_span(self.ast_ref().list(self.ast_ref().at_const(bid).as_data.type_path.parts)[0]),
                ) >= 0
            } else {
                self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_INTERFACE
            };
            if bad {
                let sp = self.name_span(
                    self.ast_ref().list(self.ast_ref().at_const(bid).as_data.type_path.parts)[(self.ast_ref().at_const(
                        bid,
                    ).as_data.type_path.parts.len - 1) as usize],
                );
                self.errors.emit_span(
                    dc::NOT_INTERFACE_BOUND_NAMES_INTERFACE_FN,
                    sp,
                    format(
                        "'{}' is not an interface: a bound names an interface or a 'fn' type",
                        diag::span_str(self.source, sp.start, sp.end),
                    ),
                );
            }
        }
    }

    fn tc_param_binding(self: &mut Self, pmod: ModuleId, pdecl: NodeId, ad: DefId, wa: []TypeId) TypeId {
        if self.mod_ast_ref(pmod).at_const(pdecl).kind != NodeKind::NODE_GENERIC_PARAM {
            return TYPE_NONE;
        }
        let r = self.tc_bounds_binding(pmod, pdecl, self.mod_ast_ref(pmod).ext(pdecl).generic_param.bounds, ad, wa);
        if r != TYPE_NONE {
            return r;
        }
        let at = pick(pmod == self.cur_module(), self.icx.current_fn, NODE_NONE);
        for w in 0..self.mod_ast_ref(pmod).where_bounds.len() {
            let sc = self.mod_ast_ref(pmod).where_scope(w, pdecl, at);
            if sc == WHERE_OWN || sc == WHERE_IN {
                let pred = self.mod_ast_ref(pmod).at_const(self.mod_ast_ref(pmod).where_bounds.at(w).pred).as_data.where_predicate;
                let r2 = self.tc_bounds_binding(pmod, pdecl, pred.bounds, ad, wa);
                if r2 != TYPE_NONE {
                    return r2;
                }
            }
        }
        return TYPE_NONE;
    }

    fn tc_bounds_binding(self: &mut Self, m: ModuleId, pdecl: NodeId, bounds: NodeList, ad: DefId, wa: []TypeId) TypeId {
        let an = self.mod_ast_ref(ad.module).at_const(
            self.mod_ast_ref(ad.module).at_const(ad.node).as_data.type_alias.name,
        ).as_data.name.text;
        let di = DefId { module: ad.module, node: self.enclosing(ad.module, ad.node, NodeKind::NODE_INTERFACE) };
        for i in 0..bounds.len {
            let bid = self.mod_ast_ref(m).list(bounds)[i as usize];
            let bn = *self.mod_ast_ref(m).at_const(bid);
            if bn.kind != NodeKind::NODE_TYPE_PATH || self.mod_ast_ref(m).type_bindings(bid).len == 0 {
                continue;
            }
            let bs = self.mod_ast_ref(m).type_bindings(bid);
            for j in 0..bs.len {
                let al = self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(bs)[j as usize]).as_data.type_alias;
                if !spans_eq2(
                    self.mod_src(m),
                    self.mod_ast_ref(m).at_const(al.name).as_data.name.text,
                    self.mod_src(ad.module),
                    an,
                ) {
                    continue;
                }
                let bi = self.mod_ast_ref(m).resolution_def(bid);
                let hit = self.tc_find_assoc_decl(
                    bi,
                    self.mod_src(ad.module).slice(an.start as usize, an.end as usize),
                    0,
                );
                if hit.module != ad.module || hit.node != ad.node {
                    continue;
                }
                let pty = self.named_type_of(m, pdecl);
                let mut ba = Tys8 {};
                let bnum = self.tc_bound_args(m, bid, bi, pty, &mut ba);
                let mut ga = Tys8 {};
                let gn = self.tc_super_args(bi, ba.as_slice()[0..bnum as usize], pty, di, &mut ga, 0);
                if gn != wa.len() as i32 {
                    continue;
                }
                let mut same = true;
                for k in 0..gn {
                    same = same && ga[k as usize] == wa[k as usize];
                }
                if same {
                    return self.lower_type_in(m, al.ty);
                }
            }
        }
        return TYPE_NONE;
    }

    pub(module) fn tc_assoc_make(self: &mut Self, am: ModuleId, ad: NodeId, args: []TypeId) TypeId {
        let r = self.tc_assoc_norm(am, ad, args);
        if r != TYPE_NONE {
            return r;
        }
        return self.ast_mut().intern_assoc(am, ad, args);
    }

    pub(module) fn tc_assoc_norm(self: &mut Self, am: ModuleId, ad: NodeId, args: []TypeId) TypeId {
        let st = args[0];
        if st == TYPE_NONE || st == TYPE_ERROR {
            return TYPE_NONE;
        }
        let y = *self.type_at(st);
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        let mut iargs = Tys8 {};
        let mut in2: i32 = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            tmod = y.module;
            tdecl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE || y.is_vec() {
            let mut inst = TyInstance {};
            let _ = self.ast_ref().targs_of(st, &mut inst);
            tmod = inst.module;
            tdecl = inst.decl;
            while in2 < inst.n as i32 && in2 < 8 {
                iargs[in2 as usize] = inst.args[in2 as usize];
                in2 += 1;
            }
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            tmod = self.pkg().core_module;
            tdecl = self.pkg().builtin_decl(y.builtin());
        }
        let iface = DefId { module: am, node: self.enclosing(am, ad, NodeKind::NODE_INTERFACE) };
        let mut imod: ModuleId = 0;
        let mut ea = Tys8 {};
        let mut en: i32 = 0;
        let mut ext = NODE_NONE;
        let tail = args[1..];
        if y.kind == TypeKind::TYPE_GENERIC {
            let pb = self.tc_param_binding(y.module, y.as_data.decl, DefId { module: am, node: ad }, tail);
            if pb != TYPE_NONE || self.tc_param_entails(y.module, y.as_data.decl, iface, tail) {
                return pb;
            }
            let _ = self.ext_begin(self.cur_module(), NODE_NONE);
            for i in 0..self.ext_blankets.len() {
                let h = self.ext_blankets[i];
                let hr = self.mod_ast_ref(h.m).resolution_def(
                    self.mod_ast_ref(h.m).ext(h.node).extend_def.interface_type,
                );
                if hr.module != iface.module || hr.node != iface.node {
                    continue;
                }
                let kn = self.tc_ext_bind(h.m, h.node, st, &mut ea);
                if kn >= 0 && (tail.len() == 0 || self.tc_conf_args_match(h.m, h.node, iface, &mut ea, kn, st, tail)) {
                    ext = h.node;
                    imod = h.m;
                    en = kn;
                    break;
                }
            }
        } else if tdecl != NODE_NONE {
            let mut k: i32 = 0;
            while k < TC_MAX_CANDIDATES as i32 {
                let mut m2: ModuleId = 0;
                let mut ea2 = Tys8 {};
                let mut en2: i32 = 0;
                let nx = self.tc_conform_ext_args(
                    tmod,
                    tdecl,
                    iface,
                    &iargs,
                    in2,
                    st,
                    tail,
                    k,
                    &mut m2,
                    &mut ea2,
                    &mut en2,
                );
                if nx == NODE_NONE {
                    break;
                }
                let holds = self.ext_bounds_hold(m2, nx, &ea2, en2, 1);
                if ext == NODE_NONE || holds {
                    ext = nx;
                    imod = m2;
                    ea = ea2;
                    en = en2;
                }
                if holds {
                    break;
                }
                k += 1;
            }
        }
        if ext == NODE_NONE {
            return TYPE_NONE;
        }
        let an = self.mod_ast_ref(am).at_const(self.mod_ast_ref(am).at_const(ad).as_data.type_alias.name).as_data.name.text;
        let items = self.mod_ast_ref(imod).ext(ext).extend_def.items;
        let mut hit = NODE_NONE;
        for j in 0..items.len {
            let hid = self.mod_ast_ref(imod).list(items)[j as usize];
            let hn = self.mod_ast_ref(imod).at_const(hid);
            if hn.kind == NodeKind::NODE_TYPE_ALIAS && hn.as_data.type_alias.ty != NODE_NONE && spans_eq2(
                self.mod_src(am),
                an,
                self.mod_src(imod),
                self.mod_ast_ref(imod).at_const(hn.as_data.type_alias.name).as_data.name.text,
            ) {
                hit = hid;
                break;
            }
        }
        if hit == NODE_NONE {
            return TYPE_NONE;
        }
        let at = self.lower_type_in(imod, self.mod_ast_ref(imod).at_const(hit).as_data.type_alias.ty);
        let gens = self.mod_ast_ref(imod).ext(ext).extend_def.generics;
        let mut gp = Defs8 {};
        let mut gn: i32 = 0;
        while gn < en && gn as u32 < gens.len {
            gp[gn as usize] = DefId { module: imod, node: self.mod_ast_ref(imod).list(gens)[gn as usize] };
            gn += 1;
        }
        return self.subst_nested(at, &gp[0], &ea[0], gn);
    }

    fn tc_assoc_path(self: &mut Self, m: ModuleId, id: NodeId, d: DefId) TypeId {
        if d.node == NODE_NONE {
            return TYPE_NONE;
        }
        let tp = self.mod_ast_ref(m).at_const(id).as_data.type_path;
        let dn = *self.mod_ast_ref(d.module).at_const(d.node);
        let sp = self.mod_ast_ref(m).at_const(id).span;
        if dn.kind == NodeKind::NODE_TYPE_ALIAS && dn.as_data.type_alias.ty == NODE_NONE && tp.parts.len >= 2 {
            let ifn = self.enclosing(d.module, d.node, NodeKind::NODE_INTERFACE);
            if ifn == NODE_NONE {
                return TYPE_NONE;
            }
            let nt = self.mod_ast_ref(d.module).at_const(dn.as_data.type_alias.name).as_data.name.text;
            return self.tc_param_assoc(
                d.module,
                ifn,
                self.mod_src(d.module).slice(nt.start as usize, nt.end as usize),
                sp,
            );
        }
        if dn.kind == NodeKind::NODE_GENERIC_PARAM && !self.mod_ast_ref(d.module).ext_gparam(d.node).is_const && tp.parts.len == tp.head + 2 {
            let seg = self.mod_ast_ref(m).list(tp.parts)[(tp.head + 1) as usize];
            let nt = self.mod_ast_ref(m).at_const(seg).as_data.name.text;
            return self.tc_param_assoc(d.module, d.node, self.mod_src(m).slice(nt.start as usize, nt.end as usize), sp);
        }
        if dn.kind == NodeKind::NODE_INTERFACE && tp.parts.len == 2 && tp.head == 0 {
            let seg = self.mod_ast_ref(m).list(tp.parts)[1];
            let nt = self.mod_ast_ref(m).at_const(seg).as_data.name.text;
            let t = self.tc_param_assoc(d.module, d.node, self.mod_src(m).slice(nt.start as usize, nt.end as usize), sp);
            if t == TYPE_NONE {
                if m == self.cur_module() && self.tc_report_once(id) {
                    self.errors.emit_span(
                        dc::NO_ASSOCIATED_TYPE_NAME_SCOPE,
                        nt,
                        format("no associated type by this name in scope"),
                    );
                }
                return TYPE_ERROR;
            }
            return t;
        }
        return TYPE_NONE;
    }

    pub(module) fn subst_nested(self: &mut Self, ty: TypeId, params: *const DefId, args: *const TypeId, n: i32) TypeId {
        let saved = replace(&mut self.subst_memo, Map::<TypeId, TypeId>::new());
        let r = self.subst_type(ty, params, args, n);
        self.subst_memo = saved;
        return r;
    }
}

extend TypeChecker {
    pub(module) const fn tc_targ_count(self: &Self, tas: NodeList) u32 {
        let mut n: u32 = 0;
        for i in 0..tas.len {
            if self.ast_ref().at_const(self.ast_ref().list(tas)[i as usize]).kind != NodeKind::NODE_LIFETIME {
                n += 1;
            }
        }
        return n;
    }

    pub(module) const fn tc_call_targs(self: &Self, callee_id: NodeId) NodeList {
        let n = self.ast_ref().at_const(callee_id);
        if n.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            return n.as_data.specialization.types;
        }
        if n.kind == NodeKind::NODE_MEMBER {
            return n.as_data.member.targs;
        }
        return NodeList { start: 0, len: 0 };
    }

    pub(module) fn tc_targ_arity_ok(self: &mut Self, fd: DefId, tas: NodeList) bool {
        let f = self.mod_ast_ref(fd.module).ext(fd.node).function;
        let nt = self.tc_targ_count(tas);
        if nt <= f.generics.len {
            return true;
        }
        let mut k: u32 = 0;
        let mut extra = NODE_NONE;
        for i in 0..tas.len {
            let tid = self.ast_ref().list(tas)[i as usize];
            if self.ast_ref().at_const(tid).kind != NodeKind::NODE_LIFETIME {
                if k == f.generics.len {
                    extra = tid;
                    break;
                }
                k += 1;
            }
        }
        let fnm = self.mod_ast_ref(fd.module).at_const(f.name).as_data.name.text;
        let s2 = plural(f.generics.len);
        self.errors.emit_span(
            dc::TAKES_GENERIC_ARGUMENT_BUT_SUPPLIED,
            self.ast_ref().at_const(extra).span,
            format(
                "'{}' takes {} generic argument{} but {} {} supplied",
                diag::span_str(self.mod_src(fd.module), fnm.start, fnm.end),
                f.generics.len,
                s2,
                nt,
                pick(nt == 1, "was", "were"),
            ),
        );
        return false;
    }

    @cold
    pub(module) fn err_field_targs(self: &mut Self, mem: NodeId, tas: NodeList) {
        let fsp = self.name_span(mem);
        self.errors.emit_span(
            dc::FIELD_TAKES_NO_GENERIC_ARGUMENTS,
            self.ast_ref().at_const(self.ast_ref().list(tas)[0]).span,
            format("field '{}' takes no generic arguments", diag::span_str(self.source, fsp.start, fsp.end)),
        );
    }

    pub(module) fn tc_check_targs(self: &mut Self, sd: DefId, types: NodeList) {
        let mut ti: u32 = 0;
        for i in 0..types.len {
            let tid = self.ast_ref().list(types)[i as usize];
            if self.ast_ref().at_const(tid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            if self.tc_wild(tid) {
                ti = ti + 1;
                continue;
            }
            let gid = self.tc_gen_param(sd, ti);
            let want = self.tc_gen_bt(sd, ti);
            let slot = sd;
            let si = ti;
            ti = ti + 1;
            if self.tc_arg_is_const(self.cur_module(), tid) {
                let ct = self.tc_arg_kind(
                    self.tc_const_arg(self.cur_module(), tid, want),
                    self.cur_module(),
                    tid,
                    slot,
                    si,
                    true,
                );
                let et = self.tc_const_enum_arg(ct, self.cur_module(), tid, sd.module, gid);
                self.ast_mut().set_type(tid, et);
                self.tc_check_aosoa_width(sd, si, et, self.cur_module(), tid);
            } else {
                let rt = self.tc_arg_type(self.cur_module(), tid, slot, si);
                let ct = self.tc_const_enum_arg(
                    self.tc_arg_kind(
                        self.tc_const_pos(rt, want, self.cur_module(), tid),
                        self.cur_module(),
                        tid,
                        slot,
                        si,
                        false,
                    ),
                    self.cur_module(),
                    tid,
                    sd.module,
                    gid,
                );
                self.ast_mut().set_type(tid, ct);
            }
        }
    }
}
