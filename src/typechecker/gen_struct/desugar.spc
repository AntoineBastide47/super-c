// Generative struct discovery, unrolling, and package rewriting.
import typechecker::gen_struct::core as *;
import typechecker::gen_struct::soa as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;
import graph::items as gitems;
import typechecker::typechecker as tc;
import utils::errors as diag;

pub(module) fn subst_pub_ty(p: &mut loader::Package, t: TypeId, gp: *const DefId, ga: *const TypeId, gn: i32) TypeId {
    if t == TYPE_NONE || t == TYPE_ERROR || gn <= 0 {
        return t;
    }
    let y = tt_get(p, t);
    if y.concrete {
        return t;
    }
    if y.kind == TypeKind::TYPE_GENERIC {
        for k in 0..gn {
            let g0 = unsafe gp[k as usize];
            if g0.module == y.module && g0.node == y.as_data.decl {
                return unsafe ga[k as usize];
            }
        }
        return t;
    }
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
        let ne = subst_pub_ty(p, y.as_data.elem, gp, ga, gn);
        if ne == y.as_data.elem {
            return t;
        }
        let mut ny = y;
        ny.as_data.elem = ne;
        ny.concrete = tt_get(p, ne).concrete;
        return p.tt.deref_mut().get_mut().intern_g(ny);
    }
    if y.arr_like() {
        let ne = subst_pub_ty(p, y.as_data.arr.elem, gp, ga, gn);
        let nl = if y.arr_sym() {
            subst_pub_ty(p, y.as_data.arr.len, gp, ga, gn)
        } else {
            y.as_data.arr.len
        };
        if ne == y.as_data.arr.elem && nl == y.as_data.arr.len {
            return t;
        }
        if y.arr_sym() {
            return p.tt.deref_mut().get_mut().intern_array_g(y.kind, ne, nl);
        }
        let mut ny = y;
        ny.as_data.arr.elem = ne;
        ny.concrete = tt_get(p, ne).concrete;
        return p.tt.deref_mut().get_mut().intern_g(ny);
    }
    if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
        let it = tt_inst(p, y.as_data.inst);
        let mut na = [TYPE_NONE; 8];
        let mut chg = false;
        for k in 0..it.n {
            let a0 = it.args[k as usize];
            let a1 = subst_pub_ty(p, a0, gp, ga, gn);
            na[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if !chg {
            return t;
        }
        let g = p.tt.deref_mut().get_mut();
        if y.kind == TypeKind::TYPE_INSTANCE {
            return g.intern_instance_g(it.module, it.decl, na[0..it.n as usize]);
        }
        if y.kind == TypeKind::TYPE_DYN {
            return g.intern_dyn_g(it.module, it.decl, na[0..it.n as usize], y.qualifier);
        }
        return g.intern_assoc_g(it.module, it.decl, na[0..it.n as usize]);
    }
    if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let mut nit = tt_inst(p, y.as_data.inst);
        let mut chg = false;
        for k in 0..nit.n {
            let a0 = nit.args[k as usize];
            let a1 = subst_pub_ty(p, a0, gp, ga, gn);
            nit.args[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if !chg {
            return t;
        }
        return p.tt.deref_mut().get_mut().intern_sig_g(&nit, y.qualifier);
    }
    return t;
}

fn deep_remap_ty(p: &mut loader::Package, t: TypeId, memo: &mut Vector<TypeId>) TypeId {
    if t == TYPE_NONE || t == TYPE_ERROR {
        return t;
    }
    let ti = t as usize;
    if ti < memo.len() {
        let cached = memo[ti];
        if cached != TYPE_NONE {
            return cached;
        }
    }
    let direct = p.gen_ty_of(t);
    if direct != TYPE_NONE {
        if ti >= memo.len() {
            memo.resize_default(p.tt.deref().get_ref().len().max(ti + 1));
        }
        memo[ti] = direct;
        return direct;
    }
    let y = tt_get(p, t);
    let mut res = t;
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
        let ne = deep_remap_ty(p, y.as_data.elem, memo);
        if ne != y.as_data.elem {
            let mut ny = y;
            ny.as_data.elem = ne;
            res = p.tt.deref_mut().get_mut().intern_g(ny);
        }
    } else if y.arr_like() {
        let ne = deep_remap_ty(p, y.as_data.arr.elem, memo);
        let nl = if y.arr_sym() {
            deep_remap_ty(p, y.as_data.arr.len, memo)
        } else {
            y.as_data.arr.len
        };
        if ne != y.as_data.arr.elem || nl != y.as_data.arr.len {
            if y.arr_sym() {
                res = p.tt.deref_mut().get_mut().intern_array_g(y.kind, ne, nl);
            } else {
                let mut ny = y;
                ny.as_data.arr.elem = ne;
                res = p.tt.deref_mut().get_mut().intern_g(ny);
            }
        }
    } else if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
        let it = tt_inst(p, y.as_data.inst);
        let mut na = [TYPE_NONE; 8];
        let mut chg = false;
        for k in 0..it.n {
            let a0 = it.args[k as usize];
            let a1 = deep_remap_ty(p, a0, memo);
            na[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if chg {
            let g = p.tt.deref_mut().get_mut();
            res = if y.kind == TypeKind::TYPE_INSTANCE {
                g.intern_instance_g(it.module, it.decl, na[0..it.n as usize])
            } else if y.kind == TypeKind::TYPE_DYN {
                g.intern_dyn_g(it.module, it.decl, na[0..it.n as usize], y.qualifier)
            } else {
                g.intern_assoc_g(it.module, it.decl, na[0..it.n as usize])
            };
            let direct2 = p.gen_ty_of(res);
            if direct2 != TYPE_NONE {
                res = direct2;
            }
        }
    } else if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let mut nit = tt_inst(p, y.as_data.inst);
        let mut chg = false;
        for k in 0..nit.n {
            let a0 = nit.args[k as usize];
            let a1 = deep_remap_ty(p, a0, memo);
            nit.args[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if chg {
            res = p.tt.deref_mut().get_mut().intern_sig_g(&nit, y.qualifier);
        }
    } else if y.kind == TypeKind::TYPE_FIELD_PROJECTION {
        let no = deep_remap_ty(p, y.as_data.proj.owner, memo);
        if no != y.as_data.proj.owner {
            let mut ny = y;
            ny.as_data.proj.owner = no;
            res = p.tt.deref_mut().get_mut().intern_g(ny);
        }
    }
    if ti >= memo.len() {
        memo.resize_default(p.tt.deref().get_ref().len().max(ti + 1));
    }
    memo[ti] = res;
    return res;
}

fn pick_home_mod(p: &loader::Package, orig_ty: TypeId) ModuleId {
    let rm = p.root_module as ModuleId;
    let y = tt_get(p, orig_ty);
    if y.kind == TypeKind::TYPE_INSTANCE {
        let it = tt_inst(p, y.as_data.inst);
        let h = p.instance_home_in(rm, &it);
        if is_user_mod(p, h) {
            return h;
        }
        return pick(is_user_mod(p, it.module), it.module, rm);
    }
    return pick(is_user_mod(p, y.module), y.module, rm);
}

fn type_ast_has_lifetime(a: &Ast, id: NodeId) bool {
    if id == NODE_NONE || !a.valid(id) {
        return false;
    }
    let nd = *a.at_const(id);
    switch nd.kind {
        NODE_LIFETIME => {
            return true;
        },
        NODE_REFERENCE_TYPE | NODE_SLICE_TYPE | NODE_POINTER_TYPE | NODE_DYN_TYPE => {
            return nd.as_data.indirect_type.lifetime != NODE_NONE || type_ast_has_lifetime(
                a,
                nd.as_data.indirect_type.ty,
            );
        },
        NODE_ARRAY_TYPE => {
            return type_ast_has_lifetime(a, nd.as_data.array_type.element);
        },
        NODE_TYPE_PATH | NODE_TUPLE_TYPE => {
            let ls = pick(
                nd.kind == NodeKind::NODE_TYPE_PATH,
                nd.as_data.type_path.args,
                nd.as_data.array_literal.elements,
            );
            for i in 0..ls.len {
                if type_ast_has_lifetime(a, a.list(ls)[i as usize]) {
                    return true;
                }
            }
            return false;
        },
        NODE_FUNCTION_TYPE => {
            let ft = nd.as_fn_type();
            for i in 0..ft.params.len {
                if type_ast_has_lifetime(a, a.list(ft.params)[i as usize]) {
                    return true;
                }
            }
            for i in 0..ft.returns.len {
                if type_ast_has_lifetime(a, a.list(ft.returns)[i as usize]) {
                    return true;
                }
            }
            return false;
        },
        _ => {
            return false;
        },
    }
}

fn flush_errs(p: &loader::Package, m: ModuleId, errs: &mut diag::Errors, first_err: *mut String) bool {
    if !errs.has_errors() {
        return true;
    }
    errs.finalize(&p.modules[m as usize].source, &p.modules[m as usize].file);
    errs.log();
    if first_err != null && errs.rendered_errors.len() != 0 {
        // Safety: `first_err` is non-null and points to caller-owned error output.
        let fe = unsafe &mut *first_err;
        if fe.len() == 0 {
            *fe = errs.rendered_errors.at(0).clone();
        }
    }
    return false;
}

pub(module) fn append_top_item(p: &mut loader::Package, m: ModuleId, item: NodeId) {
    let ast = p.modules[m as usize].ast.get_mut();
    let root = ast.root;
    let old = ast.at_const(root).as_data.program.items;
    let saved_sink = ast.sink_body;
    ast.sink_body = false;
    let mk = ast.mark();
    for i in 0..old.len {
        ast.push(ast.list(old)[i as usize]);
    }
    ast.push(item);
    ast.at(root).as_data.program.items = ast.commit(mk);
    ast.sink_body = saved_sink;
}

fn collect_gen_tmpl_exts(p: &mut loader::Package) Vector<DefId> {
    let mut exts = Vector::<DefId>::new();
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.modules[m].ast.get_ref();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let id = a.list(items)[i as usize];
            if a.at_const(id).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let td = a.resolution_def(a.ext(id).extend_def.target_type);
            if td.node == NODE_NONE {
                continue;
            }
            let ta = p.module_ast_const(td.module);
            if a.ext_extend(id).is_generative || ta.at_const(td.node).kind == NodeKind::NODE_STRUCT && ta.ext_agg(
                td.node,
            ).is_generative {
                p.gen_tmpl_exts.insert(m as u64 << 32 | id as u64);
                exts.push(DefId { module: m as ModuleId, node: id });
            }
        }
    }
    return exts;
}

fn mono_target_def(a: &Ast, node: NodeId) DefId {
    if let Some(ci_v) = a.call_info.get(&node) {
        return DefId { module: (*ci_v >> 40) as ModuleId, node: (*ci_v >> 8 & 0xFFFFFFFFu64) as NodeId };
    }
    return a.resolution_def(node);
}

const fn clear_mono_slot(a: &mut Ast, node: NodeId) {
    if (node & NODE_BODY) != 0 {
        let k = (node & NODE_BODY_MASK) as usize;
        if k < a.b.mono_at.len() {
            a.b.mono_at[k] = 0;
        }
    } else if node as usize < a.mono_at.len() {
        a.mono_at[node as usize] = 0;
    }
}

fn call_info_mono_use(
    p: &loader::Package,
    a: &Ast,
    call_node: NodeId,
    ci_v: u64,
    out_def: &mut DefId,
    out_mu: &mut MonoUse,
) bool {
    let tgt = DefId { module: (ci_v >> 40) as ModuleId, node: (ci_v >> 8 & 0xFFFFFFFFu64) as NodeId };
    if tgt.node == NODE_NONE || tgt.module as usize >= p.modules.len() || !p.modules[tgt.module as usize].has_ast {
        return false;
    }
    let cn = a.at_const(call_node);
    if cn.kind != NodeKind::NODE_CALL {
        return false;
    }
    let callee_id = cn.as_data.call.callee;
    if callee_id == NODE_NONE || a.at_const(callee_id).kind != NodeKind::NODE_MEMBER {
        return false;
    }
    let mut rty = a.type_of(a.at_const(callee_id).as_data.member.object);
    if rty == TYPE_NONE {
        return false;
    }
    let mut ry = tt_get(p, rty);
    if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
        rty = ry.as_data.elem;
        if rty == TYPE_NONE {
            return false;
        }
        ry = tt_get(p, rty);
    }
    if ry.kind != TypeKind::TYPE_INSTANCE {
        return false;
    }
    let it = tt_inst(p, ry.as_data.inst);
    let mut u = MonoUse { node: call_node, args: [TYPE_NONE; 8], n: 0 };
    for k in 0..it.n {
        if u.n < 8 {
            u.args[u.n as usize] = it.args[k as usize];
            u.n += 1;
        }
    }
    let ms = a.mono_slot(call_node);
    if ms != 0 {
        let own = *a.mono.at((ms - 1) as usize);
        let mut gp_tmp: [NodeId; 8] = [NODE_NONE; 8];
        let ng_tot = p.modules[tgt.module as usize].ast.get_ref().fn_enclosing_generics(tgt.node, &mut gp_tmp);
        if u.n as u32 + own.n as u32 == ng_tot {
            for k in 0..own.n {
                if u.n < 8 {
                    u.args[u.n as usize] = own.args[k as usize];
                    u.n += 1;
                }
            }
        }
    }
    if u.n == 0 {
        return false;
    }
    *out_def = tgt;
    *out_mu = u;
    return true;
}

// Sorted source byte span `[start, end]` of a function or method used to map call/mono sites
// back to their enclosing function during transitive generative-type discovery.
struct FnSpanEntry {
    start: u32,
    end: u32,
    node: NodeId,
}

// Per-module lazy cache built on demand by `discover_transitive` so repeated monomorphization
// worklist pops avoid re-scanning AST tables, `Free::free` methods, and call sites.
struct ModDiscCache {
    gen_tys_ready: bool,
    gen_tys: Vector<TypeId>, // Non-concrete types in this module mentioning a generative struct
    free_ready: bool,
    free_by_decl: Map<NodeId, Vector<NodeId>>, // Struct decl -> its `extend T as Free { fn free }`
    calls_ready: bool,
    calls_by_fn: Map<NodeId, Vector<u32>>, // Enclosing fn -> indices into `call_defs`/`call_mus`
    call_defs: Vector<DefId>,
    call_mus: Vector<MonoUse>,
}

extend ModDiscCache {
    pub(module) fn new() ModDiscCache {
        return ModDiscCache {
            gen_tys_ready: false,
            gen_tys: Vector::<TypeId>::new(),
            free_ready: false,
            free_by_decl: Map::<NodeId, Vector<NodeId>>::new(),
            calls_ready: false,
            calls_by_fn: Map::<NodeId, Vector<u32>>::new(),
            call_defs: Vector::<DefId>::new(),
            call_mus: Vector::<MonoUse>::new(),
        };
    }
}

fn decl_mentions_gen(
    p: &loader::Package,
    dm: ModuleId,
    dn: NodeId,
    ty_cache: &mut Vector<u8>,
    decl_cache: &mut Map<u64, u8>,
) bool {
    if dn == NODE_NONE || dm as usize >= p.modules.len() || !p.modules[dm as usize].has_ast {
        return false;
    }
    let key = dm as u64 << 32 | dn as u64;
    if let Some(v) = decl_cache.get(&key) {
        return *v == 2;
    }
    decl_cache.insert(key, 1);
    let da = p.modules[dm as usize].ast.get_ref();
    if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
        return false;
    }
    let agg = da.ext_agg(dn);
    if agg.is_generative {
        decl_cache.insert(key, 2);
        return true;
    }
    for fi in 0..agg.members.len {
        let fid = da.list(agg.members)[fi as usize];
        if da.at_const(fid).kind == NodeKind::NODE_FIELD {
            let ft = da.type_of(fid);
            if ty_mentions_gen(p, ft, ty_cache, decl_cache) {
                decl_cache.insert(key, 2);
                return true;
            }
        }
    }
    return false;
}

fn ty_mentions_gen(p: &loader::Package, t: TypeId, ty_cache: &mut Vector<u8>, decl_cache: &mut Map<u64, u8>) bool {
    if t == TYPE_NONE || t == TYPE_ERROR {
        return false;
    }
    let g_len = p.tt.deref().get_ref().len();
    if t as usize >= g_len {
        return false;
    }
    if ty_cache.len() < g_len {
        ty_cache.resize_default(g_len);
    }
    let c = ty_cache[t as usize];
    if c != 0 {
        return c == 2;
    }
    ty_cache[t as usize] = 1;
    let y = tt_get(p, t);
    let mut res = false;
    if y.kind == TypeKind::TYPE_STRUCT {
        res = decl_mentions_gen(p, y.module, y.as_data.decl, ty_cache, decl_cache);
    } else if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
        let it = tt_inst(p, y.as_data.inst);
        if y.kind == TypeKind::TYPE_INSTANCE && decl_mentions_gen(p, it.module, it.decl, ty_cache, decl_cache) {
            res = true;
        } else {
            for k in 0..it.n {
                if ty_mentions_gen(p, it.args[k as usize], ty_cache, decl_cache) {
                    res = true;
                    break;
                }
            }
        }
    } else if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
        res = ty_mentions_gen(p, y.as_data.elem, ty_cache, decl_cache);
    } else if y.arr_like() {
        res = ty_mentions_gen(p, y.as_data.arr.elem, ty_cache, decl_cache);
    } else if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let it = tt_inst(p, y.as_data.inst);
        for k in 0..it.n {
            if ty_mentions_gen(p, it.args[k as usize], ty_cache, decl_cache) {
                res = true;
                break;
            }
        }
    }
    ty_cache[t as usize] = if res {
        2
    } else {
        1
    };
    return res;
}

fn disc_fn_span(ca: &Ast, fid: NodeId) FnSpanEntry {
    let mut sp = ca.at_const(fid).span;
    if ca.at_const(fid).kind == NodeKind::NODE_FUNCTION {
        let bnode = ca.ext(fid).function.body;
        if bnode != NODE_NONE && bnode != NODE_BODY_MASK {
            let bsp = ca.at_const(bnode).span;
            if bsp.end > sp.end {
                sp.end = bsp.end;
            }
        }
    }
    return FnSpanEntry { start: sp.start, end: sp.end, node: fid };
}

const fn disc_find_enclosing_fn(spans: &Vector<FnSpanEntry>, ns: tok::Span) NodeId {
    if spans.len() == 0 {
        return NODE_NONE;
    }
    let mut lo: usize = 0;
    let mut hi: usize = spans.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if spans.at(mid).start <= ns.start {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return NODE_NONE;
    }
    let e = spans.at(lo - 1);
    if ns.start >= e.start && ns.end <= e.end {
        return e.node;
    }
    return NODE_NONE;
}

fn ensure_mod_free_fns(p: &loader::Package, dm: ModuleId, mc: &mut ModDiscCache) {
    if mc.free_ready {
        return;
    }
    mc.free_ready = true;
    let da = p.modules[dm as usize].ast.get_ref();
    let items = da.at_const(da.root).as_data.program.items;
    let src = p.modules[dm as usize].source.as_str();
    for item_i in 0..items.len {
        let eid = da.list(items)[item_i as usize];
        if da.at_const(eid).kind != NodeKind::NODE_EXTEND {
            continue;
        }
        let ed = da.ext_extend(eid);
        if ed.interface_type == NODE_NONE {
            continue;
        }
        let td = da.resolution_def(ed.target_type);
        if td.module != dm || td.node == NODE_NONE {
            continue;
        }
        for mi in 0..ed.items.len {
            let mid = da.list(ed.items)[mi as usize];
            if da.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let mn = da.ext_name(mid);
            let ms = da.at_const(mn).as_data.name.text;
            if src.slice(ms.start as usize, ms.end as usize) == "free" {
                if let Some(v) = mc.free_by_decl.get_mut(&td.node) {
                    v.push(mid);
                } else {
                    let mut v = Vector::<NodeId>::new();
                    v.push(mid);
                    mc.free_by_decl.insert(td.node, v);
                }
            }
        }
    }
}

fn ensure_mod_gen_tys(
    p: &loader::Package,
    m: ModuleId,
    mc: &mut ModDiscCache,
    ty_cache: &mut Vector<u8>,
    decl_cache: &mut Map<u64, u8>,
) {
    if mc.gen_tys_ready {
        return;
    }
    mc.gen_tys_ready = true;
    let ca = p.modules[m as usize].ast.get_ref();
    let mut seen = Set::<TypeId>::new();
    for i in 0..ca.types.len() {
        let t = *ca.types.at(i);
        if t != TYPE_NONE && !seen.contains(&t) {
            seen.insert(t);
            if !tt_get(p, t).concrete && ty_mentions_gen(p, t, ty_cache, decl_cache) {
                mc.gen_tys.push(t);
            }
        }
    }
    for i in 0..ca.b.types.len() {
        let t = *ca.b.types.at(i);
        if t != TYPE_NONE && !seen.contains(&t) {
            seen.insert(t);
            if !tt_get(p, t).concrete && ty_mentions_gen(p, t, ty_cache, decl_cache) {
                mc.gen_tys.push(t);
            }
        }
    }
}

fn ensure_mod_calls(p: &loader::Package, m: ModuleId, mc: &mut ModDiscCache) {
    if mc.calls_ready {
        return;
    }
    mc.calls_ready = true;
    let ca = p.modules[m as usize].ast.get_ref();
    let items = ca.at_const(ca.root).as_data.program.items;
    let mut spans = Vector::<FnSpanEntry>::new();
    for item_i in 0..items.len {
        let id = ca.list(items)[item_i as usize];
        let k = ca.at_const(id).kind;
        if k == NodeKind::NODE_FUNCTION {
            let e = disc_fn_span(ca, id);
            if e.end > e.start {
                spans.push(e);
            }
        } else if k == NodeKind::NODE_EXTEND {
            let ed = ca.ext_extend(id);
            for mi in 0..ed.items.len {
                let mid = ca.list(ed.items)[mi as usize];
                if ca.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                    let e = disc_fn_span(ca, mid);
                    if e.end > e.start {
                        spans.push(e);
                    }
                }
            }
        } else if k == NodeKind::NODE_INTERFACE {
            let idf = ca.ext(id).interface_def;
            for mi in 0..idf.items.len {
                let mid = ca.list(idf.items)[mi as usize];
                if ca.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                    let e = disc_fn_span(ca, mid);
                    if e.end > e.start {
                        spans.push(e);
                    }
                }
            }
        }
    }
    for i in 1..spans.len() {
        let key = *spans.at(i);
        let mut j = i;
        while j > 0 && spans.at(j - 1).start > key.start {
            spans.set(j, *spans.at(j - 1));
            j -= 1;
        }
        spans.set(j, key);
    }
    if spans.len() == 0 {
        return;
    }
    for i in 0..ca.mono.len() {
        let u2 = *ca.mono.at(i);
        if u2.n == 0 {
            continue;
        }
        let fn_id = disc_find_enclosing_fn(&spans, ca.at_const(u2.node).span);
        if fn_id == NODE_NONE {
            continue;
        }
        let tgt2 = mono_target_def(ca, u2.node);
        if tgt2.node == NODE_NONE {
            continue;
        }
        let cidx = mc.call_defs.len() as u32;
        mc.call_defs.push(tgt2);
        mc.call_mus.push(u2);
        if let Some(v) = mc.calls_by_fn.get_mut(&fn_id) {
            v.push(cidx);
        } else {
            let mut v = Vector::<u32>::new();
            v.push(cidx);
            mc.calls_by_fn.insert(fn_id, v);
        }
    }
    for ck in ca.call_info.keys() {
        let cid = *ck;
        let fn_id = disc_find_enclosing_fn(&spans, ca.at_const(cid).span);
        if fn_id == NODE_NONE {
            continue;
        }
        if let Some(vp) = ca.call_info.get(ck) {
            let mut tgt2 = DefId { module: 0, node: NODE_NONE };
            let mut u2 = MonoUse { node: NODE_NONE, args: [TYPE_NONE; 8], n: 0 };
            if call_info_mono_use(p, ca, cid, *vp, &mut tgt2, &mut u2) {
                let cidx = mc.call_defs.len() as u32;
                mc.call_defs.push(tgt2);
                mc.call_mus.push(u2);
                if let Some(v) = mc.calls_by_fn.get_mut(&fn_id) {
                    v.push(cidx);
                } else {
                    let mut v = Vector::<u32>::new();
                    v.push(cidx);
                    mc.calls_by_fn.insert(fn_id, v);
                }
            }
        }
    }
}

// Transitively instantiate all concrete generative struct types reachable through generic
// calls, `call_info` method dispatches, struct fields, and `Free::free` impls.
// Prunes to modules that can reach a generative type, seeds from concrete `MonoUse` sites and
// newly interned `TYPE_INSTANCE` entries since `prev_tt_len`, then runs a bounded BFS
// (`<= 131072` pops) substituting into `Package.tt` for `discover_new_gen_tys`.
fn discover_transitive(
    p: &mut loader::Package,
    visited_mono: &mut Set<u64>,
    round: u32,
    modified_mods: &Set<ModuleId>,
    prev_tt_len: &mut usize,
) {
    let mut ty_cache = Vector::<u8>::new();
    let mut decl_cache = Map::<u64, u8>::new();
    let nmods = p.modules.len();
    let mut mod_caches = Vector::<ModDiscCache>::with_capacity(nmods);
    for _ in 0..nmods {
        mod_caches.push(ModDiscCache::new());
    }
    // Compute which modules directly mention a non-concrete generative type or can transitively
    // call into one via `mono`/`call_info` edges so unrelated stdlib calls cannot crowd the BFS.
    let mut mod_reaches_gen = Vector::<bool>::with_capacity(nmods);
    for m in 0..nmods {
        if p.modules[m].has_ast {
            ensure_mod_gen_tys(p, m as ModuleId, mod_caches.index_mut(m), &mut ty_cache, &mut decl_cache);
            mod_reaches_gen.push(mod_caches.at(m).gen_tys.len() != 0);
        } else {
            mod_reaches_gen.push(false);
        }
    }
    for _pass in 0..nmods {
        let mut changed = false;
        for m in 0..nmods {
            if mod_reaches_gen[m] || !p.modules[m].has_ast {
                continue;
            }
            let a = p.modules[m].ast.get_ref();
            let mut reaches = false;
            for i in 0..a.mono.len() {
                let u = *a.mono.at(i);
                if u.n == 0 {
                    continue;
                }
                let tgt = mono_target_def(a, u.node);
                if tgt.node != NODE_NONE && tgt.module as usize < nmods && mod_reaches_gen[tgt.module as usize] {
                    reaches = true;
                    break;
                }
            }
            if !reaches {
                for ck in a.call_info.keys() {
                    if let Some(vp) = a.call_info.get(ck) {
                        let dm = (*vp >> 40) as usize;
                        if dm < nmods && mod_reaches_gen[dm] {
                            reaches = true;
                            break;
                        }
                    }
                }
            }
            if reaches {
                mod_reaches_gen[m] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut work_def = Vector::<DefId>::new();
    let mut work_mu = Vector::<MonoUse>::new();
    // Seed worklist from concrete `mono` and `call_info` sites in user (or newly modified) modules.
    for m in 0..nmods {
        if !is_user_mod(p, m as ModuleId) {
            continue;
        }
        if round > 0 && !modified_mods.contains(&(m as ModuleId)) {
            continue;
        }
        let a = p.modules[m].ast.get_ref();
        for i in 0..a.mono.len() {
            let u = *a.mono.at(i);
            if u.n == 0 {
                continue;
            }
            let tgt = mono_target_def(a, u.node);
            if tgt.node == NODE_NONE || tgt.module as usize >= nmods || !mod_reaches_gen[tgt.module as usize] || !p.modules[tgt.module as usize].has_ast {
                continue;
            }
            if p.modules[tgt.module as usize].ast.get_ref().at_const(tgt.node).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let mut concrete = true;
            let mut h: u64 = (tgt.module as u64).wrapping_mul(1099511628211u64) ^ tgt.node as u64;
            for k in 0..u.n {
                let arg = u.args[k as usize];
                if arg == TYPE_NONE || !tt_get(p, arg).concrete {
                    concrete = false;
                    break;
                }
                h = (h ^ arg as u64).wrapping_mul(1099511628211u64);
            }
            if concrete && !visited_mono.contains(&h) {
                visited_mono.insert(h);
                work_def.push(tgt);
                work_mu.push(u);
            }
        }
        for ck in a.call_info.keys() {
            if let Some(vp) = a.call_info.get(ck) {
                let ci_v = *vp;
                let dm = (ci_v >> 40) as usize;
                if dm >= nmods || !mod_reaches_gen[dm] {
                    continue;
                }
                let mut tgt = DefId { module: 0, node: NODE_NONE };
                let mut u = MonoUse { node: NODE_NONE, args: [TYPE_NONE; 8], n: 0 };
                if !call_info_mono_use(p, a, *ck, ci_v, &mut tgt, &mut u) {
                    continue;
                }
                let mut concrete = true;
                let mut h: u64 = (tgt.module as u64).wrapping_mul(1099511628211u64) ^ tgt.node as u64;
                for k in 0..u.n {
                    let arg = u.args[k as usize];
                    if arg == TYPE_NONE || !tt_get(p, arg).concrete {
                        concrete = false;
                        break;
                    }
                    h = (h ^ arg as u64).wrapping_mul(1099511628211u64);
                }
                if concrete && !visited_mono.contains(&h) {
                    visited_mono.insert(h);
                    work_def.push(tgt);
                    work_mu.push(u);
                }
            }
        }
    }
    // Inspect newly interned concrete `TYPE_INSTANCE`s whose fields or `Free::free` mention generative types.
    let mut inst_tys = Vector::<TypeId>::new();
    {
        let g = p.tt.deref().get_ref();
        let tid_start = if *prev_tt_len > 1 {
            *prev_tt_len
        } else {
            1
        };
        for tid in tid_start..g.len() {
            let y = *g.at(tid);
            if y.kind == TypeKind::TYPE_INSTANCE && y.concrete {
                inst_tys.push(tid as TypeId);
            }
        }
        *prev_tt_len = g.len();
    }
    for ii in 0..inst_tys.len() {
        let t = inst_tys[ii];
        let y = tt_get(p, t);
        let it = tt_inst(p, y.as_data.inst);
        let dm = it.module;
        let dn = it.decl;
        if dm as usize >= p.modules.len() || !p.modules[dm as usize].has_ast {
            continue;
        }
        let h: u64 = 0x9E3779B97F4A7C15u64 ^ (t as u64).wrapping_mul(1099511628211u64);
        if visited_mono.contains(&h) {
            continue;
        }
        visited_mono.insert(h);
        if !decl_mentions_gen(p, dm, dn, &mut ty_cache, &mut decl_cache) {
            continue;
        }
        let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
        let mut ga = [TYPE_NONE; 8];
        let mut gn: i32 = 0;
        let mut ftys = Vector::<TypeId>::new();
        {
            let da = p.modules[dm as usize].ast.get_ref();
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT || da.ext_agg(dn).is_generative {
                continue;
            }
            let agg = da.ext_agg(dn);
            while gn < agg.generics.len as i32 && gn < it.n as i32 && gn < 8 {
                gp[gn as usize] = DefId { module: dm, node: da.list(agg.generics)[gn as usize] };
                ga[gn as usize] = it.args[gn as usize];
                gn += 1;
            }
            for fi in 0..agg.members.len {
                let fid = da.list(agg.members)[fi as usize];
                if da.at_const(fid).kind == NodeKind::NODE_FIELD {
                    let ft = da.type_of(fid);
                    if ft != TYPE_NONE && !tt_get(p, ft).concrete && ty_mentions_gen(
                        p,
                        ft,
                        &mut ty_cache,
                        &mut decl_cache,
                    ) {
                        ftys.push(ft);
                    }
                }
            }
        }
        for fi in 0..ftys.len() {
            let _ = subst_pub_ty(p, ftys[fi], &gp[0], &ga[0], gn);
        }
        ensure_mod_free_fns(p, dm, mod_caches.index_mut(dm as usize));
        if let Some(free_fns) = mod_caches.at(dm as usize).free_by_decl.get(&dn) {
            for fi in 0..free_fns.len() {
                let mid = *free_fns.at(fi);
                let tgt_f = DefId { module: dm, node: mid };
                let mut hf: u64 = (tgt_f.module as u64).wrapping_mul(1099511628211u64) ^ tgt_f.node as u64;
                let mut u_f = MonoUse { node: mid, args: [TYPE_NONE; 8], n: it.n };
                for k in 0..it.n {
                    let a_k = it.args[k as usize];
                    u_f.args[k as usize] = a_k;
                    hf = (hf ^ a_k as u64).wrapping_mul(1099511628211u64);
                }
                if !visited_mono.contains(&hf) {
                    visited_mono.insert(hf);
                    work_def.push(tgt_f);
                    work_mu.push(u_f);
                }
            }
        }
    }
    // Bounded BFS propagating concrete generic arguments through callee bodies and nested calls.
    let mut wi: usize = 0;
    while wi < work_mu.len() && wi < 131072 {
        let tgt = *work_def.at(wi);
        let u = *work_mu.at(wi);
        wi += 1;
        if tgt.module as usize >= nmods || !p.modules[tgt.module as usize].has_ast {
            continue;
        }
        let mut gp_nodes: [NodeId; 8] = [NODE_NONE; 8];
        let ng = p.modules[tgt.module as usize].ast.get_ref().fn_enclosing_generics(tgt.node, &mut gp_nodes);
        if ng == 0 {
            continue;
        }
        let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
        let mut ga = [TYPE_NONE; 8];
        let mut gn: i32 = 0;
        while gn < ng as i32 && gn < u.n as i32 && gn < 8 {
            gp[gn as usize] = DefId { module: tgt.module, node: gp_nodes[gn as usize] };
            ga[gn as usize] = u.args[gn as usize];
            gn += 1;
        }
        let tm = tgt.module as usize;
        ensure_mod_gen_tys(p, tgt.module, mod_caches.index_mut(tm), &mut ty_cache, &mut decl_cache);
        ensure_mod_calls(p, tgt.module, mod_caches.index_mut(tm));
        let ngt = mod_caches.at(tm).gen_tys.len();
        for i in 0..ngt {
            let gt = mod_caches.at(tm).gen_tys[i];
            let _ = subst_pub_ty(p, gt, &gp[0], &ga[0], gn);
        }
        if let Some(cidxs) = mod_caches.at(tm).calls_by_fn.get(&tgt.node) {
            let nc = cidxs.len();
            for i in 0..nc {
                let cidx = (*cidxs.at(i)) as usize;
                let tgt2 = *mod_caches.at(tm).call_defs.at(cidx);
                if tgt2.module as usize >= nmods || !mod_reaches_gen[tgt2.module as usize] {
                    continue;
                }
                let u2 = *mod_caches.at(tm).call_mus.at(cidx);
                let mut su = MonoUse { node: u2.node, args: [TYPE_NONE; 8], n: u2.n };
                let mut concrete = true;
                let mut h2: u64 = (tgt2.module as u64).wrapping_mul(1099511628211u64) ^ tgt2.node as u64;
                for k in 0..u2.n {
                    let raw_a = u2.args[k as usize];
                    let sa = if raw_a != TYPE_NONE {
                        subst_pub_ty(p, raw_a, &gp[0], &ga[0], gn)
                    } else {
                        TYPE_NONE
                    };
                    if sa == TYPE_NONE || !tt_get(p, sa).concrete {
                        concrete = false;
                        break;
                    }
                    su.args[k as usize] = sa;
                    h2 = (h2 ^ sa as u64).wrapping_mul(1099511628211u64);
                }
                if concrete && !visited_mono.contains(&h2) {
                    visited_mono.insert(h2);
                    work_def.push(tgt2);
                    work_mu.push(su);
                }
            }
        }
    }
}

fn discover_new_gen_tys(p: &loader::Package) Vector<TypeId> {
    let mut found = Vector::<TypeId>::new();
    let g = p.tt.deref().get_ref();
    for tid in 1..g.len() {
        let t = tid as TypeId;
        if p.gen_ty_of(t) != TYPE_NONE {
            continue;
        }
        let y = *g.at(tid);
        if y.kind == TypeKind::TYPE_INSTANCE && y.concrete {
            let it = *g.instance(y.as_data.inst as usize);
            let da = p.module_ast_const(it.module);
            if da.at_const(it.decl).kind == NodeKind::NODE_STRUCT && da.ext_agg(it.decl).is_generative {
                found.push(t);
            }
        } else if y.kind == TypeKind::TYPE_STRUCT {
            let da = p.module_ast_const(y.module);
            if da.at_const(y.as_data.decl).kind == NodeKind::NODE_STRUCT && da.ext_agg(y.as_data.decl).is_generative && da.ext(
                y.as_data.decl,
            ).aggregate.generics.len == 0 {
                found.push(t);
            }
        }
    }
    let mut keys = Vector::<String>::with_capacity(found.len());
    for i in 0..found.len() {
        keys.push(canon_ty_str(p, found[i]));
    }
    for i in 1..found.len() {
        let vt = found[i];
        let vk = keys[i].clone();
        let mut j = i;
        while j > 0 && vk.as_str() < keys[j - 1].as_str() {
            found.set(j, found[j - 1]);
            keys.set(j, keys[j - 1].clone());
            j -= 1;
        }
        found.set(j, vt);
        keys.set(j, vk);
    }
    return found;
}

// Synthesized or rewritten item queued for re-typechecking at the end of a `desugar_package` round.
// `origin_mod` and `inst_label` attach "in expansion of ..." diagnostic context on failure.
pub(module) struct PendingCheck {
    pub(module) home_mod: ModuleId,
    pub(module) node: NodeId,
    pub(module) origin_mod: ModuleId,
    pub(module) inst_label: String,
}

fn unroll_user_struct_lits(
    p: &mut loader::Package,
    unrolled: &mut Set<u64>,
    modified_mods: &mut Set<ModuleId>,
    recheck_items: &mut Vector<PendingCheck>,
) bool {
    let mut any = false;
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) || !p.modules[m].ast.get_ref().has_gen_syntax {
            continue;
        }
        let mut mod_inits = Vector::<NodeId>::new();
        let mut items = Vector::<NodeId>::new();
        {
            let a = p.modules[m].ast.get_ref();
            let nb = a.nodes.len();
            for k in 0..a.nnodes() {
                let nid = Ast::nth_id_n(nb, k);
                if a.at_const(nid).kind != NodeKind::NODE_STRUCT_INITIALIZER {
                    continue;
                }
                let fs = a.at_const(nid).as_data.struct_initializer.fields;
                for j in 0..fs.len {
                    let fk = a.at_const(a.list(fs)[j as usize]).kind;
                    if fk == NodeKind::NODE_FIELD_FOR || fk == NodeKind::NODE_FIELD_IF {
                        mod_inits.push(nid);
                        break;
                    }
                }
            }
            if mod_inits.len() == 0 {
                continue;
            }
            let top = a.at_const(a.root).as_data.program.items;
            for i in 0..top.len {
                let id = a.list(top)[i as usize];
                let k = a.at_const(id).kind;
                if k == NodeKind::NODE_FUNCTION && a.ext(id).function.generics.len == 0 && a.ext(id).function.body != NODE_NONE {
                    items.push(id);
                } else if k == NodeKind::NODE_CONST {
                    items.push(id);
                } else if k == NodeKind::NODE_EXTEND && !p.is_gen_tmpl_ext(m as ModuleId, id) && a.ext(id).extend_def.generics.len == 0 {
                    let eits = a.ext(id).extend_def.items;
                    for j in 0..eits.len {
                        let mid = a.list(eits)[j as usize];
                        if a.at_const(mid).kind == NodeKind::NODE_FUNCTION && a.ext(mid).function.generics.len == 0 && a.ext(
                            mid,
                        ).function.body != NODE_NONE {
                            items.push(mid);
                        }
                    }
                }
            }
        }
        for ii in 0..items.len() {
            let item = items[ii];
            let key = m as u64 << 32 | item as u64;
            if unrolled.contains(&key) {
                continue;
            }
            let mut inits = Vector::<NodeId>::new();
            {
                let a = p.modules[m].ast.get_ref();
                let isp = a.at_const(item).span;
                for k in 0..mod_inits.len() {
                    let nsp = a.at_const(mod_inits[k]).span;
                    if nsp.start >= isp.start && nsp.end <= isp.end {
                        inits.push(mod_inits[k]);
                    }
                }
            }
            if inits.len() == 0 {
                continue;
            }
            unrolled.insert(key);
            let p_ptr = p as *mut loader::Package;
            let mut cloner = GenCloner::new(p_ptr, m as ModuleId, m as ModuleId);
            for k in 0..inits.len() {
                let nid = inits[k];
                let old_fs = p.modules[m].ast.get_ref().at_const(nid).as_data.struct_initializer.fields;
                let saved_sink = p.modules[m].ast.get_ref().sink_body;
                p.modules[m].ast.get_mut().sink_body = Ast::in_body(nid);
                let mut flat = Vector::<NodeId>::new();
                cloner.unroll_init_items(old_fs, &mut flat);
                let ast = p.modules[m].ast.get_mut();
                let nl = commit_vec(ast, &flat);
                ast.at(nid).as_data.struct_initializer.fields = nl;
                ast.sink_body = saved_sink;
                ast.grow_sidetables();
            }
            modified_mods.insert(m as ModuleId);
            let cont = p.modules[m].ast.get_ref().container_of(item);
            let check_node = if cont != NODE_NONE && p.modules[m].ast.get_ref().at_const(cont).kind == NodeKind::NODE_EXTEND {
                cont
            } else {
                item
            };
            recheck_items.push(
                PendingCheck {
                    home_mod: m as ModuleId,
                    node: check_node,
                    origin_mod: 0xFFFF,
                    inst_label: String::new(),
                },
            );
            any = true;
        }
    }
    return any;
}

const fn strip_ref_ptr(p: &loader::Package, t0: TypeId) TypeId {
    let mut t = t0;
    while t != TYPE_NONE && t != TYPE_ERROR {
        let y = tt_get(p, t);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            t = y.as_data.elem;
        } else {
            break;
        }
    }
    return t;
}

fn orig_ty_from_mu(p: &mut loader::Package, td: DefId, mu_p: *const MonoUse) TypeId {
    if td.node == NODE_NONE || mu_p == null {
        return TYPE_NONE;
    }
    let mu = unsafe *mu_p;
    let ng = p.module_ast_const(td.module).ext(td.node).aggregate.generics.len;
    if ng == 0 {
        return p.tt.deref_mut().get_mut().intern_g(
            Ty { kind: TYPE_STRUCT, qualifier: 0, concrete: true, module: td.module, as_data: TyAs { decl: td.node } },
        );
    }
    if mu.n >= ng as u8 {
        let mut ta = [TYPE_NONE; 8];
        for ai in 0..ng {
            let arg = mu.args[ai as usize];
            if arg == TYPE_NONE || !tt_get(p, arg).concrete {
                return TYPE_NONE;
            }
            ta[ai as usize] = arg;
        }
        return p.tt.deref_mut().get_mut().intern_instance_g(td.module, td.node, ta[0..ng as usize]);
    }
    return TYPE_NONE;
}

fn gen_ty_if_known(p: &loader::Package, raw: TypeId) TypeId {
    let t = strip_ref_ptr(p, raw);
    return pick(t != TYPE_NONE && p.gen_ty_of(t) != TYPE_NONE, t, TYPE_NONE);
}

// Record of a concrete method synthesized from a generative `extend` block for `inst_ty`
// (`synth_ty` is the post-remap concrete struct type, used to redirect method/operator calls).
struct SynthGenMethod {
    ext_mod: ModuleId,
    ext_node: NodeId,
    inst_ty: TypeId,
    synth_ty: TypeId,
    name: String,
    synth_fn: DefId,
}

const fn find_synth_gen_method(
    list: &Vector<SynthGenMethod>,
    ext_mod: ModuleId,
    ext_node: NodeId,
    inst_ty: TypeId,
    name: str,
) DefId {
    for i in 0..list.len() {
        let e = list.at(i);
        if e.ext_mod == ext_mod && e.ext_node == ext_node && (e.inst_ty == inst_ty || e.synth_ty != TYPE_NONE && e.synth_ty == inst_ty) && e.name.as_str() == name {
            return e.synth_fn;
        }
    }
    return DefId { module: 0, node: NODE_NONE };
}

// Collect call, operator, and sequence-pattern redirects against template extends before
// deep-remapping `Ast.types`, because lookup keys use the pre-remap generative `TypeId`s.
fn rewrite_package(
    p: &mut loader::Package,
    synth_fields: &Map<TypeId, Vector<DefId>>,
    synth_methods: &Vector<SynthGenMethod>,
) {
    let mut ty_memo = Vector::<TypeId>::new();
    ty_memo.resize_default(p.tt.deref().get_ref().len());
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) {
            continue;
        }
        let n_ci_nodes = p.modules[m].ast.get_ref().nnodes();
        let nb = p.modules[m].ast.get_ref().nodes.len();
        let mut call_fixes = Vector::<(NodeId, DefId, u8)>::new();
        let mut op_fixes = Vector::<(NodeId, DefId)>::new();
        let mut redir_mono = Map::<NodeId, DefId>::new();
        let mut cand_calls = Vector::<(NodeId, ModuleId, NodeId, u8, NodeId)>::new();
        {
            let ast_r = p.modules[m].ast.get_ref();
            for ok_k in ast_r.op_method.keys() {
                let nid = *ok_k;
                if let Some(ov) = ast_r.op_method.get(ok_k) {
                    let fmod = (*ov >> 32) as ModuleId;
                    let fdecl = (*ov & 0xFFFFFFFFu64) as NodeId;
                    let ext = p.module_ast_const(fmod).container_of(fdecl);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(fmod, ext) {
                        let nk = ast_r.at_const(nid).kind;
                        let sub = if nk == NodeKind::NODE_BINARY {
                            ast_r.at_const(nid).as_data.binary.left
                        } else if nk == NodeKind::NODE_UNARY {
                            ast_r.at_const(nid).as_data.unary.operand
                        } else if nk == NodeKind::NODE_INDEX {
                            ast_r.at_const(nid).as_data.index.object
                        } else {
                            NODE_NONE
                        };
                        let oty = if sub != NODE_NONE {
                            strip_ref_ptr(p, ast_r.type_of(sub))
                        } else {
                            TYPE_NONE
                        };
                        if oty != TYPE_NONE {
                            let sfn = p.gen_fn_of(fmod, fdecl, oty);
                            if sfn.node != NODE_NONE {
                                op_fixes.push((nid, sfn));
                                redir_mono.insert(nid, sfn);
                            }
                        }
                    }
                }
            }
            for ck in ast_r.call_info.keys() {
                let nid = *ck;
                if ast_r.at_const(nid).kind != NodeKind::NODE_CALL {
                    continue;
                }
                if let Some(ci_v) = ast_r.call_info.get(ck) {
                    let fmod = (*ci_v >> 40) as ModuleId;
                    let fdecl = (*ci_v >> 8 & 0xFFFFFFFFu64) as NodeId;
                    let skip = (*ci_v & 0xFFu64) as u8;
                    let fa = p.module_ast_const(fmod);
                    let ext = fa.container_of(fdecl);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(fmod, ext) {
                        cand_calls.push((nid, fmod, fdecl, skip, ext));
                    }
                }
            }
        }
        for cci in 0..cand_calls.len() {
            let (nid, fmod, fdecl, skip, ext) = *cand_calls.at(cci);
            let td = p.module_ast_const(fmod).resolution_def(p.module_ast_const(fmod).ext(ext).extend_def.target_type);
            let (callee, cn) = {
                let ast_r = p.modules[m].ast.get_ref();
                let c = ast_r.at_const(nid).as_data.call.callee;
                (c, *ast_r.at_const(c))
            };
            let mut orig_ty = {
                let mu = p.modules[m].ast.get_ref().type_args(nid);
                orig_ty_from_mu(p, td, mu)
            };
            if orig_ty == TYPE_NONE {
                let mu = p.modules[m].ast.get_ref().type_args(callee);
                orig_ty = orig_ty_from_mu(p, td, mu);
            }
            if orig_ty == TYPE_NONE && cn.kind == NodeKind::NODE_MEMBER {
                let ob = cn.as_data.member.object;
                if cn.as_member().path {
                    let mu = p.modules[m].ast.get_ref().type_args(ob);
                    orig_ty = orig_ty_from_mu(p, td, mu);
                    if orig_ty == TYPE_NONE {
                        let ast_r = p.modules[m].ast.get_ref();
                        let mut rq = ob;
                        if ast_r.at_const(rq).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                            orig_ty = gen_ty_if_known(p, ast_r.type_of(rq));
                            rq = ast_r.at_const(rq).as_data.specialization.expression;
                        }
                        if orig_ty == TYPE_NONE {
                            orig_ty = gen_ty_if_known(p, ast_r.type_of(rq));
                        }
                    }
                } else {
                    orig_ty = gen_ty_if_known(p, p.modules[m].ast.get_ref().type_of(ob));
                }
            }
            if orig_ty == TYPE_NONE && cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let inner = cn.as_data.specialization.expression;
                let mu = p.modules[m].ast.get_ref().type_args(inner);
                orig_ty = orig_ty_from_mu(p, td, mu);
                if orig_ty == TYPE_NONE {
                    let ast_r = p.modules[m].ast.get_ref();
                    if ast_r.at_const(inner).kind == NodeKind::NODE_MEMBER {
                        orig_ty = gen_ty_if_known(p, ast_r.type_of(ast_r.at_const(inner).as_data.member.object));
                    }
                }
            }
            if orig_ty == TYPE_NONE && td.node != NODE_NONE && p.module_ast_const(td.module).ext(td.node).aggregate.generics.len == 0 {
                orig_ty = p.tt.deref_mut().get_mut().intern_g(
                    Ty {
                        kind: TYPE_STRUCT,
                        qualifier: 0,
                        concrete: true,
                        module: td.module,
                        as_data: TyAs { decl: td.node },
                    },
                );
            }
            if orig_ty != TYPE_NONE {
                let sfn = p.gen_fn_of(fmod, fdecl, orig_ty);
                if sfn.node != NODE_NONE {
                    call_fixes.push((nid, sfn, skip));
                    redir_mono.insert(nid, sfn);
                    redir_mono.insert(callee, sfn);
                    if cn.kind == NodeKind::NODE_MEMBER && cn.as_member().path {
                        redir_mono.insert(cn.as_data.member.object, sfn);
                    } else if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                        let inner = cn.as_data.specialization.expression;
                        redir_mono.insert(inner, sfn);
                        let ast_r = p.modules[m].ast.get_ref();
                        if ast_r.at_const(inner).kind == NodeKind::NODE_MEMBER && ast_r.at_const(inner).as_member().path {
                            redir_mono.insert(ast_r.at_const(inner).as_data.member.object, sfn);
                        }
                    }
                }
            }
        }
        for oi in 0..op_fixes.len() {
            let (nid, sfn) = *op_fixes.at(oi);
            p.modules[m].ast.get_mut().op_method.insert(nid, sfn.module as u64 << 32 | sfn.node as u64);
        }
        let n_seq_pats = p.modules[m].ast.get_ref().seq_pats.len();
        for si in 0..n_seq_pats {
            let sp0 = *p.modules[m].ast.get_ref().seq_pats.at(si);
            let oty = strip_ref_ptr(p, sp0.recv_ty);
            if oty != TYPE_NONE {
                let mut sp1 = sp0;
                let mut changed = false;
                if sp0.len_md.node != NODE_NONE {
                    let ext = p.module_ast_const(sp0.len_md.module).container_of(sp0.len_md.node);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(sp0.len_md.module, ext) {
                        let sfn = p.gen_fn_of(sp0.len_md.module, sp0.len_md.node, oty);
                        if sfn.node != NODE_NONE {
                            sp1.len_md = sfn;
                            changed = true;
                        }
                    }
                }
                if sp0.index_md.node != NODE_NONE {
                    let ext = p.module_ast_const(sp0.index_md.module).container_of(sp0.index_md.node);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(sp0.index_md.module, ext) {
                        let sfn = p.gen_fn_of(sp0.index_md.module, sp0.index_md.node, oty);
                        if sfn.node != NODE_NONE {
                            sp1.index_md = sfn;
                            changed = true;
                        }
                    }
                }
                if sp0.range_md.node != NODE_NONE {
                    let ext = p.module_ast_const(sp0.range_md.module).container_of(sp0.range_md.node);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(sp0.range_md.module, ext) {
                        let sfn = p.gen_fn_of(sp0.range_md.module, sp0.range_md.node, oty);
                        if sfn.node != NODE_NONE {
                            sp1.range_md = sfn;
                            changed = true;
                        }
                    }
                }
                if changed {
                    p.modules[m].ast.get_mut().seq_pats.set(si, sp1);
                }
            }
        }
        let n_mvs = p.modules[m].ast.get_ref().match_views.len();
        for mi in 0..n_mvs {
            let mv0 = *p.modules[m].ast.get_ref().match_views.at(mi);
            let oty = strip_ref_ptr(p, mv0.recv_ty);
            if oty != TYPE_NONE && mv0.view_md.node != NODE_NONE {
                let ext = p.module_ast_const(mv0.view_md.module).container_of(mv0.view_md.node);
                if ext != NODE_NONE && p.is_gen_tmpl_ext(mv0.view_md.module, ext) {
                    let sfn = p.gen_fn_of(mv0.view_md.module, mv0.view_md.node, oty);
                    if sfn.node != NODE_NONE {
                        p.modules[m].ast.get_mut().match_views.index_mut(mi).view_md = sfn;
                    }
                }
            }
        }
        {
            let nmr = p.modules[m].ast.get_ref().gen_method_refs.len();
            for i in 0..nmr {
                let gmr = *p.modules[m].ast.get_ref().gen_method_refs.at(i);
                let msp = p.modules[m].ast.get_ref().at_const(gmr.node).as_data.name.text;
                let mname = String::from(p.modules[m].source.as_str().slice(msp.start as usize, msp.end as usize));
                let sfn = find_synth_gen_method(synth_methods, gmr.ext_mod, gmr.ext_node, gmr.inst_ty, &mname);
                if sfn.node != NODE_NONE {
                    p.modules[m].ast.get_mut().set_resolution_def(gmr.node, sfn);
                    if gmr.call_node != NODE_NONE {
                        let skip: u8 = switch p.modules[m].ast.get_ref().call_info.get(&gmr.call_node) {
                            Some(v) => (*v & 0xFFu64) as u8,
                            None => 0,
                        };
                        call_fixes.push((gmr.call_node, sfn, skip));
                        redir_mono.insert(gmr.call_node, sfn);
                    }
                }
            }
            p.modules[m].ast.get_mut().gen_method_refs.clear();
        }
        for ci in 0..call_fixes.len() {
            let (nid, sfn, skip) = *call_fixes.at(ci);
            let ast = p.modules[m].ast.get_mut();
            ast.call_info.insert(nid, sfn.module as u64 << 40 | sfn.node as u64 << 8 | skip as u64);
            let callee = ast.at_const(nid).as_data.call.callee;
            let cn = *ast.at_const(callee);
            if cn.kind == NodeKind::NODE_MEMBER {
                if cn.as_member().path {
                    ast.set_resolution_def(callee, sfn);
                }
                ast.set_resolution_def(cn.as_data.member.member, sfn);
            } else if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let inner = cn.as_data.specialization.expression;
                ast.set_resolution_def(callee, sfn);
                ast.set_resolution_def(inner, sfn);
                if ast.at_const(inner).kind == NodeKind::NODE_MEMBER {
                    ast.set_resolution_def(ast.at_const(inner).as_data.member.member, sfn);
                }
            } else {
                ast.set_resolution_def(callee, sfn);
            }
        }
        let mut any_ty_remapped = false;
        let nt = p.modules[m].ast.get_ref().types.len();
        for i in 0..nt {
            let t0 = *p.modules[m].ast.get_ref().types.at(i);
            if t0 != TYPE_NONE {
                let t1 = if t0 as usize < ty_memo.len() && ty_memo[t0 as usize] != TYPE_NONE {
                    ty_memo[t0 as usize]
                } else {
                    deep_remap_ty(p, t0, &mut ty_memo)
                };
                if t1 != t0 {
                    p.modules[m].ast.get_mut().types.set(i, t1);
                    any_ty_remapped = true;
                }
            }
        }
        let nbt = p.modules[m].ast.get_ref().b.types.len();
        for i in 0..nbt {
            let t0 = *p.modules[m].ast.get_ref().b.types.at(i);
            if t0 != TYPE_NONE {
                let t1 = if t0 as usize < ty_memo.len() && ty_memo[t0 as usize] != TYPE_NONE {
                    ty_memo[t0 as usize]
                } else {
                    deep_remap_ty(p, t0, &mut ty_memo)
                };
                if t1 != t0 {
                    p.modules[m].ast.get_mut().b.types.set(i, t1);
                    any_ty_remapped = true;
                }
            }
        }
        for i in 0..p.modules[m].ast.get_ref().gen_field_refs.len() {
            let gfr = *p.modules[m].ast.get_ref().gen_field_refs.at(i);
            if let Some(fvec) = synth_fields.get(&gfr.inst_ty) {
                if gfr.field_idx as usize < fvec.len() {
                    p.modules[m].ast.get_mut().set_resolution_def(gfr.node, *fvec.at(gfr.field_idx as usize));
                }
            }
        }
        p.modules[m].ast.get_mut().gen_field_refs.clear();
        if any_ty_remapped {
            for k in 0..n_ci_nodes {
                let nid = Ast::nth_id_n(nb, k);
                let ast_r = p.modules[m].ast.get_ref();
                let nk = ast_r.at_const(nid).kind;
                let tgt_node = if nk == NodeKind::NODE_STRUCT_INITIALIZER {
                    ast_r.at_const(nid).as_data.struct_initializer.ty
                } else if nk == NodeKind::NODE_PATTERN_STRUCT {
                    ast_r.at_const(nid).as_data.pattern.name
                } else {
                    NODE_NONE
                };
                if tgt_node == NODE_NONE {
                    continue;
                }
                let cur = ast_r.resolution_def(tgt_node);
                if cur.node == NODE_NONE {
                    continue;
                }
                let ca = p.module_ast_const(cur.module);
                if ca.at_const(cur.node).kind == NodeKind::NODE_STRUCT && ca.ext_agg(cur.node).is_generative {
                    let sty = ast_r.type_of(nid);
                    if sty != TYPE_NONE {
                        let y = tt_get(p, sty);
                        if y.kind == TypeKind::TYPE_STRUCT {
                            p.modules[m].ast.get_mut().set_resolution_def(
                                tgt_node,
                                DefId { module: y.module, node: y.as_data.decl },
                            );
                        }
                    }
                }
            }
        }
        for i in 0..p.modules[m].ast.get_ref().cap_facts.len() {
            let t0 = p.modules[m].ast.get_ref().cap_facts.at(i).ty;
            p.modules[m].ast.get_mut().cap_facts.index_mut(i).ty = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().mono.len() {
            let mut u = *p.modules[m].ast.get_ref().mono.at(i);
            if u.n == 0 {
                continue;
            }
            let tgt = switch redir_mono.get(&u.node) {
                Some(d) => *d,
                None => mono_target_def(p.modules[m].ast.get_ref(), u.node),
            };
            if tgt.node != NODE_NONE && tgt.module as usize < p.modules.len() && p.modules[tgt.module as usize].has_ast {
                let fa = p.module_ast_const(tgt.module);
                let ext = fa.container_of(tgt.node);
                if ext != NODE_NONE && p.is_gen_synth(tgt.module, ext) {
                    let fg = if fa.at_const(tgt.node).kind == NodeKind::NODE_FUNCTION {
                        fa.ext(tgt.node).function.generics.len as u8
                    } else {
                        0u8
                    };
                    if fg == 0 {
                        u.n = 0;
                        p.modules[m].ast.get_mut().mono.set(i, u);
                        clear_mono_slot(p.modules[m].ast.get_mut(), u.node);
                        continue;
                    }
                    if u.n > fg {
                        let drop_n = u.n - fg;
                        for ai in 0..fg {
                            u.args[ai as usize] = u.args[(ai + drop_n) as usize];
                        }
                        u.n = fg;
                    }
                }
            }
            for k in 0..u.n {
                u.args[k as usize] = deep_remap_ty(p, u.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().mono.set(i, u);
        }
        for i in 0..p.modules[m].ast.get_ref().method_refs.len() {
            let r0 = *p.modules[m].ast.get_ref().method_refs.at(i);
            let r1 = deep_remap_ty(p, r0.recv, &mut ty_memo);
            p.modules[m].ast.get_mut().method_refs.index_mut(i).recv = r1;
            if r0.callee.node != NODE_NONE {
                let ext = p.module_ast_const(r0.callee.module).container_of(r0.callee.node);
                if ext != NODE_NONE && p.is_gen_tmpl_ext(r0.callee.module, ext) {
                    let sfn = p.gen_fn_of(r0.callee.module, r0.callee.node, r0.recv);
                    if sfn.node != NODE_NONE {
                        p.modules[m].ast.get_mut().method_refs.index_mut(i).callee = sfn;
                    }
                }
            }
        }
        for i in 0..p.modules[m].ast.get_ref().wide_lits.len() {
            let t0 = p.modules[m].ast.get_ref().wide_lits.at(i).ty;
            p.modules[m].ast.get_mut().wide_lits.index_mut(i).ty = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().coerces.len() {
            let t0 = p.modules[m].ast.get_ref().coerces.at(i).target;
            p.modules[m].ast.get_mut().coerces.index_mut(i).target = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().proj_obs.len() {
            let mut po = *p.modules[m].ast.get_ref().proj_obs.at(i);
            po.owner = deep_remap_ty(p, po.owner, &mut ty_memo);
            for k in 0..po.n {
                po.args[k as usize] = deep_remap_ty(p, po.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().proj_obs.set(i, po);
        }
        for i in 0..p.modules[m].ast.get_ref().dmd_uses.len() {
            let mut du = *p.modules[m].ast.get_ref().dmd_uses.at(i);
            du.owner = deep_remap_ty(p, du.owner, &mut ty_memo);
            for k in 0..du.n {
                du.args[k as usize] = deep_remap_ty(p, du.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().dmd_uses.set(i, du);
        }
        for i in 0..p.modules[m].ast.get_ref().frame_uses.len() {
            let f0 = *p.modules[m].ast.get_ref().frame_uses.at(i);
            for k in 0..f0.n {
                let a1 = deep_remap_ty(p, f0.args[k], &mut ty_memo);
                p.modules[m].ast.get_mut().frame_uses.index_mut(i).args[k] = a1;
            }
        }
        for i in 0..p.modules[m].ast.get_ref().bound_calls.len() {
            let t0 = p.modules[m].ast.get_ref().bound_calls.at(i).iface;
            p.modules[m].ast.get_mut().bound_calls.index_mut(i).iface = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().seq_pats.len() {
            let s0 = *p.modules[m].ast.get_ref().seq_pats.at(i);
            let r1 = deep_remap_ty(p, s0.recv_ty, &mut ty_memo);
            let e1 = deep_remap_ty(p, s0.elem_ty, &mut ty_memo);
            let s1 = deep_remap_ty(p, s0.rest_ty, &mut ty_memo);
            let rg1 = deep_remap_ty(p, s0.range_ty, &mut ty_memo);
            let bc1 = deep_remap_ty(p, s0.index_bc, &mut ty_memo);
            let sp = p.modules[m].ast.get_mut().seq_pats.index_mut(i);
            sp.recv_ty = r1;
            sp.elem_ty = e1;
            sp.rest_ty = s1;
            sp.range_ty = rg1;
            sp.index_bc = bc1;
        }
        for i in 0..p.modules[m].ast.get_ref().match_views.len() {
            let mv0 = *p.modules[m].ast.get_ref().match_views.at(i);
            let r1 = deep_remap_ty(p, mv0.recv_ty, &mut ty_memo);
            let v1 = deep_remap_ty(p, mv0.view_ty, &mut ty_memo);
            let mv = p.modules[m].ast.get_mut().match_views.index_mut(i);
            mv.recv_ty = r1;
            mv.view_ty = v1;
        }
        for i in 0..p.modules[m].ast.get_ref().dyn_uses.len() {
            let d0 = *p.modules[m].ast.get_ref().dyn_uses.at(i);
            let s1 = deep_remap_ty(p, d0.src, &mut ty_memo);
            let dt1 = deep_remap_ty(p, d0.dyn_ty, &mut ty_memo);
            let al1 = deep_remap_ty(p, d0.alloc, &mut ty_memo);
            let d = p.modules[m].ast.get_mut().dyn_uses.index_mut(i);
            d.src = s1;
            d.dyn_ty = dt1;
            d.alloc = al1;
        }
        for i in 0..p.modules[m].ast.get_ref().deref_uses.len() {
            let d0 = *p.modules[m].ast.get_ref().deref_uses.at(i);
            p.modules[m].ast.get_mut().deref_uses.index_mut(i).target = deep_remap_ty(p, d0.target, &mut ty_memo);
            for k in 0..d0.n {
                let r1 = deep_remap_ty(p, d0.recv[k as usize], &mut ty_memo);
                p.modules[m].ast.get_mut().deref_uses.index_mut(i).recv[k as usize] = r1;
            }
        }
        let mut used_changed = false;
        for i in 0..p.modules[m].ast.get_ref().used.len() {
            let u0 = p.modules[m].ast.get_ref().used[i];
            let u1 = deep_remap_ty(p, u0, &mut ty_memo);
            if u1 != u0 {
                p.modules[m].ast.get_mut().used[i] = u1;
                used_changed = true;
            }
        }
        if used_changed {
            let ast = p.modules[m].ast.get_mut();
            ast.used_bits.clear();
            if ast.used.len() != 0 {
                let mut max_w: usize = 0;
                for i in 0..ast.used.len() {
                    let w = (ast.used[i] >> 6) as usize;
                    if w > max_w {
                        max_w = w;
                    }
                }
                ast.used_bits.resize_default(max_w + 1);
                for i in 0..ast.used.len() {
                    let id = ast.used[i];
                    let w = (id >> 6) as usize;
                    ast.used_bits[w] = ast.used_bits[w] | 1u64 << (id & 63) as u64;
                }
            }
        }
    }
}

fn escape_c_str_lit(raw: str) String {
    let mut out = String::with_capacity(raw.len() + 4);
    out.push_byte(b'"');
    for i in 0..raw.len() {
        let b = raw[i];
        if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
    return out;
}

const fn line_col_of(starts: &Vector<u32>, off: u32) (u32, u32) {
    let mut lo: usize = 0;
    let mut hi = starts.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if starts[mid] <= off {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let li = if lo == 0 {
        0
    } else {
        lo - 1
    };
    let line = li as u32 + 1;
    let col = off - starts[li] + 1;
    return (line, col);
}

/// Materialize implicit trailing `Caller` arguments for all recorded `@caller_location` calls.
/// Forwards an enclosing `@caller_location` parameter when present; otherwise synthesizes a
/// `Caller` literal at the call span and clears `Ast.caller_loc_calls`.
pub(package) fn materialize_caller_locations(p: &mut loader::Package) {
    let mut any = false;
    for mi in 0..p.modules.len() {
        if p.modules[mi].ast.get_ref().caller_loc_calls.len() != 0 {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    sync_publish(p);
    let u32_ty = Ast::builtin(BuiltinType::BT_U32);
    for mi in 0..p.modules.len() {
        let ncalls = p.modules[mi].ast.get_ref().caller_loc_calls.len();
        if ncalls == 0 {
            continue;
        }
        let m = mi as ModuleId;
        let orig_len = if p.modules[mi].orig_src_len == 0xFFFFFFFF {
            p.modules[mi].source.len()
        } else {
            p.modules[mi].orig_src_len as usize
        };
        let starts = diag::line_starts_of(p.modules[mi].source.as_str()[0..orig_len]);
        let file_path = p.modules[mi].file.clone();
        let mut calls = Vector::<CallerLocCall>::with_capacity(ncalls);
        for k in 0..ncalls {
            calls.push(*p.modules[mi].ast.get_ref().caller_loc_calls.at(k));
        }
        p.modules[mi].ast.get_mut().caller_loc_calls.clear();
        for k in 0..calls.len() {
            let cl = calls[k];
            let call_sp = p.modules[mi].ast.get_ref().at_const(cl.call_id).span;
            let orig_args = p.modules[mi].ast.get_ref().at_const(cl.call_id).as_data.call.args;
            let mut new_args = Vector::<NodeId>::with_capacity(orig_args.len as usize + 1);
            for ai in 0..orig_args.len {
                new_args.push(p.modules[mi].ast.get_ref().list(orig_args)[ai as usize]);
            }
            let saved_sink = p.modules[mi].ast.get_ref().sink_body;
            p.modules[mi].ast.get_mut().sink_body = Ast::in_body(cl.call_id);

            let mut forwarded_param = NODE_NONE;
            if cl.enclosing_fn != NODE_NONE && p.modules[mi].ast.get_ref().attr_of(
                cl.enclosing_fn,
                AttrKind::ATTR_CALLER_LOCATION,
            ) != null {
                let ep = p.modules[mi].ast.get_ref().ext(cl.enclosing_fn).function.params;
                if ep.len != 0 {
                    forwarded_param = p.modules[mi].ast.get_ref().list(ep)[(ep.len - 1) as usize];
                }
            }

            let arg_id: NodeId;
            if forwarded_param != NODE_NONE {
                let pnm = p.modules[mi].ast.get_ref().at_const(forwarded_param).as_data.parameter.name;
                let psp = p.modules[mi].ast.get_ref().at_const(pnm).as_data.name.text;
                let pname = String::from_str(p.modules[mi].source.as_str()[psp.start as usize..psp.end as usize]);
                let id_sp = append_src(p, m, &pname);
                let ast = p.modules[mi].ast.get_mut();
                arg_id = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: id_sp } } },
                );
                ast.grow_sidetables();
                ast.set_resolution_def(arg_id, DefId { module: m, node: forwarded_param });
                ast.set_type(arg_id, cl.caller_ty);
            } else {
                let cy = tt_get(p, cl.caller_ty);
                let cdef = DefId { module: cy.module, node: cy.as_data.decl };
                let cmembers = p.modules[cdef.module as usize].ast.get_ref().ext(cdef.node).aggregate.members;
                let file_field = p.modules[cdef.module as usize].ast.get_ref().list(cmembers)[0];
                let mut file_ty = p.modules[cdef.module as usize].ast.get_ref().type_of(file_field);
                if file_ty == TYPE_NONE {
                    let ft_node = p.modules[cdef.module as usize].ast.get_ref().at_const(file_field).as_data.field.ty;
                    file_ty = p.modules[cdef.module as usize].ast.get_ref().type_of(ft_node);
                }
                let (line, col) = line_col_of(&starts, call_sp.start);

                let qfile = escape_c_str_lit(&file_path);
                let file_lit_sp = append_src(p, m, &qfile);
                let line_txt = format("{}", line);
                let line_lit_sp = append_src(p, m, &line_txt);
                let col_txt = format("{}", col);
                let col_lit_sp = append_src(p, m, &col_txt);
                let ty_sp = append_src(p, m, "Caller");
                let f_sp = append_src(p, m, "file");
                let l_sp = append_src(p, m, "line");
                let c_sp = append_src(p, m, "col");

                let ast = p.modules[mi].ast.get_mut();
                let ty_id = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: ty_sp } } },
                );
                let f_name = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: f_sp } } },
                );
                let f_val = ast.add(
                    Node {
                        kind: NODE_LITERAL,
                        span: call_sp,
                        as_data: NodeAs {
                            literal: LiteralData { token_type: tt::TokenType::StringLiteral, raw: file_lit_sp },
                        },
                    },
                );
                let fi_file = ast.add(
                    Node {
                        kind: NODE_FIELD_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs { field_initializer: FieldInitializerData { name: f_name, value: f_val } },
                    },
                );
                let l_name = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: l_sp } } },
                );
                let l_val = ast.add(
                    Node {
                        kind: NODE_LITERAL,
                        span: call_sp,
                        as_data: NodeAs {
                            literal: LiteralData { token_type: tt::TokenType::IntegerLiteral, raw: line_lit_sp },
                        },
                    },
                );
                let fi_line = ast.add(
                    Node {
                        kind: NODE_FIELD_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs { field_initializer: FieldInitializerData { name: l_name, value: l_val } },
                    },
                );
                let c_name = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: c_sp } } },
                );
                let c_val = ast.add(
                    Node {
                        kind: NODE_LITERAL,
                        span: call_sp,
                        as_data: NodeAs {
                            literal: LiteralData { token_type: tt::TokenType::IntegerLiteral, raw: col_lit_sp },
                        },
                    },
                );
                let fi_col = ast.add(
                    Node {
                        kind: NODE_FIELD_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs { field_initializer: FieldInitializerData { name: c_name, value: c_val } },
                    },
                );
                let mut fvec = Vector::<NodeId>::with_capacity(3);
                fvec.push(fi_file);
                fvec.push(fi_line);
                fvec.push(fi_col);
                let flist = commit_vec(ast, &fvec);
                arg_id = ast.add(
                    Node {
                        kind: NODE_STRUCT_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs {
                            struct_initializer: StructInitializerData { ty: ty_id, fields: flist, base: NODE_NONE },
                        },
                    },
                );
                ast.grow_sidetables();
                ast.set_resolution_def(ty_id, cdef);
                ast.set_type(ty_id, cl.caller_ty);
                ast.set_type(f_val, file_ty);
                ast.set_type(l_val, u32_ty);
                ast.set_type(c_val, u32_ty);
                ast.set_resolution_def(arg_id, cdef);
                ast.set_type(arg_id, cl.caller_ty);
            }

            new_args.push(arg_id);
            let ast = p.modules[mi].ast.get_mut();
            let nl = commit_vec(ast, &new_args);
            ast.at(cl.call_id).as_data.call.args = nl;
            ast.sink_body = saved_sink;
            ast.grow_sidetables();
        }
    }
}

/// Synthesize concrete structs and extends for generative types, unroll `inline for` literals,
/// lower SoA/AoSoA syntax to a fixpoint, and deep-remap all generative `TypeId`s and `DefId`s.
/// Returns `false` if any synthesized item fails typechecking; writes the first rendered
/// diagnostic into `first_err` when non-null.
pub(package) fn desugar_package(p: &mut loader::Package, first_err: *mut String) bool {
    if !p.has_generative_structs() {
        return true;
    }
    sync_publish(p);
    let tmpl_exts = collect_gen_tmpl_exts(p);
    let mut synth_structs = Map::<TypeId, DefId>::new();
    let mut synth_fields = Map::<TypeId, Vector<DefId>>::new();
    let mut synth_methods = Vector::<SynthGenMethod>::new();
    let mut synth_ext_done = Set::<u64>::new();
    let mut visited_mono = Set::<u64>::new();
    let mut unrolled_lits = Set::<u64>::new();
    let mut modified_mods = Set::<ModuleId>::new();
    let mut name_seq: u32 = 0;
    let mut ok = true;

    let mut prev_tt_len: usize = 1;
    for _round in 0..64 {
        discover_transitive(p, &mut visited_mono, _round as u32, &modified_mods, &mut prev_tt_len);
        let new_tys = discover_new_gen_tys(p);
        let mut pending = Vector::<PendingCheck>::new();

        for ti in 0..new_tys.len() {
            let orig_ty = new_tys[ti];
            let home_mod = pick_home_mod(p, orig_ty);
            let y = tt_get(p, orig_ty);
            let mut tmpl_mod = y.module;
            let mut tmpl_decl = y.as_data.decl;
            let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
            let mut ga = [TYPE_NONE; 8];
            let mut gn: i32 = 0;
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = tt_inst(p, y.as_data.inst);
                tmpl_mod = it.module;
                tmpl_decl = it.decl;
                let ta = p.module_ast_const(tmpl_mod);
                let gens = ta.ext(tmpl_decl).aggregate.generics;
                while gn < gens.len as i32 && gn < it.n as i32 && gn < 8 {
                    gp[gn as usize] = DefId { module: tmpl_mod, node: ta.list(gens)[gn as usize] };
                    ga[gn as usize] = it.args[gn as usize];
                    gn += 1;
                }
            }
            let inst_label = canon_ty_str(p, orig_ty);
            let tmpl_sp = p.modules[tmpl_mod as usize].ast.get_ref().at_const(tmpl_decl).span;
            let mut fields_copy = Vector::<tc::GenFieldInfo>::new();
            let mut exp_ok = false;
            {
                let p_ptr = p as *mut loader::Package;
                let tsrc = p.modules[tmpl_mod as usize].source.as_str();
                let mut checker = tc::TypeChecker::new(
                    p.modules[tmpl_mod as usize].ast.get_mut(),
                    unsafe str::from_raw(tsrc.ptr(), tsrc.len()),
                    p_ptr,
                );
                let gi = checker.tc_gen_expand(orig_ty, tmpl_sp, true);
                if checker.errors.has_errors() {
                    checker.errors.note(format("in expansion of '{}'", inst_label.as_str()));
                    ok = flush_errs(p, tmpl_mod, &mut checker.errors, first_err) && ok;
                } else if gi >= 0 && checker.gen_infos[gi as usize].ok {
                    exp_ok = true;
                    let nf = checker.gen_infos[gi as usize].fields.len();
                    for fi in 0..nf {
                        let gf = checker.gen_infos[gi as usize].fields.at(fi);
                        fields_copy.push(
                            tc::GenFieldInfo {
                                name: gf.name.clone(),
                                ty: gf.ty,
                                vis: gf.vis,
                                tmpl_mod: gf.tmpl_mod,
                                tmpl_vis: gf.tmpl_vis,
                                src_mod: gf.src_mod,
                                src_vis: gf.src_vis,
                                tmpl_node: gf.tmpl_node,
                                src_node: gf.src_node,
                                src_ty: gf.src_ty,
                                for_node: gf.for_node,
                                index: gf.index,
                            },
                        );
                    }
                }
            }
            sync_publish(p);
            if tmpl_mod as usize < p.pub_map.len() && p.pub_map.at(tmpl_mod as usize).len() != 0 {
                let pm = p.pub_map.at(tmpl_mod as usize);
                for fi in 0..fields_copy.len() {
                    fields_copy.index_mut(fi).ty = pub_map1(pm, fields_copy.at(fi).ty);
                    fields_copy.index_mut(fi).src_ty = pub_map1(pm, fields_copy.at(fi).src_ty);
                }
            }
            if !exp_ok {
                continue;
            }
            let sfx = sanitize_ident(&inst_label);
            let sname = format("__gen_{}_{}", sfx.as_str(), name_seq);
            name_seq += 1;
            let p_ptr = p as *mut loader::Package;
            let mut cloner = GenCloner::new(p_ptr, tmpl_mod, home_mod);
            for k in 0..gn {
                cloner.gp[k as usize] = gp[k as usize];
                cloner.ga[k as usize] = ga[k as usize];
            }
            cloner.gn = gn;
            let tmpl_lts = p.modules[tmpl_mod as usize].ast.get_ref().lifetimes_of(tmpl_decl);
            let saved_sink = p.modules[home_mod as usize].ast.get_ref().sink_body;
            p.modules[home_mod as usize].ast.get_mut().sink_body = false;
            let cloned_lts = cloner.clone_list(tmpl_lts);
            let mut field_nodes = Vector::<NodeId>::with_capacity(fields_copy.len());
            let mut field_defs = Vector::<DefId>::with_capacity(fields_copy.len());
            for fi in 0..fields_copy.len() {
                let gf = fields_copy.at(fi);
                let fnm = mk_ident(p, home_mod, &gf.name);
                let tmpl_fty_node = p.modules[gf.tmpl_mod as usize].ast.get_ref().at_const(gf.tmpl_node).as_data.field.ty;
                let fty_ast = if type_ast_has_lifetime(p.modules[gf.tmpl_mod as usize].ast.get_ref(), tmpl_fty_node) {
                    cloner.field_for_node = gf.for_node;
                    cloner.field_src_ty = gf.src_ty;
                    let tn = cloner.clone_node(tmpl_fty_node);
                    cloner.field_for_node = NODE_NONE;
                    cloner.field_src_ty = TYPE_NONE;
                    tn
                } else {
                    build_type_ast(p, home_mod, gf.ty, 0)
                };
                let da = p.modules[home_mod as usize].ast.get_mut();
                let fnode = da.add(
                    Node {
                        kind: NODE_FIELD,
                        span: da.at_const(fnm).span,
                        as_data: NodeAs { field: FieldData { name: fnm, ty: fty_ast, vis: gf.vis } },
                    },
                );
                cloner.copy_attrs_of(gf.tmpl_node, fnode);
                cloner.copy_custom_attrs_of(gf.tmpl_mod, gf.tmpl_node, fnode);
                cloner.copy_metas_of(gf.tmpl_mod, gf.tmpl_node, fnode);
                if gf.src_node != NODE_NONE && (gf.src_mod != gf.tmpl_mod || gf.src_node != gf.tmpl_node) {
                    cloner.copy_metas_of(gf.src_mod, gf.src_node, fnode);
                    cloner.copy_custom_attrs_of(gf.src_mod, gf.src_node, fnode);
                }
                field_nodes.push(fnode);
                field_defs.push(DefId { module: home_mod, node: fnode });
            }
            let sname_id = mk_ident(p, home_mod, &sname);
            let sdecl = {
                let da = p.modules[home_mod as usize].ast.get_mut();
                let mlist = commit_vec(da, &field_nodes);
                da.add_ext(
                    NodeKind::NODE_STRUCT,
                    da.at_const(sname_id).span,
                    NodeExt {
                        aggregate: AggregateData {
                            name: sname_id,
                            generics: NodeList { start: 0, len: 0 },
                            members: mlist,
                            vis: VIS_PUB,
                            is_union: false,
                            is_tuple: false,
                            is_extern: false,
                            is_generative: false,
                            discr_int: 0,
                        },
                    },
                )
            };
            if cloned_lts.len != 0 {
                p.modules[home_mod as usize].ast.get_mut().set_lifetimes(sdecl, cloned_lts);
            }
            cloner.copy_attrs_of(tmpl_decl, sdecl);
            cloner.copy_custom_attrs_of(tmpl_mod, tmpl_decl, sdecl);
            let da = p.modules[home_mod as usize].ast.get_mut();
            da.grow_sidetables();
            da.sink_body = saved_sink;
            append_top_item(p, home_mod, sdecl);
            p.gen_synth_items.insert(home_mod as u64 << 32 | sdecl as u64);
            modified_mods.insert(home_mod);
            let synth_ty = p.tt.deref_mut().get_mut().intern_g(
                Ty { kind: TYPE_STRUCT, qualifier: 0, concrete: true, module: home_mod, as_data: TyAs { decl: sdecl } },
            );
            p.gen_ty_map.insert(orig_ty, synth_ty);
            synth_structs.insert(orig_ty, DefId { module: home_mod, node: sdecl });
            synth_fields.insert(orig_ty, field_defs);
            pending.push(PendingCheck { home_mod: home_mod, node: sdecl, origin_mod: 0xFFFF, inst_label: inst_label });
        }

        for ei in 0..tmpl_exts.len() {
            let ed = *tmpl_exts.at(ei);
            let ext_tgt = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.target_type;
            let ext_is_gen = p.modules[ed.module as usize].ast.get_ref().ext_extend(ed.node).is_generative;
            let ext_gens_len = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.generics.len;
            let td = p.modules[ed.module as usize].ast.get_ref().resolution_def(ext_tgt);
            if td.node == NODE_NONE {
                continue;
            }
            let tgt_is_gen_struct = p.module_ast_const(td.module).at_const(td.node).kind == NodeKind::NODE_STRUCT && p.module_ast_const(
                td.module,
            ).ext_agg(td.node).is_generative;
            let mut tgt_tys = Vector::<TypeId>::new();
            if tgt_is_gen_struct {
                for ti in 0..new_tys.len() {
                    tgt_tys.push(new_tys[ti]);
                }
            } else if ext_is_gen {
                if ext_gens_len == 0 {
                    let mut cty = p.modules[ed.module as usize].ast.get_ref().type_of(ext_tgt);
                    if cty == TYPE_NONE {
                        let p_ptr = p as *mut loader::Package;
                        let esrc = p.modules[ed.module as usize].source.as_str();
                        let mut checker = tc::TypeChecker::new(
                            p.modules[ed.module as usize].ast.get_mut(),
                            unsafe str::from_raw(esrc.ptr(), esrc.len()),
                            p_ptr,
                        );
                        cty = checker.lower_type_in(ed.module, ext_tgt);
                        sync_publish(p);
                        if ed.module as usize < p.pub_map.len() && p.pub_map.at(ed.module as usize).len() != 0 {
                            cty = pub_map1(p.pub_map.at(ed.module as usize), cty);
                        }
                    }
                    if cty != TYPE_NONE && cty != TYPE_ERROR {
                        tgt_tys.push(cty);
                    }
                } else {
                    for mm in 0..p.modules.len() {
                        if !p.modules[mm].has_ast {
                            continue;
                        }
                        let mr = &p.modules[mm].ast.get_ref().gen_method_refs;
                        for k in 0..mr.len() {
                            let g = *mr.at(k);
                            if g.ext_mod == ed.module && g.ext_node == ed.node && g.inst_ty != TYPE_NONE {
                                tgt_tys.push(g.inst_ty);
                            }
                        }
                    }
                    let tt_len = p.tt.deref().get_ref().len();
                    for tid_u in 1..tt_len {
                        let tid = tid_u as TypeId;
                        let y = tt_get(p, tid);
                        if y.kind == TypeKind::TYPE_INSTANCE && y.concrete {
                            let it = tt_inst(p, y.as_data.inst);
                            if it.module == td.module && it.decl == td.node {
                                tgt_tys.push(tid);
                            }
                        }
                    }
                }
            }
            for ti in 0..tgt_tys.len() {
                let orig_ty = tgt_tys[ti];
                let mut sdef = DefId { module: td.module, node: td.node };
                let mut has_sdef = false;
                if tgt_is_gen_struct {
                    switch synth_structs.get(&orig_ty) {
                        Some(d) => {
                            sdef = *d;
                            has_sdef = true;
                        },
                        None => {
                            continue;
                        },
                    }
                }
                let y = tt_get(p, orig_ty);
                let mut omod = y.module;
                let mut odecl = y.as_data.decl;
                let mut oga = [TYPE_NONE; 8];
                let mut ogn: i32 = 0;
                if y.kind == TypeKind::TYPE_INSTANCE {
                    let it = tt_inst(p, y.as_data.inst);
                    omod = it.module;
                    odecl = it.decl;
                    for k in 0..it.n {
                        oga[k as usize] = it.args[k as usize];
                    }
                    ogn = it.n;
                }
                if omod != td.module || odecl != td.node {
                    continue;
                }
                let ekey = (orig_ty as u64).wrapping_mul(1099511628211u64) ^ (ed.module as u64 << 32 | ed.node as u64);
                if synth_ext_done.contains(&ekey) {
                    continue;
                }
                if ext_gens_len != 0 {
                    let bounds_ok = {
                        let p_ptr = p as *mut loader::Package;
                        let esrc = p.modules[ed.module as usize].source.as_str();
                        let mut checker = tc::TypeChecker::new(
                            p.modules[ed.module as usize].ast.get_mut(),
                            unsafe str::from_raw(esrc.ptr(), esrc.len()),
                            p_ptr,
                        );
                        checker.ext_bounds_hold_for(orig_ty, ed)
                    };
                    if !bounds_ok {
                        continue;
                    }
                }
                synth_ext_done.insert(ekey);
                let home_mod = if has_sdef {
                    sdef.module
                } else {
                    ed.module
                };
                let p_ptr = p as *mut loader::Package;
                let mut cloner = GenCloner::new(p_ptr, ed.module, home_mod);
                if has_sdef {
                    cloner.self_src = td;
                    cloner.self_dst = sdef;
                }
                let ext_gens = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.generics;
                let mut k: i32 = 0;
                while k < ext_gens.len as i32 && k < ogn && k < 8 {
                    cloner.gp[k as usize] = DefId {
                        module: ed.module,
                        node: p.modules[ed.module as usize].ast.get_ref().list(ext_gens)[k as usize],
                    };
                    cloner.ga[k as usize] = oga[k as usize];
                    k += 1;
                }
                cloner.gn = k;
                let saved_sink = p.modules[home_mod as usize].ast.get_ref().sink_body;
                p.modules[home_mod as usize].ast.get_mut().sink_body = false;
                let cloned_lts = cloner.clone_list(p.modules[ed.module as usize].ast.get_ref().lifetimes_of(ed.node));
                let tgt_node = if has_sdef {
                    cloner.clone_node(ext_tgt)
                } else {
                    build_type_ast(p, home_mod, orig_ty, 0)
                };
                let iface_node = cloner.clone_node(
                    p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.interface_type,
                );
                let ext_items_nl = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.items;
                let mut dst_items = Vector::<NodeId>::new();
                let mut mnames = Vector::<String>::new();
                let mut src_fns = Vector::<NodeId>::new();
                cloner.unroll_extend_items(ext_items_nl, &mut dst_items, &mut mnames, &mut src_fns);
                let synth_ty = p.gen_ty_of(orig_ty);
                for j in 0..dst_items.len() {
                    let ditem = dst_items[j];
                    let sfn_src = src_fns[j];
                    if sfn_src != NODE_NONE {
                        let sdef_fn = DefId { module: home_mod, node: ditem };
                        if mnames.at(j).len() != 0 {
                            synth_methods.push(
                                SynthGenMethod {
                                    ext_mod: ed.module,
                                    ext_node: ed.node,
                                    inst_ty: orig_ty,
                                    synth_ty: synth_ty,
                                    name: mnames.at(j).clone(),
                                    synth_fn: sdef_fn,
                                },
                            );
                        }
                        p.gen_fn_put(ed.module, sfn_src, orig_ty, sdef_fn);
                        if synth_ty != TYPE_NONE && synth_ty != orig_ty {
                            p.gen_fn_put(ed.module, sfn_src, synth_ty, sdef_fn);
                        }
                    }
                }
                let esp = cloner.copy_span(p.modules[ed.module as usize].ast.get_ref().at_const(ed.node).span);
                let is_un = p.modules[ed.module as usize].ast.get_ref().ext_extend(ed.node).is_unsafe;
                let sext = {
                    let da = p.modules[home_mod as usize].ast.get_mut();
                    let il = commit_vec(da, &dst_items);
                    let ex = da.add_ext(
                        NodeKind::NODE_EXTEND,
                        esp,
                        NodeExt {
                            extend_def: ExtendData {
                                generics: NodeList { start: 0, len: 0 },
                                target_type: tgt_node,
                                interface_type: iface_node,
                                items: il,
                                is_unsafe: is_un,
                                is_generative: false,
                            },
                        },
                    );
                    for j in 0..dst_items.len() {
                        da.member_of.insert(dst_items[j], ex);
                    }
                    ex
                };
                if cloned_lts.len != 0 {
                    p.modules[home_mod as usize].ast.get_mut().set_lifetimes(sext, cloned_lts);
                }
                cloner.copy_attrs_of(ed.node, sext);
                cloner.copy_custom_attrs_of(ed.module, ed.node, sext);
                let da = p.modules[home_mod as usize].ast.get_mut();
                da.grow_sidetables();
                da.sink_body = saved_sink;
                append_top_item(p, home_mod, sext);
                p.gen_synth_items.insert(home_mod as u64 << 32 | sext as u64);
                modified_mods.insert(home_mod);
                for eci in 0..cloner.extra_consts.len() {
                    let ec = cloner.extra_consts[eci];
                    p.gen_synth_items.insert(home_mod as u64 << 32 | ec as u64);
                    pending.push(
                        PendingCheck {
                            home_mod: home_mod,
                            node: ec,
                            origin_mod: ed.module,
                            inst_label: canon_ty_str(p, orig_ty),
                        },
                    );
                }
                pending.push(
                    PendingCheck {
                        home_mod: home_mod,
                        node: sext,
                        origin_mod: ed.module,
                        inst_label: canon_ty_str(p, orig_ty),
                    },
                );
            }
        }

        let did_unroll = unroll_user_struct_lits(p, &mut unrolled_lits, &mut modified_mods, &mut pending);
        let did_soa = if pending.len() == 0 && !did_unroll {
            desugar_soa_syntax(p, &mut modified_mods, &mut pending)
        } else {
            false
        };
        if pending.len() == 0 && !did_unroll && !did_soa {
            break;
        }

        p.build_index();
        for pi in 0..pending.len() {
            let pc = pending.at(pi);
            let hm = pc.home_mod;
            let p_ptr = p as *mut loader::Package;
            let hsrc = p.modules[hm as usize].source.as_str();
            let mut checker = tc::TypeChecker::new(
                p.modules[hm as usize].ast.get_mut(),
                unsafe str::from_raw(hsrc.ptr(), hsrc.len()),
                p_ptr,
            );
            checker.cur_top = pc.node;
            checker.gen_origin_mod = pc.origin_mod;
            checker.check_item(pc.node);
            checker.cur_top = NODE_NONE;
            if checker.errors.has_errors() {
                if pc.inst_label.len() != 0 {
                    checker.errors.note(format("in expansion of '{}'", pc.inst_label.as_str()));
                }
                ok = flush_errs(p, hm, &mut checker.errors, first_err) && ok;
            }
        }
        sync_publish(p);
        if !ok {
            return false;
        }
    }

    if !ok {
        return false;
    }

    rewrite_package(p, &synth_fields, &synth_methods);

    let n = p.modules.len();
    for m in 0..n {
        if modified_mods.contains(&(m as ModuleId)) {
            p.modules[m].ast.get_mut().last_use.clear();
        }
    }
    p.build_index();
    if modified_mods.len() != 0 {
        gitems::open(p);
        let sps = gitems::spans_all(p);
        let mut tedges = Vector::<u64>::new();
        let mut pre_edges = Vector::<u64>::new();
        for m in 0..n {
            let e0 = tedges.len();
            gitems::module_edges(p, m, &sps, &mut tedges, gitems::BODY_EDGE);
            if m >= p.root_module as usize {
                for ei in e0..tedges.len() {
                    pre_edges.push(tedges[ei] & ~gitems::BODY_EDGE);
                }
                gitems::builtin_edges(p, m, &sps, &mut pre_edges);
            }
        }
        gitems::build(p, &pre_edges);
        gitems::build_final(p, &tedges);
    }
    sync_publish(p);
    return true;
}
