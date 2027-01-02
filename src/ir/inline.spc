// Post-elaboration Core IR inliner: splices qualifying direct non-variadic `TM_CALL`s in place so
// caller-local BCE and LIR lowering see callee checks, guards, and proved `!panics if` bodies.
// Operates strictly on elaborated bodies (`ir::drops` already ran on both caller and callee),
// preserving drop terminators and guard flags without re-running borrowck; translates callee types
// and generic bindings into the caller module and enforces bounded depth (`MAX_DEPTH`) and growth.
import ast::ast as *;
import lexer::token as tok;
import module::loader as loader;
import ir::layout as lay;
import ir::core as ir;
import ir::contracts as ir_ct;
import ir::facts as fx;
import ir::lower as irl;
import ir::cpu_features as cf;
import utils::par as par;
import utils::persist as *;
import atomic;
import stdlib;

/// Rejection reason codes (ordered for `SC_INLINE_STATS` reporting).
pub(package) const IJ_NOT_FN: u8 = 0; /// extern, bodiless, disallowed attribute, or missing caller CPU features
pub(package) const IJ_RECURSIVE: u8 = 1;
pub(package) const IJ_SHAPE: u8 = 2; /// asm, closure, reflection, assert, `from` coercion, or wide literal
pub(package) const IJ_TOO_BIG: u8 = 3;
pub(package) const IJ_BUDGET: u8 = 4;
pub(package) const IJ_DEPTH: u8 = 5;
pub(package) const IJ_GENERIC: u8 = 6; /// unbound generic parameter or untranslatable type
pub(package) const IJ_ARITY: u8 = 7; /// variadic call or arg/dest count mismatch
pub(package) const IJ_COUNT: usize = 8;

/// Environment variables affecting emission-mode caches; index order is part of build stamps and TU-cache keys.
pub(package) const EMIT_MODE_ENV_N: usize = 5;

pub(package) fn emit_mode_env(i: usize) str<'static> {
    if i == 0 {
        return "SC_INLINE";
    }
    if i == 1 {
        return "SC_BCE";
    }
    if i == 2 {
        return "SC_BCE_DISABLE";
    }
    if i == 3 {
        return "SC_SIMD_SCALAR";
    }
    assert(i == 4);
    return "SC_LIR";
}

const MAX_CALLEE_STMTS: usize = 40;
const MAX_CALLEE_BLOCKS: usize = 10;
const MAX_CALLEE_LOCALS: usize = 32;

const VEC_SCALE: usize = 4;

/// Return true if `b`'s pre-elaboration size (excluding strip-mined loop and contract overhead) fits callee limits.
pub(package) fn callee_size_ok(b: &ir::CoreBody, pkg: &loader::Package) bool {
    return size_within(b, size_scale(b, pkg));
}

const fn size_within(b: &ir::CoreBody, k: usize) bool {
    let ns = b.stmts_len() - 2 * b.chunks as usize - b.contract_stmts as usize;
    let nb = b.blocks_len() - b.count_blocks as usize - b.contract_blocks as usize;
    let nl = b.locals_len() - 2 * b.chunks as usize - b.contract_locals as usize;
    return ns <= MAX_CALLEE_STMTS * k && nb <= MAX_CALLEE_BLOCKS * k && nl <= MAX_CALLEE_LOCALS * k;
}

pub(package) const fn has_native_lanes(b: &ir::CoreBody) bool {
    for i in 0..b.rvalues_len() {
        let rv = b.rvalue(i as u32);
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_SIMD_NATIVE_LANES {
            return true;
        }
    }
    return false;
}

pub(package) fn holds_vector(b: &ir::CoreBody, pkg: &loader::Package) bool {
    let a = pkg.module_ast_const(b.module);
    for i in 0..b.locals_len() {
        let t = b.local(i as u32).ty;
        if t != TYPE_NONE && a.type_at(t).kind == TypeKind::TYPE_SIMD {
            return true;
        }
    }
    return has_native_lanes(b);
}

fn in_cycle(b: &ir::CoreBody, k: u32, seen: &mut Vector<bool>, work: &mut Vector<u32>) bool {
    seen.truncate(0);
    seen.resize_default(b.blocks_len());
    work.truncate(0);
    work.push(k);
    let mut first = true;
    while work.len() != 0 {
        let x = work.pop().unwrap();
        if x == k && !first {
            return true;
        }
        if !first {
            if seen[x as usize] {
                continue;
            }
            seen[x as usize] = true;
        }
        first = false;
        let t = &b.block(x).term;
        if t.kind == ir::TM_SWITCH {
            for j in 0..t.sw_len {
                work.push((b.switch_pair((t.sw_start + j) as usize) & 0xFFFFFFFFu64) as u32);
            }
        }
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_SWITCH {
            work.push(t.t0);
        }
    }
    return false;
}

fn has_call_cycle(b: &ir::CoreBody, seen: &mut Vector<bool>, work: &mut Vector<u32>) bool {
    for k in 0..b.blocks_len() {
        let t = &b.block_ref(k as u32).term;
        if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && t.targs_len == 0 && in_cycle(b, k as u32, seen, work) {
            return true;
        }
    }
    return false;
}

fn size_scale(b: &ir::CoreBody, pkg: &loader::Package) usize {
    let a = pkg.module_ast_const(b.module);
    for i in 0..(b.returns + b.args) as usize {
        let t = b.local(i as u32).ty;
        if t != TYPE_NONE && a.type_at(t).kind == TypeKind::TYPE_SIMD {
            return VEC_SCALE;
        }
    }
    return 1;
}
const MAX_ADDED_STMTS: usize = 512;
pub(package) const MAX_DEPTH: usize = 6;

const REJ_BASE: u64 = 0xFFFFFFFF00000000u64;

const W_EXACT: u8 = 0;
const W_AUTOREF: u8 = 1;
const W_DEREF: u8 = 2;
const W_PTR: u8 = 3;
const W_FN: u8 = 4;

const PF_WRITE: u8 = 1;
const PF_ADDR: u8 = 2;
const PF_PLACE: u8 = 4;
const PF_BARE: u8 = 8;

const SUB_SHIFT: u8 = 4;
const SUB_NONE: u8 = 0;
const SUB_PLACE: u8 = 1;
const SUB_REF: u8 = 2;
const SUB_CONST: u8 = 3;

/// Cached vetted callee: compact elaborated `CoreBody` plus generic parameter decls in targ order
/// (extend parameters followed by the trailing `fg` function parameters).
pub(package) struct CalleeInfo {
    pub(package) body: ir::CoreBody,
    pub(package) gp: Vector<NodeId>,
    pub(package) fg: u32,
    pub(package) demand: bool,
    pub(package) big: bool,
    pub(package) vec_only: bool,
    pub(package) always: bool,
}

fn always_inline(p: &loader::Package, d: DefId) bool {
    return p.modules.at(d.module as usize).has_ast && p.module_ast_const(d.module).attr_of(
        d.node,
        AttrKind::ATTR_ALWAYS_INLINE,
    ) != null;
}

/// Return true if `d` is `@always_inline` in a native build, bypassing size, budget, and vector gates.
pub(package) fn always_native(pkg: &loader::Package, d: DefId) bool {
    let p = pkg;
    return p.native && always_inline(p, d);
}

/// Generic type-parameter binding `(pm, pnode) -> at` unified at a call site in caller module space.
pub(package) struct GBind {
    pub(package) pm: ModuleId,
    pub(package) pnode: NodeId,
    pub(package) at: TypeId,
}

/// Call-stack breadcrumb for spliced blocks: links back to the enclosing `Origin` to detect recursion and enforce `MAX_DEPTH`.
pub(package) struct Origin {
    pub(package) parent: u32, // `IR_NONE` for top-level inlined blocks
    pub(package) key: u64, // callee `callee_key`
}

// Conservative pre-reservation delta across `CoreBody` arenas before splicing a batch of callees.
struct Growth {
    pub(package) locals: usize,
    pub(package) blocks: usize,
    pub(package) statements: usize,
    pub(package) places: usize,
    pub(package) projections: usize,
    pub(package) operands: usize,
    pub(package) rvalues: usize,
    pub(package) constants: usize,
    pub(package) oper_pool: usize,
    pub(package) dest_pool: usize,
    pub(package) switch_pool: usize,
    pub(package) targ_pool: usize,
}

/// Per-body inlining counters: sites inspected, sites spliced, and rejection tallies indexed by `IJ_*`.
pub(package) struct InlineStats {
    pub(package) considered: u32,
    pub(package) inlined: u32,
    pub(package) reasons: [u32; 8],
}

extend InlineStats {
    pub(package) fn new() InlineStats {
        return InlineStats { considered: 0, inlined: 0, reasons: [[0] = 0u32] };
    }
}

/// Shared read-only store of vetted elaborated callees (`Package.inl_store`) consulted by emission tasks.
/// `keep_ix` maps callee key to `kept` index or `REJ_BASE | IJ_*`; `vec_bodies` stores vector-holding
/// copies for feature-clone re-emission, and `lir_small` marks small callees deferred to LIR inlining.
pub(package) struct InlineStore {
    pub(package) keep_ix: Map<u64, u64>,
    pub(package) kept: Vector<CalleeInfo>,
    pub(package) vec_ix: Map<u64, u64>,
    pub(package) vec_bodies: Vector<ir::CoreBody>,
    pub(package) lir_small: Set<u64>,
}

extend CalleeInfo as Persist {}
extend InlineStore as Persist {}

/// Per-worker inliner state: shared `InlineStore` pointer, cached type-translation tables (`xm_*`),
/// re-lowered generic-list callees (`rl_*`), and reusable splice scratch. Decisions never depend on cache state.
pub(package) struct InlineCtx {
    pub(package) off: bool,
    pub(package) deps_on: bool,
    pub(package) deps: Vector<u64>,
    pub(package) only_fixed: bool,
    pub(package) only_nopanic: bool,
    pub(package) stats_on: bool,
    pub(package) store: *const InlineStore,
    pub(package) xm_ix: Map<u64, u64>,
    pub(package) xm_keys: Vector<u64>,
    pub(package) xm_ko: Vector<u32>,
    pub(package) xm_tys: Vector<u64>,
    pub(package) xm_to: Vector<u32>,
    pub(package) xm_pfo: Vector<u32>,
    pub(package) xm_wf: Vector<u8>,
    pub(package) xm_pfs: Vector<u8>,
    pub(package) rl_ix: Map<u64, u64>,
    pub(package) rl: Vector<CalleeInfo>,
    pub(package) sc_blk_origin: Vector<u32>,
    pub(package) sc_origins: Vector<Origin>,
    pub(package) sc_binds: Vector<GBind>,
    pub(package) sc_tymap: Map<u64, u64>,
    pub(package) sc_pairs: Vector<u64>,
    pub(package) sc_tys: Vector<u64>,
    pub(package) sc_wire: Vector<u8>,
    pub(package) sc_probe: Vector<TypeId>,
    pub(package) sc_shape: Vector<u64>,
    pub(package) sc_live: Vector<bool>,
    pub(package) sc_stack: Vector<u32>,
    pub(package) sc_expo: Vector<u32>,
    pub(package) sc_writes: Writes,
    pub(package) sc_oref: Vector<u32>,
    pub(package) sc_orph: Vector<u32>,
    pub(package) sc_pf: Vector<u8>,
}

fn bind_add(binds: &mut Vector<GBind>, pm: ModuleId, pnode: NodeId, at: TypeId) {
    for i in 0..binds.len() {
        if binds.at(i).pm == pm && binds.at(i).pnode == pnode {
            return;
        }
    }
    binds.push(GBind { pm: pm, pnode: pnode, at: at });
}

fn unify(
    pkg: &loader::Package,
    km: ModuleId,
    kt: TypeId,
    cm: ModuleId,
    ct: TypeId,
    binds: &mut Vector<GBind>,
    depth: u32,
) {
    if kt == TYPE_NONE || ct == TYPE_NONE || depth > 8 {
        return;
    }
    let p = pkg;
    let y = *p.module_ast_const(km).type_at(kt);
    if y.kind == TypeKind::TYPE_GENERIC {
        bind_add(binds, y.module, y.as_data.decl, ct);
        return;
    }
    let z = *p.module_ast_const(cm).type_at(ct);
    if z.kind != y.kind {
        if y.kind == TypeKind::TYPE_REFERENCE {
            unify(pkg, km, y.as_data.elem, cm, ct, binds, depth + 1);
        } else if z.kind == TypeKind::TYPE_REFERENCE {
            unify(pkg, km, kt, cm, z.as_data.elem, binds, depth + 1);
        }
        return;
    }
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.arr_like() {
        unify(pkg, km, y.as_data.elem, cm, z.as_data.elem, binds, depth + 1);
        if y.arr_sym() {
            let ca = unsafe &mut *p.module_ast_ptr(cm);
            let ly = *p.module_ast_const(km).type_at(y.as_data.arr.len);
            let zl = if z.arr_sym() {
                z.as_data.arr.len
            } else if ly.kind == TypeKind::TYPE_GENERIC {
                ca.const_value(z.as_data.arr.len, p.const_param_bt(ly.module, ly.as_data.decl))
            } else {
                TYPE_NONE
            };
            unify(pkg, km, y.as_data.arr.len, cm, zl, binds, depth + 1);
        }
        return;
    }
    if y.kind == TypeKind::TYPE_INSTANCE || y.fn_sig() && z.fn_sig() || y.fn_inst() && z.fn_inst() && y.as_data.fnp.decl == z.as_data.fnp.decl {
        let yi = *p.module_ast_const(km).instance(y.rec());
        let zi = *p.module_ast_const(cm).instance(z.rec());
        if yi.module == zi.module && yi.decl == zi.decl && yi.n == zi.n {
            for i in 0..yi.n {
                unify(pkg, km, yi.args[i as usize], cm, zi.args[i as usize], binds, depth + 1);
            }
        }
    }
}

fn xty(pkg: &loader::Package, km: ModuleId, kt: TypeId, cm: ModuleId, binds: &Vector<GBind>, depth: u32) TypeId {
    if kt == TYPE_NONE || depth > 24 {
        return TYPE_NONE;
    }
    let mut t0: u64 = 0;
    if unsafe TS_ON {
        ts_add(TS_XTY, 1);
        if unsafe TS_DEPTH == 0 {
            t0 = ts_now();
        }
        unsafe TS_DEPTH += 1;
    }
    let r = xty_i(pkg, km, kt, cm, binds, depth);
    if unsafe TS_ON {
        unsafe TS_DEPTH -= 1;
        if t0 != 0 {
            ts_add(TS_XTY_NS, ts_now() - t0);
        }
    }
    return r;
}

fn xty_i(pkg: &loader::Package, km: ModuleId, kt: TypeId, cm: ModuleId, binds: &Vector<GBind>, depth: u32) TypeId {
    let p = pkg;
    let ka = p.module_ast_const(km);
    let y = *ka.type_at(kt);
    if y.has_pat() {
        return xty_pat(pkg, km, kt, y, cm, binds, depth);
    }
    return xty_ty(pkg, km, kt, y, cm, binds, depth);
}

fn xty_pat(pkg: &loader::Package, km: ModuleId, kt: TypeId, y: Ty, cm: ModuleId, binds: &Vector<GBind>, depth: u32) TypeId {
    let p = pkg;
    let ka = p.module_ast_const(km);
    let ca = unsafe &mut *p.module_ast_ptr(cm);
    if ka.type_concrete(kt) && (km == cm || (kt & TYPE_PROV) == 0) {
        return kt;
    }
    let mut by = y;
    by.qualifier = by.qualifier & ~TQ_PAT;
    by.as_data.pat.slot = TYPE_NONE;
    let b = xty_ty(pkg, km, TYPE_NONE, by, cm, binds, depth);
    let py = *ka.type_at(y.pat());
    let mut np = py;
    for k in 0..2 {
        let bt = pick(k == 0, py.as_data.arr.elem, py.as_data.arr.len);
        let x = if bt == TYPE_NONE {
            TYPE_NONE
        } else {
            xty(pkg, km, bt, cm, binds, depth + 1)
        };
        if bt != TYPE_NONE && x == TYPE_NONE || b == TYPE_NONE {
            return TYPE_NONE;
        }
        if k == 0 {
            np.as_data.arr.elem = x;
        } else {
            np.as_data.arr.len = x;
        }
    }
    if np.as_data.arr.len != TYPE_NONE {
        let hy = *ca.type_at(np.as_data.arr.len);
        if let Some(v) = pat_hi_incl(&np, &hy, lay::target_for(p.arch).ptr == 4) {
            np.as_data.arr.len = ca.const_value(cval_bits(v), hy.cbt());
            np.qualifier = np.qualifier & ~PK_HI_EXCL;
        }
    }
    let pt = ca.intern_type(np);
    return ca.with_pat(b, pt);
}

fn xty_ty(pkg: &loader::Package, km: ModuleId, kt: TypeId, y: Ty, cm: ModuleId, binds: &Vector<GBind>, depth: u32) TypeId {
    let p = pkg;
    let ka = p.module_ast_const(km);
    let ca = unsafe &mut *p.module_ast_ptr(cm);
    return switch y.kind {
        TYPE_GENERIC => {
            let mut r = TYPE_NONE;
            for i in 0..binds.len() {
                if binds.at(i).pm == y.module && binds.at(i).pnode == y.as_data.decl {
                    r = binds.at(i).at;
                    break;
                }
            }
            r
        },
        TYPE_CONST_EXPR => {
            let l = *ka.const_lin_at(y.as_data.inst);
            let mut v = l.k;
            let mut ok = true;
            for i in 0..l.n {
                let pd = l.p[i as usize];
                let mut x = TYPE_NONE;
                for j in 0..binds.len() {
                    if binds.at(j).pm == pd.module && binds.at(j).pnode == pd.node {
                        x = binds.at(j).at;
                    }
                }
                ok = ok && x != TYPE_NONE && ca.type_at(x).kind == TypeKind::TYPE_CONST && lin_acc(
                    &mut v,
                    l.c[i as usize],
                    cval_exact(ca.type_at(x).as_data.value, ca.type_at(x).cbt()),
                );
            }
            let mut out = i128::zero();
            let mut r = TYPE_NONE;
            if ok && l.finish(v, lay::target_for(p.arch).ptr == 4, &mut out) {
                r = ca.const_value(cval_bits(out), l.to);
            }
            r
        },
        TYPE_FIELD_PROJECTION | TYPE_ERROR => TYPE_NONE,
        TYPE_FUNCTION => {
            let mut r = TYPE_NONE;
            if y.fn_sig() {
                let mut it = *ka.instance(y.as_data.fnp.sig);
                let mut ok = true;
                for i in 0..it.n {
                    let ai = xty(pkg, km, it.args[i as usize], cm, binds, depth + 1);
                    if ai == TYPE_NONE {
                        ok = false;
                    }
                    it.args[i as usize] = ai;
                }
                if ok {
                    r = ca.intern_sig_rec(&it, y.qualifier);
                }
            } else if y.fn_inst() {
                let mut it = *ka.instance(y.as_data.fnp.sig);
                let mut ok = true;
                for i in 0..it.n {
                    let ai = xty(pkg, km, it.args[i as usize], cm, binds, depth + 1);
                    if ai == TYPE_NONE {
                        ok = false;
                    }
                    it.args[i as usize] = ai;
                }
                if ok {
                    r = ca.intern_closure_inst(y.module, y.as_data.fnp.decl, it.decl, it.args[0..it.n as usize]);
                }
            } else if binds.len() == 0 {
                r = kt;
            }
            r
        },
        TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE | TYPE_ARRAY | TYPE_SIMD | TYPE_MASK => {
            let e = xty(pkg, km, y.as_data.elem, cm, binds, depth + 1);
            let mut r = TYPE_NONE;
            if y.arr_sym() {
                let lt = xty(pkg, km, y.as_data.arr.len, cm, binds, depth + 1);
                if e != TYPE_NONE && lt != TYPE_NONE {
                    r = ca.intern_array(y.kind, e, lt);
                }
            } else if e != TYPE_NONE || y.as_data.elem == TYPE_NONE {
                let mut nt = y;
                nt.as_data.elem = e;
                r = ca.intern_type(nt);
            }
            r
        },
        TYPE_INSTANCE | TYPE_DYN => {
            let inst = *ka.instance(y.as_data.inst);
            let mut na: [TypeId; 8] = [[0] = TYPE_NONE];
            let mut ok = true;
            for i in 0..inst.n {
                let ai = xty(pkg, km, inst.args[i as usize], cm, binds, depth + 1);
                if ai == TYPE_NONE {
                    ok = false;
                }
                na[i as usize] = ai;
            }
            let mut r = TYPE_NONE;
            if ok && y.kind == TypeKind::TYPE_DYN {
                r = ca.intern_dyn(inst.module, inst.decl, na[0..inst.n as usize], y.qualifier);
            } else if ok {
                r = ca.intern_instance(inst.module, inst.decl, na[0..inst.n as usize]);
            }
            r
        },
        _ => ca.intern_type(y),
    };
}

fn extend_of(a: &Ast, fnode: NodeId) NodeId {
    let c = a.container_of(fnode);
    if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND {
        return c;
    }
    return NODE_NONE;
}

const fn callee_key(d: DefId) u64 {
    return skey_mix(3, d.module as u64 << 32 | d.node as u64);
}

fn is_spelled_fn(pkg: &loader::Package, d: DefId) bool {
    let p = pkg;
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() || !p.modules.at(d.module as usize).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    let n = a.at_const(d.node);
    if n.kind != NodeKind::NODE_FUNCTION || a.ext(d.node).function.is_extern() {
        return false;
    }
    let c = a.container_of(d.node);
    return a.ext(d.node).function.body != NODE_NONE || c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE;
}

fn is_concrete_pub_fn(pkg: &loader::Package, d: DefId) bool {
    let p = pkg;
    let a = p.module_ast_const(d.module);
    let n = a.at_const(d.node);
    if n.kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    let f = a.ext(d.node).function;
    if !vis_exported(f.vis) || f.is_extern() || f.body == NODE_NONE || f.generics.len != 0 {
        return false;
    }
    let ext = extend_of(a, d.node);
    return ext == NODE_NONE || a.ext(ext).extend_def.generics.len == 0;
}

fn is_global_extern_fn(pkg: &loader::Package, d: DefId) bool {
    let p = pkg;
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() || !p.modules.at(d.module as usize).has_ast || p.extern_item_scoped(
        d,
    ) {
        return false;
    }
    let a = p.module_ast_const(d.module);
    let n = a.at_const(d.node);
    return n.kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_extern() && !a.ext(d.node).function.is_variadic();
}

fn ty_scoped(p: &loader::Package, m: ModuleId, t: TypeId) bool {
    let a = p.module_ast_const(m);
    let mut x = t;
    for _d in 0..ELEM_CHAIN_MAX {
        if x == TYPE_NONE {
            return false;
        }
        let y = *a.type_at(x);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_OPAQUE {
            return p.extern_item_scoped(DefId { module: y.module, node: y.as_data.decl });
        }
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_SLICE && !y.arr_like() {
            return false;
        }
        x = y.as_data.elem;
    }
    panic("an element chain longer than ELEM_CHAIN_MAX");
}

const ELEM_CHAIN_MAX: u32 = 4096;

extend InlineCtx {
    pub(package) const fn xm_bytes(self: &Self) u64 {
        let b = (self.xm_tys.len() + self.xm_keys.len()) * 8 + self.xm_ko.len() * 13;
        return (b + self.xm_ix.len() * 17 * 2 + self.xm_pfs.len()) as u64;
    }

    pub(package) fn new(store: *const InlineStore) InlineCtx {
        return InlineCtx {
            off: stdlib::env_is("SC_INLINE", "0"),
            stats_on: stdlib::getenv("SC_INLINE_STATS") != null,
            store: store,
        };
    }

    const fn st(self: &Self) &InlineStore {
        return unsafe &*self.store;
    }

    fn relowered(self: &mut Self, pkg: &loader::Package, slot: usize, d: DefId, cm: ModuleId, binds: &Vector<GBind>) Option<
        usize
    > {
        let mut key = callee_key(d) ^ (cm as u64).wrapping_mul(1099511628211u64);
        for i in 0..binds.len() {
            let g = binds.at(i);
            key = (key ^ (g.pm as u64 << 32 | g.pnode as u64)).wrapping_mul(1099511628211u64);
            key = (key ^ g.at as u64).wrapping_mul(1099511628211u64);
        }
        switch self.rl_ix.get(&key) {
            Some(v) => {
                if *v == REJ_BASE {
                    return None;
                }
                return Some((*v) as usize);
            },
            None => {},
        }
        let mut drops = false;
        {
            let k = &self.st().kept.at(slot).body;
            for i in 0..k.blocks_len() {
                drops = drops || k.block_ref(i as u32).term.kind == ir::TM_DROP;
            }
        }
        let mut lw = irl::Lowerer::new(pkg, d.module, d.node);
        for i in 0..binds.len() {
            let g = binds.at(i);
            lw.env.push(irl::LSub { pm: g.pm, pnode: g.pnode, am: cm, at: g.at });
        }
        if drops || !lw.lower_fn(d.node) || lw.body.has_lists || lw.body.has_reflect || lw.user_err != NODE_NONE {
            self.rl_ix.insert(key, REJ_BASE);
            return None;
        }
        let pk = pkg;
        ir_ct::skip_contracts(
            &mut lw.body,
            pk.contract_checks_run(d.module),
            pk.pat_checks_run(),
            null,
            lay::target_for(pk.arch).ptr == 4,
        );
        let mut body = ir::CoreBody::compact_from(&lw.body);
        body.elaborated = true;
        let gp = self.st().kept.at(slot).gp.clone();
        let fg = self.st().kept.at(slot).fg;
        let demand = self.st().kept.at(slot).demand;
        let big = self.st().kept.at(slot).big;
        let vec_only = self.st().kept.at(slot).vec_only;
        let always = self.st().kept.at(slot).always;
        self.rl.push(
            CalleeInfo { body: body, gp: gp, fg: fg, demand: demand, big: big, vec_only: vec_only, always: always },
        );
        let ri = self.rl.len() - 1;
        self.rl_ix.insert(key, ri as u64);
        return Some(ri);
    }

    pub(package) fn kept(self: &Self, d: DefId) bool {
        return self.st().keeps(d);
    }

    pub(package) fn fixed_result(self: &Self, pkg: &loader::Package, d: DefId) bool {
        let slot = self.callee_slot(d);
        if slot >= REJ_BASE {
            return false;
        }
        let k = &self.st().kept.at(slot as usize).body;
        if k.args != 0 {
            return false;
        }
        for i in 0..k.blocks_len() {
            if k.block_ref(i as u32).term.kind == ir::TM_CALL {
                return false;
            }
        }
        for i in 0..k.locals_len() {
            if k.local(i as u32).storage == ir::LS_STATIC_REF && !is_param(pkg, k.local(i as u32).item) {
                return false;
            }
        }
        return true;
    }

    fn callee_slot(self: &Self, d: DefId) u64 {
        let key = callee_key(d);
        switch self.st().keep_ix.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {
                return REJ_BASE | IJ_NOT_FN as u64;
            },
        }
    }
}

const fn is_param(p: &loader::Package, d: DefId) bool {
    return d.node != NODE_NONE && p.module_ast_const(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM;
}

fn scrutinee(p: &loader::Package, b: &ir::CoreBody, o0: u32, s0: usize, l0: u32, bl0: usize) u32 {
    let mut o = o0;
    for _ in 0..4 {
        let op = b.operand(o);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return o;
        }
        let rv = temp_source(b, op.data, s0, l0, bl0);
        if rv.kind == ir::RV_USE {
            o = rv.a;
            continue;
        }
        if rv.kind != ir::RV_DISCRIMINANT || b.place(rv.a).proj_len != 0 {
            return o;
        }
        let y = *p.module_ast_const(b.module).type_at(b.place(rv.a).ty);
        if y.kind != TypeKind::TYPE_ENUM || p.module_ast_const(y.module).enum_has_payload(y.as_data.decl) {
            return o;
        }
        let src = temp_source(b, rv.a, s0, l0, bl0);
        if src.kind != ir::RV_USE {
            return o;
        }
        o = src.a;
    }
    return o;
}

const fn temp_source(b: &ir::CoreBody, pl0: u32, s0: usize, l0: u32, bl0: usize) ir::Rvalue {
    let none = ir::rv(ir::RV_CLOSURE, 0, 0, 0, TYPE_NONE);
    let pl = b.place(pl0);
    let sk = b.local(pl.base).storage;
    if pl.proj_len != 0 || pl.base < l0 || sk != ir::LS_TEMP && sk != ir::LS_USER && sk != ir::LS_INL {
        return none;
    }
    let mut src = none;
    let mut n: u32 = 0;
    for i in s0..b.stmts_len() {
        let st = b.stmt(i as u32);
        if st.kind != ir::ST_ASSIGN || st.place == ir::IR_NONE {
            continue;
        }
        let rv = b.rvalue(st.rvalue);
        if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && b.place(rv.a).base == pl.base {
            return none;
        }
        if b.place(st.place).base == pl.base {
            n += 1;
            if b.place(st.place).proj_len != 0 {
                return none;
            }
            src = rv;
        }
    }
    for i in bl0..b.blocks_len() {
        let t = b.block(i as u32).term;
        for j in 0..pick(t.kind == ir::TM_CALL, t.dests_len, 0) {
            let d = b.dest_arg((t.dests_start + j) as usize);
            if d != ir::IR_NONE && b.place(d).base == pl.base {
                return none;
            }
        }
    }
    return pick(n == 1, src, none);
}

const fn const_value(p: &loader::Package, b: &ir::CoreBody, c: &ir::Constant, v: &mut i64) bool {
    *v = c.val;
    if c.kind != ir::CK_INT {
        return c.kind == ir::CK_BOOL;
    }
    let m = if c.item.node != NODE_NONE {
        c.item.module
    } else {
        b.module
    };
    return c.int_value(&p.modules.at(m as usize).source, v);
}

const fn switch_on_const(p: &loader::Package, b: &ir::CoreBody, o: u32) bool {
    if b.operand(o).kind != ir::OP_CONST {
        return false;
    }
    let c = b.constant(b.operand(o).data);
    let mut v: i64 = 0;
    return c.kind != ir::CK_INT || const_value(p, b, &c, &mut v) && v == c.val;
}

fn int_operand(p: &loader::Package, b: &ir::CoreBody, o: u32, cm: ModuleId, binds: &Vector<GBind>, v: &mut i64) bool {
    let op = b.operand(o);
    if op.kind == ir::OP_CONST {
        let c = b.constant(op.data);
        return const_value(p, b, &c, v);
    }
    let pl = b.place(op.data);
    let l = b.local(pl.base);
    return pl.proj_len == 0 && l.storage == ir::LS_STATIC_REF && is_param(p, l.item) && param_value(
        p,
        l.item,
        cm,
        binds,
        v,
    );
}

fn switch_goes(p: &loader::Package, b: &ir::CoreBody, tm: &ir::Terminator, cm: ModuleId, binds: &Vector<GBind>) u32 {
    let mut v: i64 = 0;
    let mut o = tm.a;
    if b.operand(o).kind != ir::OP_CONST && !b_param_read(p, b, o) {
        o = scrutinee(p, b, o, 0, 0, 0);
    }
    if !int_operand(p, b, o, cm, binds, &mut v) || v < 0 || v > 0xFFFFFFFF {
        return ir::IR_NONE;
    }
    for k in 0..tm.sw_len {
        let pair = b.switch_pair((tm.sw_start + k) as usize);
        if pair >> 32 == v as u64 {
            return (pair & 0xFFFFFFFFu64) as u32;
        }
    }
    return tm.t0;
}

fn reach(b: &ir::CoreBody, from: u32, live: &mut Vector<bool>, stack: &mut Vector<u32>) usize {
    let mut ns: usize = 0;
    stack.clear();
    stack.push(from);
    while stack.len() != 0 {
        let x = stack.pop().unwrap();
        if live[x as usize] {
            continue;
        }
        live.set(x as usize, true);
        let blk = b.block(x);
        ns += blk.stmt_len as usize;
        let t = blk.term;
        if t.kind == ir::TM_SWITCH && b.operand(t.a).kind == ir::OP_CONST {
            let c = b.constant(b.operand(t.a).data);
            let mut to = t.t0;
            for k in 0..t.sw_len {
                let pair = b.switch_pair((t.sw_start + k) as usize);
                if (pair >> 32) as u32 == c.val as u32 {
                    to = (pair & 0xFFFFFFFFu64) as u32;
                    break;
                }
            }
            stack.push(to);
            continue;
        }
        if t.kind == ir::TM_SWITCH {
            for k in 0..t.sw_len {
                stack.push((b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32);
            }
        }
        if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE && t.t0 != ir::IR_NONE {
            stack.push(t.t0);
        }
    }
    return ns;
}

fn live_size(p: &loader::Package, k: &ir::CoreBody, cm: ModuleId, binds: &Vector<GBind>, nb: &mut usize) usize {
    let mut live = Vector::<bool>::new();
    live.resize_default(k.blocks_len());
    let mut stack = Vector::<u32>::new();
    stack.push(k.entry);
    let mut ns: usize = 0;
    *nb = 0;
    while stack.len() != 0 {
        let x = stack.pop().unwrap();
        if live[x as usize] {
            continue;
        }
        live.set(x as usize, true);
        *nb += 1;
        let blk = k.block(x);
        ns += blk.stmt_len as usize;
        let t = blk.term;
        if t.kind == ir::TM_SWITCH {
            let to = switch_goes(p, k, &t, cm, binds);
            if to != ir::IR_NONE {
                stack.push(to);
                continue;
            }
            for j in 0..t.sw_len {
                stack.push((k.switch_pair((t.sw_start + j) as usize) & 0xFFFFFFFFu64) as u32);
            }
        }
        if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE && t.t0 != ir::IR_NONE {
            stack.push(t.t0);
        }
    }
    return ns;
}

fn param_switch(p: &loader::Package, k: &ir::CoreBody) bool {
    let mut reads = false;
    for i in 0..k.locals_len() {
        reads = reads || k.local(i as u32).storage == ir::LS_STATIC_REF && is_param(p, k.local(i as u32).item);
    }
    if !reads {
        return false;
    }
    for i in 0..k.blocks_len() {
        let t = k.block(i as u32).term;
        if t.kind != ir::TM_SWITCH {
            continue;
        }
        if b_param_read(p, k, scrutinee(p, k, t.a, 0, 0, 0)) {
            return true;
        }
    }
    return false;
}

const fn b_param_read(p: &loader::Package, b: &ir::CoreBody, o: u32) bool {
    let op = b.operand(o);
    if op.kind == ir::OP_CONST {
        return false;
    }
    let pl = b.place(op.data);
    let l = b.local(pl.base);
    return pl.proj_len == 0 && l.storage == ir::LS_STATIC_REF && is_param(p, l.item);
}

fn env_receiver(p: &loader::Package, b: &ir::CoreBody, t: &ir::Terminator) bool {
    let d = t.callee;
    let a = p.module_ast_const(d.module);
    if a.extend_arity(d.node) <= 0 || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || t.recv != TYPE_NONE {
        return false;
    }
    let ps = a.ext(d.node).function.params;
    if ps.len != 0 {
        let nm = a.at_const(a.at_const(a.list(ps)[0]).as_data.parameter.name).as_data.name.text;
        if p.modules.at(d.module as usize).source.as_str().slice(nm.start as usize, nm.end as usize) == "self" {
            return false;
        }
    }
    let tn = a.ext(a.container_of(d.node)).extend_def.target_type;
    let mut tg = TyInstance {};
    let mut tdecl = a.resolution_def(tn);
    if a.targs_of(a.type_of(tn), &mut tg) {
        tdecl = DefId { module: tg.module, node: tg.decl };
    }
    if t.dests_len == 1 {
        let ba = p.module_ast_const(b.module);
        let mut dt = b.place(b.dest_arg(t.dests_start as usize)).ty;
        for _ in 0..4 {
            let y = *ba.type_at(dt);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            dt = y.as_data.elem;
        }
        let mut it = TyInstance {};
        if ba.targs_of(dt, &mut it) && it.module == tdecl.module && it.decl == tdecl.node {
            return false;
        }
    }
    if tdecl.node == NODE_NONE || t.targs_len == 0 {
        return true;
    }
    let td = p.module_ast_const(tdecl.module).at_const(tdecl.node);
    return !((td.kind == NodeKind::NODE_STRUCT || td.kind == NodeKind::NODE_ENUM) && p.module_ast_const(tdecl.module).ext(
        tdecl.node,
    ).aggregate.generics.len == t.targs_len);
}

fn is_plain_item(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || Ast::in_body(d.node) {
        return false;
    }
    let a = p.module_ast_const(d.module);
    let c = a.container_of(d.node);
    return c == NODE_NONE || a.at_const(c).kind == NodeKind::NODE_EXTEND && a.ext(c).extend_def.generics.len == 0;
}

const fn const_or_param(p: &loader::Package, b: &ir::CoreBody, o: u32) bool {
    let op = b.operand(o);
    if op.kind == ir::OP_CONST {
        return true;
    }
    let pl = b.place(op.data);
    return pl.proj_len == 0 && b.local(pl.base).storage == ir::LS_STATIC_REF && is_param(p, b.local(pl.base).item);
}

fn param_param(p: &loader::Package, d: DefId, cm: ModuleId, binds: &Vector<GBind>) DefId {
    for i in 0..binds.len() {
        let g = binds.at(i);
        if g.pm == d.module && g.pnode == d.node {
            let y = *p.module_ast_const(cm).type_at(g.at);
            let q = DefId { module: y.module, node: y.as_data.decl };
            return pick(y.kind == TypeKind::TYPE_GENERIC && is_param(p, q), q, DefId { module: 0, node: NODE_NONE });
        }
    }
    return DefId { module: 0, node: NODE_NONE };
}

fn param_value(p: &loader::Package, d: DefId, cm: ModuleId, binds: &Vector<GBind>, v: &mut i64) bool {
    for i in 0..binds.len() {
        let g = binds.at(i);
        if g.pm == d.module && g.pnode == d.node {
            let y = *p.module_ast_const(cm).type_at(g.at);
            *v = y.as_data.value;
            return y.kind == TypeKind::TYPE_CONST;
        }
    }
    return false;
}

fn multi_alias(b: &ir::CoreBody, dpl: u32, nret: u32, alias: &mut Vector<u32>) bool {
    alias.truncate(0);
    alias.push(b.place(dpl).base);
    let mut grew = true;
    let mut rounds = 0;
    while grew && rounds < 4 {
        grew = false;
        rounds += 1;
        for i in 0..b.stmts_len() {
            let x = alias_copy(b, i, alias);
            if x != ir::IR_NONE && !alias.contains(&x) {
                alias.push(x);
                grew = true;
            }
        }
    }
    let mut cops = Vector::<u32>::new();
    for k in 0..b.stmts_len() {
        if alias_copy(b, k, alias) != ir::IR_NONE {
            cops.push(b.rvalue(b.stmt(k as u32).rvalue).a);
        }
    }
    for i in 0..b.operands_len() {
        let o = b.operand(i as u32);
        if o.kind == ir::OP_CONST || !alias.contains(&b.place(o.data).base) {
            continue;
        }
        let p = b.place(o.data);
        if p.proj_len == 0 {
            if !cops.contains(&(i as u32)) {
                return false;
            }
        } else if b.proj(p.proj_start).kind != ir::PJ_FIELD || b.proj(p.proj_start).data >= nret {
            return false;
        }
    }
    return true;
}

const fn alias_copy(b: &ir::CoreBody, i: usize, alias: &Vector<u32>) u32 {
    let st = b.stmt(i as u32);
    if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
        return ir::IR_NONE;
    }
    let rv = b.rvalue(st.rvalue);
    if rv.kind != ir::RV_USE {
        return ir::IR_NONE;
    }
    let o = b.operand(rv.a);
    if o.kind == ir::OP_CONST || b.place(o.data).proj_len != 0 || !alias.contains(&b.place(o.data).base) {
        return ir::IR_NONE;
    }
    return b.place(st.place).base;
}

const fn alias_copy_t(bt: &ir::CoreTables, i: usize, alias: &Vector<u32>) u32 {
    let st = *bt.statements.at(i);
    if st.kind != ir::ST_ASSIGN || bt.places.at(st.place as usize).proj_len != 0 {
        return ir::IR_NONE;
    }
    let rv = *bt.rvalues.at(st.rvalue as usize);
    if rv.kind != ir::RV_USE {
        return ir::IR_NONE;
    }
    let o = *bt.operands.at(rv.a as usize);
    if o.kind == ir::OP_CONST || bt.places.at(o.data as usize).proj_len != 0 || !alias.contains(
        &bt.places.at(o.data as usize).base,
    ) {
        return ir::IR_NONE;
    }
    return bt.places.at(st.place as usize).base;
}

fn vet_decl(pkg: &loader::Package, d: DefId, ext: &mut NodeId, demand: &mut bool) u64 {
    let p = pkg;
    if d.module as usize >= p.modules.len() || !p.modules.at(d.module as usize).has_ast {
        return REJ_BASE | IJ_NOT_FN as u64;
    }
    let a = p.module_ast_const(d.module);
    let n = a.at_const(d.node);
    if n.kind != NodeKind::NODE_FUNCTION {
        return REJ_BASE | IJ_NOT_FN as u64;
    }
    let f = a.ext(d.node).function;
    let c = a.container_of(d.node);
    if f.is_extern() || f.body == NODE_NONE || c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE {
        return REJ_BASE | IJ_NOT_FN as u64;
    }
    for k in 0..a.attrs.len() {
        if a.attrs.at(k).owner != d.node {
            continue;
        }
        let kd = a.attrs.at(k).kind;
        let benign = kd == AttrKind::ATTR_INLINE as u8 || kd == AttrKind::ATTR_ALWAYS_INLINE as u8 || kd == AttrKind::ATTR_USED as u8 || kd == AttrKind::ATTR_UNUSED as u8 || kd == AttrKind::ATTR_FMT_SKIP as u8 || kd == AttrKind::ATTR_NO_CONST as u8 || kd == AttrKind::ATTR_PLATFORM as u8 || kd == AttrKind::ATTR_ARCH as u8 || kd == AttrKind::ATTR_WHEN as u8 || kd == AttrKind::ATTR_TARGET_FEATURE as u8 || kd == AttrKind::ATTR_TAIL_RECURSE as u8 || kd == AttrKind::ATTR_PROVE_EXHAUSTIVE as u8 || kd == AttrKind::ATTR_REFINES as u8;
        if !benign {
            return REJ_BASE | IJ_NOT_FN as u64;
        }
    }
    *ext = extend_of(a, d.node);
    *demand = (f.generics.len != 0 || *ext != NODE_NONE && a.ext(*ext).extend_def.generics.len != 0) && a.assert_fns.contains(
        &d.node,
    );
    return 0;
}

const fn called_bit(base: &Vector<usize>, d: DefId) i64 {
    let m = d.module as usize;
    if Ast::in_body(d.node) || d.node as usize >= (base[m + 1] - base[m]) * 64 {
        return -1;
    }
    return (base[m] * 64 + d.node as usize) as i64;
}

extend InlineStore {
    pub(package) fn keeps(self: &Self, d: DefId) bool {
        return switch self.keep_ix.get(&callee_key(d)) {
            Some(v) => *v < REJ_BASE,
            None => false,
        };
    }

    pub(package) fn reach_skips(self: &Self, d: DefId) bool {
        let k = callee_key(d);
        if self.lir_small.len() != 0 && self.lir_small.contains(&k) {
            return true;
        }
        return switch self.keep_ix.get(&k) {
            Some(v) => *v < REJ_BASE,
            None => false,
        };
    }

    pub(package) fn new() InlineStore {
        return InlineStore {
            keep_ix: Map::<u64, u64>::new(),
            kept: Vector::<CalleeInfo>::new(),
            vec_ix: Map::<u64, u64>::new(),
            vec_bodies: Vector::<ir::CoreBody>::new(),
            lir_small: Set::<u64>::new(),
        };
    }

    pub(package) fn vec_body(self: &Self, d: DefId) *const ir::CoreBody {
        return switch self.vec_ix.get(&callee_key(d)) {
            Some(v) => self.vec_bodies.at((*v) as usize),
            None => null,
        };
    }

    pub(package) fn vec_body_ref(self: &Self, d: DefId) Option<&ir::CoreBody> {
        return switch self.vec_ix.get(&callee_key(d)) {
            Some(v) => Some(self.vec_bodies.at((*v) as usize)),
            None => None,
        };
    }
}

// Shared read-only context for parallel `inline_called_chunk` marking of reachable callee bits.
struct InlineCalledCtx {
    pkg: *const loader::Package,
    keep: *const irl::Keep,
    base: *const Vector<usize>, // per-module word offsets into `called`
    called: *mut u64, // atomic bitset of called or trait-dispatched functions
    nk: usize,
    nchunks: usize,
    lir_mode: bool,
}

fn inline_called_chunk(raw: *mut void, c: usize) {
    // Safety: caller keeps `InlineCalledCtx` and its backing `pkg`/`keep`/`base`/`called` slices alive
    // across the parallel job; workers partition `[0, nk)` disjointly and update `called` atomically.
    let ctx = unsafe &*(raw as *const InlineCalledCtx);
    let lo = ctx.nk * c / ctx.nchunks;
    let hi = ctx.nk * (c + 1) / ctx.nchunks;
    let p = unsafe &*ctx.pkg;
    let keep = unsafe &*ctx.keep;
    let base = unsafe &*ctx.base;
    let mut scratch_raw = Vector::<u8>::new();
    let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for i in lo..hi {
        let lw = keep.kept.at(i);
        let d = lw.owner;
        if lw.nblocks != 0 {
            let b = keep.body_or_unpack(i, &mut scratch_raw, &mut scratch_body);
            for k in 0..b.blocks_len() {
                let t = &b.block(k as u32).term;
                if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && (!ctx.lir_mode || t.proved == ir::CP_NO_PANIC) {
                    let at = called_bit(base, t.callee);
                    if at >= 0 {
                        let wp = unsafe (ctx.called + at as usize / 64);
                        let _ = unsafe atomic::or_u64(wp, 1u64 << at as u64 % 64, 0);
                    }
                }
            }
        }
        let at = called_bit(base, d);
        if at >= 0 {
            let a = p.module_ast_const(d.module);
            let ext = extend_of(a, d.node);
            if ext != NODE_NONE && a.ext(ext).extend_def.interface_type != NODE_NONE {
                let wp = unsafe (ctx.called + at as usize / 64);
                let _ = unsafe atomic::or_u64(wp, 1u64 << at as u64 % 64, 0);
            }
        }
    }
}

// Per-chunk output buckets merged serially into `InlineStore` after parallel vetting.
struct InlineVetOut {
    vec_k: Vector<u64>,
    vec_b: Vector<ir::CoreBody>,
    vec_cands: Vector<u32>,
    vet_k: Vector<u64>,
    vet_r: Vector<u64>, // `0` for accepted, `REJ_BASE | IJ_*` for rejected
    vet_info: Vector<Option<CalleeInfo>>,
    lir_small: Vector<u64>,
}

// Shared read-only context for parallel `inline_vet_chunk` callee vetting.
struct InlineVetCtx {
    pkg: *const loader::Package,
    keep: *const irl::Keep,
    base: *const Vector<usize>,
    called: *const u64,
    outs: *mut InlineVetOut,
    nk: usize,
    nchunks: usize,
    vec_prog: bool,
    lir_mode: bool,
}

fn inline_vet_chunk(raw: *mut void, c: usize) {
    // Safety: caller keeps `InlineVetCtx` alive across the parallel job; each worker `c` owns `outs[c]` exclusively.
    let ctx = unsafe &*(raw as *const InlineVetCtx);
    let lo = ctx.nk * c / ctx.nchunks;
    let hi = ctx.nk * (c + 1) / ctx.nchunks;
    let p = unsafe &*ctx.pkg;
    let keep = unsafe &*ctx.keep;
    let base = unsafe &*ctx.base;
    let out = unsafe &mut *(ctx.outs + c);
    let mut scratch_raw = Vector::<u8>::new();
    let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    let mut seen = Vector::<bool>::new();
    let mut work = Vector::<u32>::new();
    for i in lo..hi {
        let lw = keep.kept.at(i);
        let d = lw.owner;
        if Ast::in_body(d.node) {
            continue;
        }
        let key = callee_key(d);
        let need_vec = ctx.vec_prog && lw.closures.len() == 0;
        let at = called_bit(base, d);
        let is_called = at >= 0 && (unsafe *(ctx.called + at as usize / 64) >> at as u64 % 64 & 1) != 0;
        if !need_vec && !is_called {
            if ctx.lir_mode && (lw.inline_size_ok() || always_inline(p, d)) {
                let mut ext = NODE_NONE;
                let mut demand = false;
                if vet_decl(p, d, &mut ext, &mut demand) == 0 {
                    out.lir_small.push(key);
                }
            }
            continue;
        }
        let b = keep.body_or_unpack(i, &mut scratch_raw, &mut scratch_body);
        if need_vec {
            if holds_vector(b, p) {
                out.vec_k.push(key);
                out.vec_b.push(ir::CoreBody::compact_from(b));
            } else if lw.nblocks != 0 && has_call_cycle(b, &mut seen, &mut work) {
                out.vec_cands.push(i as u32);
            }
        }
        if !is_called {
            if ctx.lir_mode && (lw.inline_size_ok() || always_inline(p, d)) {
                let mut ext = NODE_NONE;
                let mut demand = false;
                if vet_decl(p, d, &mut ext, &mut demand) == 0 {
                    out.lir_small.push(key);
                }
            }
            continue;
        }
        let mut r: u64 = 0;
        let mut info = Option::<CalleeInfo>::None;
        if !lw.inline_size_ok() && !param_switch(p, b) && !always_inline(p, d) {
            r = REJ_BASE | IJ_TOO_BIG as u64;
        } else {
            let mut ext = NODE_NONE;
            let mut demand = false;
            r = vet_decl(p, d, &mut ext, &mut demand);
            if r == 0 {
                r = vet_body_ro(p, d, ext, b, lw.closures.len(), demand, ctx.vec_prog, &mut info);
            }
        }
        out.vet_k.push(key);
        out.vet_r.push(r);
        out.vet_info.push(info);
    }
}

extend InlineStore {
    /// Vet every kept env-free function body in `keep` and compact-copy accepted callees into this store.
    ///
    /// Runs three phases: parallel call-graph reachability bitset (plus transitive `@simd` callees),
    /// parallel callee vetting into per-chunk buckets merged deterministically, and a `MAX_DEPTH`-bounded
    /// fixpoint collecting bodies whose loops call vector-holding functions.
    pub(package) fn build(self: &mut Self, pkg: &loader::Package, keep: &irl::Keep) {
        // Phase 1: size the per-node `called` bitset and mark direct calls / interface methods in parallel.
        let p = pkg;
        let mut base = Vector::<usize>::new();
        let mut words: usize = 0;
        for m in 0..p.modules.len() {
            base.push(words);
            if p.modules.at(m).has_ast {
                words += (p.module_ast_const(m as ModuleId).nodes.len() + 63) / 64;
            }
        }
        base.push(words);
        let mut called = Vector::<u64>::new();
        called.resize_default(words);
        let vec_prog = p.names_vectors();
        let lir_mode = p.native && p.lir_opt;
        let nk = keep.kept.len();
        let nchunks = if p.jobs == 1 || nk < 256 {
            1
        } else {
            (p.jobs as usize * 4).min((nk + 63) / 64).max(1)
        };
        if nk != 0 && words != 0 {
            let mut cctx = InlineCalledCtx {
                pkg: pkg,
                keep: keep,
                base: &base,
                called: called.as_mut_ptr(),
                nk: nk,
                nchunks: nchunks,
                lir_mode: lir_mode,
            };
            par::chunks(nchunks, p.jobs, inline_called_chunk, &mut cctx);
            // Under LIR optimization, transitively mark callees of `@simd` functions so feature clones can inline them.
            if lir_mode && p.simd_table.len() != 0 {
                let mut simd_set = Vector::<u64>::new();
                simd_set.resize_default(words);
                for e in 0..p.simd_table.len() {
                    let en = *p.simd_table.at(e);
                    let at = called_bit(&base, DefId { module: en.module, node: en.node });
                    if at >= 0 {
                        let w = at as usize / 64;
                        let bit = 1u64 << at as u64 % 64;
                        simd_set[w] |= bit;
                    }
                }
                let mut scratch_raw = Vector::<u8>::new();
                let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
                for _ in 0..MAX_DEPTH {
                    let mut added = false;
                    for i in 0..nk {
                        let lw = keep.kept.at(i);
                        let oat = called_bit(&base, lw.owner);
                        if oat < 0 || (simd_set[oat as usize / 64] >> oat as u64 % 64 & 1) == 0 || lw.nblocks == 0 {
                            continue;
                        }
                        let b = keep.body_or_unpack(i, &mut scratch_raw, &mut scratch_body);
                        for k in 0..b.blocks_len() {
                            let t = &b.block(k as u32).term;
                            if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
                                let at = called_bit(&base, t.callee);
                                if at >= 0 {
                                    let w = at as usize / 64;
                                    let bit = 1u64 << at as u64 % 64;
                                    called[w] |= bit;
                                    if (simd_set[w] & bit) == 0 {
                                        simd_set[w] |= bit;
                                        added = true;
                                    }
                                }
                            }
                        }
                    }
                    if !added {
                        break;
                    }
                }
            }
        }
        // Phase 2: vet called bodies in parallel, then merge per-chunk outputs in chunk order for determinism.
        let mut vec_cands = Vector::<u32>::new();
        if nk != 0 {
            let mut outs = Vector::<InlineVetOut>::with_capacity(nchunks);
            for _ in 0..nchunks {
                outs.push(
                    InlineVetOut {
                        vec_k: Vector::<u64>::new(),
                        vec_b: Vector::<ir::CoreBody>::new(),
                        vec_cands: Vector::<u32>::new(),
                        vet_k: Vector::<u64>::new(),
                        vet_r: Vector::<u64>::new(),
                        vet_info: Vector::<Option<CalleeInfo>>::new(),
                        lir_small: Vector::<u64>::new(),
                    },
                );
            }
            let mut vctx = InlineVetCtx {
                pkg: pkg,
                keep: keep,
                base: &base,
                called: called.as_ptr(),
                outs: outs.as_mut_ptr(),
                nk: nk,
                nchunks: nchunks,
                vec_prog: vec_prog,
                lir_mode: lir_mode,
            };
            par::chunks(nchunks, p.jobs, inline_vet_chunk, &mut vctx);
            for c in 0..nchunks {
                let o = outs.index_mut(c);
                for j in 0..o.lir_small.len() {
                    self.lir_small.insert(o.lir_small[j]);
                }
                for j in 0..o.vec_k.len() {
                    let key = o.vec_k[j];
                    if !self.vec_ix.contains_key(&key) {
                        self.vec_ix.insert(key, self.vec_bodies.len() as u64);
                        self.vec_bodies.push(
                            replace(o.vec_b.index_mut(j), ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0)),
                        );
                    }
                }
                if vec_prog {
                    vec_cands.extend_from_slice(&o.vec_cands);
                }
                for j in 0..o.vet_k.len() {
                    let key = o.vet_k[j];
                    if self.keep_ix.contains_key(&key) {
                        continue;
                    }
                    let r = o.vet_r[j];
                    if r == 0 {
                        switch replace(o.vet_info.index_mut(j), Option::<CalleeInfo>::None) {
                            Some(ci) => {
                                let slot = self.kept.len() as u64;
                                self.kept.push(ci);
                                self.keep_ix.insert(key, slot);
                            },
                            None => {},
                        }
                    } else {
                        self.keep_ix.insert(key, r);
                    }
                }
            }
        }
        // Phase 3: transitively record bodies that loop into vector-holding callees for feature-clone re-emission.
        if !vec_prog || vec_cands.len() == 0 {
            return;
        }
        let mut seen = Vector::<bool>::new();
        let mut work = Vector::<u32>::new();
        let mut scratch_raw = Vector::<u8>::new();
        let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for _ in 0..MAX_DEPTH {
            let mut added = false;
            for c in 0..vec_cands.len() {
                let i = vec_cands[c] as usize;
                let lw = keep.kept.at(i);
                let d = lw.owner;
                let key = callee_key(d);
                if self.vec_ix.contains_key(&key) {
                    continue;
                }
                let b = keep.body_or_unpack(i, &mut scratch_raw, &mut scratch_body);
                if !self.loops_into_vector(b, &mut seen, &mut work) {
                    continue;
                }
                self.vec_ix.insert(key, self.vec_bodies.len() as u64);
                self.vec_bodies.push(ir::CoreBody::compact_from(b));
                added = true;
            }
            if !added {
                break;
            }
        }
    }

    fn loops_into_vector(self: &Self, b: &ir::CoreBody, seen: &mut Vector<bool>, work: &mut Vector<u32>) bool {
        for k in 0..b.blocks_len() {
            let t = &b.block_ref(k as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || t.targs_len != 0 {
                continue;
            }
            switch self.vec_body_ref(t.callee) {
                Some(vb) => {
                    if !size_within(vb, VEC_SCALE) {
                        continue;
                    }
                },
                None => {
                    continue;
                },
            }
            if in_cycle(b, k as u32, seen, work) {
                return true;
            }
        }
        return false;
    }
}

fn vet_body_ro(
    pkg: &loader::Package,
    d: DefId,
    ext: NodeId,
    body: &ir::CoreBody,
    nclosures: usize,
    demand: bool,
    vec_prog: bool,
    out_info: &mut Option<CalleeInfo>,
) u64 {
    let p = pkg;
    let a = p.module_ast_const(d.module);
    let f = a.ext(d.node).function;
    let shape = REJ_BASE | IJ_SHAPE as u64;
    let mut vec_only = false;
    if body.has_reflect || body.has_zst_cond || nclosures != 0 {
        return shape;
    }
    for i in 0..body.blocks_len() {
        let tk = &body.block_ref(i as u32).term;
        if tk.kind == ir::TM_RETURN && tk.args_len == ir::RET_CANCEL {
            return shape;
        }
        if tk.kind == ir::TM_ASSERT && tk.proved != ir::CP_ASSUME {
            return shape;
        }
        vec_only = vec_only || tk.kind == ir::TM_CALL && tk.intr < ir::CI_ATOMIC_LOAD && (tk.targs_len != 0 || tk.callee.node == NODE_NONE || !is_concrete_pub_fn(
            pkg,
            tk.callee,
        ) && !is_global_extern_fn(pkg, tk.callee));
        if tk.kind == ir::TM_CALL && tk.intr < ir::CI_ATOMIC_LOAD && tk.callee.node != NODE_NONE && !is_spelled_fn(
            pkg,
            tk.callee,
        ) && !is_global_extern_fn(pkg, tk.callee) {
            return shape;
        }
        if tk.kind == ir::TM_CALL && tk.callee.node != NODE_NONE && env_receiver(p, body, tk) {
            return shape;
        }
    }
    for i in 0..body.locals_len() {
        if ty_scoped(p, body.module, body.local(i as u32).ty) || body.local(i as u32).storage == ir::LS_STATIC_REF && p.extern_item_scoped(
            body.local(i as u32).item,
        ) {
            return shape;
        }
        if body.local(i as u32).storage == ir::LS_STATIC_REF && !is_param(p, body.local(i as u32).item) && !is_plain_item(
            p,
            body.local(i as u32).item,
        ) {
            return shape;
        }
    }
    for i in 0..body.rvalues_len() {
        let rv = body.rvalue(i as u32);
        let mut bad = rv.kind == ir::RV_CLOSURE;
        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_COERCE_FROM as u32 {
            bad = true;
        }
        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_VA_START || rv.c == ir::IN_VA_ARG || rv.c == ir::IN_VA_END || rv.c == ir::IN_ASM || rv.c == ir::IN_REFLECT) {
            bad = true;
        }
        if rv.kind == ir::RV_REPEAT && body.is_generic && !const_or_param(p, body, rv.b) {
            bad = true;
        }
        if bad {
            return shape;
        }
    }
    for i in 0..body.consts_len() {
        let c9 = body.constant(i as u32);
        if c9.kind == ir::CK_WIDE {
            return shape;
        }
        if c9.kind == ir::CK_ITEM && !is_spelled_fn(pkg, c9.item) {
            return shape;
        }
        vec_only = vec_only || c9.kind == ir::CK_ITEM && (c9.targ_len() != 0 || !is_concrete_pub_fn(pkg, c9.item));
    }
    for i in 0..body.locals_len() {
        vec_only = vec_only || body.local(i as u32).storage == ir::LS_STATIC_REF && !is_param(
            p,
            body.local(i as u32).item,
        );
    }
    let always = always_native(pkg, d);
    vec_only = vec_only && !always;
    if vec_only && !vec_prog {
        return shape;
    }
    let kb = ir::CoreBody::compact_from(body);
    let mut gp = Vector::<NodeId>::new();
    if ext != NODE_NONE {
        let xg = a.ext(ext).extend_def.generics;
        for i in 0..xg.len {
            gp.push(a.list(xg)[i as usize]);
        }
    }
    let fgl = f.generics;
    for i in 0..fgl.len {
        gp.push(a.list(fgl)[i as usize]);
    }
    *out_info = Some(
        CalleeInfo {
            body: kb,
            gp: gp,
            fg: fgl.len,
            demand: demand,
            big: !body.inline_size_ok && a.attr_of(d.node, AttrKind::ATTR_ALWAYS_INLINE) == null,
            vec_only: vec_only,
            always: always,
        },
    );
    return 0;
}

/// Return true if `b` would be accepted into `InlineStore::kept` or `vec_bodies`.
pub(package) fn would_keep(p: &loader::Package, b: &ir::CoreBody, closures_len: usize) bool {
    let d = b.owner;
    if Ast::in_body(d.node) {
        return false;
    }
    let vec_prog = p.names_vectors();
    if vec_prog && closures_len == 0 && holds_vector(b, p) {
        return true;
    }
    if !b.inline_size_ok && !param_switch(p, b) && !always_inline(p, d) {
        return false;
    }
    let mut ext = NODE_NONE;
    let mut demand = false;
    if vet_decl(p, d, &mut ext, &mut demand) != 0 {
        return false;
    }
    let mut info = Option::<CalleeInfo>::None;
    return vet_body_ro(p, d, ext, b, closures_len, demand, vec_prog, &mut info) == 0;
}

pub(package) fn stats_line(st: &InlineStats, out: &mut String) {
    out.push_str("inline considered ");
    out.push_u64(st.considered);
    out.push_str(" inlined ");
    out.push_u64(st.inlined);
    out.push_str(" reasons");
    for i in 0..IJ_COUNT {
        out.push_str(" ");
        out.push_u64(st.reasons[i]);
    }
}

/// Inline qualifying calls inside `lw.body` in place, revisiting spliced blocks up to `MAX_DEPTH`.
///
/// Precondition: `lw.body` is a valid Core IR body and `cx` holds the immutable `InlineStore`.
/// Maintains caller reachability (`live`), address-exposure (`expo`), single-write (`wr`), and cached
/// type-translation tables across splices; skips bodies containing `IN_REFLECT` intrinsics.
pub(package) fn run(lw: &mut irl::Lowerer, cx: &mut InlineCtx, st: &mut InlineStats) {
    // Phase 1: fast bailout when no direct call exists or reflection forbids body rewriting.
    let mut any = false;
    for i in 0..lw.body.blocks_len() {
        let t = &lw.body.block(i as u32).term;
        if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    for i in 0..lw.body.rvalues_len() {
        let rv = lw.body.rvalue(i as u32);
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_REFLECT {
            return;
        }
    }
    // Phase 2: borrow reusable scratch buffers from `cx` and seed reachability from `entry`.
    let pkg = lw.p();
    let owner_key = callee_key(lw.body.owner);
    let mut blk_origin = replace(&mut cx.sc_blk_origin, Vector::<u32>::new());
    blk_origin.truncate(0);
    blk_origin.resize_default(lw.body.blocks_len());
    for i in 0..lw.body.blocks_len() {
        blk_origin.set(i, ir::IR_NONE);
    }
    let mut origins = replace(&mut cx.sc_origins, Vector::<Origin>::new());
    origins.truncate(0);
    let mut added: usize = 0;
    let mut binds = replace(&mut cx.sc_binds, Vector::<GBind>::new());
    let mut tymap = replace(&mut cx.sc_tymap, Map::<u64, u64>::new());
    let mut pairs = replace(&mut cx.sc_pairs, Vector::<u64>::new());
    let mut tys = replace(&mut cx.sc_tys, Vector::<u64>::new());
    let mut wire = replace(&mut cx.sc_wire, Vector::<u8>::new());
    let mut probe = replace(&mut cx.sc_probe, Vector::<TypeId>::new());
    let mut shape = replace(&mut cx.sc_shape, Vector::<u64>::new());
    let mut alias = Vector::<u32>::new();
    let mut live = replace(&mut cx.sc_live, Vector::<bool>::new());
    let mut stack = replace(&mut cx.sc_stack, Vector::<u32>::new());
    live.clear();
    live.resize_default(lw.body.blocks_len());
    let _ = reach(&lw.body, lw.body.entry, &mut live, &mut stack);
    let vec_caller = holds_vector(&lw.body, pkg);
    let mut expo = replace(&mut cx.sc_expo, Vector::<u32>::new());
    let mut oref = replace(&mut cx.sc_oref, Vector::<u32>::new());
    let mut orph = replace(&mut cx.sc_orph, Vector::<u32>::new());
    orph.truncate(0);
    let mut expo_on = false;
    let mut wr = replace(&mut cx.sc_writes, Writes { cnt: Vector::<u32>::new(), rv: Vector::<u32>::new() });
    let mut wr_on = false;
    let mut pf = replace(&mut cx.sc_pf, Vector::<u8>::new());
    let cl = pkg.module_ast_const(lw.body.owner.module).closure_fact_ref(lw.body.owner.node).is_some();
    let budget = MAX_ADDED_STMTS * pick(vec_caller, VEC_SCALE, 1usize);
    let mut reserved = false;
    // Phase 3: forward worklist over blocks (growing as splices append blocks), checking eligibility,
    // unifying generic parameters, translating types, validating argument wiring, and splicing.
    let mut bi: usize = 0;
    while bi < lw.body.blocks_len() {
        let t = lw.body.block(bi as u32).term;
        bi += 1;
        if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || !live[bi - 1] || t.proved == ir::CP_BOUNDS {
            continue;
        }
        if cx.only_nopanic && t.proved != ir::CP_NO_PANIC {
            continue;
        }
        st.considered += 1;
        if cx.deps_on {
            cx.deps.push(t.callee.module as u64 << 32 | t.callee.node as u64);
        }
        if cx.only_fixed && !cx.fixed_result(pkg, t.callee) && !always_native(pkg, t.callee) {
            st.reasons[IJ_SHAPE as usize] = st.reasons[IJ_SHAPE as usize] + 1;
            continue;
        }
        if t.is_variadic {
            st.reasons[IJ_ARITY as usize] = st.reasons[IJ_ARITY as usize] + 1;
            continue;
        }
        let key = callee_key(t.callee);
        let mut depth: usize = 0;
        let mut cyc = key == owner_key;
        let mut oi = blk_origin[bi - 1];
        while oi != ir::IR_NONE {
            depth += 1;
            if origins.at(oi as usize).key == key {
                cyc = true;
            }
            oi = origins.at(oi as usize).parent;
        }
        if cyc {
            st.reasons[IJ_RECURSIVE as usize] = st.reasons[IJ_RECURSIVE as usize] + 1;
            continue;
        }
        if depth >= MAX_DEPTH {
            st.reasons[IJ_DEPTH as usize] = st.reasons[IJ_DEPTH as usize] + 1;
            continue;
        }
        let ca = pkg.module_ast_const(t.callee.module);
        if ca.at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION && ca.ext(t.callee.node).function.needs_features() && !cf::contains(
            pkg.fn_set(lw.body.owner.module, lw.body.owner.node),
            pkg.fn_features(t.callee.module, t.callee.node),
        ) {
            st.reasons[IJ_NOT_FN as usize] = st.reasons[IJ_NOT_FN as usize] + 1;
            continue;
        }
        let slot = cx.callee_slot(t.callee);
        if slot >= REJ_BASE {
            let rr = (slot & 0xFFu64) as usize;
            st.reasons[rr] = st.reasons[rr] + 1;
            continue;
        }
        let ki0 = cx.st().kept.at(slot as usize);
        let k0 = &ki0.body;
        let mut void_dest = false;
        if k0.returns == 0 && t.dests_len == 1 {
            let dpl = lw.body.dest_arg(t.dests_start as usize);
            void_dest = eff_pty(&lw.body, dpl) == Ast::builtin(BuiltinType::BT_VOID);
        }
        let multi = k0.returns > 1 && t.dests_len == 1;
        if k0.args != t.args_len || k0.returns != t.dests_len && !void_dest && !multi {
            st.reasons[IJ_ARITY as usize] = st.reasons[IJ_ARITY as usize] + 1;
            continue;
        }
        if ki0.vec_only && !vec_caller && t.proved != ir::CP_NO_PANIC {
            st.reasons[IJ_SHAPE as usize] = st.reasons[IJ_SHAPE as usize] + 1;
            continue;
        }
        if !ki0.big && !ki0.always && added + k0.stmts_len() + k0.args as usize + k0.returns as usize > budget {
            st.reasons[IJ_BUDGET as usize] = st.reasons[IJ_BUDGET as usize] + 1;
            continue;
        }
        // Unify callee parameter, return, receiver, and explicit type arguments into `binds`.
        binds.truncate(0);
        let cm = lw.body.module;
        let km = t.callee.module;
        for j in 0..k0.args {
            let opid = lw.body.oper_arg((t.args_start + j) as usize);
            let cty = lw.body.operand(opid).ty;
            unify(pkg, km, k0.local(k0.returns + j).ty, cm, cty, &mut binds, 0);
        }
        for r in 0..k0.returns {
            if !multi {
                let dpl = lw.body.dest_arg((t.dests_start + r) as usize);
                unify(pkg, km, k0.local(r).ty, cm, lw.body.place(dpl).ty, &mut binds, 0);
            }
        }
        let ka = pkg.module_ast_const(km);
        if t.recv != TYPE_NONE && ka.extend_arity(t.callee.node) > 0 {
            let xt = ka.ext(ka.container_of(t.callee.node)).extend_def.target_type;
            unify(pkg, km, ka.type_of(xt), cm, t.recv, &mut binds, 0);
        }
        if t.targs_len as usize == ki0.gp.len() && ki0.gp.len() != 0 {
            for i in 0..ki0.gp.len() {
                bind_add(&mut binds, km, ki0.gp[i], lw.body.targ_pool[t.targs_start as usize + i]);
            }
        } else if ki0.fg != 0 && t.targs_len >= ki0.fg {
            let skip = (t.targs_len - ki0.fg) as usize;
            let base0 = ki0.gp.len() - ki0.fg as usize;
            for i in 0..ki0.fg as usize {
                bind_add(&mut binds, km, ki0.gp[base0 + i], lw.body.targ_pool[t.targs_start as usize + skip + i]);
            }
        }
        let has_lists = k0.has_lists;
        let mut rl_idx: usize = usize::MAX;
        if has_lists {
            switch cx.relowered(pkg, slot as usize, t.callee, cm, &binds) {
                Some(ri) => {
                    rl_idx = ri;
                },
                None => {
                    st.reasons[IJ_GENERIC as usize] = st.reasons[IJ_GENERIC as usize] + 1;
                    continue;
                },
            }
        }
        let ki = if rl_idx != usize::MAX {
            cx.rl.at(rl_idx)
        } else {
            cx.st().kept.at(slot as usize)
        };
        let k = &ki.body;
        let mut kstmts = k.stmts_len();
        if ki.big {
            let mut nb: usize = 0;
            kstmts = live_size(pkg, k, cm, &binds, &mut nb);
            let sc = size_scale(k, pkg);
            if kstmts > MAX_CALLEE_STMTS * sc || nb > MAX_CALLEE_BLOCKS * sc {
                st.reasons[IJ_TOO_BIG as usize] = st.reasons[IJ_TOO_BIG as usize] + 1;
                continue;
            }
            if added + kstmts + k.args as usize + k.returns as usize > budget {
                st.reasons[IJ_BUDGET as usize] = st.reasons[IJ_BUDGET as usize] + 1;
                continue;
            }
        }
        // Look up or build the cached `(slot, caller_module, binds)` type-translation table `tyr`.
        let mut tok9 = true;
        shape.truncate(0);
        shape.push(slot);
        shape.push(cm);
        for i in 0..binds.len() {
            shape.push(binds.at(i).pm as u64 << 32 | binds.at(i).pnode as u64);
            shape.push(binds.at(i).at);
        }
        let mut h9: u64 = 14695981039346656037;
        for i in 0..shape.len() {
            h9 = (h9 ^ shape[i]).wrapping_mul(1099511628211);
        }
        let mut cix: i64 = -1;
        let mut collide = false;
        switch cx.xm_ix.get(&h9) {
            Some(v) => {
                let e = (*v) as usize;
                let ks = cx.xm_ko[e] as usize;
                if same_words(cx.xm_keys[ks..pool_end(&cx.xm_ko, cx.xm_keys.len(), e)], &shape) {
                    cix = (*v) as i64;
                    if unsafe TS_ON {
                        ts_add(TS_XTY_HIT, 1);
                    }
                } else {
                    collide = true;
                }
            },
            _ => {},
        }
        if cix < 0 {
            body_types(k, &mut probe);
            tymap.clear();
            pairs.truncate(0);
            for i in 0..probe.len() {
                let kt = probe[i];
                let kk: u64 = kt;
                if kt == TYPE_NONE || tymap.contains_key(&kk) {
                    continue;
                }
                let nt = xty(pkg, km, kt, cm, &binds, 0);
                if nt == TYPE_NONE {
                    tok9 = false;
                    break;
                }
                tymap.insert(kk, nt);
                pairs.push(kk << 32 | nt as u64);
            }
            if tok9 && !collide {
                cix = cx.xm_ko.len() as i64;
                cx.xm_ko.push(cx.xm_keys.len() as u32);
                for i in 0..shape.len() {
                    cx.xm_keys.push(shape[i]);
                }
                cx.xm_to.push(cx.xm_tys.len() as u32);
                ty_table(&pairs, &mut cx.xm_tys);
                cx.xm_pfo.push(0);
                cx.xm_wf.push(0);
                cx.xm_ix.insert(h9, cix as u64);
            } else if tok9 {
                tys.truncate(0);
                ty_table(&pairs, &mut tys);
            }
        }
        if !tok9 {
            st.reasons[IJ_GENERIC as usize] = st.reasons[IJ_GENERIC as usize] + 1;
            continue;
        }
        let tyr = if cix >= 0 {
            cx.xm_tys[cx.xm_to[cix as usize] as usize..pool_end(&cx.xm_to, cx.xm_tys.len(), cix as usize)]
        } else {
            tys[0..tys.len()]
        };
        // Determine per-argument wiring mode (`W_EXACT`, `W_PTR`, `W_FN`, `W_AUTOREF`, `W_DEREF`) and return compatibility.
        wire.truncate(0);
        let mut wok = true;
        for j in 0..k.args {
            let opid = lw.body.oper_arg((t.args_start + j) as usize);
            let op = lw.body.operand(opid);
            let pt = mty(tyr, k.local(k.returns + j).ty);
            let mut sty = op.ty;
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                sty = eff_pty(&lw.body, op.data);
            }
            if pt == sty && pt != TYPE_NONE {
                wire.push(W_EXACT);
                continue;
            }
            let ca = pkg.module_ast_const(cm);
            let mut mode: u8 = 255;
            if pt != TYPE_NONE && sty != TYPE_NONE {
                let py0 = *ca.type_at(pt);
                let sy0 = *ca.type_at(sty);
                let ptr_like = py0.kind == sy0.kind && (py0.kind == TypeKind::TYPE_REFERENCE || py0.kind == TypeKind::TYPE_POINTER) || py0.kind == TypeKind::TYPE_POINTER && sy0.kind == TypeKind::TYPE_REFERENCE;
                let to_void = py0.kind == TypeKind::TYPE_POINTER && ca.type_at(py0.as_data.elem).kind == TypeKind::TYPE_BUILTIN && ca.type_at(
                    py0.as_data.elem,
                ).builtin() == BuiltinType::BT_VOID;
                if ptr_like && (py0.as_data.elem == sy0.as_data.elem || to_void) {
                    mode = W_PTR;
                } else if py0.kind == TypeKind::TYPE_FUNCTION && py0.fn_sig() && sy0.kind == TypeKind::TYPE_FUNCTION && !sy0.fn_sig() {
                    mode = W_FN;
                }
            }
            if mode == 255 && pt != TYPE_NONE && op.kind == ir::OP_COPY {
                let py = *ca.type_at(pt);
                if py.kind == TypeKind::TYPE_REFERENCE && py.as_data.elem == sty {
                    mode = W_AUTOREF;
                }
                if mode == 255 && sty != TYPE_NONE {
                    let oy = *ca.type_at(sty);
                    if oy.kind == TypeKind::TYPE_REFERENCE && oy.as_data.elem == pt {
                        mode = W_DEREF;
                    }
                }
            }
            if mode == 255 {
                wok = false;
                break;
            }
            wire.push(mode);
        }
        if wok {
            for r in 0..k.returns {
                if !multi && mty(tyr, k.local(r).ty) != eff_pty(
                    &lw.body,
                    lw.body.dest_arg((t.dests_start + r) as usize),
                ) {
                    wok = false;
                    break;
                }
            }
            if multi {
                wok = multi_alias(&lw.body, lw.body.dest_arg(t.dests_start as usize), k.returns, &mut alias);
            }
        }
        for i in 0..k.locals_len() {
            let mut v: i64 = 0;
            let it = k.local(i as u32).item;
            if wok && k.local(i as u32).storage == ir::LS_STATIC_REF && is_param(pkg, it) && !param_value(
                pkg,
                it,
                cm,
                &binds,
                &mut v,
            ) && param_param(pkg, it, cm, &binds).node == NODE_NONE {
                wok = false;
            }
        }
        if !wok {
            st.reasons[IJ_GENERIC as usize] = st.reasons[IJ_GENERIC as usize] + 1;
            continue;
        }
        if !multi {
            alias.truncate(0);
        }
        // Compute or load parameter usage facts (`pf`/`wfree`), lazily initialize exposure/write summaries, and splice.
        let prelude = lw.body.blocks_len() + k.blocks_len();
        let cma = pkg.module_ast_const(cm);
        let b_old = lw.body.blocks_len();
        let mut wfree = false;
        if cix >= 0 && cx.xm_wf[cix as usize] != 0 {
            pf.truncate(0);
            let o = cx.xm_pfo[cix as usize] as usize;
            for q in 0..k.args as usize {
                pf.push(cx.xm_pfs[o + q]);
            }
            wfree = cx.xm_wf[cix as usize] == 2;
        } else {
            wfree = param_facts(pkg, k, cma, tyr, &mut pf);
            if cix >= 0 {
                cx.xm_pfo.set(cix as usize, cx.xm_pfs.len() as u32);
                for q in 0..pf.len() {
                    cx.xm_pfs.push(pf[q]);
                }
                cx.xm_wf.set(cix as usize, pick(wfree, 2u8, 1u8));
            }
        }
        if !expo_on && !wfree && reads_exposure(&lw.body, cma, &t, &wire, &pf) {
            scan_all(pkg, &lw.body, cma, &mut expo);
            expo_on = true;
        }
        if expo_on {
            expose_term(pkg, &lw.body, cma, &t, &mut expo, false);
        }
        if !reserved {
            reserved = true;
            expect_growth(cx, &lw.body, bi - 1, &live, owner_key, budget).reserve_in(&mut lw.body);
        }
        if !wr_on {
            writes_all(&lw.body, &mut wr);
            wr_on = true;
        }
        splice(
            lw,
            ki,
            &t,
            bi - 1,
            tyr,
            &binds,
            &alias,
            &wire,
            &mut blk_origin,
            &mut origins,
            &expo,
            &wr,
            &mut pf,
            wfree,
            cl,
        );
        // Refresh exposure, single-write, orphan-copy, and reachability summaries over the newly appended blocks.
        if expo_on && multi {
            scan_all(pkg, &lw.body, cma, &mut expo);
        } else if expo_on {
            expo.resize_default(lw.body.locals_len());
            scan_from(pkg, &lw.body, cma, b_old, &mut expo);
        }
        if multi {
            writes_all(&lw.body, &mut wr);
        } else {
            writes_term(&lw.body, &t, &mut wr, false);
            writes_from(&lw.body, b_old, &mut wr);
        }
        if !ki.demand {
            for j in 0..t.args_len {
                let o = lw.body.oper_arg((t.args_start + j) as usize);
                if pf[j as usize] >> SUB_SHIFT != SUB_NONE && lw.body.operand(o).kind != ir::OP_CONST {
                    orph.push(o);
                }
            }
        }
        live.resize_default(lw.body.blocks_len());
        let _ = reach(&lw.body, prelude as u32, &mut live, &mut stack);
        added += kstmts + k.args as usize + k.returns as usize;
        st.inlined += 1;
    }
    // Phase 4: return scratch buffers to `cx` and strip dead copies orphaned by direct argument substitution.
    cx.sc_blk_origin = blk_origin;
    cx.sc_origins = origins;
    cx.sc_binds = binds;
    cx.sc_tymap = tymap;
    cx.sc_pairs = pairs;
    cx.sc_tys = tys;
    cx.sc_wire = wire;
    cx.sc_probe = probe;
    cx.sc_shape = shape;
    cx.sc_live = live;
    cx.sc_stack = stack;
    if orph.len() != 0 {
        unread(&mut lw.body, &orph, &mut oref);
    }
    cx.sc_expo = expo;
    cx.sc_writes = wr;
    cx.sc_oref = oref;
    cx.sc_orph = orph;
    cx.sc_pf = pf;
}

fn expect_growth(cx: &InlineCtx, b: &ir::CoreBody, from: usize, live: &Vector<bool>, owner: u64, budget: usize) Growth {
    let mut g = Growth {};
    let kept = &cx.st().kept;
    for i in from..b.blocks_len() {
        let t = &b.block_ref(i as u32).term;
        if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || !live[i] || callee_key(t.callee) == owner {
            continue;
        }
        let slot = cx.callee_slot(t.callee);
        if slot >= REJ_BASE {
            continue;
        }
        let k = &kept.at(slot as usize).body;
        let key = callee_key(t.callee);
        g.add(k);
        for j in 0..k.blocks_len() {
            let kt = &k.block_ref(j as u32).term;
            if kt.kind == ir::TM_CALL && kt.callee.node != NODE_NONE {
                let kk = callee_key(kt.callee);
                let ks = cx.callee_slot(kt.callee);
                if kk != key && kk != owner && ks < REJ_BASE {
                    g.add(&kept.at(ks as usize).body);
                }
            }
        }
        if g.statements >= budget {
            break;
        }
    }
    return g;
}

fn body_types(k: &ir::CoreBody, out: &mut Vector<TypeId>) {
    out.truncate(0);
    out.reserve(
        k.locals_len() + k.places_len() + k.projs_len() + k.operands_len() + k.consts_len() + k.targ_pool.len() + 2 * (k.blocks_len() + k.rvalues_len()),
    );
    for i in 0..k.locals_len() {
        out.push(k.local(i as u32).ty);
    }
    for i in 0..k.places_len() {
        out.push(k.place(i as u32).ty);
    }
    for i in 0..k.projs_len() {
        out.push(k.proj(i as u32).ty);
    }
    for i in 0..k.operands_len() {
        out.push(k.operand(i as u32).ty);
    }
    for i in 0..k.consts_len() {
        out.push(k.constant(i as u32).ty);
    }
    for i in 0..k.targ_pool.len() {
        out.push(k.targ_pool[i]);
    }
    for i in 0..k.blocks_len() {
        let tm = &k.block_ref(i as u32).term;
        out.push(tm.iface);
        out.push(tm.recv);
    }
    for i in 0..k.rvalues_len() {
        let rv = k.rvalue_ref(i as u32);
        out.push(rv.target);
        if takes_type(rv) {
            out.push(rv.b);
        }
    }
}

const fn takes_type(rv: &ir::Rvalue) bool {
    return rv.kind == ir::RV_DYN || rv.kind == ir::RV_INTRINSIC && ir::type_payload(rv.c);
}

/// Substitute generic bindings `binds` across `lw.body` in place; returns false leaving `lw.body` unchanged
/// if any type fails to substitute.
pub(package) fn ground_body(lw: &mut irl::Lowerer, binds: &Vector<GBind>) bool {
    let pkg = lw.p();
    let m = lw.body.module;
    let mut tys = Vector::<TypeId>::new();
    body_types(&lw.body, &mut tys);
    let mut map = Map::<u64, u64>::new();
    let mut pairs = Vector::<u64>::new();
    for i in 0..tys.len() {
        let t = tys[i];
        if t == TYPE_NONE || map.contains_key(&(t as u64)) {
            continue;
        }
        let g = xty(pkg, m, t, m, binds, 0);
        if g == TYPE_NONE {
            return false;
        }
        map.insert(t, g);
        pairs.push(t as u64 << 32 | g as u64);
    }
    let mut tab = Vector::<u64>::new();
    ty_table(&pairs, &mut tab);
    let tr = tab[0..tab.len()];
    let b = &mut lw.body;
    let mut bt = b.unseal();
    for i in 0..bt.locals.len() {
        bt.locals.index_mut(i).ty = mty(tr, bt.locals.at(i).ty);
    }
    for i in 0..bt.places.len() {
        bt.places.index_mut(i).ty = mty(tr, bt.places.at(i).ty);
    }
    for i in 0..bt.projections.len() {
        bt.projections.index_mut(i).ty = mty(tr, bt.projections.at(i).ty);
    }
    for i in 0..bt.operands.len() {
        bt.operands.index_mut(i).ty = mty(tr, bt.operands.at(i).ty);
    }
    for i in 0..bt.constants.len() {
        bt.constants.index_mut(i).ty = mty(tr, bt.constants.at(i).ty);
    }
    for i in 0..b.targ_pool.len() {
        b.targ_pool.set(i, mty(tr, b.targ_pool[i]));
    }
    for i in 0..bt.blocks.len() {
        let tm = &mut bt.blocks.index_mut(i).term;
        tm.iface = mty(tr, tm.iface);
        tm.recv = mty(tr, tm.recv);
    }
    for i in 0..bt.rvalues.len() {
        let rv = bt.rvalues.index_mut(i);
        rv.target = mty(tr, rv.target);
        if takes_type(rv) {
            rv.b = mty(tr, rv.b);
        }
    }
    b.seal(bt);
    for i in 0..b.operands_len() {
        let mut v: i64 = 0;
        let op = b.operand(i as u32);
        if op.kind != ir::OP_CONST && int_operand(pkg, b, i as u32, m, binds, &mut v) {
            b.replace_operand_const(
                i as u32,
                ir::Constant {
                    kind: ir::CK_INT,
                    ty: op.ty,
                    val: v,
                    raw: tok::Span::empty(),
                    item: DefId { module: 0, node: NODE_NONE },
                },
            );
        }
    }
    for i in 0..b.blocks_len() {
        let tm = b.block(i as u32).term;
        if tm.kind == ir::TM_SWITCH && b.operand(tm.a).kind != ir::OP_CONST {
            let o = scrutinee(pkg, b, tm.a, 0, 0, 0);
            if switch_on_const(pkg, b, o) {
                b.set_term_a(i as u32, o);
            }
        }
    }
    return true;
}

const fn eff_pty(b: &ir::CoreBody, plid: ir::PlaceId) TypeId {
    let pl = b.place(plid);
    if pl.proj_len == 0 {
        return b.local(pl.base).ty;
    }
    return b.proj(pl.proj_start + pl.proj_len - 1).ty;
}

const fn pool_end(starts: &Vector<u32>, n: usize, e: usize) usize {
    if e + 1 < starts.len() {
        return starts[e + 1] as usize;
    }
    return n;
}

const fn same_words(a: []u64, b: &Vector<u64>) bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0..a.len() {
        if a[i] != b[i] {
            return false;
        }
    }
    return true;
}

const fn ty_slot(t: TypeId, n: usize) usize {
    return ((t as u64).wrapping_mul(0x9E3779B97F4A7C15u64) >> 32) as usize & n - 1;
}

fn ty_table(pairs: &Vector<u64>, out: &mut Vector<u64>) {
    let mut n: usize = 2;
    while n < 2 * pairs.len() {
        n *= 2;
    }
    let s = out.len();
    out.resize_default(s + n);
    for i in 0..pairs.len() {
        let mut j = ty_slot((pairs[i] >> 32) as TypeId, n);
        for _ in 0..n {
            if out[s + j] == 0 {
                break;
            }
            j = j + 1 & n - 1;
        }
        out.set(s + j, pairs[i]);
    }
}

fn drop_of_borrow(p: &loader::Package, m: ModuleId, t: TypeId, tymap: []u64) bool {
    let a = p.module_ast_const(m);
    let st = mty(tymap, t);
    if st == t || t == TYPE_NONE {
        return false;
    }
    let k = a.type_at(t).kind;
    let sk = a.type_at(st).kind;
    return k != TypeKind::TYPE_REFERENCE && k != TypeKind::TYPE_POINTER && (sk == TypeKind::TYPE_REFERENCE || sk == TypeKind::TYPE_POINTER);
}

const fn mty(tymap: []u64, t: TypeId) TypeId {
    if t == TYPE_NONE {
        return t;
    }
    let n = tymap.len();
    let mut j = ty_slot(t, n);
    for _ in 0..n {
        let w = tymap[j];
        if w == 0 {
            break;
        }
        if (w >> 32) as TypeId == t {
            return w as TypeId;
        }
        j = j + 1 & n - 1;
    }
    return TYPE_NONE;
}

fn ref_like(a: &Ast, t: TypeId) bool {
    if t == TYPE_NONE {
        return false;
    }
    let k = a.type_at(t).kind;
    return k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_POINTER;
}

fn maybe_array(a: &Ast, t: TypeId) bool {
    if t == TYPE_NONE {
        return true;
    }
    let k = a.type_at(t).kind;
    return k == TypeKind::TYPE_ARRAY || k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC || k == TypeKind::TYPE_ERROR || k == TypeKind::TYPE_CONST || k == TypeKind::TYPE_CONST_EXPR || k == TypeKind::TYPE_FIELD_PROJECTION;
}

fn resident(b: &ir::CoreBody, a: &Ast, p: ir::PlaceId) bool {
    let pl = b.place(p);
    let mut pre = b.local(pl.base).ty;
    for i in 0..pl.proj_len {
        let pj = b.proj(pl.proj_start + i);
        if pj.kind == ir::PJ_DEREF || pj.kind == ir::PJ_INDEX_OP {
            return false;
        }
        if pj.kind == ir::PJ_INDEX_CONST && (pre == TYPE_NONE || a.type_at(pre).kind != TypeKind::TYPE_ARRAY) {
            return false;
        }
        pre = pj.ty;
    }
    return true;
}

fn expose(b: &ir::CoreBody, p: ir::PlaceId, cnt: &mut Vector<u32>, up: bool) {
    if b.place_has_deref(p) {
        return;
    }
    let x = b.place(p).base as usize;
    if up {
        cnt.set(x, cnt[x] + 1);
    } else {
        assert(cnt[x] != 0);
        cnt.set(x, cnt[x] - 1);
    }
}

fn expose_op(b: &ir::CoreBody, o: ir::OperandId, cnt: &mut Vector<u32>, up: bool) {
    if o != ir::IR_NONE && b.operand(o).kind != ir::OP_CONST {
        expose(b, b.operand(o).data, cnt, up);
    }
}

const fn effect_intrinsic(c: u8) bool {
    return c == ir::IN_ASM || c == ir::IN_VA_START || c == ir::IN_VA_ARG || c == ir::IN_VA_END;
}

fn expose_stmt(b: &ir::CoreBody, a: &Ast, s: &ir::Statement, cnt: &mut Vector<u32>, up: bool) {
    if s.kind != ir::ST_ASSIGN {
        return;
    }
    let rv = b.rvalue(s.rvalue);
    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
        expose(b, rv.a, cnt, up);
    } else if rv.kind == ir::RV_USE && rv.b != 0 || rv.kind == ir::RV_CAST && rv.b == ir::CAST_COERCE_FROM || rv.kind == ir::RV_DYN {
        expose_op(b, rv.a, cnt, up);
    } else if rv.kind == ir::RV_CLOSURE || rv.kind == ir::RV_INTRINSIC && effect_intrinsic(rv.c) {
        for i in 0..rv.b {
            expose_op(b, b.oper_arg((rv.a + i) as usize), cnt, up);
        }
    } else if rv.kind == ir::RV_BINARY && rv.target == Ast::builtin(BuiltinType::BT_BOOL) {
        expose_cmp(b, a, rv.a, cnt, up);
        expose_cmp(b, a, rv.b, cnt, up);
    }
}

fn expose_cmp(b: &ir::CoreBody, a: &Ast, o: ir::OperandId, cnt: &mut Vector<u32>, up: bool) {
    let op = b.operand(o);
    if op.kind != ir::OP_CONST {
        let t = eff_pty(b, op.data);
        if t == TYPE_NONE || a.type_at(t).kind != TypeKind::TYPE_BUILTIN && !ref_like(a, t) {
            expose(b, op.data, cnt, up);
        }
    }
}

fn expose_term(p: &loader::Package, b: &ir::CoreBody, a: &Ast, t: &ir::Terminator, cnt: &mut Vector<u32>, up: bool) {
    if t.kind == ir::TM_DROP {
        expose(b, t.a, cnt, up);
    } else if t.kind == ir::TM_CALL {
        if t.callee.node == NODE_NONE {
            expose_op(b, t.a, cnt, up);
        }
        for i in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + i) as usize));
            if op.kind != ir::OP_CONST {
                let ty = eff_pty(b, op.data);
                if i == 0 && !ref_like(a, ty) && recv_ref(p, t) || maybe_array(a, ty) {
                    expose(b, op.data, cnt, up);
                }
            }
        }
    }
}

fn scan_from(p: &loader::Package, b: &ir::CoreBody, a: &Ast, b0: usize, expo: &mut Vector<u32>) {
    for bi in b0..b.blocks_len() {
        let blk = b.block(bi as u32);
        for si in 0..blk.stmt_len {
            let st = b.stmt(blk.stmt_start + si);
            expose_stmt(b, a, &st, expo, true);
        }
        expose_term(p, b, a, &blk.term, expo, true);
    }
}

fn scan_all(p: &loader::Package, b: &ir::CoreBody, a: &Ast, expo: &mut Vector<u32>) {
    expo.truncate(0);
    expo.resize_default(b.locals_len());
    scan_from(p, b, a, 0, expo);
}

fn reads_exposure(b: &ir::CoreBody, a: &Ast, t: &ir::Terminator, wire: &Vector<u8>, pf: &Vector<u8>) bool {
    for j in 0..t.args_len {
        let op = b.operand(b.oper_arg((t.args_start + j) as usize));
        let f = pf[j as usize];
        let w = wire[j as usize];
        if op.kind == ir::OP_CONST {
            continue;
        }
        if w == W_AUTOREF && (f & (PF_BARE | PF_WRITE)) == 0 && !resident(b, a, op.data) {
            return true;
        }
        if w != W_AUTOREF && w != W_FN && w != W_DEREF && (f & (PF_WRITE | PF_ADDR)) == 0 && resident(b, a, op.data) {
            return true;
        }
    }
    return false;
}

const fn ref_mark(o: ir::OperandId, mark: &mut Vector<u32>) {
    if o != ir::IR_NONE && mark[o as usize] == 1 {
        mark.set(o as usize, 2);
    }
}

fn unread(b: &mut ir::CoreBody, orph: &Vector<u32>, mark: &mut Vector<u32>) {
    mark.truncate(0);
    mark.resize_default(b.operands_len());
    for i in 0..orph.len() {
        mark.set(orph[i] as usize, 1);
    }
    for bi in 0..b.blocks_len() {
        let blk = b.block(bi as u32);
        for si in 0..blk.stmt_len {
            let s = b.stmt(blk.stmt_start + si);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
                ref_mark(rv.a, mark);
            } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
                ref_mark(rv.a, mark);
                ref_mark(rv.b, mark);
            } else if rv.kind == ir::RV_SLICE {
                ref_mark(rv.b, mark);
                ref_mark(rv.item.node, mark);
            } else if ir::has_op_range(&rv) {
                for i in 0..rv.b {
                    ref_mark(b.oper_arg((rv.a + i) as usize), mark);
                }
            }
        }
        let t = blk.term;
        if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL && t.callee.node == NODE_NONE {
            ref_mark(t.a, mark);
        }
        if t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
            for i in 0..t.args_len {
                ref_mark(b.oper_arg((t.args_start + i) as usize), mark);
            }
        }
    }
    for q in 0..b.projs_len() {
        let pj = b.proj(q as u32);
        if pj.kind == ir::PJ_INDEX_OP {
            ref_mark(pj.data, mark);
        }
    }
    let mut bt = b.unseal();
    let mut unit = ir::IR_NONE;
    for c in 0..bt.constants.len() {
        if bt.constants.at(c).kind == ir::CK_UNIT {
            unit = c as u32;
            break;
        }
    }
    for i in 0..orph.len() {
        let o = orph[i] as usize;
        if mark[o] != 1 {
            continue;
        }
        mark.set(o, 0);
        if unit == ir::IR_NONE {
            bt.constants.push(
                ir::Constant {
                    kind: ir::CK_UNIT,
                    ty: Ast::builtin(BuiltinType::BT_VOID),
                    val: 0,
                    raw: tok::Span::empty(),
                    item: DefId { module: 0, node: NODE_NONE },
                },
            );
            unit = bt.constants.len() as u32 - 1;
        }
        let od = bt.operands.index_mut(o);
        od.kind = ir::OP_CONST;
        od.data = unit;
    }
    b.seal(bt);
}

fn recv_ref(p: &loader::Package, t: &ir::Terminator) bool {
    if t.callee.node == NODE_NONE {
        return false;
    }
    if Ast::in_body(t.callee.node) {
        return true;
    }
    let fa = p.module_ast_const(t.callee.module);
    let fnn = fa.at_const(t.callee.node);
    if fnn.kind != NodeKind::NODE_FUNCTION {
        return true;
    }
    let ps = fa.ext(t.callee.node).function.params;
    if ps.len == 0 {
        return false;
    }
    let pn = fa.at_const(fa.list(ps)[0]);
    if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
        return true;
    }
    let pty = fa.type_of(pn.as_data.parameter.ty);
    if pty == TYPE_NONE {
        return true;
    }
    let k = fa.type_at(pty).kind;
    return k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC || k == TypeKind::TYPE_ERROR;
}

fn item_fixed(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || Ast::in_body(d.node) || !p.modules.at(d.module as usize).has_ast {
        return false;
    }
    let n = p.module_ast_const(d.module).at_const(d.node);
    if n.kind == NodeKind::NODE_FUNCTION || n.kind == NodeKind::NODE_GENERIC_PARAM {
        return true;
    }
    return n.kind == NodeKind::NODE_CONST && !n.as_const_def().is_static_mut && !n.as_const_def().is_extern;
}

fn exposed(p: &loader::Package, b: &ir::CoreBody, a: &Ast, x: u32, cnt: &Vector<u32>, cl: bool) bool {
    let d = b.local(x);
    if d.storage == ir::LS_STATIC_REF {
        return !item_fixed(p, d.item);
    }
    if d.storage == ir::LS_ARG && (cl || maybe_array(a, d.ty)) {
        return true;
    }
    return cnt[x as usize] != 0;
}

const fn receives(b: &ir::CoreBody, t: &ir::Terminator, wire: &Vector<u8>, x: u32) bool {
    for j in 0..t.args_len {
        let op = b.operand(b.oper_arg((t.args_start + j) as usize));
        if wire[j as usize] == W_AUTOREF && op.kind != ir::OP_CONST && b.place(op.data).base == x {
            return true;
        }
    }
    return false;
}

fn addr_kept(pk: &loader::Package, b: &ir::CoreBody, a: &Ast, p: ir::PlaceId, cnt: &Vector<u32>, cl: bool, wfree: bool) bool {
    if wfree || resident(b, a, p) {
        return true;
    }
    let pl = b.place(p);
    if pl.proj_len == 0 || b.proj(pl.proj_start).kind != ir::PJ_DEREF {
        return false;
    }
    let mut pre = b.proj(pl.proj_start).ty;
    for i in 1..pl.proj_len {
        let pj = b.proj(pl.proj_start + i);
        if pj.kind == ir::PJ_DEREF || pj.kind == ir::PJ_INDEX_OP {
            return false;
        }
        if pj.kind == ir::PJ_INDEX_CONST && (pre == TYPE_NONE || a.type_at(pre).kind != TypeKind::TYPE_ARRAY) {
            return false;
        }
        pre = pj.ty;
    }
    return !exposed(pk, b, a, pl.base, cnt, cl);
}

const fn pure_intrinsic(c: u8) bool {
    return ir::type_payload(c) || c == ir::IN_ZEROED || c == ir::IN_DYN_TID || c == ir::IN_DYN_DATA || c == ir::IN_LIKELY || c == ir::IN_UNLIKELY || c == ir::IN_DECLASSIFY || c == ir::IN_GROUP_FITS || ir::is_check(
        c,
    );
}

const fn pmark(k: &ir::CoreBody, p: ir::PlaceId, bits: u8, pf: &mut Vector<u8>) {
    let x = k.place(p).base;
    if x >= k.returns && x < k.returns + k.args {
        let j = (x - k.returns) as usize;
        pf.set(j, pf[j] | bits);
    }
}

const fn pmark_op(k: &ir::CoreBody, o: ir::OperandId, bits: u8, pf: &mut Vector<u8>) {
    if o != ir::IR_NONE && k.operand(o).kind != ir::OP_CONST {
        let p = k.operand(o).data;
        if !k.place_has_deref(p) {
            pmark(k, p, bits, pf);
        }
    }
}

fn pf_use(k: &ir::CoreBody, p: ir::PlaceId, operand: bool, pf: &mut Vector<u8>) {
    let pl = k.place(p);
    let lead = pl.proj_len != 0 && k.proj(pl.proj_start).kind == ir::PJ_DEREF;
    pmark(k, p, pick(pl.proj_len != 0 || !operand, PF_PLACE, 0u8) | pick(lead, 0u8, PF_BARE), pf);
    for q in 0..pl.proj_len {
        let pj = k.proj(pl.proj_start + q);
        if pj.kind == ir::PJ_INDEX_OP {
            pf_use_op(k, pj.data, pf);
        }
    }
}

fn pf_use_op(k: &ir::CoreBody, o: ir::OperandId, pf: &mut Vector<u8>) {
    if o != ir::IR_NONE && k.operand(o).kind != ir::OP_CONST {
        pf_use(k, k.operand(o).data, true, pf);
    }
}

fn pf_uses(k: &ir::CoreBody, rv: &ir::Rvalue, pf: &mut Vector<u8>) {
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
        pf_use_op(k, rv.a, pf);
    } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
        pf_use_op(k, rv.a, pf);
        pf_use_op(k, rv.b, pf);
    } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
        pf_use(k, rv.a, false, pf);
    } else if rv.kind == ir::RV_SLICE {
        pf_use(k, rv.a, false, pf);
        pf_use_op(k, rv.b, pf);
        pf_use_op(k, rv.item.node, pf);
    } else if ir::has_op_range(rv) {
        for i in 0..rv.b {
            pf_use_op(k, k.oper_arg((rv.a + i) as usize), pf);
        }
    }
}

fn param_facts(p: &loader::Package, k: &ir::CoreBody, a: &Ast, tymap: []u64, pf: &mut Vector<u8>) bool {
    pf.truncate(0);
    pf.resize_default(k.args as usize);
    let mut wfree = true;
    for bi in 0..k.blocks_len() {
        let blk = k.block(bi as u32);
        for si in 0..blk.stmt_len {
            let s = k.stmt(blk.stmt_start + si);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            let own = !k.place_has_deref(s.place);
            pf_use(k, s.place, false, pf);
            pmark(k, s.place, pick(own, PF_WRITE, 0u8), pf);
            let dp = k.place(s.place);
            if !own || k.local(dp.base).storage == ir::LS_STATIC_REF {
                wfree = false;
            }
            for q in 0..dp.proj_len {
                let pk = k.proj(dp.proj_start + q).kind;
                if pk == ir::PJ_INDEX_OP || pk == ir::PJ_INDEX_CONST {
                    wfree = false;
                }
            }
            let rv = k.rvalue(s.rvalue);
            pf_uses(k, &rv, pf);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
                pmark(k, rv.a, pick(!k.place_has_deref(rv.a), PF_ADDR, 0u8), pf);
            } else if rv.kind == ir::RV_USE && rv.b != 0 || rv.kind == ir::RV_CAST && rv.b == ir::CAST_COERCE_FROM {
                pmark_op(k, rv.a, PF_ADDR, pf);
            } else if rv.kind == ir::RV_DYN {
                pmark_op(k, rv.a, PF_ADDR, pf);
                wfree = false;
            } else if rv.kind == ir::RV_CLOSURE || rv.kind == ir::RV_INTRINSIC && effect_intrinsic(rv.c) {
                for i in 0..rv.b {
                    pmark_op(k, k.oper_arg((rv.a + i) as usize), PF_ADDR, pf);
                }
                wfree = false;
            } else if rv.kind == ir::RV_INTRINSIC && !pure_intrinsic(rv.c) || rv.kind == ir::RV_SIMD && ir::simd_writes(
                rv.c,
            ) {
                wfree = false;
            }
        }
        let t = blk.term;
        if t.kind == ir::TM_SWITCH {
            pf_use_op(k, t.a, pf);
        } else if t.kind == ir::TM_ASSERT {
            pf_use_op(k, t.a, pf);
            for i in 0..t.args_len {
                pf_use_op(k, k.oper_arg((t.args_start + i) as usize), pf);
            }
        }
        if t.kind == ir::TM_DROP {
            pf_use(k, t.a, false, pf);
            pmark(k, t.a, pick(!k.place_has_deref(t.a), PF_WRITE, 0u8), pf);
            if t.args_len == 1 && t.args_start >= k.returns && t.args_start < k.returns + k.args {
                let j = (t.args_start - k.returns) as usize;
                pf.set(j, pf[j] | PF_WRITE);
            }
            wfree = false;
        } else if t.kind == ir::TM_CALL {
            for d in 0..t.dests_len {
                let dp = k.dest_arg((t.dests_start + d) as usize);
                pf_use(k, dp, false, pf);
                pmark(k, dp, pick(!k.place_has_deref(dp), PF_WRITE, 0u8), pf);
            }
            if t.callee.node == NODE_NONE {
                pf_use_op(k, t.a, pf);
                pmark_op(k, t.a, PF_ADDR, pf);
            }
            for i in 0..t.args_len {
                let o = k.oper_arg((t.args_start + i) as usize);
                pf_use_op(k, o, pf);
                if k.operand(o).kind != ir::OP_CONST {
                    let ty = mty(tymap, eff_pty(k, k.operand(o).data));
                    if i == 0 && !ref_like(a, ty) && recv_ref(p, &t) || maybe_array(a, ty) {
                        pmark_op(k, o, PF_ADDR, pf);
                    }
                }
            }
            wfree = false;
        } else if t.kind != ir::TM_GOTO && t.kind != ir::TM_SWITCH && t.kind != ir::TM_RETURN && t.kind != ir::TM_ASSERT && t.kind != ir::TM_UNREACHABLE {
            wfree = false;
        }
    }
    return wfree;
}

/// Per-local write count and single whole-assignment rvalue (`0` none, `WR_MULTI` multiple/partial).
pub(package) struct Writes {
    pub(package) cnt: Vector<u32>,
    pub(package) rv: Vector<u32>,
}

const WR_MULTI: u32 = 0xFFFFFFFF;

const fn writes_stmt(b: &ir::CoreBody, st: &ir::Statement, w: &mut Writes) {
    if st.kind != ir::ST_ASSIGN {
        return;
    }
    let pl = b.place(st.place);
    let x = pl.base as usize;
    w.cnt.set(x, w.cnt[x] + 1);
    w.rv.set(
        x,
        if pl.proj_len == 0 && w.rv[x] == 0 {
            st.rvalue + 1
        } else {
            WR_MULTI
        },
    );
    let rv = b.rvalue(st.rvalue);
    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
        let y = b.place(rv.a).base as usize;
        w.cnt.set(y, w.cnt[y] + 1);
    }
}

const fn writes_term(b: &ir::CoreBody, t: &ir::Terminator, w: &mut Writes, up: bool) {
    if t.kind != ir::TM_CALL {
        return;
    }
    for d in 0..t.dests_len {
        let x = b.place(b.dest_arg((t.dests_start + d) as usize)).base as usize;
        if up {
            w.cnt.set(x, w.cnt[x] + 1);
        } else {
            w.cnt.set(x, w.cnt[x] - 1);
        }
    }
}

fn writes_from(b: &ir::CoreBody, b0: usize, w: &mut Writes) {
    w.cnt.resize_default(b.locals_len());
    w.rv.resize_default(b.locals_len());
    for bi in b0..b.blocks_len() {
        let blk = b.block(bi as u32);
        for si in 0..blk.stmt_len {
            let st = b.stmt(blk.stmt_start + si);
            writes_stmt(b, &st, w);
        }
        writes_term(b, &blk.term, w, true);
    }
}

fn writes_all(b: &ir::CoreBody, w: &mut Writes) {
    w.cnt.truncate(0);
    w.rv.truncate(0);
    writes_from(b, 0, w);
}

const fn once_aggregate(bt: &ir::CoreTables, w: &Writes, p: ir::PlaceId) u32 {
    let pl = *bt.places.at(p as usize);
    if pl.proj_len != 0 || bt.locals.at(pl.base as usize).storage != ir::LS_TEMP {
        return ir::IR_NONE;
    }
    let x = pl.base as usize;
    if w.cnt[x] != 1 || w.rv[x] == 0 || w.rv[x] == WR_MULTI {
        return ir::IR_NONE;
    }
    let r = w.rv[x] - 1;
    let rv = *bt.rvalues.at(r as usize);
    if rv.kind != ir::RV_AGGREGATE || rv.c != ir::AGG_STRUCT {
        return ir::IR_NONE;
    }
    return r;
}

fn agg_field(p: &loader::Package, bm: ModuleId, bt: &ir::CoreTables, w: &Writes, r: u32, pj: &ir::Projection) u32 {
    let rv = *bt.rvalues.at(r as usize);
    let a = p.module_ast_const(bm);
    let mut i = pj.data;
    if i == ir::IR_NONE {
        let mut d = rv.item;
        if d.node == NODE_NONE && rv.target != TYPE_NONE {
            let y = *a.type_at(rv.target);
            if y.kind == TypeKind::TYPE_STRUCT {
                d = DefId { module: y.module, node: y.as_data.decl };
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                d = DefId { module: a.instance(y.as_data.inst).module, node: a.instance(y.as_data.inst).decl };
            }
        }
        if d.node != NODE_NONE {
            let da = p.module_ast_const(d.module);
            let ms = da.ext(d.node).aggregate.members;
            for j in 0..ms.len {
                if da.list(ms)[j as usize] == pj.sub {
                    i = j;
                }
            }
        }
    }
    if i >= rv.b {
        return ir::IR_NONE;
    }
    let oi = bt.oper_pool[(rv.a + i) as usize];
    if oi == ir::IR_NONE {
        return ir::IR_NONE;
    }
    let o = *bt.operands.at(oi as usize);
    if o.kind == ir::OP_CONST {
        return oi;
    }
    let pl = *bt.places.at(o.data as usize);
    let sg = bt.locals.at(pl.base as usize).storage;
    if pl.proj_len != 0 || sg != ir::LS_TEMP && sg != ir::LS_ARG || o.ty == TYPE_NONE || a.type_at(o.ty).kind != TypeKind::TYPE_BUILTIN {
        return ir::IR_NONE;
    }
    if w.cnt[pl.base as usize] != pick(sg == ir::LS_ARG, 0u32, 1u32) {
        return ir::IR_NONE;
    }
    return oi;
}

// Splice vetted callee `ki` into `lw.body` at `call_blk`, replacing the `TM_CALL` with a jump to a
// synthesized prelude block and rewriting callee `TM_RETURN` terminators to a join block targeting `t.t0`.
//
// Phase 1 chooses direct argument substitutions (`SUB_CONST`/`SUB_REF`/`SUB_PLACE`) when sound under `pf`
// and `expo`. Phase 2 unseals `lw.body`, clones and rebases all callee arenas with translated types (`tymap`)
// and substituted places/constants, propagates `CP_NO_PANIC` into checked intrinsics and panic calls, and
// emits prelude/join blocks. Phase 3 reseals and folds switches whose scrutinee or enum tag became constant.
fn splice(
    lw: &mut irl::Lowerer,
    ki: &CalleeInfo,
    t: &ir::Terminator,
    call_blk: usize,
    tymap: []u64,
    binds: &Vector<GBind>,
    alias: &Vector<u32>,
    wire: &Vector<u8>,
    blk_origin: &mut Vector<u32>,
    origins: &mut Vector<Origin>,
    expo: &Vector<u32>,
    wr: &Writes,
    pf: &mut Vector<u8>,
    wfree: bool,
    cl: bool,
) {
    let k = &ki.body;
    let pkg_ptr = lw.pkg;
    let pkg9 = unsafe &*pkg_ptr;
    let b = &mut lw.body;
    let sp = t.span;
    // Phase 1: select zero-copy argument substitutions (`SUB_CONST`, `SUB_REF`, `SUB_PLACE`) permitted by `pf`/`expo`.
    {
        let ca = pkg9.module_ast_const(b.module);
        for j in 0..k.args {
            let op = b.operand(b.oper_arg((t.args_start + j) as usize));
            let f = pf[j as usize];
            let w = wire[j as usize];
            let mut sub = SUB_NONE;
            if op.kind == ir::OP_CONST {
                let ck = b.constant(op.data).kind;
                if w == W_EXACT && (ck == ir::CK_INT || ck == ir::CK_FLOAT || ck == ir::CK_BOOL || ck == ir::CK_STR) && (f & (PF_WRITE | PF_ADDR | PF_PLACE)) == 0 {
                    sub = SUB_CONST;
                }
            } else if w == W_AUTOREF {
                if (f & (PF_BARE | PF_WRITE)) == 0 && !maybe_array(ca, eff_pty(b, op.data)) && addr_kept(
                    pkg9,
                    b,
                    ca,
                    op.data,
                    expo,
                    cl,
                    wfree,
                ) {
                    sub = SUB_REF;
                }
            } else if w != W_FN && (f & (PF_WRITE | PF_ADDR)) == 0 {
                let x = b.place(op.data).base;
                if wfree || w != W_DEREF && resident(b, ca, op.data) && !exposed(pkg9, b, ca, x, expo, cl) && !receives(
                    b,
                    t,
                    wire,
                    x,
                ) {
                    sub = SUB_PLACE;
                }
            }
            pf.set(j as usize, f | sub << SUB_SHIFT);
        }
    }
    if !k.inst_ticks && k.has_safepoint() {
        b.inst_ticks = false;
    }
    // Phase 2: unseal caller arenas, record base offsets, and clone/rebase locals, projections, places, and constants.
    let mut bt = b.unseal();
    let km = k.owner.module;
    let l0 = bt.locals.len() as u32;
    let b0 = bt.blocks.len() as u32;
    let s0 = bt.statements.len() as u32;
    let p0 = bt.places.len() as u32;
    let j0 = bt.projections.len() as u32;
    let o0 = bt.operands.len() as u32;
    let r0 = bt.rvalues.len() as u32;
    let c0 = bt.constants.len() as u32;
    let op0 = bt.oper_pool.len() as u32;
    let d0 = bt.dest_pool.len() as u32;
    let sw0 = bt.switch_pool.len() as u32;
    let tg0 = b.targ_pool.len() as u32;
    let ax0 = b.simd_aux.len() as u32;
    let nkb = k.blocks_len() as u32;
    let prelude = b0 + nkb;
    let join = prelude + 1;
    for i in 0..k.locals_len() {
        let mut d = k.local(i as u32);
        d.ty = mty(tymap, d.ty);
        let mut v: i64 = 0;
        if d.storage == ir::LS_STATIC_REF && !is_param(pkg9, d.item) {} else if d.storage == ir::LS_STATIC_REF && !param_value(
            pkg9,
            d.item,
            b.module,
            binds,
            &mut v,
        ) {
            d.item = param_param(pkg9, d.item, b.module, binds);
        } else if d.storage == ir::LS_RET || d.storage == ir::LS_STATIC_REF {
            d.storage = ir::LS_TEMP;
            d.item = DefId { module: 0, node: NODE_NONE };
        } else if d.storage == ir::LS_ARG || d.decl != NODE_NONE {
            d.storage = ir::LS_INL;
        }
        d.decl = NODE_NONE;
        d.span = sp;
        bt.locals.push(d);
    }
    for i in 0..k.projs_len() {
        let mut pj = k.proj(i as u32);
        if pj.kind == ir::PJ_INDEX_OP {
            pj.data += o0;
        }
        pj.ty = mty(tymap, pj.ty);
        bt.projections.push(pj);
    }
    for i in 0..k.places_len() {
        let mut pl = k.place(i as u32);
        let x = pl.base;
        pl.base += l0;
        pl.proj_start += j0;
        pl.ty = mty(tymap, pl.ty);
        let sub = if x >= k.returns && x < k.returns + k.args {
            pf[(x - k.returns) as usize] >> SUB_SHIFT
        } else {
            SUB_NONE
        };
        if sub == SUB_PLACE || sub == SUB_REF {
            let j = x - k.returns;
            let ap = *bt.places.at(bt.operands.at(bt.oper_pool[(t.args_start + j) as usize] as usize).data as usize);
            let skip = pick(sub == SUB_REF, 1u32, 0u32);
            if ap.proj_len == 0 && !(sub == SUB_PLACE && wire[j as usize] == W_DEREF) {
                pl.base = ap.base;
                if pl.proj_len != 0 {
                    pl.proj_start += skip;
                    pl.proj_len -= skip;
                }
                bt.places.push(pl);
                continue;
            }
            let start = bt.projections.len() as u32;
            for q in 0..ap.proj_len {
                let pj = *bt.projections.at((ap.proj_start + q) as usize);
                bt.projections.push(pj);
            }
            if sub == SUB_PLACE && wire[j as usize] == W_DEREF {
                bt.projections.push(
                    ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: bt.locals.at(pl.base as usize).ty },
                );
            }
            for q in skip..pl.proj_len {
                let pj = *bt.projections.at((pl.proj_start + q) as usize);
                bt.projections.push(pj);
            }
            pl.base = ap.base;
            pl.proj_start = start;
            pl.proj_len = bt.projections.len() as u32 - start;
        }
        bt.places.push(pl);
    }
    for i in 0..k.consts_len() {
        let mut c = k.constant(i as u32);
        c.ty = mty(tymap, c.ty);
        if c.kind == ir::CK_ITEM && c.targ_len() != 0 {
            c.val = ir::targ_val(c.targ_start() + tg0, c.targ_len());
        }
        if c.kind == ir::CK_BYTES {
            let at = b.bytes.len() as i64;
            for q in 0..c.val & 0xFFFFFFFF {
                b.bytes.push(k.bytes[((c.val >> 32) + q) as usize]);
            }
            c.val = at << 32 | c.val & 0xFFFFFFFF;
        }
        if c.kind == ir::CK_STR || c.kind == ir::CK_FLOAT || c.kind == ir::CK_INT {
            if c.item.node == NODE_NONE {
                c.item = DefId { module: km, node: k.owner.node };
            }
        }
        bt.constants.push(c);
    }
    // Rebase operands with constant/aggregate-field forwarding, then rebase rvalues, pools, and statements.
    let mut agg = Vector::<u32>::new();
    for j in 0..k.args {
        let mut r = ir::IR_NONE;
        let op = *bt.operands.at(bt.oper_pool[(t.args_start + j) as usize] as usize);
        if pf[j as usize] >> SUB_SHIFT == SUB_PLACE && op.kind != ir::OP_CONST {
            r = once_aggregate(&bt, wr, op.data);
        }
        agg.push(r);
    }
    for i in 0..k.operands_len() {
        let mut o = k.operand(i as u32);
        o.ty = mty(tymap, o.ty);
        let mut v: i64 = 0;
        let px = if o.kind == ir::OP_CONST {
            ir::IR_NONE
        } else {
            k.place(o.data).base
        };
        let mut fo = ir::IR_NONE;
        if px >= k.returns && px < k.returns + k.args && agg[(px - k.returns) as usize] != ir::IR_NONE && k.place(
            o.data,
        ).proj_len == 1 {
            let pj = k.proj(k.place(o.data).proj_start);
            if pj.kind == ir::PJ_FIELD {
                fo = agg_field(pkg9, b.module, &bt, wr, agg[(px - k.returns) as usize], &pj);
            }
        }
        if px >= k.returns && px < k.returns + k.args && pf[(px - k.returns) as usize] >> SUB_SHIFT == SUB_CONST {
            o.kind = ir::OP_CONST;
            o.data = bt.operands.at(bt.oper_pool[(t.args_start + px - k.returns) as usize] as usize).data;
        } else if fo != ir::IR_NONE {
            let f = *bt.operands.at(fo as usize);
            o.kind = if f.kind == ir::OP_CONST {
                ir::OP_CONST
            } else {
                ir::OP_COPY
            };
            o.data = f.data;
        } else if (o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE) && k.place(o.data).proj_len == 0 && param_value(
            pkg9,
            k.local(k.place(o.data).base).item,
            b.module,
            binds,
            &mut v,
        ) {
            bt.constants.push(
                ir::Constant {
                    kind: ir::CK_INT,
                    ty: o.ty,
                    val: v,
                    raw: tok::Span::empty(),
                    item: DefId { module: 0, node: NODE_NONE },
                },
            );
            o.kind = ir::OP_CONST;
            o.data = bt.constants.len() as u32 - 1;
        } else if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
            o.data += p0;
        } else {
            o.data += c0;
        }
        bt.operands.push(o);
    }
    for i in 0..k.rvalues_len() {
        let mut rv = k.rvalue(i as u32);
        rv.target = mty(tymap, rv.target);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
            rv.a += o0;
        } else if rv.kind == ir::RV_BINARY {
            rv.a += o0;
            rv.b += o0;
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            rv.a += p0;
        } else if rv.kind == ir::RV_REPEAT {
            rv.a += o0;
            rv.b += o0;
        } else if rv.kind == ir::RV_DYN {
            rv.a += o0;
            rv.b = mty(tymap, rv.b);
        } else if rv.kind == ir::RV_SLICE {
            rv.a += p0;
            if rv.b != ir::IR_NONE {
                rv.b += o0;
            }
            if rv.item.node != ir::IR_NONE {
                rv.item.node += o0;
            }
        } else if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_SIMD {
            rv.a += op0;
            if rv.kind == ir::RV_SIMD && rv.item.node != ir::IR_NONE {
                rv.item.node += ax0;
            }
        } else if rv.kind == ir::RV_INTRINSIC {
            if ir::type_payload(rv.c) {
                rv.b = mty(tymap, rv.b);
            } else if rv.b != 0 {
                rv.a += op0;
            }
            if t.proved == ir::CP_NO_PANIC && ir::is_check(rv.c) {
                rv.c = ir::proven_twin(rv.c);
                rv.item.module = ir::CHECK_PROVER;
            }
        }
        bt.rvalues.push(rv);
    }
    for i in 0..k.oper_pool_len() {
        let e = k.oper_arg(i);
        bt.oper_pool.push(
            if e == ir::IR_NONE {
                e
            } else {
                e + o0
            },
        );
    }
    for i in 0..k.dest_pool_len() {
        let e = k.dest_arg(i);
        bt.dest_pool.push(
            if e == ir::IR_NONE {
                e
            } else {
                e + p0
            },
        );
    }
    for i in 0..k.switch_pool_len() {
        let pair = k.switch_pair(i);
        bt.switch_pool.push(pair & 0xFFFFFFFF00000000u64 | (pair & 0xFFFFFFFFu64) + b0 as u64);
    }
    for i in 0..k.targ_pool.len() {
        b.targ_pool.push(mty(tymap, k.targ_pool[i]));
    }
    for i in 0..k.simd_aux.len() {
        b.simd_aux.push(k.simd_aux[i]);
    }
    for i in 0..k.stmts_len() {
        let mut s = k.stmt(i as u32);
        if s.place != ir::IR_NONE {
            s.place += p0;
        }
        if s.rvalue != ir::IR_NONE {
            s.rvalue += r0;
        }
        if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            s.a += l0;
        }
        s.span = sp;
        bt.statements.push(s);
    }
    // Clone callee CFG blocks, redirect `TM_RETURN` to `join`, drop borrowed-type drops, and propagate `CP_NO_PANIC`.
    let orec = origins.len() as u32;
    origins.push(Origin { parent: blk_origin[call_blk], key: callee_key(k.owner) });
    for i in 0..k.blocks_len() {
        let kb = k.block(i as u32);
        let mut tm = kb.term;
        if tm.kind == ir::TM_RETURN {
            tm = ir::goto_term(join, sp);
        } else {
            tm.span = sp;
            if tm.kind == ir::TM_GOTO {
                tm.t0 += b0;
            } else if tm.kind == ir::TM_SWITCH {
                tm.a += o0;
                tm.sw_start += sw0;
                tm.t0 += b0;
            } else if tm.kind == ir::TM_ASSERT {
                tm.a += o0;
                if tm.args_len != 0 {
                    tm.args_start += op0;
                }
                tm.t0 += b0;
            } else if tm.kind == ir::TM_DROP && drop_of_borrow(pkg9, b.module, k.place(tm.a).ty, tymap) {
                tm = ir::goto_term(tm.t0 + b0, sp);
            } else if tm.kind == ir::TM_DROP {
                tm.a += p0;
                if tm.args_len == 1 {
                    tm.args_start += l0;
                }
                tm.t0 += b0;
            } else if tm.kind == ir::TM_CALL {
                if t.proved == ir::CP_NO_PANIC && tm.callee.node != NODE_NONE && is_panic_callee(pkg9, tm.callee) {
                    tm = ir::term0(ir::TM_UNREACHABLE, sp);
                } else {
                    if tm.a != ir::IR_NONE {
                        tm.a += o0;
                    }
                    tm.args_start += op0;
                    tm.dests_start += d0;
                    tm.targs_start += tg0;
                    tm.iface = mty(tymap, tm.iface);
                    tm.recv = mty(tymap, tm.recv);
                    tm.t0 += b0;
                    if t.proved == ir::CP_NO_PANIC && tm.proved == ir::CP_NONE && tm.callee.node != NODE_NONE {
                        if std_bounds_kind(pkg9, tm.callee, tm.args_len) != ir::SBK_NONE {
                            tm.proved = ir::CP_BOUNDS;
                        } else {
                            tm.proved = ir::CP_NO_PANIC;
                        }
                    }
                }
            }
        }
        bt.blocks.push(ir::BasicBlock { stmt_start: kb.stmt_start + s0, stmt_len: kb.stmt_len, term: tm, sealed: true });
        blk_origin.push(orec);
    }
    if t.proved == ir::CP_NO_PANIC {
        let b_end = bt.blocks.len();
        for bi in b0 as usize..b_end {
            let tm = bt.blocks[bi].term;
            if tm.kind == ir::TM_SWITCH && tm.sw_len == 1 {
                let t_arm = (bt.switch_pool[tm.sw_start as usize] & 0xFFFFFFFFu64) as u32;
                let t_def = tm.t0;
                if t_arm as usize >= b0 as usize && t_arm as usize < b_end && bt.blocks[t_arm as usize].term.kind == ir::TM_UNREACHABLE {
                    bt.blocks[bi].term = ir::goto_term(t_def, tm.span);
                } else if t_def as usize >= b0 as usize && t_def as usize < b_end && bt.blocks[t_def as usize].term.kind == ir::TM_UNREACHABLE {
                    bt.blocks[bi].term = ir::goto_term(t_arm, tm.span);
                }
            }
        }
    }
    // Emit the prelude block wiring any non-substituted arguments into callee parameter locals.
    {
        let ps = bt.statements.len() as u32;
        for j in 0..k.args {
            if pf[j as usize] >> SUB_SHIFT != SUB_NONE {
                continue;
            }
            let al = l0 + k.returns + j;
            let opid = bt.oper_pool[(t.args_start + j) as usize];
            let mode = wire[j as usize];
            if mode == W_EXACT || mode == W_PTR || mode == W_FN {
                bt.assign_local_use(al, opid, sp);
            } else if mode == W_AUTOREF {
                let aty = bt.locals.at(al as usize).ty;
                let src9 = bt.operands.at(opid as usize).data;
                let a9 = pkg9.module_ast_const(b.module);
                let mut mf: u32 = 0;
                if a9.type_at(aty).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    mf = 1;
                }
                bt.assign_local(al, ir::rv(ir::RV_REF, src9, mf, 0, aty), sp);
            } else {
                let aty = bt.locals.at(al as usize).ty;
                let spl = *bt.places.at(bt.operands.at(opid as usize).data as usize);
                for q in 0..spl.proj_len {
                    let pj9 = *bt.projections.at((spl.proj_start + q) as usize);
                    bt.projections.push(pj9);
                }
                bt.projections.push(ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: aty });
                bt.places.push(
                    ir::Place {
                        base: spl.base,
                        proj_start: bt.projections.len() as u32 - 1 - spl.proj_len,
                        proj_len: spl.proj_len + 1,
                        ty: aty,
                    },
                );
                bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: bt.places.len() as u32 - 1, ty: aty });
                bt.assign_local_use(al, bt.operands.len() as u32 - 1, sp);
            }
        }
        bt.blocks.push(
            ir::BasicBlock {
                stmt_start: ps,
                stmt_len: bt.statements.len() as u32 - ps,
                term: ir::goto_term(b0 + k.entry, sp),
                sealed: true,
            },
        );
        blk_origin.push(orec);
    }
    // Emit the join block moving callee return locals (or rewriting multi-return tuple aliases) into call destinations.
    {
        let js = bt.statements.len() as u32;
        let multi = alias.len() != 0;
        if multi {
            for i in 0..p0 as usize {
                let p = *bt.places.at(i);
                if p.proj_len != 0 && alias.contains(&p.base) {
                    let pl = bt.places.index_mut(i);
                    pl.base = l0 + bt.projections.at(p.proj_start as usize).data;
                    pl.proj_start += 1;
                    pl.proj_len -= 1;
                }
            }
            let slot0 = bt.places.len() as u32;
            bt.places.push(ir::Place { base: l0, proj_start: 0, proj_len: 0, ty: bt.locals.at(l0 as usize).ty });
            for i in 0..s0 as usize {
                let x = alias_copy_t(&bt, i, alias);
                if x != ir::IR_NONE {
                    let oi = bt.rvalues.at(bt.statements.at(i).rvalue as usize).a as usize;
                    bt.operands.index_mut(oi).data = slot0;
                    bt.operands.index_mut(oi).ty = bt.locals.at(l0 as usize).ty;
                    let st = bt.statements.index_mut(i);
                    st.kind = ir::ST_STORAGE_LIVE;
                    st.a = x;
                }
            }
        }
        for r in 0..pick(multi, 0u32, k.returns) {
            let rl = l0 + r;
            bt.places.push(ir::Place { base: rl, proj_start: 0, proj_len: 0, ty: bt.locals.at(rl as usize).ty });
            bt.operands.push(
                ir::Operand { kind: ir::OP_MOVE, data: bt.places.len() as u32 - 1, ty: bt.locals.at(rl as usize).ty },
            );
            let dpl = bt.dest_pool[(t.dests_start + r) as usize];
            bt.push_assign(
                dpl,
                ir::rv(ir::RV_USE, bt.operands.len() as u32 - 1, 0, 0, bt.places.at(dpl as usize).ty),
                sp,
            );
        }
        if ki.demand {
            b.demands.push(*t);
        }
        bt.blocks.push(
            ir::BasicBlock {
                stmt_start: js,
                stmt_len: bt.statements.len() as u32 - js,
                term: ir::goto_term(t.t0, sp),
                sealed: true,
            },
        );
        blk_origin.push(orec);
    }
    // Phase 3: reseal `lw.body` and fold newly constant switch scrutinees and known enum discriminants.
    bt.blocks[call_blk].term = ir::goto_term(prelude, sp);
    b.seal(bt);
    for i in b0..b0 + nkb {
        let tm = b.block(i).term;
        if tm.kind != ir::TM_SWITCH || b.operand(tm.a).kind == ir::OP_CONST {
            continue;
        }
        let o = scrutinee(pkg9, b, tm.a, s0 as usize, l0, b0 as usize);
        if switch_on_const(pkg9, b, o) {
            b.set_term_a(i, o);
        }
    }
    for i in b0..b0 + nkb {
        let tm = lw.body.block(i).term;
        if tm.kind != ir::TM_SWITCH {
            continue;
        }
        let op = lw.body.operand(tm.a);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            continue;
        }
        let rv = temp_source(&lw.body, op.data, s0 as usize, l0, b0 as usize);
        if rv.kind != ir::RV_DISCRIMINANT {
            continue;
        }
        let vd = known_variant(&lw.body, rv.a, s0 as usize, l0, b0 as usize, call_blk);
        if vd.node == NODE_NONE {
            continue;
        }
        let mut ord: i64 = 0;
        let en = pkg9.variant_enum(vd, &mut ord);
        let tag = lw.tag_of_decl(vd.module, en, ord);
        lw.body.replace_operand_const(
            tm.a,
            ir::Constant { kind: ir::CK_INT, ty: op.ty, val: tag, raw: sp, item: DefId { module: 0, node: NODE_NONE } },
        );
    }
}

fn known_variant(b: &ir::CoreBody, pl0: u32, s0: usize, l0: u32, bl0: usize, cb: usize) DefId {
    let none = DefId { module: 0, node: NODE_NONE };
    let mut pl = pl0;
    for _ in 0..4 {
        if b.place(pl).proj_len != 0 {
            return none;
        }
        let rv = if b.place(pl).base >= l0 {
            temp_source(b, pl, s0, l0, bl0)
        } else {
            block_source(b, pl, cb)
        };
        if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_VARIANT {
            return rv.item;
        }
        if rv.kind != ir::RV_USE {
            return none;
        }
        let op = b.operand(rv.a);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return none;
        }
        pl = op.data;
    }
    return none;
}

fn block_source(b: &ir::CoreBody, pl: u32, cb: usize) ir::Rvalue {
    let none = ir::rv(ir::RV_CLOSURE, 0, 0, 0, TYPE_NONE);
    let x = b.place(pl).base;
    let blk = b.block(cb as u32);
    let mut i = blk.stmt_len;
    while i > 0 {
        i -= 1;
        let st = b.stmt(blk.stmt_start + i);
        if st.kind != ir::ST_ASSIGN {
            continue;
        }
        let rv = b.rvalue(st.rvalue);
        if b.place(st.place).base == x {
            return pick(b.place(st.place).proj_len == 0, rv, none);
        }
        let taken = (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && b.place(rv.a).base == x;
        if taken || b.place_has_deref(st.place) || fx::stmt_effect(b, &st).kind != fx::EF_WRITE {
            return none;
        }
    }
    return none;
}

extend Growth {
    const fn add(self: &mut Self, k: &ir::CoreBody) {
        let io = (k.args + k.returns) as usize;
        self.locals += k.locals_len();
        self.blocks += k.blocks_len() + 2;
        self.statements += k.stmts_len() + io;
        self.places += k.places_len() + io;
        self.projections += k.projs_len();
        self.operands += k.operands_len() + k.returns as usize;
        self.rvalues += k.rvalues_len() + io;
        self.constants += k.consts_len();
        self.oper_pool += k.oper_pool_len();
        self.dest_pool += k.dest_pool_len();
        self.switch_pool += k.switch_pool_len();
        self.targ_pool += k.targ_pool.len();
    }

    fn reserve_in(self: &Self, b: &mut ir::CoreBody) {
        b.reserve_pools(
            self.locals + self.locals / 4,
            self.blocks + self.blocks / 4,
            self.statements + self.statements / 4,
            self.places + self.places / 4,
            self.projections + self.projections / 4,
            self.operands + self.operands / 4,
            self.rvalues + self.rvalues / 4,
            self.constants + self.constants / 4,
            self.oper_pool + self.oper_pool / 4,
            self.dest_pool + self.dest_pool / 4,
            self.switch_pool + self.switch_pool / 4,
        );
        b.targ_pool.reserve_exact(self.targ_pool + self.targ_pool / 4);
    }
}

pub(package) fn is_panic_callee(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module != p.core_module {
        return false;
    }
    if d.module as usize >= p.modules.len() || !p.modules.at(d.module as usize).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    let sp = a.at_const(a.ext_name(d.node)).span;
    let nm = p.modules.at(d.module as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
    return nm == "panic" || nm == "panic_parts";
}

/// Classify a std container bounds-checked method call `d` (`args_len` args) into `ir::SBK_*`,
/// or `ir::SBK_NONE` for other callees; shared by `ir::inline`, `lir::lower`, and `emit::cemit`.
pub(package) fn std_bounds_kind(p: &loader::Package, d: DefId, args_len: u32) u8 {
    if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= p.modules.len() {
        return ir::SBK_NONE;
    }
    let md = p.modules.at(d.module as usize);
    if !md.has_ast {
        return ir::SBK_NONE;
    }
    let mp = md.path.as_str();
    if !mp.starts_with("std::") && !mp.starts_with("__std::") {
        return ir::SBK_NONE;
    }
    let a = p.module_ast_const(d.module);
    if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return ir::SBK_NONE;
    }
    let ext = a.container_of(d.node);
    if ext == NODE_NONE || a.at_const(ext).kind != NodeKind::NODE_EXTEND {
        return ir::SBK_NONE;
    }
    let tt = a.ext(ext).extend_def.target_type;
    if tt == NODE_NONE {
        return ir::SBK_NONE;
    }
    let tdef = a.resolution_def(tt);
    if tdef.node == NODE_NONE || tdef.module as usize >= p.modules.len() || !p.modules.at(tdef.module as usize).has_ast {
        return ir::SBK_NONE;
    }
    let ta = p.module_ast_const(tdef.module);
    if ta.at_const(tdef.node).kind != NodeKind::NODE_STRUCT {
        return ir::SBK_NONE;
    }
    let tsp = ta.at_const(ta.ext_name(tdef.node)).span;
    let tn = p.modules.at(tdef.module as usize).source.as_str().slice(tsp.start as usize, tsp.end as usize);
    let msp = a.at_const(a.ext_name(d.node)).span;
    let nm = md.source.as_str().slice(msp.start as usize, msp.end as usize);
    if tn == "Vector" {
        if args_len == 2 {
            if nm == "index" || nm == "index_mut" || nm == "at" {
                return ir::SBK_ELEM_PTR;
            }
            if nm == "index_range" || nm == "index_range_mut" {
                return ir::SBK_RANGE_SLICE;
            }
        } else if args_len == 3 && nm == "set" {
            return ir::SBK_ELEM_SET;
        }
        return ir::SBK_NONE;
    }
    if tn == "Slice" {
        if args_len == 2 {
            if nm == "index" || nm == "at" || nm == "get" {
                return ir::SBK_ELEM_PTR;
            }
            if nm == "index_range" {
                return ir::SBK_RANGE_SLICE;
            }
        }
        return ir::SBK_NONE;
    }
    if tn == "SliceMut" {
        if args_len == 2 {
            if nm == "index" || nm == "index_mut" || nm == "at" || nm == "get" {
                return ir::SBK_ELEM_PTR;
            }
            if nm == "index_range" || nm == "index_range_mut" {
                return ir::SBK_RANGE_SLICE;
            }
        } else if args_len == 3 && nm == "set" {
            return ir::SBK_SLICE_SET;
        }
        return ir::SBK_NONE;
    }
    if tn == "str" {
        if args_len == 2 {
            if nm == "index" {
                return ir::SBK_ELEM_PTR;
            }
            if nm == "byte_at" {
                return ir::SBK_STR_BYTE_AT;
            }
            if nm == "index_range" {
                return ir::SBK_RANGE_SLICE;
            }
        } else if args_len == 3 && nm == "slice" {
            return ir::SBK_STR_SLICE;
        }
        return ir::SBK_NONE;
    }
    if tn == "Array" {
        if args_len == 2 {
            if nm == "index" || nm == "index_mut" || nm == "at" {
                return ir::SBK_ARR_ELEM_PTR;
            }
            if nm == "index_range" || nm == "index_range_mut" {
                return ir::SBK_ARR_RANGE_SLICE;
            }
        } else if args_len == 3 && nm == "set" {
            return ir::SBK_ARR_SET;
        }
        return ir::SBK_NONE;
    }
    return ir::SBK_NONE;
}
