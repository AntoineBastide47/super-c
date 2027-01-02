// Concrete generic instantiation and reachability graph over lowered Core IR bodies.
// Walks concrete roots under substitution frames to discover every concrete aggregate, function, and
// method instance using package-stable final `TypeId` keys, then closes reachability in `reach`.
// Runs serially so package `TypePool` appends and discovery order remain deterministic; keeps one
// lowered body per declaration in pointer-stable `kept`/`kept_box` storage for parallel emission.

import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::pack as irp;
import ir::lower as irl;
import ir::layout as lay;
import lexer::token as tok;
import lexer::token_type as tt;
import typechecker::typechecker as tc;
import typechecker::render as rnd;
import ir::inline as inl;
import std::simd;
import atomic;

/// Instance record kinds stored in `InstRec.kind`.
pub(package) const IG_AGG: u8 = 0;
pub(package) const IG_FN: u8 = 1;
pub(package) const IG_METHOD: u8 = 2;

/// Sentinel absent instance record index.
pub(package) const IG_NONE: u32 = 0xFFFFFFFF;

// Maximum nesting depth for recursive generic instantiation; deeper records stay unexpanded.
const ARG_NEST_MAX: u32 = 256;

/// Canonical generic argument key interned in `InstGraph.keys` for deduplication and hashing.
/// `has_val` selects a compile-time constant argument (`val` with `bt`) over a type argument (`ty`).
pub(package) struct ArgKey {
    pub(package) val: i64, // constant value when `has_val` is set
    pub(package) ty: TypeId, // package-stable concrete type ID (TYPE_NONE for pure values)
    pub(package) has_val: bool,
    pub(package) bt: BuiltinType, // const-generic builtin type for width/signedness disambiguation
}

/// Concrete instantiation record packed to 32 bytes (two per cache line).
/// `aty` (`TYPE_NONE` if derived via substitution only) anchors the first concrete pool spelling.
pub(package) struct InstRec {
    pub(package) hash: u64,
    pub(package) def: DefId,
    pub(package) args_start: u32,
    pub(package) args_len: u32,
    pub(package) aty: TypeId,
    pub(package) amod: ModuleId,
    pub(package) kind: u8,
    pub(package) expanded: bool,
}

// Association between an `extend` block (`emod`, `enode`) and its target nominal declaration (`dmod`, `ddecl`).
// Indexed per target via intrusive linked lists (`ext_head`/`ext_next`) built during `collect`.
struct ExtRow {
    pub(package) dmod: ModuleId, // target declaration module
    pub(package) ddecl: NodeId, // target declaration node
    pub(package) emod: ModuleId, // extend block module
    pub(package) enode: NodeId, // extend block AST node
}

// Precomputed generic matching summary for one `ExtRow` (parallel to `InstGraph.exts`).
// Avoids reparsing extend target patterns on every concrete aggregate instantiation.
struct ExtShape {
    pub(package) np: u32, // matched pattern argument arity stored in `xslots[xs..xs+np]`
    pub(package) pn: u32, // target type instance argument count
    pub(package) xs: u32, // start offset in `InstGraph.xslots`
    pub(package) ss: u32, // start offset in `InstGraph.esigs`
    pub(package) sn: u32, // number of non-generic member signatures in `esigs[ss..ss+sn]`
    pub(package) ident: bool, // target pattern is an identity mapping of extend generics
    pub(package) inst: bool, // target type carries explicit generic arguments
    pub(package) wide: bool, // extend declares more than 8 generic parameters
    pub(package) keyed: bool, // extend is keyed directly by its own generic list rather than target args
}

// Non-generic method signature slice inside an `extend` block, pointing into package signature storage.
struct ESig {
    pub(package) iid: NodeId, // method declaration node inside the extend block
    pub(package) start: u32, // offset into package signature type table
    pub(package) n: u32, // total parameter plus return type count
}

// Pre-classified target pattern argument slot used to bind concrete `ArgKey`s to extend generic parameters.
struct XSlot {
    pub(package) x: XArg, // classified pattern argument (param, const formula, or concrete)
    pub(package) ty: TypeId, // raw pattern argument type in extend module AST
    pub(package) gid: NodeId, // bound generic parameter node (NODE_NONE unless XA_PARAM/XA_FORM)
    pub(package) bt: BuiltinType, // const parameter builtin type (BT_COUNT unless XA_FORM)
}

// Single active generic parameter binding in a substitution frame passed through body/type walks.
struct Subst {
    pub(package) pmod: ModuleId,
    pub(package) pdecl: NodeId,
    pub(package) key: ArgKey,
}

// Compact per-body walk slices laid consecutively in `InstGraph.wpool` (`field..next_field`),
// avoiding repeated full-body scans when one generic body is walked under many frames.
// `calls` packs `block_id << 2 | 2 (iface member) | 1 (recv_binds)`.
struct WalkCache {
    pub(package) built: bool,
    pub(package) tys: u32,
    pub(package) consts: u32,
    pub(package) meas: u32,
    pub(package) calls: u32,
    pub(package) dyns: u32,
    pub(package) casts: u32,
    pub(package) bins: u32,
    pub(package) stats: u32,
    pub(package) end: u32,
}

/// Deferred array-length or const-generic evaluation fault recorded during concrete instantiation.
/// Suppressed for speculative (`RF_SPEC`) records until real reachability promotes the record.
pub(package) struct LenFault {
    pub(package) module: ModuleId, // declaration module where the length expression resides
    pub(package) span: tok::Span,
    pub(package) msg: String,
    pub(package) inst: DefId, // instantiated definition triggering the fault
    pub(package) site_module: ModuleId, // call/instantiation site module
    pub(package) site: tok::Span,
}

struct DynImpl {
    pub(package) iface_ty: TypeId,
    pub(package) sk: ArgKey,
    pub(package) unit: u32,
}

pub(package) struct DynGCall {
    pub(package) iface_ty: TypeId,
    pub(package) method: DefId,
    pub(package) inode: NodeId,
    pub(package) targs: [ArgKey; 8],
    pub(package) ntargs: u8,
}

/// Closed package instantiation graph deduplicated by `(kind, def, argument keys)`.
/// Hot interning and walk fields are packed first; embedded scratch `Lowerer`s and cold fault buffers sit last.
pub(package) struct InstGraph {
    pub(package) pkg: *const loader::Package,
    pub(package) recs: Vector<InstRec>,
    pub(package) keys: Vector<ArgKey>,
    index: Vector<u32>,
    index_ctrl: Vector<u8>,
    argbuf: Vector<ArgKey>,
    // Per-record `RF_*` flags: speculative (`RF_SPEC`) records suppress length faults and method pairing
    // until a real demand promotes them into `redo`; `RF_DEAD` marks unemittable speculative layouts.
    flags: Vector<u8>,
    origin: Vector<u64>,
    cur_org: u64,
    cur_rec: u32,
    cur_unit: u32,
    in_spec: bool,
    pub(package) overflow: bool,
    fault_hit: bool,
    step_fault: bool,
    budget: u32,
    cursor: usize,
    unit_key: Vector<u64>,
    unit_ix: Map<u64, u32>,
    erecent: Vector<u64>,
    esrc: Vector<u32>,
    edst: Vector<u32>,
    // Final `TypeId`s fully walked under an empty frame by a demanded walk (never set speculatively).
    noted: Vector<bool>,
    exts: Vector<ExtRow>,
    ext_of: Map<u64, u64>,
    ext_head: Map<u64, u32>,
    blanks: Vector<u32>,
    ext_next: Vector<u32>,
    shapes: Vector<ExtShape>,
    xslots: Vector<XSlot>,
    esigs: Vector<ESig>,
    iface_of: Map<u64, u64>,
    step_head: Map<u64, u32>,
    step_next: Vector<u32>,
    step_base: Vector<u32>,
    pair_cur: Map<u64, u64>,
    dwalked: Set<u64>,
    nest: Map<u64, u64>,
    /// Shared per-declaration lowered bodies (`(module << 32 | node) -> slot`; `u64::MAX` = failed).
    pub(package) kept_ix: Map<u64, u64>,
    // Per-slot atomic claim flags initialized after `collect()` so parallel workers take disjoint slots locklessly.
    kept_taken: UnsafeCell<Vector<u32>>,
    // `kept` never grows past its initial reserve (overflow spills to `kept_box`) so body pointers stay stable
    // while nested walks append new bodies.
    kept: Vector<irl::KeptBody>,
    kept_box: Vector<Box<irl::KeptBody>>,
    wcache: Vector<WalkCache>,
    wpool: Vector<u32>,
    wt_stamp: Vector<u32>,
    wt_seen: Map<u64, u64>,
    wt_dyns: Vector<u32>,
    wt_casts: Vector<u32>,
    wt_bins: Vector<u32>,
    keep: *mut irl::Keep,
    live: *const bool,
    redo: Vector<u32>,
    spool: Vector<Vector<Subst>>,
    pub(package) bodies: u64,
    pub(package) rounds: u64,
    pub(package) faults: Vector<LenFault>,
    fault_msg: String,
    chk_decl: DefId,
    chk_span: tok::Span,
    dm_static: Vector<DefId>,
    pub(package) reached: Set<u64>,
    dyn_impls: Vector<DynImpl>,
    pub(package) dyn_gcalls: Vector<DynGCall>,
    dyn_pair_seen: Set<u64>,
    low: irl::Lowerer,
    clow: irl::Lowerer,
    spill: Option<Box<irp::SpillFile>>,
    walk_raw: Vector<u8>,
    walk_scratch: ir::CoreBody,
}

const U_REC: u64 = 0;
pub(package) const UK_REC: u64 = 0;
pub(package) const UK_FN: u64 = 1;
pub(package) const UK_TY: u64 = 2;
pub(package) const UK_CALL: u64 = 6;
const U_FN: u64 = UK_FN << 61;
const U_TY: u64 = UK_TY << 61;
const U_TN: u64 = 3u64 << 61;
const U_DEF: u64 = 4u64 << 61;
const U_ROOT: u64 = 5u64 << 61;
const U_CALL: u64 = UK_CALL << 61;
const U_KIND: u64 = 7u64 << 61;
const UNIT_DEAD: u32 = 0;
const UNIT_ROOT: u32 = 1;
const EDGE_RECENT: usize = 4096;

const ORG_BODY: u64 = 1u64 << 63;
const ORG_MEMBER: u64 = 1u64 << 62;
const RF_SPEC: u8 = 1;
const RF_WALKED: u8 = 2;
const RF_DEAD: u8 = 4;
const POOL_MAX: usize = 64;

extend InstGraph {
    const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    pub(package) fn new(pkg: *const loader::Package, keep: *mut irl::Keep, live: *const bool) InstGraph {
        return InstGraph {
            keep: keep,
            live: live,
            pkg: pkg,
            low: irl::Lowerer::new(pkg, 0, NODE_NONE),
            clow: irl::Lowerer::new(pkg, 0, NODE_NONE),
            spill: None,
            walk_raw: Vector::<u8>::new(),
            walk_scratch: ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0),
            budget: 64000000,
            cur_rec: IG_NONE,
            chk_decl: DefId { module: 0, node: NODE_NONE },
            cur_unit: UNIT_ROOT,
            kept_taken: UnsafeCell::<Vector<u32>>::new(Vector::<u32>::new()),
        };
    }

    fn unit(self: &mut Self, key: u64) u32 {
        if unlikely(self.unit_key.len() == 0) {
            self.unit_key.push(0xFFFFFFFFFFFFFFFFu64);
            self.unit_key.push(U_ROOT);
            self.unit_ix.insert(U_ROOT, UNIT_ROOT);
            self.erecent.resize_default(EDGE_RECENT);
        }
        return switch self.unit_ix.entry(key) {
            Occupied(o) => *o.get(),
            Vacant(v) => {
                let id = self.unit_key.len() as u32;
                self.unit_key.push(key);
                *v.insert(id)
            },
        };
    }

    fn enter(self: &mut Self, key: u64) u32 {
        let prev = self.cur_unit;
        self.cur_unit = self.unit(key);
        return prev;
    }

    fn edge(self: &mut Self, key: u64) {
        if self.cur_unit == UNIT_DEAD {
            return;
        }
        let d = self.unit(key);
        if d == self.cur_unit {
            return;
        }
        let e = self.cur_unit as u64 << 32 | d as u64;
        let slot = (e.wrapping_mul(0x9E3779B97F4A7C15u64) >> 52) as usize;
        if self.erecent[slot] == e {
            return;
        }
        self.erecent.set(slot, e);
        self.esrc.push(self.cur_unit);
        self.edst.push(d);
    }

    fn edge_fn(self: &mut Self, d: DefId) {
        self.edge(U_FN | d.module as u64 << 32 | d.node as u64);
    }

    fn note_annotated_roots(self: &mut Self, a: &Ast, attr_ty: TypeId, fns_only: bool, frame: &Vector<Subst>) {
        if attr_ty == TYPE_NONE || !self.concrete_subst(a, attr_ty, frame, 0) {
            return;
        }
        let akey = self.subst_intern(a, attr_ty, frame, 0);
        if akey == TYPE_NONE {
            return;
        }
        let empty = Vector::<Subst>::new();
        let nm = self.p().modules.len();
        for mi in 0..nm {
            if !self.p().modules[mi].has_ast {
                continue;
            }
            let dm = mi as ModuleId;
            let da = self.p().module_ast_const(dm);
            let nca = da.custom_attrs.len();
            for ci in 0..nca {
                let ca = *da.custom_attrs.at(ci);
                if da.container_of(ca.owner) != NODE_NONE || self.p().is_gen_synth(dm, ca.owner) {
                    continue;
                }
                let ety = da.type_of(ca.expr);
                if ety == TYPE_NONE || self.subst_intern(da, ety, &empty, 0) != akey {
                    continue;
                }
                if fns_only {
                    if da.at_const(ca.owner).kind == NodeKind::NODE_FUNCTION {
                        let fd = da.ext(ca.owner).function;
                        if fd.generics.len == 0 && (fd.body != NODE_NONE || fd.is_extern()) {
                            self.edge_fn(DefId { module: dm, node: ca.owner });
                        }
                    }
                } else if ca.owner_ty != TYPE_NONE {
                    self.note_type(da, ca.owner_ty, &empty, 0);
                }
            }
        }
    }

    fn take_frame(self: &mut Self) Vector<Subst> {
        return self.spool.pop().unwrap_or(Vector::<Subst>::new());
    }

    fn give_frame(self: &mut Self, f: Vector<Subst>) {
        if self.spool.len() < POOL_MAX {
            let mut v = f;
            v.truncate(0);
            self.spool.push(v);
        }
    }

    pub(package) const fn retained_bytes(self: &Self) u64 {
        return (self.keys.len() * sizeof(ArgKey) + self.recs.len() * sizeof(InstRec) + self.index.len() * 4 + self.index_ctrl.len()) as u64;
    }

    @noinline
    fn grow_index(self: &mut Self) {
        let mut cap: usize = 64;
        for _ in 0..64 {
            if cap >= (self.recs.len() + 1) * 4 {
                break;
            }
            cap = cap * 2;
        }
        let mask = cap - 1;
        let mut nix = Vector::<u32>::with_capacity(cap);
        nix.assign_fill(cap, IG_NONE);
        let mut nctrl = Vector::<u8>::with_capacity(cap + 16);
        nctrl.resize_default(cap + 16);
        let ncp = nctrl.as_mut_slice();
        let nip = nix.as_mut_slice();
        for r in 0..self.recs.len() {
            let rh = self.recs.at(r).hash;
            let rtag = (rh >> 57) as u8 | 0x80u8;
            let mut i2 = rh as usize & mask;
            for _ in 0..cap {
                if ncp[i2] == 0 {
                    ncp[i2] = rtag;
                    if i2 < 16 {
                        ncp[cap + i2] = rtag;
                    }
                    nip[i2] = r as u32;
                    break;
                }
                i2 = i2 + 1 & mask;
            }
        }
        self.index = nix;
        self.index_ctrl = nctrl;
    }

    const fn spend(self: &mut Self, n: u32) bool {
        if unlikely(self.budget < n) {
            self.budget = 0;
            self.overflow = true;
            return false;
        }
        self.budget -= n;
        return true;
    }

    pub(package) fn add(self: &mut Self, kind: u8, def: DefId, fresh: &mut bool) u32 {
        let ts = unsafe TS_ON;
        let mut t0: u64 = 0;
        if unlikely(ts) {
            ts_add(TS_IGADD, 1);
            t0 = ts_now();
        }
        let mut h = skey_mix(skey_mix(0xcbf29ce484222325u64, kind), def.module);
        h = skey_mix(h, def.node);
        for i in 0..self.argbuf.len() {
            h = skey_mix(h, self.argbuf.at(i).ty);
        }
        if unlikely(self.index.len() == 0 || (self.recs.len() + 1) * 4 >= self.index.len() * 3) {
            self.grow_index();
        }
        let cap = self.index.len();
        let mask = cap - 1;
        let tag = (h >> 57) as u8 | 0x80u8;
        let vtag = u8x16::splat(tag);
        let vzero = u8x16::splat(0u8);
        let cp = self.index_ctrl.as_slice();
        let ip = self.index.as_slice();
        let mut pos = h as usize & mask;
        let max_groups = (cap >> 4) + 1;
        for _g in 0..max_groups {
            let grp = simd::load::<u8, 16>(cp, pos);
            let mut mm = grp.equal(vtag).to_bits();
            for _m in 0..16 {
                if mm == 0 {
                    break;
                }
                let bit = mm.trailing_zeros();
                mm &= mm - 1;
                let slot = pos + bit & mask;
                let cur = ip[slot];
                let r = self.recs.at(cur as usize);
                if r.hash == h && r.kind == kind && r.def.module == def.module && r.def.node == def.node && r.args_len as usize == self.argbuf.len() {
                    let mut eq = true;
                    for k in 0..r.args_len {
                        if self.keys.at((r.args_start + k) as usize).ty != self.argbuf.at(k as usize).ty {
                            eq = false;
                            break;
                        }
                    }
                    if eq {
                        let fl = self.flags[cur as usize];
                        if !self.in_spec && (fl & RF_SPEC) != 0 {
                            self.flags.set(cur as usize, fl & ~(RF_SPEC | RF_DEAD));
                            if (fl & RF_WALKED) != 0 {
                                self.redo.push(cur);
                            }
                            self.pair_cur.clear();
                        }
                        *fresh = false;
                        self.edge(U_REC | cur as u64);
                        if unlikely(ts) {
                            ts_add(TS_IGADD_HIT, 1);
                            ts_add(TS_IGADD_NS, ts_now() - t0);
                        }
                        return cur;
                    }
                }
            }
            let em = grp.equal(vzero).to_bits();
            if em != 0 {
                let bit = em.trailing_zeros();
                let slot = pos + bit & mask;
                let start = self.keys.len() as u32;
                for k in 0..self.argbuf.len() {
                    self.keys.push(*self.argbuf.at(k));
                }
                let mut deep = false;
                let a = self.p().module_ast_const(def.module);
                for k in 0..self.argbuf.len() {
                    deep = deep || self.nest_depth(a, self.argbuf.at(k).ty) > ARG_NEST_MAX;
                }
                self.recs.push(
                    InstRec {
                        hash: h,
                        def: def,
                        args_start: start,
                        args_len: self.argbuf.len() as u32,
                        aty: TYPE_NONE,
                        amod: 0,
                        kind: kind,
                        expanded: deep,
                    },
                );
                self.origin.push(self.cur_org);
                self.flags.push(
                    if self.in_spec {
                        RF_SPEC
                    } else {
                        0
                    },
                );
                let id = self.recs.len() as u32 - 1;
                self.index.set(slot, id);
                self.index_ctrl.set(slot, tag);
                if slot < 16 {
                    self.index_ctrl.set(cap + slot, tag);
                }
                *fresh = true;
                self.edge(U_REC | id as u64);
                if unlikely(ts) {
                    ts_add(TS_IGADD_NS, ts_now() - t0);
                }
                return id;
            }
            pos = pos + 16 & mask;
        }
        assert(false, "the instance index keeps a free slot");
        return 0;
    }

    fn nest_depth(self: &mut Self, a: &Ast, t: TypeId) u32 {
        if t == TYPE_NONE {
            return 0;
        }
        let key = skey_mix(0, a.module as u64 << 32 | t as u64);
        switch self.nest.get(&key) {
            Some(v) => {
                return (*v) as u32;
            },
            None => {},
        }
        let y = *a.type_at(t);
        let mut d: u32 = 0;
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            d = self.nest_depth(a, y.as_data.elem);
        } else if y.arr_like() {
            d = self.nest_depth(a, y.as_data.arr.elem);
        } else if y.kind == TypeKind::TYPE_INSTANCE || y.fn_sig() || y.fn_inst() {
            let it = *a.instance(y.rec());
            for i in 0..it.n {
                d = d.max(self.nest_depth(a, it.args[i]));
            }
        }
        if d <= ARG_NEST_MAX {
            d += 1;
        }
        self.nest.insert(key, d);
        return d;
    }

    // Substitutes `t` under `frame` and interns into the package pool (deterministic because this stage is serial).
    // Normalizes shared-reference `CONST` qualifiers to `NONE` so `&'a T` and checker-inserted borrows share keys.
    fn subst_intern(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) TypeId {
        if t == TYPE_NONE || depth > 8 {
            return TYPE_NONE;
        }
        let y = *a.type_at(t);
        if !y.has_pat() {
            return self.subst_ty(a, t, y, frame, depth);
        }
        if (t & TYPE_PROV) == 0 && a.type_concrete(t) {
            return t;
        }
        let mut by = y;
        by.qualifier = by.qualifier & ~TQ_PAT;
        by.as_data.pat.slot = TYPE_NONE;
        let b = self.subst_ty(a, TYPE_NONE, by, frame, depth);
        let p = *a.type_at(y.pat());
        let mut np = p;
        np.as_data.arr.elem = self.subst_intern(a, p.as_data.arr.elem, frame, depth + 1);
        np.as_data.arr.len = self.subst_intern(a, p.as_data.arr.len, frame, depth + 1);
        let g = self.g();
        if np.as_data.arr.len != TYPE_NONE {
            let hy = *g.at(np.as_data.arr.len as usize);
            if let Some(v) = pat_hi_incl(&np, &hy, self.ptr32()) {
                np.as_data.arr.len = g.const_value_g(cval_bits(v), hy.cbt());
                np.qualifier = np.qualifier & ~PK_HI_EXCL;
            }
        }
        let mut ry = *g.at(b as usize);
        ry.qualifier = ry.qualifier | TQ_PAT;
        ry.as_data.pat.slot = g.intern_g(np);
        return g.intern_g(ry);
    }

    fn subst_ty(self: &Self, a: &Ast, t: TypeId, y: Ty, frame: &Vector<Subst>, depth: i32) TypeId {
        let g = self.g();
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..frame.len() {
                if frame.at(i).pmod == y.module && frame.at(i).pdecl == y.as_data.decl {
                    return frame.at(i).key.ty;
                }
            }
            return g.intern_g(y);
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let bound = self.const_expr_bound(a, &y, frame);
            if bound.ty != TYPE_NONE {
                return bound.ty;
            }
            return g.intern_clin_g(a.const_lin_at(y.as_data.inst));
        }
        return switch y.kind {
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => {
                let mut nt = y;
                nt.as_data.elem = self.subst_intern(a, y.as_data.elem, frame, depth + 1);
                if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 {
                    nt.qualifier = TypeQualifier::TYPE_QUAL_NONE as u8;
                }
                g.intern_g(nt)
            },
            TYPE_ARRAY | TYPE_SIMD | TYPE_MASK => {
                let e = self.subst_intern(a, y.as_data.arr.elem, frame, depth + 1);
                let r9 = if y.arr_sym() {
                    g.intern_array_g(y.kind, e, self.subst_intern(a, y.as_data.arr.len, frame, depth + 1))
                } else {
                    let mut nt = y;
                    nt.as_data.arr.elem = e;
                    g.intern_g(nt)
                };
                r9
            },
            TYPE_FIELD_PROJECTION => {
                let mut nt = y;
                nt.as_data.proj.owner = self.subst_intern(a, y.as_data.proj.owner, frame, depth + 1);
                g.intern_g(nt)
            },
            TYPE_ASSOC => {
                let mut it = *a.instance(y.as_data.inst);
                for i in 0..it.n {
                    it.args[i as usize] = self.subst_intern(a, it.args[i as usize], frame, depth + 1);
                }
                let r9 = if a.type_concrete(it.args[0]) {
                    self.assoc_norm_g(&it, depth + 1)
                } else {
                    TYPE_NONE
                };
                pick(r9 != TYPE_NONE, r9, g.intern_assoc_g(it.module, it.decl, it.args[0..it.n as usize]))
            },
            TYPE_INSTANCE | TYPE_DYN => {
                let it = *a.instance(y.as_data.inst);
                let mut na: [TypeId; 8] = [[0] = TYPE_NONE];
                for i in 0..it.n {
                    na[i as usize] = self.subst_intern(a, it.args[i as usize], frame, depth + 1);
                }
                let r9 = if y.kind == TypeKind::TYPE_DYN {
                    g.intern_dyn_g(it.module, it.decl, na[0..it.n as usize], y.qualifier)
                } else {
                    let inst_t = g.intern_instance_g(it.module, it.decl, na[0..it.n as usize]);
                    if self.p().has_gen_syntax {
                        let gm = self.p().gen_ty_of(inst_t);
                        pick(gm != TYPE_NONE, gm, inst_t)
                    } else {
                        inst_t
                    }
                };
                r9
            },
            TYPE_FUNCTION => {
                let r9 = if y.fn_sig() {
                    let mut it = *a.instance(y.as_data.fnp.sig);
                    for i in 0..it.n {
                        it.args[i as usize] = self.subst_intern(a, it.args[i as usize], frame, depth + 1);
                    }
                    g.intern_sig_g(&it, y.qualifier)
                } else if y.fn_inst() {
                    let it = *a.instance(y.as_data.fnp.sig);
                    let mut na: [TypeId; 8] = [[0] = TYPE_NONE];
                    for i in 0..it.n {
                        na[i as usize] = self.subst_intern(a, it.args[i as usize], frame, depth + 1);
                    }
                    g.intern_closure_inst_g(y.module, y.as_data.fnp.decl, it.decl, na[0..it.n as usize])
                } else if t != TYPE_NONE && (t & TYPE_PROV) == 0 {
                    t
                } else {
                    g.intern_g(y)
                };
                r9
            },
            _ => {
                let r9 = if t != TYPE_NONE && (t & TYPE_PROV) == 0 {
                    t
                } else {
                    g.intern_g(y)
                };
                r9
            },
        };
    }

    fn target_def_inst(self: &Self, a: &Ast, ty: TypeId, it: &mut TyInstance) (DefId, bool) {
        let p = self.p();
        let y = *a.type_at(ty);
        let mut d = DefId { module: y.module, node: NODE_NONE };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            d.node = y.as_data.decl;
        } else if a.targs_of(ty, it) {
            return (DefId { module: it.module, node: it.decl }, true);
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            d = DefId { module: p.core_module, node: p.builtin_decl(y.builtin()) };
        }
        return (d, false);
    }

    fn assoc_norm_g(self: &Self, ai: &TyInstance, depth: i32) TypeId {
        let p = self.p();
        let ia = p.module_ast_const(ai.module);
        let mut keys = Vector::<ArgKey>::new();
        let mut it = TyInstance {};
        let (d, has_it) = self.target_def_inst(ia, ai.args[0], &mut it);
        if has_it {
            for i in 0..it.n {
                let at = it.args[i as usize];
                let ay = *ia.type_at(at);
                let cv = ay.kind == TypeKind::TYPE_CONST;
                keys.push(
                    ArgKey {
                        ty: at,
                        val: pick(cv, ay.as_data.value, 0),
                        has_val: cv,
                        bt: pick(cv, ay.cbt(), BuiltinType::BT_COUNT),
                    },
                );
            }
        }
        let iface = iface_of_member(ia, ai.decl);
        if iface == NODE_NONE {
            return TYPE_NONE;
        }
        let want = self.g().intern_dyn_g(
            ai.module,
            iface,
            ai.args[1..ai.n as usize],
            TypeQualifier::TYPE_QUAL_NONE as u8,
        );
        let an = ia.at_const(ia.at_const(ai.decl).as_data.type_alias.name).as_data.name.text;
        let aname = p.modules.at(ai.module as usize).source.as_str().slice(an.start as usize, an.end as usize);
        let ry = *ia.type_at(ai.args[0]);
        let rcv = ry.kind == TypeKind::TYPE_CONST;
        let rk = ArgKey {
            ty: ai.args[0],
            val: pick(rcv, ry.as_data.value, 0),
            has_val: rcv,
            bt: pick(rcv, ry.cbt(), BuiltinType::BT_COUNT),
        };
        let mut r = pick(d.node == NODE_NONE, IG_NONE, self.ext_first(d));
        let mut bk: usize = 0;
        loop {
            let ri = self.ext_step(&mut r, &mut bk);
            if ri == IG_NONE {
                break;
            }
            let row = *self.exts.at(ri as usize);
            let ea = p.module_ast_const(row.emod);
            let ed = ea.ext_extend(row.enode);
            if ed.interface_type == NODE_NONE {
                continue;
            }
            let ir = ea.resolution_def(ed.interface_type);
            let dt = ea.type_of(ed.interface_type);
            if ir.module != ai.module || ir.node != iface || dt == TYPE_NONE {
                continue;
            }
            let mut frame = Vector::<Subst>::new();
            if !self.conf_bind(ri, rk, &keys, want, &mut frame) {
                continue;
            }
            if self.subst_intern(ea, dt, &frame, depth + 1) != want {
                continue;
            }
            for j in 0..ed.items.len {
                let hid = ea.list(ed.items)[j as usize];
                let hn = ea.at_const(hid);
                if hn.kind != NodeKind::NODE_TYPE_ALIAS || hn.as_data.type_alias.ty == NODE_NONE {
                    continue;
                }
                let hs = ea.at_const(hn.as_data.type_alias.name).as_data.name.text;
                if p.modules.at(row.emod as usize).source.as_str().slice(hs.start as usize, hs.end as usize) != aname {
                    continue;
                }
                let at = ea.type_of(hn.as_data.type_alias.ty);
                if at == TYPE_NONE {
                    return TYPE_NONE;
                }
                return self.subst_intern(ea, at, &frame, depth + 1);
            }
            return TYPE_NONE;
        }
        return TYPE_NONE;
    }

    fn cval_key(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, k: &mut ArgKey) bool {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_CONST {
            k.val = y.as_data.value;
            k.bt = y.cbt();
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..frame.len() {
                if frame.at(i).pmod == y.module && frame.at(i).pdecl == y.as_data.decl && frame.at(i).key.has_val {
                    k.val = frame.at(i).key.val;
                    k.bt = frame.at(i).key.bt;
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = a.const_lin_at(y.as_data.inst);
            let mut v = i128::zero();
            if !self.lin_fold(l, frame, &mut v) {
                return false;
            }
            k.val = cval_bits(v);
            k.bt = l.to;
            return true;
        }
        return false;
    }

    fn len_value(self: &Self, a: &Ast, lt: TypeId, frame: &Vector<Subst>, v: &mut i128) bool {
        let ly = *a.type_at(lt);
        if ly.kind == TypeKind::TYPE_CONST_EXPR {
            let l = a.const_lin_at(ly.as_data.inst);
            let mut sum = i128::zero();
            if !self.lin_sum(l, frame, &mut sum) {
                return false;
            }
            *v = l.floor_of(sum);
            return true;
        }
        let mut k = ArgKey { ty: TYPE_NONE, val: 0, has_val: false, bt: BT_COUNT };
        if !self.cval_key(a, lt, frame, &mut k) {
            return false;
        }
        *v = cval_exact(k.val, k.bt);
        return true;
    }

    fn vec_fault(self: &Self, a: &Ast, y: &Ty, frame: &Vector<Subst>) String {
        let mut v = i128::zero();
        if !self.concrete_subst(a, y.as_data.arr.elem, frame, 0) || !self.len_value(a, y.as_data.arr.len, frame, &mut v) {
            return String::new();
        }
        let et = self.subst_intern(a, y.as_data.arr.elem, frame, 0);
        if et == TYPE_NONE {
            return String::new();
        }
        let e = *self.g().at(et as usize);
        let bt = if e.kind == TypeKind::TYPE_BUILTIN {
            e.builtin()
        } else {
            BuiltinType::BT_COUNT
        };
        let tn = pick(bt == BuiltinType::BT_COUNT, "this type", bt_name(bt));
        return vec_err(y.kind == TypeKind::TYPE_MASK, bt, tn, cval_bits(v) as u64);
    }

    fn ty_bad(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) bool {
        if t == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *a.type_at(t);
        return switch y.kind {
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => self.ty_bad(a, y.as_data.elem, frame, depth + 1),
            TYPE_ARRAY => {
                let mut v = i128::zero();
                let bad = y.arr_sym() && (self.len_value(a, y.as_data.arr.len, frame, &mut v) && len_count(v) < 0 || self.cexpr_ovf(
                    a,
                    y.as_data.arr.len,
                    frame,
                ));
                bad || self.ty_bad(a, y.as_data.arr.elem, frame, depth + 1)
            },
            TYPE_SIMD | TYPE_MASK => self.cexpr_ovf(a, y.as_data.arr.len, frame) || self.vec_fault(a, &y, frame).len() != 0,
            TYPE_INSTANCE | TYPE_DYN | TYPE_FUNCTION => {
                let mut bad = false;
                let r = y.rec();
                let it = if r != NO_REC {
                    *a.instance(r)
                } else {
                    TyInstance { module: 0, decl: NODE_NONE, n: 0 }
                };
                for i in 0..it.n {
                    bad = bad || self.cexpr_ovf(a, it.args[i as usize], frame) || self.ty_bad(
                        a,
                        it.args[i as usize],
                        frame,
                        depth + 1,
                    );
                }
                bad
            },
            _ => false,
        };
    }

    fn len_msg(self: &Self, a: &Ast, lt: TypeId, v: &i128, frame: &Vector<Subst>) String {
        let mut form = String::new();
        let mut binds = String::new();
        let terms = self.lin_text(a, lt, frame, &mut form, &mut binds);
        if terms == 0 {
            if v.is_negative() {
                return format("array length {} is negative", *v);
            }
            return format("array length {} exceeds the maximum array length 4294967295", *v);
        }
        if v.is_negative() {
            return format("array length {} is negative ({}){}", form.as_str(), *v, binds.as_str());
        }
        return format(
            "array length {} is {}{}, past the maximum array length 4294967295",
            form.as_str(),
            *v,
            binds.as_str(),
        );
    }

    fn lin_text(self: &Self, a: &Ast, lt: TypeId, frame: &Vector<Subst>, form: &mut String, binds: &mut String) i32 {
        let ly = *a.type_at(lt);
        let mut l = ConstLin::new(BuiltinType::BT_COUNT);
        if ly.kind == TypeKind::TYPE_GENERIC {
            l.n = 1;
            l.p[0] = DefId { module: ly.module, node: ly.as_data.decl };
            l.c[0] = i128::one();
        } else if ly.kind == TypeKind::TYPE_CONST_EXPR {
            l = *a.const_lin_at(ly.as_data.inst);
        }
        return self.lin_text_of(&l, frame, form, binds);
    }

    fn lin_text_of(self: &Self, l: &ConstLin, frame: &Vector<Subst>, form: &mut String, binds: &mut String) i32 {
        let p = self.p();
        let mut terms = 0;
        for i in 0..l.n {
            let c = l.c[i as usize];
            if c.is_zero() {
                continue;
            }
            let pd = l.p[i as usize];
            let pa = p.module_ast_const(pd.module);
            let ns = pa.at_const(pa.ext_name(pd.node)).as_data.name.text;
            let name = p.modules.at(pd.module as usize).source.as_str().slice(ns.start as usize, ns.end as usize);
            if terms != 0 {
                form.push_str(pick(c.is_negative(), " - ", " + "));
            } else if c.is_negative() {
                form.push_str("-");
            }
            terms += 1;
            let mag = c.abs();
            if mag != i128::one() {
                form.format_into("{}", mag);
                form.push_str(" * ");
            }
            form.push_str(name);
            for f in 0..frame.len() {
                if frame.at(f).pmod == pd.module && frame.at(f).pdecl == pd.node {
                    binds.push_str(
                        if binds.len() == 0 {
                            " for "
                        } else {
                            ", "
                        },
                    );
                    binds.push_str(name);
                    binds.push_str(" = ");
                    binds.format_into("{}", cval_exact(frame.at(f).key.val, frame.at(f).key.bt));
                }
            }
        }
        if !l.k.is_zero() {
            form.push_str(pick(l.k.is_negative(), " - ", " + "));
            form.format_into("{}", l.k.abs());
        }
        let div = l.div_of();
        if div != i128::one() {
            form.insert_str(0, "(");
            form.push_str(") / ");
            form.format_into("{}", div);
        }
        return terms;
    }

    fn cexpr_overflows(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>) bool {
        if !self.cexpr_ovf(a, t, frame) {
            return false;
        }
        let mut form = String::new();
        let mut binds = String::new();
        let _ = self.lin_text(a, t, frame, &mut form, &mut binds);
        let l = a.const_lin_at(a.type_at(t).as_data.inst);
        let mut sum = i128::zero();
        let ptr32 = self.ptr32();
        let bt = pick(self.lin_sum(l, frame, &mut sum) && bt_holds(l.ty, l.floor_of(sum), ptr32), l.to, l.ty);
        self.fault_msg = format("const expression {{{}}} overflows {}{}", form.as_str(), bt_name(bt), binds.as_str());
        return true;
    }

    fn check_steps(self: &mut Self, m: ModuleId, owner: NodeId, frame: &Vector<Subst>) {
        let mut g = switch self.step_head.get(&skey_mix(0, m as u64 << 32 | owner as u64)) {
            Some(v) => *v,
            None => IG_NONE,
        };
        if g == IG_NONE {
            return;
        }
        let a = self.p().module_ast_const(m);
        let base = self.step_base[m as usize];
        while g != IG_NONE {
            let s = a.csteps.at((g - base) as usize);
            g = self.step_next[g as usize];
            let mut sum = i128::zero();
            if !self.lin_sum(&s.lin, frame, &mut sum) || s.holds(sum, self.ptr32()) {
                continue;
            }
            self.fault_msg = self.step_msg(s, sum, frame);
            self.step_fault = true;
            self.take_fault(s.module, s.span);
        }
    }

    fn step_msg(self: &Self, s: &ConstStep, sum: i128, frame: &Vector<Subst>) String {
        let mut form = String::new();
        let mut binds = String::new();
        let _ = self.lin_text_of(&s.lin, frame, &mut form, &mut binds);
        if !s.canon {
            let src = self.p().modules.at(s.module as usize).source.as_str();
            form = String::from_str(src.slice(s.span.start as usize, s.span.end as usize));
        }
        if s.idx {
            return format(
                "index {} is out of bounds for an array of length {}{}",
                s.div,
                s.lin.floor_of(sum),
                binds.as_str(),
            );
        }
        if s.div.is_zero() {
            let bt = pick(bt_holds(s.lin.ty, s.lin.floor_of(sum), self.ptr32()), s.lin.to, s.lin.ty);
            return format("const expression {{{}}} overflows {}{}", form.as_str(), bt_name(bt), binds.as_str());
        }
        return format(
            "const expression {{{}}} truncates the negative quotient {} / {}{}: a const-generic division needs a dividend that is not negative or a divisor that divides it",
            form.as_str(),
            sum,
            s.div,
            binds.as_str(),
        );
    }

    fn take_type_fault(self: &mut Self, m: ModuleId, span: tok::Span) {
        if self.step_fault {
            self.fault_hit = false;
            self.fault_msg.clear();
            return;
        }
        self.take_fault(m, span);
    }

    fn cexpr_ovf(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>) bool {
        let y = *a.type_at(t);
        if y.kind != TypeKind::TYPE_CONST_EXPR {
            return false;
        }
        let l = a.const_lin_at(y.as_data.inst);
        for i in 0..l.n {
            let pd = l.p[i as usize];
            let mut bound = false;
            for f in 0..frame.len() {
                bound = bound || frame.at(f).pmod == pd.module && frame.at(f).pdecl == pd.node && frame.at(f).key.has_val;
            }
            if !l.c[i as usize].is_zero() && !bound {
                return false;
            }
        }
        let mut v = i128::zero();
        return !self.lin_fold(l, frame, &mut v);
    }

    fn fault_span(self: &Self, b: &ir::CoreBody, a: &Ast, frame: &Vector<Subst>) tok::Span {
        for i in b.returns as usize..b.locals_len() {
            let l = b.local(i as u32);
            if l.span.end != 0 && self.ty_bad(a, l.ty, frame, 0) {
                return l.span;
            }
        }
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            if st.kind != ir::ST_ASSIGN || st.span.end == 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if self.ty_bad(a, rv.target, frame, 0) {
                return st.span;
            }
        }
        return a.at_const(b.owner.node).span;
    }

    fn take_fault(self: &mut Self, m: ModuleId, span: tok::Span) {
        let mut f = LenFault {
            module: m,
            span: span,
            msg: replace(&mut self.fault_msg, String::new()),
            inst: DefId { module: 0, node: NODE_NONE },
            site_module: 0,
            site: tok::Span { start: 0, end: 0 },
        };
        self.fault_hit = false;
        if self.in_spec {
            return;
        }
        for i in 0..self.faults.len() {
            let o = self.faults.at(i);
            if o.module == m && o.span.start == span.start && o.span.end == span.end && o.msg.as_str() == f.msg.as_str() {
                return;
            }
        }
        if self.cur_rec != IG_NONE {
            let r = *self.recs.at(self.cur_rec as usize);
            f.inst = r.def;
            let org = self.origin[self.cur_rec as usize];
            if (org & ORG_BODY) != 0 {
                let ki_f = (org & 0xFFFFFFFFu64) as usize;
                let sp = self.spill_ptr();
                let mut tmp_raw = Vector::<u8>::new();
                let mut tmp_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
                let kb_ptr = self.kept_at(ki_f as i64);
                let b = (unsafe &*kb_ptr).body_or_unpack(sp, &mut tmp_raw, &mut tmp_body);
                f.site_module = b.module;
                f.site = self.demand_site(b, &r);
            } else if (org & ORG_MEMBER) != 0 {
                f.site_module = ((org & ~ORG_MEMBER) >> 32) as ModuleId;
                let ma = self.p().module_ast_const(f.site_module);
                f.site = ma.at_const((org & 0xFFFFFFFFu64) as NodeId).span;
            }
        }
        self.faults.push(f);
    }

    fn check_ty(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) bool {
        if t == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return self.check_ty(a, y.as_data.elem, frame, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let mut v = i128::zero();
            if y.arr_sym() && self.len_value(a, y.as_data.arr.len, frame, &mut v) && len_count(v) < 0 {
                self.fault_msg = self.len_msg(a, y.as_data.arr.len, &v, frame);
                self.chk_decl = DefId { module: 0, node: NODE_NONE };
                return true;
            }
            if y.arr_sym() && self.cexpr_overflows(a, y.as_data.arr.len, frame) {
                self.chk_decl = DefId { module: 0, node: NODE_NONE };
                return true;
            }
            return self.check_ty(a, y.as_data.arr.elem, frame, depth + 1);
        }
        if y.is_vec() {
            self.chk_decl = DefId { module: 0, node: NODE_NONE };
            if self.cexpr_overflows(a, y.as_data.arr.len, frame) {
                return true;
            }
            self.fault_msg = self.vec_fault(a, &y, frame);
            return self.fault_msg.len() != 0;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *a.instance(y.as_data.inst);
        for i in 0..it.n {
            if self.check_ty(a, it.args[i as usize], frame, depth + 1) {
                return true;
            }
        }
        let da = self.p().module_ast_const(it.module);
        let dn = da.at_const(it.decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return false;
        }
        let mut inner = self.take_frame();
        let gs = da.ext(it.decl).aggregate.generics;
        let mut ai: u32 = 0;
        for g in 0..gs.len {
            let gp = da.list(gs)[g as usize];
            if da.ext_gparam(gp).is_lifetime || ai >= it.n as u32 {
                continue;
            }
            let mut key = ArgKey { ty: TYPE_NONE, val: 0, has_val: false, bt: BT_COUNT };
            key.has_val = self.cval_key(a, it.args[ai as usize], frame, &mut key);
            if !key.has_val && self.concrete_subst(a, it.args[ai as usize], frame, 0) {
                key.ty = self.subst_intern(a, it.args[ai as usize], frame, 0);
            }
            inner.push(Subst { pmod: it.module, pdecl: gp, key: key });
            ai += 1;
        }
        let mut sp = tok::Span { start: 0, end: 0 };
        let hit = self.check_decl(da, it.decl, &inner, depth + 1, &mut sp);
        self.give_frame(inner);
        return hit;
    }

    fn check_decl(self: &mut Self, a: &Ast, decl: NodeId, frame: &Vector<Subst>, depth: i32, span: &mut tok::Span) bool {
        let is_tuple = a.ext_agg(decl).is_tuple;
        let ms = a.ext(decl).aggregate.members;
        for i in 0..ms.len {
            let mid = a.list(ms)[i as usize];
            let mk = a.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD || is_tuple {
                let tnode = a.member_type_node(mid, is_tuple);
                let mut t = a.type_of(mid);
                if t == TYPE_NONE && tnode != NODE_NONE {
                    t = a.type_of(tnode);
                }
                *span = a.at_const(pick(tnode != NODE_NONE, tnode, mid)).span;
                if self.check_ty(a, t, frame, depth) {
                    self.chk_at(a.module, decl, *span);
                    return true;
                }
            } else if mk == NodeKind::NODE_VARIANT {
                let pl = a.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    let pn = a.list(pl)[j as usize];
                    let mut t = a.type_of(pn);
                    if t == TYPE_NONE && a.at_const(pn).kind == NodeKind::NODE_PARAMETER {
                        t = a.type_of(a.at_const(pn).as_data.parameter.ty);
                    }
                    *span = a.at_const(pn).span;
                    if self.check_ty(a, t, frame, depth) {
                        self.chk_at(a.module, decl, *span);
                        return true;
                    }
                }
            }
        }
        return false;
    }

    const fn chk_at(self: &mut Self, m: ModuleId, decl: NodeId, span: tok::Span) {
        if self.chk_decl.node == NODE_NONE {
            self.chk_decl = DefId { module: m, node: decl };
            self.chk_span = span;
        }
    }

    fn take_check(self: &mut Self, m: ModuleId, span: tok::Span) {
        if self.chk_decl.node == NODE_NONE {
            self.fault_hit = true;
            self.take_fault(m, span);
            return;
        }
        if self.in_spec {
            return;
        }
        self.faults.push(
            LenFault {
                module: self.chk_decl.module,
                span: self.chk_span,
                msg: replace(&mut self.fault_msg, String::new()),
                inst: self.chk_decl,
                site_module: m,
                site: span,
            },
        );
    }

    fn check_measured(self: &mut Self, b: &ir::CoreBody, si: u32, a: &Ast, frame: &Vector<Subst>) {
        let st = b.stmt(si);
        if st.kind != ir::ST_ASSIGN {
            return;
        }
        let rv = b.rvalue(st.rvalue);
        let mt = measured(&rv);
        if mt != TYPE_NONE && self.check_ty(a, mt, frame, 0) {
            self.take_check(a.module, st.span);
        }
    }

    fn check_cast(self: &mut Self, b: &ir::CoreBody, si: u32, a: &Ast, frame: &Vector<Subst>) {
        let st = b.stmt(si);
        let rv = b.rvalue(st.rvalue);
        let s0 = b.operand(rv.a).ty;
        if !self.concrete_subst(a, s0, frame, 0) || !self.concrete_subst(a, rv.target, frame, 0) {
            return;
        }
        let s = self.subst_intern(a, s0, frame, 0);
        let d = self.subst_intern(a, rv.target, frame, 0);
        if cast_ok(self.p(), a, s, d, self.fn_ptr_param(a, rv.target, b.owner.node)) {
            return;
        }
        let src = self.p().modules.at(a.module as usize).source.as_str();
        self.fault_msg = format(
            "invalid cast from '{}' to '{}'",
            rnd::type_str_of(self.p(), a, src, s),
            rnd::type_str_of(self.p(), a, src, d),
        );
        self.take_fault(a.module, st.span);
    }

    fn fn_ptr_param(self: &Self, a: &Ast, t: TypeId, owner: NodeId) bool {
        let y = a.type_at(t);
        if y.kind != TypeKind::TYPE_GENERIC {
            return false;
        }
        let p = self.p();
        let h = p.prelude_lookup("FnPtr", true);
        if h.node == NODE_NONE {
            return false;
        }
        let ga = p.module_ast_const(y.module);
        if fn_ptr_bound(p, ga, ga.ext(y.as_data.decl).generic_param.bounds, h, 0) {
            return true;
        }
        let at = pick(y.module == a.module, owner, NODE_NONE);
        for w in 0..ga.where_bounds.len() {
            let sc = ga.where_scope(w, y.as_data.decl, at);
            if (sc == WHERE_OWN || sc == WHERE_IN) && fn_ptr_bound(
                p,
                ga,
                ga.at_const(ga.where_bounds.at(w).pred).as_data.where_predicate.bounds,
                h,
                0,
            ) {
                return true;
            }
        }
        return false;
    }

    fn check_members(self: &mut Self, a: &Ast, decl: NodeId) {
        let empty = Vector::<Subst>::new();
        let mut sp = tok::Span { start: 0, end: 0 };
        if self.check_decl(a, decl, &empty, 0, &mut sp) {
            self.take_check(a.module, sp);
        }
    }

    fn demand_site(self: &Self, b: &ir::CoreBody, r: &InstRec) tok::Span {
        let a = self.p().module_ast_const(b.module);
        if r.kind != IG_AGG {
            let mut first = tok::Span { start: 0, end: 0 };
            for i in 0..b.blocks_len() {
                let t = b.block(i as u32).term;
                if t.kind != ir::TM_CALL || t.callee.module != r.def.module || t.callee.node != r.def.node {
                    continue;
                }
                let mut same = t.targs_len == r.args_len;
                for k in 0..pick(same, r.args_len, 0) {
                    let key = self.keys[(r.args_start + k) as usize];
                    let at = b.targ_pool[(t.targs_start + k) as usize];
                    let y = a.type_at(at);
                    same = same && (key.has_val && y.kind == TypeKind::TYPE_CONST && y.as_data.value == key.val || !key.has_val && at == key.ty);
                }
                if same {
                    return t.span;
                }
                if first.end == 0 {
                    first = t.span;
                }
            }
            if first.end == 0 {
                first = self.iface_demand_site(b, r);
            }
            return first;
        }
        for i in 0..b.locals_len() {
            let l = b.local(i as u32);
            if l.span.end != 0 && ty_names(a, l.ty, r.def, 0) {
                return l.span;
            }
        }
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            if st.kind != ir::ST_ASSIGN || st.span.end == 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if ty_names(a, rv.target, r.def, 0) {
                return st.span;
            }
        }
        return tok::Span { start: 0, end: 0 };
    }

    fn iface_demand_site(self: &Self, b: &ir::CoreBody, r: &InstRec) tok::Span {
        let p = self.p();
        let ra = p.module_ast_const(r.def.module);
        let rd = ra.at_const(r.def.node);
        if rd.kind != NodeKind::NODE_FUNCTION {
            return tok::Span { start: 0, end: 0 };
        }
        let rs = ra.at_const(ra.ext_name(r.def.node)).as_data.name.text;
        let rname = p.modules.at(r.def.module as usize).source.as_str().slice(rs.start as usize, rs.end as usize);
        for i in 0..b.blocks_len() {
            let t = b.block(i as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || !self.iface_of.contains_key(
                &skey_mix(0, t.callee.module as u64 << 32 | t.callee.node as u64),
            ) {
                continue;
            }
            let ca = p.module_ast_const(t.callee.module);
            let cs = ca.at_const(ca.ext_name(t.callee.node)).as_data.name.text;
            if p.modules.at(t.callee.module as usize).source.as_str().slice(cs.start as usize, cs.end as usize) == rname {
                return t.span;
            }
        }
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            if st.kind == ir::ST_ASSIGN && st.span.end != 0 && b.rvalue(st.rvalue).kind == ir::RV_DYN {
                return st.span;
            }
        }
        return tok::Span { start: 0, end: 0 };
    }

    const fn g(self: &Self) &mut TypePool {
        return unsafe &mut *self.p().tt.deref().get();
    }

    const fn ptr32(self: &Self) bool {
        return lay::target_for(self.p().arch).ptr == 4;
    }

    fn const_expr_bound(self: &Self, a: &Ast, y: &Ty, frame: &Vector<Subst>) ArgKey {
        let none = ArgKey { ty: TYPE_NONE, val: 0, has_val: false, bt: BT_COUNT };
        let l = a.const_lin_at(y.as_data.inst);
        let hit = lin_identity(l);
        if hit >= 0 {
            let pd = l.p[hit as usize];
            for i in 0..frame.len() {
                if frame.at(i).pmod == pd.module && frame.at(i).pdecl == pd.node {
                    return frame.at(i).key;
                }
            }
            return none;
        }
        let mut v = i128::zero();
        if !self.lin_fold(l, frame, &mut v) {
            return none;
        }
        let bits = cval_bits(v);
        return ArgKey { ty: self.g().const_value_g(bits, l.to), val: bits, has_val: true, bt: l.to };
    }

    fn lin_sum(self: &Self, l: &ConstLin, frame: &Vector<Subst>, sum: &mut i128) bool {
        let mut v = l.k;
        for i in 0..l.n {
            let c = l.c[i as usize];
            if c.is_zero() {
                continue;
            }
            let pd = l.p[i as usize];
            let mut bound = false;
            for f in 0..frame.len() {
                let k = frame.at(f).key;
                if frame.at(f).pmod == pd.module && frame.at(f).pdecl == pd.node && k.has_val && !bound {
                    if !lin_acc(&mut v, c, cval_exact(k.val, k.bt)) {
                        return false;
                    }
                    bound = true;
                }
            }
            if !bound {
                return false;
            }
        }
        *sum = v;
        return true;
    }

    fn lin_fold(self: &Self, l: &ConstLin, frame: &Vector<Subst>, out: &mut i128) bool {
        let mut sum = i128::zero();
        return self.lin_sum(l, frame, &mut sum) && l.finish(sum, self.ptr32(), out);
    }

    fn argkey_subst(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>) ArgKey {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_CONST {
            return ArgKey { ty: self.subst_intern(a, t, frame, 0), val: y.as_data.value, has_val: true, bt: y.cbt() };
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let b = self.const_expr_bound(a, &y, frame);
            if b.ty != TYPE_NONE {
                return b;
            }
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..frame.len() {
                if frame.at(i).pmod == y.module && frame.at(i).pdecl == y.as_data.decl {
                    return frame.at(i).key;
                }
            }
        }
        return ArgKey { ty: self.subst_intern(a, t, frame, 0), val: 0, has_val: false, bt: BT_COUNT };
    }

    fn concrete_subst(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) bool {
        if t == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..frame.len() {
                if frame.at(i).pmod == y.module && frame.at(i).pdecl == y.as_data.decl {
                    return frame.at(i).key.ty != TYPE_NONE || frame.at(i).key.has_val;
                }
            }
            return false;
        }
        return switch y.kind {
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => self.concrete_subst(a, y.as_data.elem, frame, depth + 1),
            TYPE_ARRAY | TYPE_SIMD | TYPE_MASK => self.concrete_subst(a, y.as_data.arr.elem, frame, depth + 1) && (!y.arr_sym() || self.concrete_subst(
                a,
                y.as_data.arr.len,
                frame,
                depth + 1,
            )),
            TYPE_CONST_EXPR => self.const_expr_bound(a, &y, frame).ty != TYPE_NONE,
            TYPE_FIELD_PROJECTION => false,
            TYPE_INSTANCE | TYPE_DYN | TYPE_FUNCTION | TYPE_ASSOC => {
                let r = y.rec();
                let mut ok = true;
                if r != NO_REC {
                    let it = a.instance(r);
                    for i in 0..it.n {
                        if !self.concrete_subst(a, it.args[i], frame, depth + 1) {
                            ok = false;
                        }
                    }
                }
                ok
            },
            _ => true,
        };
    }

    // Registers concrete aggregate instantiations inside `t`. Only final ids (`TYPE_PROV == 0`) memoize in
    // `noted` under an empty demanded frame; speculative walks skip computed const args (`{N + 1}`) to avoid
    // unbounded signature-propagation chains.
    fn note_type(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) {
        if t == TYPE_NONE || depth > 8 {
            return;
        }
        let memo = frame.len() == 0 && (t & TYPE_PROV) == 0;
        if memo {
            self.edge(U_TN | t as u64);
        }
        if memo && t as usize < self.noted.len() && self.noted[t as usize] {
            return;
        }
        let prev = if memo {
            self.enter(U_TN | t as u64)
        } else {
            self.cur_unit
        };
        self.note_type_walk(a, t, frame, depth);
        self.cur_unit = prev;
        if memo && depth == 0 && !self.in_spec {
            while self.noted.len() <= t as usize {
                self.noted.push(false);
            }
            self.noted.set(t as usize, true);
        }
    }

    fn note_type_walk(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) {
        if !self.spend(1) {
            return;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_SLICE {
            self.note_type(a, y.as_data.elem, frame, depth + 1);
            let p2 = self.p();
            let hit = if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                p2.prelude_lookup("SliceMut", true)
            } else {
                p2.prelude_lookup("Slice", true)
            };
            if hit.node != NODE_NONE && self.concrete_subst(a, y.as_data.elem, frame, depth + 1) {
                let k0 = self.argkey_subst(a, y.as_data.elem, frame);
                self.argbuf.truncate(0);
                self.argbuf.push(k0);
                let mut fresh = false;
                let _ = self.add(IG_AGG, DefId { module: hit.mid, node: hit.node }, &mut fresh);
            }
            return;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            self.note_type(a, y.as_data.elem, frame, depth + 1);
            return;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            if y.arr_sym() && !self.fault_hit {
                let mut v = i128::zero();
                if self.len_value(a, y.as_data.arr.len, frame, &mut v) && len_count(v) < 0 {
                    self.fault_hit = true;
                    self.fault_msg = self.len_msg(a, y.as_data.arr.len, &v, frame);
                } else if self.cexpr_overflows(a, y.as_data.arr.len, frame) {
                    self.fault_hit = true;
                }
            }
            self.note_type(a, y.as_data.arr.elem, frame, depth + 1);
            return;
        }
        if y.is_vec() {
            if !self.fault_hit && self.cexpr_overflows(a, y.as_data.arr.len, frame) {
                self.fault_hit = true;
            } else if !self.fault_hit {
                self.fault_msg = self.vec_fault(a, &y, frame);
                self.fault_hit = self.fault_msg.len() != 0;
            }
            return;
        }
        if y.fn_sig() || y.fn_inst() {
            let it = *a.instance(y.as_data.fnp.sig);
            for i in 0..it.n {
                self.note_type(a, it.args[i], frame, depth + 1);
            }
            return;
        }
        if y.kind == TypeKind::TYPE_ASSOC {
            let nt = self.subst_intern(a, t, frame, 0);
            if nt != TYPE_NONE && a.type_at(nt).kind != TypeKind::TYPE_ASSOC {
                let empty = Vector::<Subst>::new();
                self.note_type(a, nt, &empty, depth + 1);
            }
            return;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            self.edge(U_TY | y.module as u64 << 32 | y.as_data.decl as u64);
            return;
        }
        if y.kind != TypeKind::TYPE_INSTANCE && y.kind != TypeKind::TYPE_DYN {
            return;
        }
        let it = *a.instance(y.as_data.inst);
        let da = self.p().module_ast_const(it.module);
        let dk = da.at_const(it.decl).kind;
        for i in 0..it.n {
            if !self.fault_hit && self.cexpr_overflows(a, it.args[i], frame) {
                self.fault_hit = true;
            }
            self.note_type(a, it.args[i], frame, depth + 1);
        }
        if dk != NodeKind::NODE_STRUCT && dk != NodeKind::NODE_ENUM {
            return;
        }
        for i in 0..it.n {
            if self.in_spec && folds_const(a, it.args[i], 0) {
                return;
            }
        }
        self.argbuf.truncate(0);
        for i in 0..it.n {
            if !self.concrete_subst(a, it.args[i], frame, depth + 1) {
                return;
            }
            let k0 = self.argkey_subst(a, it.args[i], frame);
            self.argbuf.push(k0);
        }
        let mut fresh = false;
        let id = self.add(IG_AGG, DefId { module: it.module, node: it.decl }, &mut fresh);
        if self.recs.at(id as usize).aty == TYPE_NONE && a.type_concrete(t) {
            self.recs[id as usize].amod = a.module;
            self.recs[id as usize].aty = t;
        }
    }

    fn walk_body(self: &mut Self, b: &ir::CoreBody, a: &Ast, frame: &Vector<Subst>) {
        self.bodies += 1;
        for i in 0..b.locals_len() {
            self.note_type(a, b.local(i as u32).ty, frame, 0);
        }
        for i in 0..b.rvalues_len() {
            let rv = *b.rvalue_ref(i as u32);
            self.note_type(a, rv.target, frame, 0);
            if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ANNOTATED || rv.c == ir::IN_ANNOTATED_FNS) {
                self.note_annotated_roots(a, rv.b, rv.c == ir::IN_ANNOTATED_FNS, frame);
            }
        }
        if self.fault_hit {
            let sp = self.fault_span(b, a, frame);
            self.take_fault(a.module, sp);
        }
        for i in 0..b.stmts_len() {
            self.check_measured(b, i as u32, a, frame);
        }
        for i in 0..b.consts_len() {
            let c = b.constant(i as u32);
            if c.kind == ir::CK_ITEM && c.targ_len() != 0 {
                self.note_call(a, c.item, b, c.targ_start(), c.targ_len(), frame, c.raw);
            } else if c.kind == ir::CK_ITEM {
                self.edge_fn(c.item);
            }
        }
        for i in 0..b.blocks_len() {
            let t = &b.block_ref(i as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            if self.note_gen_call(a, t, b, frame) {
                continue;
            }
            if !self.note_iface_call(a, t, b, frame) && t.targs_len != 0 && !self.recv_binds(t) {
                self.note_call(a, t.callee, b, t.targs_start, t.targs_len, frame, t.span);
            }
            if self.recv_binds(t) {
                self.note_method_of(a, t, b, frame);
            }
        }
        for i in 0..b.rvalues_len() {
            let rv = b.rvalue_ref(i as u32);
            if rv.kind == ir::RV_DYN {
                self.note_dyn(a, rv, b, frame);
            } else if rv.kind == ir::RV_BINARY && binop_dispatches(a, b, rv) {
                self.note_binop(a, rv, b, frame);
            }
        }
    }

    fn dyn_supers_g(self: &mut Self, dt: TypeId, out: &mut Vector<TypeId>) {
        out.truncate(0);
        if dt == TYPE_NONE {
            return;
        }
        let d0 = *self.g().at(dt as usize);
        if d0.kind != TypeKind::TYPE_DYN {
            return;
        }
        let i0 = *self.g().instance(d0.as_data.inst as usize);
        if i0.decl == NODE_NONE {
            return;
        }
        let n0 = self.g().intern_dyn_g(
            i0.module,
            i0.decl,
            i0.args[0..i0.n as usize],
            TypeQualifier::TYPE_QUAL_NONE as u8,
        );
        out.push(n0);
        let mut scan: usize = 0;
        while scan < out.len() {
            let ci = *self.g().instance(self.g().at(out[scan] as usize).as_data.inst as usize);
            let da = self.p().module_ast_const(ci.module);
            let idf = da.ext(ci.decl).interface_def;
            let mut frame = self.take_frame();
            let mut g: u32 = 0;
            while g < idf.generics.len && g < ci.n as u32 {
                let at = ci.args[g as usize];
                let ry = *self.g().at(at as usize);
                let rcv = ry.kind == TypeKind::TYPE_CONST;
                let k = ArgKey {
                    ty: at,
                    val: pick(rcv, ry.as_data.value, 0),
                    has_val: rcv,
                    bt: pick(rcv, ry.cbt(), BuiltinType::BT_COUNT),
                };
                frame.push(Subst { pmod: ci.module, pdecl: da.list(idf.generics)[g as usize], key: k });
                g += 1;
            }
            for b in 0..idf.bounds.len {
                let bt = da.type_of(da.list(idf.bounds)[b as usize]);
                if bt == TYPE_NONE || !self.concrete_subst(da, bt, &frame, 0) {
                    continue;
                }
                let sg = self.subst_intern(da, bt, &frame, 0);
                let sy = *self.g().at(sg as usize);
                if sy.kind != TypeKind::TYPE_DYN {
                    continue;
                }
                let sit = *self.g().instance(sy.as_data.inst as usize);
                if sit.decl == NODE_NONE {
                    continue;
                }
                let ng = self.g().intern_dyn_g(
                    sit.module,
                    sit.decl,
                    sit.args[0..sit.n as usize],
                    TypeQualifier::TYPE_QUAL_NONE as u8,
                );
                let mut seen = false;
                for k in 0..out.len() {
                    if out[k] == ng {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    out.push(ng);
                }
            }
            self.give_frame(frame);
            scan += 1;
        }
    }

    fn note_dyn_gcall(self: &mut Self, rts: TypeId, callee: DefId, inode: NodeId, tk: &Vector<ArgKey>) {
        if tk.len() == 0 || tk.len() > 8 {
            return;
        }
        let mut sup = Vector::<TypeId>::new();
        self.dyn_supers_g(rts, &mut sup);
        let mut sit = TYPE_NONE;
        for i in 0..sup.len() {
            let si = *self.g().instance(self.g().at(sup[i] as usize).as_data.inst as usize);
            if si.module == callee.module && si.decl == inode {
                sit = sup[i];
                break;
            }
        }
        if sit == TYPE_NONE {
            return;
        }
        for i in 0..self.dyn_gcalls.len() {
            let gc = self.dyn_gcalls.at(i);
            if gc.iface_ty != sit || gc.method.module != callee.module || gc.method.node != callee.node || gc.ntargs as usize != tk.len() {
                continue;
            }
            let mut same = true;
            for k in 0..tk.len() {
                if gc.targs[k].ty != tk.at(k).ty || gc.targs[k].has_val != tk.at(k).has_val || gc.targs[k].val != tk.at(
                    k,
                ).val {
                    same = false;
                    break;
                }
            }
            if same {
                return;
            }
        }
        let mut gc = DynGCall { iface_ty: sit, method: callee, inode: inode, ntargs: tk.len() as u8 };
        for k in 0..tk.len() {
            gc.targs[k] = *tk.at(k);
        }
        self.dyn_gcalls.push(gc);
    }

    fn note_dyn(self: &mut Self, a: &Ast, rv: &ir::Rvalue, b: &ir::CoreBody, frame: &Vector<Subst>) {
        let p = self.p();
        let mut st = b.operand(rv.a).ty;
        let mut dt = rv.target;
        for _ in 0..4 {
            let sy = *a.type_at(st);
            if sy.kind == TypeKind::TYPE_REFERENCE || sy.kind == TypeKind::TYPE_POINTER {
                st = sy.as_data.elem;
            } else if sy.kind == TypeKind::TYPE_INSTANCE {
                let bi = *a.instance(sy.as_data.inst);
                if bi.n >= 1 && p.modules.at(bi.module as usize).prelude {
                    let ba = p.module_ast_const(bi.module);
                    let bn = ba.at_const(ba.ext_name(bi.decl)).as_data.name.text;
                    if p.modules.at(bi.module as usize).source.as_str().slice(bn.start as usize, bn.end as usize) == "Box" {
                        st = bi.args[0];
                    }
                }
            }
            let dy = *a.type_at(dt);
            if dy.kind == TypeKind::TYPE_REFERENCE || dy.kind == TypeKind::TYPE_POINTER {
                dt = dy.as_data.elem;
            } else if dy.kind == TypeKind::TYPE_INSTANCE && a.instance(dy.as_data.inst).n != 0 {
                dt = a.instance(dy.as_data.inst).args[0];
            }
        }
        if a.type_at(dt).kind != TypeKind::TYPE_DYN || !self.concrete_subst(a, st, frame, 0) || !self.concrete_subst(
            a,
            dt,
            frame,
            0,
        ) {
            return;
        }
        let sk = self.argkey_subst(a, st, frame);
        if a.type_at(sk.ty).kind == TypeKind::TYPE_DYN {
            return;
        }
        let want0 = self.subst_intern(a, dt, frame, 0);
        let mut sup = Vector::<TypeId>::new();
        self.dyn_supers_g(want0, &mut sup);
        let mut keys = Vector::<ArgKey>::new();
        let d = self.target_def_keys(a, sk.ty, frame, &mut keys);
        for si in 0..sup.len() {
            let want = sup[si];
            let mut dup_impl = false;
            for k in 0..self.dyn_impls.len() {
                let im = self.dyn_impls.at(k);
                if im.iface_ty == want && im.sk.ty == sk.ty && im.unit == self.cur_unit {
                    dup_impl = true;
                    break;
                }
            }
            if !dup_impl {
                self.dyn_impls.push(DynImpl { iface_ty: want, sk: sk, unit: self.cur_unit });
            }
            let di = *a.instance(a.type_at(want).as_data.inst);
            let mut r = pick(d.node == NODE_NONE, IG_NONE, self.ext_first(d));
            let mut bk: usize = 0;
            loop {
                let ri = self.ext_step(&mut r, &mut bk);
                if ri == IG_NONE {
                    break;
                }
                let row = *self.exts.at(ri as usize);
                let ea = p.module_ast_const(row.emod);
                let ir = self.ext_interface(ea, row.enode);
                if ir.module != di.module || ir.node != di.decl {
                    continue;
                }
                if !self.shapes.at(ri as usize).keyed {
                    if ea.ext(row.enode).extend_def.generics.len == 0 {
                        self.edge_vtable(ri, ir);
                    }
                    continue;
                }
                let mut ef = Vector::<Subst>::new();
                if !self.conf_bind(ri, sk, &keys, want, &mut ef) {
                    continue;
                }
                let ed = ea.ext_extend(row.enode);
                for j in 0..ed.items.len {
                    let hid = ea.list(ed.items)[j as usize];
                    if ea.at_const(hid).kind != NodeKind::NODE_FUNCTION || ea.ext(hid).function.generics.len != 0 {
                        continue;
                    }
                    self.argbuf.truncate(0);
                    for g in 0..ed.generics.len {
                        let gid = ea.list(ed.generics)[g as usize];
                        for f in 0..ef.len() {
                            if ef.at(f).pmod == row.emod && ef.at(f).pdecl == gid {
                                self.argbuf.push(ef.at(f).key);
                            }
                        }
                    }
                    let mut fresh = false;
                    let _ = self.add(IG_METHOD, DefId { module: row.emod, node: hid }, &mut fresh);
                }
                break;
            }
        }
    }

    const fn ext_step(self: &Self, r: &mut u32, bk: &mut usize) u32 {
        if *r != IG_NONE {
            let ri = *r;
            *r = *self.ext_next.at(ri as usize);
            return ri;
        }
        if *bk < self.blanks.len() {
            let ri = *self.blanks.at(*bk);
            *bk += 1;
            return ri;
        }
        return IG_NONE;
    }

    fn target_def_keys(self: &mut Self, a: &Ast, ty: TypeId, frame: &Vector<Subst>, keys: &mut Vector<ArgKey>) DefId {
        let mut it = TyInstance {};
        let (d, has_it) = self.target_def_inst(a, ty, &mut it);
        if has_it {
            for i in 0..it.n {
                keys.push(self.argkey_subst(a, it.args[i as usize], frame));
            }
        }
        return d;
    }

    fn recv_binds(self: &Self, t: &ir::Terminator) bool {
        let x = self.enclosing_row(t.callee);
        return (t.args_len != 0 || t.recv != TYPE_NONE) && x != IG_NONE && !self.shapes.at(x as usize).keyed;
    }

    fn note_method_of(self: &mut Self, a: &Ast, t: &ir::Terminator, b: &ir::CoreBody, frame: &Vector<Subst>) {
        let mut rt = t.recv;
        if rt == TYPE_NONE || self.p().self_first(t.callee) {
            if t.args_len == 0 {
                return;
            }
            rt = b.operand(b.oper_arg(t.args_start as usize)).ty;
        }
        let mut guard = 0;
        while guard < 4 {
            let y = *a.type_at(rt);
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                rt = y.as_data.elem;
            } else {
                break;
            }
            guard += 1;
        }
        let mut it = TyInstance {};
        if !a.targs_of(rt, &mut it) {
            return;
        }
        self.argbuf.truncate(0);
        for i in 0..it.n {
            if !self.concrete_subst(a, it.args[i], frame, 0) {
                return;
            }
            let k0 = self.argkey_subst(a, it.args[i], frame);
            self.argbuf.push(k0);
        }
        for i in 0..t.targs_len {
            let ty2 = b.targ_pool[(t.targs_start + i) as usize];
            if !self.concrete_subst(a, ty2, frame, 0) {
                return;
            }
            let k1 = self.argkey_subst(a, ty2, frame);
            self.argbuf.push(k1);
        }
        let mut fresh = false;
        let _ = self.add(IG_METHOD, t.callee, &mut fresh);
    }

    fn note_iface_call(self: &mut Self, a: &Ast, t: &ir::Terminator, b: &ir::CoreBody, frame: &Vector<Subst>) bool {
        let p = self.p();
        let ca = p.module_ast_const(t.callee.module);
        let fg = ca.ext(t.callee.node).function.generics;
        if t.targs_len < fg.len {
            return false;
        }
        let inode = switch self.iface_of.get(&skey_mix(0, t.callee.module as u64 << 32 | t.callee.node as u64)) {
            Some(v) => (*v) as NodeId,
            None => NODE_NONE,
        };
        if inode == NODE_NONE {
            return false;
        }
        let mut rt = t.recv;
        if rt == TYPE_NONE && t.args_len != 0 {
            rt = b.operand(b.oper_arg(t.args_start as usize)).ty;
        }
        for _ in 0..4 {
            if rt == TYPE_NONE {
                break;
            }
            let y = *a.type_at(rt);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            rt = y.as_data.elem;
        }
        if rt == TYPE_NONE || !self.concrete_subst(a, rt, frame, 0) {
            return true;
        }
        let rts = self.subst_intern(a, rt, frame, 0);
        if a.type_at(rts).kind == TypeKind::TYPE_DYN {
            if fg.len != 0 {
                let mut tk = Vector::<ArgKey>::new();
                for i in t.targs_len - fg.len..t.targs_len {
                    let ta = b.targ_pool[(t.targs_start + i) as usize];
                    if !self.concrete_subst(a, ta, frame, 0) {
                        return true;
                    }
                    tk.push(self.argkey_subst(a, ta, frame));
                }
                self.note_dyn_gcall(rts, t.callee, inode, &tk);
            }
            return true;
        }
        let mut tk = Vector::<ArgKey>::new();
        for i in t.targs_len - fg.len..t.targs_len {
            let ta = b.targ_pool[(t.targs_start + i) as usize];
            if !self.concrete_subst(a, ta, frame, 0) {
                return true;
            }
            tk.push(self.argkey_subst(a, ta, frame));
        }
        let rk = self.argkey_subst(a, rt, frame);
        let want = pick(t.iface != TYPE_NONE, self.subst_intern(a, t.iface, frame, 0), TYPE_NONE);
        self.demand_iface_method(a, rk, want, t.callee, inode, &tk, frame);
        return true;
    }

    fn demand_iface_method(
        self: &mut Self,
        a: &Ast,
        rk: ArgKey,
        want: TypeId,
        callee: DefId,
        inode: NodeId,
        tk: &Vector<ArgKey>,
        frame: &Vector<Subst>,
    ) {
        let p = self.p();
        let ca = p.module_ast_const(callee.module);
        let fg = ca.ext(callee.node).function.generics;
        let mut keys = Vector::<ArgKey>::new();
        let d = self.target_def_keys(a, rk.ty, frame, &mut keys);
        let mn = ca.at_const(ca.ext_name(callee.node)).as_data.name.text;
        let mname = p.modules.at(callee.module as usize).source.as_str().slice(mn.start as usize, mn.end as usize);
        let mut r = pick(d.node == NODE_NONE, IG_NONE, self.ext_first(d));
        let mut bk: usize = 0;
        loop {
            let ri = self.ext_step(&mut r, &mut bk);
            if ri == IG_NONE {
                break;
            }
            let row = *self.exts.at(ri as usize);
            let ea = p.module_ast_const(row.emod);
            let ed = ea.ext_extend(row.enode);
            let ir = self.ext_interface(ea, row.enode);
            if ir.module != callee.module || ir.node != inode {
                continue;
            }
            let mut ef = Vector::<Subst>::new();
            if !self.conf_bind(ri, rk, &keys, want, &mut ef) {
                continue;
            }
            let dt = ea.type_of(ed.interface_type);
            if want != TYPE_NONE && (dt == TYPE_NONE || self.subst_intern(ea, dt, &ef, 1) != want) {
                continue;
            }
            if fg.len == 0 && !self.shapes.at(ri as usize).keyed {
                if ed.generics.len == 0 {
                    self.edge_conf(ri, mname, callee.node);
                }
                return;
            }
            let esrc = p.modules.at(row.emod as usize).source.as_str();
            for j in 0..ed.items.len {
                let hid = ea.list(ed.items)[j as usize];
                let hn = ea.at_const(hid);
                if hn.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let hs = ea.at_const(ea.ext_name(hid)).as_data.name.text;
                if esrc.slice(hs.start as usize, hs.end as usize) != mname {
                    continue;
                }
                self.argbuf.truncate(0);
                let generic = ed.generics.len != 0;
                if self.shapes.at(ri as usize).keyed {
                    for g in 0..ed.generics.len {
                        let gid = ea.list(ed.generics)[g as usize];
                        for f in 0..ef.len() {
                            if ef.at(f).pmod == row.emod && ef.at(f).pdecl == gid {
                                self.argbuf.push(ef.at(f).key);
                            }
                        }
                    }
                } else if generic {
                    for k in 0..keys.len() {
                        self.argbuf.push(*keys.at(k));
                    }
                }
                for k in 0..tk.len() {
                    self.argbuf.push(*tk.at(k));
                }
                let mut fresh = false;
                let _ = self.add(pick(generic, IG_METHOD, IG_FN), DefId { module: row.emod, node: hid }, &mut fresh);
                return;
            }
            if ca.ext(callee.node).function.body == NODE_NONE {
                return;
            }
            let base = ef.len();
            ef.push(Subst { pmod: callee.module, pdecl: inode, key: rk });
            if dt != TYPE_NONE {
                let di = *ea.instance(ea.type_at(dt).as_data.inst);
                let igens = ca.ext(inode).interface_def.generics;
                let mut g: u32 = 0;
                while g < igens.len && g < di.n as u32 {
                    let at = di.args[g as usize];
                    if !self.concrete_subst(ea, at, &ef, 0) {
                        return;
                    }
                    let k0 = self.argkey_subst(ea, at, &ef);
                    ef.push(Subst { pmod: callee.module, pdecl: ca.list(igens)[g as usize], key: k0 });
                    g += 1;
                }
            }
            self.argbuf.truncate(0);
            for k in base..ef.len() {
                self.argbuf.push(ef.at(k).key);
            }
            for k in 0..tk.len() {
                self.argbuf.push(*tk.at(k));
            }
            let mut fresh = false;
            let _ = self.add(IG_METHOD, callee, &mut fresh);
            return;
        }
    }

    fn pair_dyn_generic(self: &mut Self) {
        if self.dyn_impls.len() == 0 || self.dyn_gcalls.len() == 0 {
            return;
        }
        let empty = Vector::<Subst>::new();
        let ni = self.dyn_impls.len();
        let ng = self.dyn_gcalls.len();
        for ii in 0..ni {
            let im = *self.dyn_impls.at(ii);
            for gi in 0..ng {
                let gc = *self.dyn_gcalls.at(gi);
                if im.iface_ty != gc.iface_ty {
                    continue;
                }
                let pk = ii as u64 << 32 | gi as u64;
                if self.dyn_pair_seen.contains(&pk) {
                    continue;
                }
                self.dyn_pair_seen.insert(pk);
                let mut tk = Vector::<ArgKey>::with_capacity(gc.ntargs as usize);
                for k in 0..gc.ntargs {
                    tk.push(gc.targs[k as usize]);
                }
                let di = *self.g().instance(self.g().at(gc.iface_ty as usize).as_data.inst as usize);
                let want = pick(di.n != 0, gc.iface_ty, TYPE_NONE);
                let u0 = self.cur_unit;
                self.cur_unit = im.unit;
                let ma = self.p().module_ast_const(gc.method.module);
                self.demand_iface_method(ma, im.sk, want, gc.method, gc.inode, &tk, &empty);
                self.cur_unit = u0;
            }
        }
    }

    fn note_call(
        self: &mut Self,
        a: &Ast,
        callee: DefId,
        b: &ir::CoreBody,
        ts: u32,
        tn: u32,
        frame: &Vector<Subst>,
        sp: tok::Span,
    ) {
        self.argbuf.truncate(0);
        for i in 0..tn {
            let t = b.targ_pool[(ts + i) as usize];
            if self.cexpr_overflows(a, t, frame) {
                self.take_type_fault(a.module, sp);
                return;
            }
            if !self.concrete_subst(a, t, frame, 0) {
                return;
            }
            let k0 = self.argkey_subst(a, t, frame);
            self.argbuf.push(k0);
        }
        if self.p().module_ast_const(callee.module).at_const(callee.node).kind == NodeKind::NODE_CONST {
            let x = self.enclosing_row(callee);
            if x != IG_NONE {
                let mut cf = Vector::<Subst>::new();
                let _ = self.bind_ext_keys(x, &self.argbuf, 0, tn, &mut cf);
                self.check_steps(callee.module, callee.node, &cf);
                self.check_steps(callee.module, self.exts.at(x as usize).enode, &cf);
            }
            return;
        }
        let mut fresh = false;
        let _ = self.add(IG_FN, callee, &mut fresh);
    }

    /// Drains queued instances to a fixpoint, alternating body expansion with per-declaration method
    /// demand pairing (`cross_demand`).
    pub(package) fn run(self: &mut Self) {
        self.static_demand();
        loop {
            self.rounds += 1;
            self.drain();
            self.pair_dyn_generic();
            let before = self.recs.len();
            self.in_spec = true;
            self.cross_demand();
            self.in_spec = false;
            if self.recs.len() == before && self.cursor >= self.recs.len() {
                break;
            }
        }
    }

    // Pairs every demanded non-generic method declaration with every non-speculative target instance
    // (bounds filtering stays in the emitter). `free`, interface defaults, and `dyn` vtable methods
    // are demanded without explicit call sites.
    fn cross_demand(self: &mut Self) {
        let mut dm = Vector::<DefId>::new();
        let mut dseen = Set::<u64>::new();
        for r in 0..self.recs.len() {
            let rec = self.recs.at(r);
            if rec.kind != IG_METHOD {
                continue;
            }
            let dk = skey_mix(0, rec.def.module as u64 << 32 | rec.def.node as u64);
            if !dseen.contains(&dk) {
                dseen.insert(dk);
                dm.push(rec.def);
            }
        }
        for i in 0..self.dm_static.len() {
            let d = *self.dm_static.at(i);
            if !dseen.contains(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
                dm.push(d);
            }
        }
        let mut gk = Map::<u64, u64>::new();
        let mut groups = Vector::<Vector<u32>>::new();
        for r in 0..self.recs.len() {
            let rec = self.recs.at(r);
            if rec.kind != IG_AGG {
                continue;
            }
            let key = skey_mix(0, rec.def.module as u64 << 32 | rec.def.node as u64);
            let gi = switch gk.entry(key) {
                Occupied(o) => *o.get(),
                Vacant(v) => {
                    let id = groups.len() as u64;
                    groups.push(Vector::<u32>::new());
                    *v.insert(id)
                },
            };
            groups[gi as usize].push(r as u32);
        }
        self.cross_defaults(&gk, &groups);
        for d in 0..dm.len() {
            let md = *dm.at(d);
            let x = self.enclosing_row(md);
            if x == IG_NONE {
                continue;
            }
            let a = self.p().module_ast_const(md.module);
            if a.ext(md.node).function.generics.len != 0 {
                continue;
            }
            let row = *self.exts.at(x as usize);
            let ck = skey_mix(skey_mix(0, md.module as u64 << 32 | md.node as u64), 1);
            self.pair_group(&gk, &groups, DefId { module: row.dmod, node: row.ddecl }, ck, md, x);
        }
    }

    fn static_demand(self: &mut Self) {
        let mut dseen = Set::<u64>::new();
        let mut dm = Vector::<DefId>::new();
        let p = self.p();
        for m in 0..p.method_used.len() {
            let row = p.method_used.at(m);
            for n in 0..row.len() {
                if row[n] {
                    let dk = skey_mix(0, m as u64 << 32 | n as u64);
                    if !dseen.contains(&dk) {
                        dseen.insert(dk);
                        dm.push(DefId { module: m as ModuleId, node: n as NodeId });
                    }
                }
            }
        }
        for x in 0..self.exts.len() {
            let row = *self.exts.at(x);
            let a = p.module_ast_const(row.emod);
            let src = p.modules.at(row.emod as usize).source.as_str();
            let ed = a.ext_extend(row.enode);
            let conforming = ed.interface_type != NODE_NONE;
            for j in 0..ed.items.len {
                let iid = a.list(ed.items)[j as usize];
                let it = a.at_const(iid);
                if it.kind != NodeKind::NODE_FUNCTION || a.ext(iid).function.body == NODE_NONE {
                    continue;
                }
                let nsp = a.at_const(a.ext_name(iid)).as_data.name.text;
                if conforming || src.slice(nsp.start as usize, nsp.end as usize) == "free" {
                    let dk = skey_mix(0, row.emod as u64 << 32 | iid as u64);
                    if !dseen.contains(&dk) {
                        dseen.insert(dk);
                        dm.push(DefId { module: row.emod, node: iid });
                    }
                }
            }
        }
        for i in 0..dm.len() {
            let d = *dm.at(i);
            if self.enclosing_row(d) != IG_NONE && p.module_ast_const(d.module).ext(d.node).function.generics.len == 0 {
                self.dm_static.push(d);
            }
        }
    }

    fn pair_group(
        self: &mut Self,
        gk: &Map<u64, u64>,
        groups: &Vector<Vector<u32>>,
        target: DefId,
        ck: u64,
        def: DefId,
        x: u32,
    ) {
        let gi = switch gk.get(&skey_mix(0, target.module as u64 << 32 | target.node as u64)) {
            Some(v) => (*v) as i64,
            None => (-1) as i64,
        };
        if gi < 0 {
            return;
        }
        let start: usize = switch self.pair_cur.get(&ck) {
            Some(v) => (*v) as usize,
            None => 0,
        };
        let a = self.p().module_ast_const(def.module);
        let src = self.p().modules.at(def.module as usize).source.as_str();
        let nsp = a.at_const(a.ext_name(def.node)).as_data.name.text;
        let is_free = src.slice(nsp.start as usize, nsp.end as usize) == "free";
        let glen = groups[gi as usize].len();
        for k9 in start..glen {
            let id = groups[gi as usize][k9];
            if (self.flags[id as usize] & (RF_DEAD | RF_SPEC)) != 0 {
                continue;
            }
            let rec = *self.recs.at(id as usize);
            if !self.ext_applies(x, &self.keys, rec.args_start, rec.args_len) {
                continue;
            }
            self.argbuf.truncate(0);
            for k in 0..rec.args_len {
                let k0 = *self.keys.at((rec.args_start + k) as usize);
                self.argbuf.push(k0);
            }
            let mut fresh = false;
            let u0 = if is_free {
                self.enter(U_REC | id as u64)
            } else {
                let prev = self.cur_unit;
                self.cur_unit = UNIT_DEAD;
                prev
            };
            let _ = self.add(IG_METHOD, def, &mut fresh);
            self.cur_unit = u0;
        }
        self.pair_cur.insert(ck, glen as u64);
    }

    fn cross_defaults(self: &mut Self, gk: &Map<u64, u64>, groups: &Vector<Vector<u32>>) {
        for x in 0..self.exts.len() {
            let row = *self.exts.at(x);
            let a = self.p().module_ast_const(row.emod);
            let ed = a.ext_extend(row.enode);
            let iface = self.ext_interface(a, row.enode);
            if iface.node == NODE_NONE {
                continue;
            }
            let ia = self.p().module_ast_const(iface.module);
            if ia.at_const(iface.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let src = self.p().modules.at(row.emod as usize).source.as_str();
            let isrc = self.p().modules.at(iface.module as usize).source.as_str();
            let ims = ia.ext(iface.node).interface_def.items;
            for j in 0..ims.len {
                let imid = ia.list(ims)[j as usize];
                let imf = ia.at_const(imid);
                if imf.kind != NodeKind::NODE_FUNCTION || ia.ext(imid).function.body == NODE_NONE {
                    continue;
                }
                let insp = ia.at_const(ia.ext_name(imid)).as_data.name.text;
                let iname = isrc.slice(insp.start as usize, insp.end as usize);
                let mut overridden = false;
                for k in 0..ed.items.len {
                    let oid = a.list(ed.items)[k as usize];
                    let on = a.at_const(oid);
                    if on.kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let osp = a.at_const(a.ext_name(oid)).as_data.name.text;
                    if src.slice(osp.start as usize, osp.end as usize) == iname {
                        overridden = true;
                        break;
                    }
                }
                if !overridden {
                    let ck = skey_mix(skey_mix(0, x as u64 << 32 | imid as u64), 2);
                    self.walk_defaults(gk, groups, x as u32, iface, imid, ck);
                }
            }
        }
    }

    fn walk_defaults(
        self: &mut Self,
        gk: &Map<u64, u64>,
        groups: &Vector<Vector<u32>>,
        x: u32,
        iface: DefId,
        imid: NodeId,
        ck: u64,
    ) {
        let row = *self.exts.at(x as usize);
        let da = self.p().module_ast_const(row.dmod);
        let dn = da.at_const(row.ddecl);
        let generic = (dn.kind == NodeKind::NODE_STRUCT || dn.kind == NodeKind::NODE_ENUM) && da.ext(row.ddecl).aggregate.generics.len != 0;
        if !generic {
            if !self.dwalked.contains(&ck) {
                self.dwalked.insert(ck);
                let u0 = self.enter(U_DEF | x as u64 << 32 | imid as u64);
                self.walk_default(x, iface, imid, 0, 0, IG_NONE);
                self.cur_unit = u0;
            }
            return;
        }
        let gi = switch gk.get(&skey_mix(0, row.dmod as u64 << 32 | row.ddecl as u64)) {
            Some(v) => (*v) as i64,
            None => (-1) as i64,
        };
        if gi < 0 {
            return;
        }
        for k in 0..groups[gi as usize].len() {
            let id = groups[gi as usize][k];
            let wk = skey_mix(ck, id);
            let rec = *self.recs.at(id as usize);
            if self.dwalked.contains(&wk) || (self.flags[id as usize] & RF_SPEC) != 0 || !self.ext_applies(
                x,
                &self.keys,
                rec.args_start,
                rec.args_len,
            ) {
                continue;
            }
            self.dwalked.insert(wk);
            let u0 = self.cur_unit;
            self.cur_unit = UNIT_DEAD;
            self.walk_default(x, iface, imid, rec.args_start, rec.args_len, id);
            self.cur_unit = u0;
        }
    }

    fn walk_default(self: &mut Self, x: u32, iface: DefId, imid: NodeId, start: u32, n: u32, rec: u32) {
        let mut frame = self.take_frame();
        let mut iargs = self.take_frame();
        self.walk_default_in(x, iface, imid, start, n, rec, &mut frame, &mut iargs);
        self.give_frame(iargs);
        self.give_frame(frame);
    }

    fn walk_default_in(
        self: &mut Self,
        x: u32,
        iface: DefId,
        imid: NodeId,
        start: u32,
        n: u32,
        rec: u32,
        frame: &mut Vector<Subst>,
        iargs: &mut Vector<Subst>,
    ) {
        let row = *self.exts.at(x as usize);
        let a = self.p().module_ast_const(row.emod);
        let ia = self.p().module_ast_const(iface.module);
        let ed = a.ext_extend(row.enode);
        let _ = self.bind_ext_keys(x, &self.keys, start, n, frame);
        let mut pat = a.type_of(ed.target_type);
        if pat == TYPE_NONE && rec == IG_NONE {
            pat = self.p().module_ast_const(row.dmod).type_of(row.ddecl);
        }
        if pat == TYPE_NONE || !self.concrete_subst(a, pat, frame, 0) {
            return;
        }
        let sk = self.argkey_subst(a, pat, frame);
        let igens = ia.ext(iface.node).interface_def.generics;
        if a.at_const(ed.interface_type).kind == NodeKind::NODE_TYPE_PATH {
            let targs = a.at_const(ed.interface_type).as_data.type_path.args;
            for g in 0..targs.len {
                let an = a.list(targs)[g as usize];
                let t = a.type_of(an);
                if iargs.len() as u32 >= igens.len || a.at_const(an).kind == NodeKind::NODE_LIFETIME {
                    continue;
                }
                if t != TYPE_NONE && self.cexpr_overflows(a, t, frame) {
                    let cur0 = self.cur_rec;
                    let spec0 = self.in_spec;
                    self.cur_rec = rec;
                    self.in_spec = false;
                    self.take_fault(row.emod, a.at_const(an).span);
                    self.cur_rec = cur0;
                    self.in_spec = spec0;
                    return;
                }
                if t == TYPE_NONE || !self.concrete_subst(a, t, frame, 0) {
                    break;
                }
                let k0 = self.argkey_subst(a, t, frame);
                iargs.push(Subst { pmod: iface.module, pdecl: ia.list(igens)[iargs.len()], key: k0 });
            }
        }
        frame.push(Subst { pmod: iface.module, pdecl: iface.node, key: sk });
        for g in 0..iargs.len() {
            frame.push(*iargs.at(g));
        }
        let cur0 = self.cur_rec;
        let spec0 = self.in_spec;
        self.cur_rec = rec;
        self.in_spec = false;
        self.step_fault = false;
        self.check_steps(row.emod, row.enode, frame);
        self.check_steps(iface.module, imid, frame);
        if !self.step_fault && ia.ext(imid).function.body != NODE_NONE {
            self.seed_body(iface.module, imid, ia, frame);
        }
        self.cur_rec = cur0;
        self.in_spec = spec0;
    }

    fn drain(self: &mut Self) {
        let mut ri: usize = 0;
        while self.cursor < self.recs.len() || ri < self.redo.len() {
            let mut id = self.cursor as u32;
            if self.cursor < self.recs.len() {
                self.cursor += 1;
                if self.recs.at(id as usize).expanded {
                    continue;
                }
            } else {
                id = self.redo[ri];
                ri += 1;
            }
            if !self.spend(64) {
                continue;
            }
            self.recs[id as usize].expanded = true;
            self.flags.set(id as usize, self.flags[id as usize] | RF_WALKED);
            let u0 = self.enter(U_REC | id as u64);
            self.expand(id);
            self.cur_unit = u0;
        }
        self.redo.truncate(0);
        self.cur_rec = IG_NONE;
        self.in_spec = false;
    }

    fn expand(self: &mut Self, id: u32) {
        let r = *self.recs.at(id as usize);
        self.cur_rec = id;
        self.in_spec = (self.flags[id as usize] & RF_SPEC) != 0;
        self.step_fault = false;
        if r.kind == IG_AGG {
            self.expand_fields(&r);
            if (self.flags[id as usize] & (RF_DEAD | RF_SPEC)) == 0 {
                self.expand_signatures(&r);
            }
            return;
        }
        let inode = self.default_iface(&r);
        if inode != NODE_NONE {
            let mut frame = self.take_frame();
            self.bind_default(&r, inode, &mut frame);
            self.check_steps(r.def.module, r.def.node, &frame);
            self.seed_body(r.def.module, r.def.node, self.p().module_ast_const(r.def.module), &frame);
            self.give_frame(frame);
            return;
        }
        if r.kind == IG_METHOD || r.kind == IG_FN && self.enclosing_row(r.def) != IG_NONE {
            self.expand_method(&r);
            return;
        }
        let da = self.p().module_ast_const(r.def.module);
        if da.at_const(r.def.node).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        let fd = da.ext(r.def.node).function;
        let mut frame = self.take_frame();
        self.bind_generics(da, fd.generics, &r, 0, &mut frame);
        self.check_steps(r.def.module, r.def.node, &frame);
        if fd.body != NODE_NONE && !fd.is_extern() {
            self.seed_body(r.def.module, r.def.node, da, &frame);
        }
        self.give_frame(frame);
    }

    const fn ext_target(self: &Self, a: &Ast, ext: NodeId) DefId {
        let tt = a.ext(ext).extend_def.target_type;
        if tt == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.path_def(tt);
    }

    fn expand_fields(self: &mut Self, r: &InstRec) {
        let a = self.p().module_ast_const(r.def.module);
        let mut frame = self.take_frame();
        self.bind_generics(a, a.ext(r.def.node).aggregate.generics, r, 0, &mut frame);
        self.check_steps(r.def.module, r.def.node, &frame);
        let is_tuple = a.ext_agg(r.def.node).is_tuple;
        let ms = a.ext(r.def.node).aggregate.members;
        for i in 0..ms.len {
            let mid = a.list(ms)[i as usize];
            let mk = a.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD || is_tuple {
                let tnode = a.member_type_node(mid, is_tuple);
                let mut t = a.type_of(mid);
                if t == TYPE_NONE && tnode != NODE_NONE {
                    t = a.type_of(tnode);
                }
                let at = pick(tnode != NODE_NONE, tnode, mid);
                self.cur_org = ORG_MEMBER | a.module as u64 << 32 | at as u64;
                self.note_type(a, t, &frame, 0);
                self.mark_dead(a, t, &frame);
                if self.fault_hit {
                    self.take_type_fault(a.module, a.at_const(at).span);
                }
            } else if mk == NodeKind::NODE_VARIANT {
                let pl = a.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    let pn = a.list(pl)[j as usize];
                    let mut t = a.type_of(pn);
                    if t == TYPE_NONE && a.at_const(pn).kind == NodeKind::NODE_PARAMETER {
                        t = a.type_of(a.at_const(pn).as_data.parameter.ty);
                    }
                    self.cur_org = ORG_MEMBER | a.module as u64 << 32 | pn as u64;
                    self.note_type(a, t, &frame, 0);
                    self.mark_dead(a, t, &frame);
                    if self.fault_hit {
                        self.take_type_fault(a.module, a.at_const(pn).span);
                    }
                }
            }
        }
        self.cur_org = 0;
        self.give_frame(frame);
    }

    fn mark_dead(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>) {
        if !self.in_spec || (self.flags[self.cur_rec as usize] & RF_DEAD) != 0 {
            return;
        }
        if self.fault_hit || self.check_ty(a, t, frame, 0) {
            self.flags.set(self.cur_rec as usize, self.flags[self.cur_rec as usize] | RF_DEAD);
        }
        if !self.fault_hit {
            self.fault_msg.clear();
        }
    }

    const fn ext_interface(self: &Self, a: &Ast, ext: NodeId) DefId {
        let it = a.ext(ext).extend_def.interface_type;
        if it == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.path_def(it);
    }

    fn expand_signatures(self: &mut Self, r: &InstRec) {
        let spec0 = self.in_spec;
        self.in_spec = true;
        let mut x = self.ext_first(r.def);
        while x != IG_NONE {
            let xi = x;
            let row = *self.exts.at(x as usize);
            x = self.ext_next[x as usize];
            let a = self.p().module_ast_const(row.emod);
            let sh = *self.shapes.at(xi as usize);
            if sh.sn == 0 || !self.ext_applies(xi, &self.keys, r.args_start, r.args_len) {
                continue;
            }
            let mut frame = self.take_frame();
            let _ = self.bind_ext_keys(xi, &self.keys, r.args_start, r.args_len, &mut frame);
            for j in sh.ss..sh.ss + sh.sn {
                let es = *self.esigs.at(j as usize);
                for si in 0..es.n {
                    self.note_type(a, self.p().sig_type(es.start + si), &frame, 0);
                }
                if self.fault_hit {
                    self.take_fault(row.emod, a.at_const(es.iid).span);
                }
            }
            self.give_frame(frame);
        }
        self.in_spec = spec0;
    }

    fn push_shape(self: &mut Self, a: &Ast, ext: NodeId) {
        let pat = a.type_of(a.ext(ext).extend_def.target_type);
        let gens = a.ext(ext).extend_def.generics;
        let mut pi = TyInstance {};
        let mut sh = ExtShape {
            ident: ext_is_identity(a, pat, a, a.module, ext),
            inst: pat != TYPE_NONE && a.targs_of(pat, &mut pi),
            wide: gens.len > 8,
            np: 0,
            pn: 0,
            xs: self.xslots.len() as u32,
            ss: self.esigs.len() as u32,
            sn: 0,
            keyed: ext_keyed(a, ext),
        };
        let items = a.ext(ext).extend_def.items;
        for j in 0..items.len {
            let iid = a.list(items)[j as usize];
            let sg = self.p().item_sig(a.module, iid);
            if sg != null && !unsafe (*sg).generic {
                let n = (unsafe (*sg).np) as u32 + (unsafe (*sg).nr) as u32;
                self.esigs.push(ESig { iid: iid, start: unsafe (*sg).start, n: n });
                sh.sn += 1;
            }
        }
        if sh.inst {
            sh.pn = pi.n;
            sh.np = ext_arity(a, ext, pi.n);
            for j in 0..sh.np {
                let ty = pi.args[j as usize];
                let x = xarg_of(a, ty, a, a.module, gens);
                let mut sl = XSlot { x: x, ty: ty, gid: NODE_NONE, bt: BT_COUNT };
                if x.kind == XA_PARAM || x.kind == XA_FORM {
                    sl.gid = a.list(gens)[x.par as usize];
                }
                if x.kind == XA_FORM {
                    sl.bt = self.p().const_param_bt(a.module, sl.gid);
                }
                self.xslots.push(sl);
            }
        }
        if ext_blanket(a, pat, a, a.module, ext) >= 0 {
            self.blanks.push(self.shapes.len() as u32);
        }
        self.shapes.push(sh);
    }

    fn bind_ext_keys(self: &Self, x: u32, keys: &Vector<ArgKey>, start: u32, n: u32, frame: &mut Vector<Subst>) u32 {
        let sh = *self.shapes.at(x as usize);
        if sh.keyed {
            let row = *self.exts.at(x as usize);
            let ea = self.p().module_ast_const(row.emod);
            let gens = ea.ext(row.enode).extend_def.generics;
            for j in 0..gens.len {
                if j < n {
                    frame.push(
                        Subst { pmod: row.emod, pdecl: ea.list(gens)[j as usize], key: *keys.at((start + j) as usize) },
                    );
                }
            }
            return gens.len;
        }
        return self.bind_target_keys(x, keys, start, n, frame);
    }

    fn bind_target_keys(self: &Self, x: u32, keys: &Vector<ArgKey>, start: u32, n: u32, frame: &mut Vector<Subst>) u32 {
        let sh = *self.shapes.at(x as usize);
        if !sh.inst {
            return 0;
        }
        let em = self.exts.at(x as usize).emod;
        for j in 0..sh.np {
            if j >= n {
                break;
            }
            let sl = self.xslots.at((sh.xs + j) as usize);
            let key = *keys.at((start + j) as usize);
            if sl.x.kind == XA_PARAM {
                frame.push(Subst { pmod: em, pdecl: sl.gid, key: key });
            } else if sl.x.kind == XA_FORM && key.has_val {
                let mut q = i128::zero();
                if xarg_solve(&sl.x, cval_exact(key.val, key.bt), sl.bt, self.ptr32(), &mut q) {
                    let bits = cval_bits(q);
                    frame.push(
                        Subst {
                            pmod: em,
                            pdecl: sl.gid,
                            key: ArgKey { ty: self.g().const_value_g(bits, sl.bt), val: bits, has_val: true, bt: sl.bt },
                        },
                    );
                }
            }
        }
        return sh.pn;
    }

    fn conf_bind(self: &Self, x: u32, rk: ArgKey, keys: &Vector<ArgKey>, want: TypeId, frame: &mut Vector<Subst>) bool {
        let sh = *self.shapes.at(x as usize);
        let row = *self.exts.at(x as usize);
        let ea = self.p().module_ast_const(row.emod);
        let ed = ea.ext_extend(row.enode);
        if !sh.keyed {
            if !self.ext_applies(x, keys, 0, keys.len() as u32) {
                return false;
            }
            let _ = self.bind_ext_keys(x, keys, 0, keys.len() as u32, frame);
            return self.frame_bounds_hold(x, frame);
        }
        let bp = ext_blanket(ea, ea.type_of(ed.target_type), ea, row.emod, row.enode);
        if bp >= 0 {
            frame.push(Subst { pmod: row.emod, pdecl: ea.list(ed.generics)[bp as usize], key: rk });
        } else {
            let _ = self.bind_target_keys(x, keys, 0, keys.len() as u32, frame);
        }
        let dt = ea.type_of(ed.interface_type);
        if want != TYPE_NONE && (dt == TYPE_NONE || !self.gunify(ea, row.emod, dt, want, ed.generics, frame, 0)) {
            return false;
        }
        for g in 0..ed.generics.len {
            let gid = ea.list(ed.generics)[g as usize];
            let mut hit = false;
            for i in 0..frame.len() {
                hit = hit || frame.at(i).pmod == row.emod && frame.at(i).pdecl == gid;
            }
            if !hit {
                return false;
            }
        }
        return self.frame_bounds_hold(x, frame);
    }

    fn frame_bounds_hold(self: &Self, x: u32, frame: &Vector<Subst>) bool {
        let row = *self.exts.at(x as usize);
        let ea = self.p().module_ast_const(row.emod);
        let gens = ea.ext(row.enode).extend_def.generics;
        if gens.len > 8 {
            return true;
        }
        let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
        for g in 0..gens.len {
            let gid = ea.list(gens)[g as usize];
            lp[g as usize] = DefId { module: row.emod, node: gid };
            for i in 0..frame.len() {
                if frame.at(i).pmod == row.emod && frame.at(i).pdecl == gid && !frame.at(i).key.has_val {
                    la[g as usize] = frame.at(i).key.ty;
                }
            }
        }
        return self.p().ext_bounds_concrete(row.emod, row.enode, &lp, &la, gens.len, row.emod, 0);
    }

    fn gunify(
        self: &Self,
        ea: &Ast,
        em: ModuleId,
        pt: TypeId,
        wt: TypeId,
        gens: NodeList,
        frame: &mut Vector<Subst>,
        depth: i32,
    ) bool {
        if depth > 8 || pt == TYPE_NONE || wt == TYPE_NONE {
            return false;
        }
        let py = *ea.type_at(pt);
        let wy = *ea.type_at(wt);
        if py.kind == TypeKind::TYPE_GENERIC && py.module == em {
            for i in 0..gens.len {
                if ea.list(gens)[i as usize] != py.as_data.decl {
                    continue;
                }
                for f in 0..frame.len() {
                    if frame.at(f).pmod == em && frame.at(f).pdecl == py.as_data.decl {
                        return frame.at(f).key.ty == wt;
                    }
                }
                let cv = wy.kind == TypeKind::TYPE_CONST;
                frame.push(
                    Subst {
                        pmod: em,
                        pdecl: py.as_data.decl,
                        key: ArgKey {
                            ty: wt,
                            val: pick(cv, wy.as_data.value, 0),
                            has_val: cv,
                            bt: pick(cv, wy.cbt(), BuiltinType::BT_COUNT),
                        },
                    },
                );
                return true;
            }
        }
        if ea.type_concrete(pt) {
            return self.subst_intern(ea, pt, frame, 0) == wt;
        }
        if py.kind != wy.kind {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE || py.kind == TypeKind::TYPE_DYN {
            let pi = *ea.instance(py.as_data.inst);
            let wi = *ea.instance(wy.as_data.inst);
            if pi.module != wi.module || pi.decl != wi.decl || pi.n != wi.n {
                return false;
            }
            for k in 0..pi.n {
                if !self.gunify(ea, em, pi.args[k as usize], wi.args[k as usize], gens, frame, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if py.arr_like() {
            if py.kind != TypeKind::TYPE_MASK && !self.gunify(
                ea,
                em,
                py.as_data.arr.elem,
                wy.as_data.arr.elem,
                gens,
                frame,
                depth + 1,
            ) {
                return false;
            }
            if py.is_vec() || py.arr_sym() && wy.arr_sym() {
                return self.gunify(ea, em, py.as_data.arr.len, wy.as_data.arr.len, gens, frame, depth + 1);
            }
            if py.arr_sym() {
                let ly = *ea.type_at(py.as_data.arr.len);
                if ly.kind != TypeKind::TYPE_GENERIC {
                    return true;
                }
                let bt = self.p().const_param_bt(ly.module, ly.as_data.decl);
                let ct = self.g().const_value_g(wy.as_data.arr.len, bt);
                return self.gunify(ea, em, py.as_data.arr.len, ct, gens, frame, depth + 1);
            }
            return py.as_data.arr.len == wy.as_data.arr.len;
        }
        if py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER || py.kind == TypeKind::TYPE_SLICE {
            return self.gunify(ea, em, py.as_data.elem, wy.as_data.elem, gens, frame, depth + 1);
        }
        return false;
    }

    fn ext_applies(self: &Self, x: u32, keys: &Vector<ArgKey>, start: u32, n: u32) bool {
        let sh = *self.shapes.at(x as usize);
        if sh.keyed {
            return false;
        }
        if sh.ident {
            return true;
        }
        if sh.np > n || sh.wide {
            return false;
        }
        let mut bound = [TYPE_NONE; 8];
        for j in 0..sh.np {
            let sl = self.xslots.at((sh.xs + j) as usize);
            let key = *keys.at((start + j) as usize);
            let mut v = key.ty;
            if sl.x.kind == XA_FIXED {
                if key.ty != sl.ty {
                    return false;
                }
                continue;
            }
            if sl.x.kind == XA_FORM {
                let mut q = i128::zero();
                if !key.has_val || !xarg_solve(&sl.x, cval_exact(key.val, key.bt), sl.bt, self.ptr32(), &mut q) {
                    return false;
                }
                v = self.g().const_value_g(cval_bits(q), sl.bt);
            } else if sl.x.kind != XA_PARAM {
                return false;
            }
            let prev = bound[sl.x.par as usize];
            if prev != TYPE_NONE && prev != v {
                return false;
            }
            bound[sl.x.par as usize] = v;
        }
        return true;
    }

    fn bind_generics(self: &Self, a: &Ast, gs: NodeList, r: &InstRec, pos: u32, frame: &mut Vector<Subst>) {
        let mut ai = pos;
        for g in 0..gs.len {
            let gp = a.list(gs)[g as usize];
            if a.ext_gparam(gp).is_lifetime {
                continue;
            }
            if ai < r.args_len {
                frame.push(Subst { pmod: r.def.module, pdecl: gp, key: *self.keys.at((r.args_start + ai) as usize) });
            }
            ai += 1;
        }
    }

    fn default_iface(self: &Self, r: &InstRec) NodeId {
        if r.kind != IG_METHOD {
            return NODE_NONE;
        }
        return switch self.iface_of.get(&skey_mix(0, r.def.module as u64 << 32 | r.def.node as u64)) {
            Some(v) => (*v) as NodeId,
            None => NODE_NONE,
        };
    }

    fn bind_default(self: &Self, r: &InstRec, inode: NodeId, frame: &mut Vector<Subst>) {
        let a = self.p().module_ast_const(r.def.module);
        let fg = a.ext(r.def.node).function.generics;
        assert(r.args_len > fg.len, "a default method record keys Self and the method's parameters");
        let ni = r.args_len - 1 - fg.len;
        let igens = a.ext(inode).interface_def.generics;
        frame.push(Subst { pmod: r.def.module, pdecl: inode, key: *self.keys.at(r.args_start as usize) });
        for g in 0..ni {
            frame.push(
                Subst {
                    pmod: r.def.module,
                    pdecl: a.list(igens)[g as usize],
                    key: *self.keys.at((r.args_start + 1 + g) as usize),
                },
            );
        }
        for k in 0..fg.len {
            frame.push(
                Subst {
                    pmod: r.def.module,
                    pdecl: a.list(fg)[k as usize],
                    key: *self.keys.at((r.args_start + 1 + ni + k) as usize),
                },
            );
        }
    }

    fn ext_first(self: &Self, d: DefId) u32 {
        return switch self.ext_head.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => IG_NONE,
        };
    }

    fn enclosing_row(self: &Self, d: DefId) u32 {
        let x = switch self.ext_of.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => (*v) as u32,
            None => IG_NONE,
        };
        if x == IG_NONE {
            return IG_NONE;
        }
        let a = self.p().module_ast_const(d.module);
        if a.ext(self.exts.at(x as usize).enode).extend_def.generics.len == 0 {
            return IG_NONE;
        }
        return x;
    }

    fn expand_method(self: &mut Self, r: &InstRec) {
        let a = self.p().module_ast_const(r.def.module);
        let x = self.enclosing_row(r.def);
        if x == IG_NONE {
            return;
        }
        let ext = self.exts.at(x as usize).enode;
        let mut frame = self.take_frame();
        let pos = self.bind_ext_keys(x, &self.keys, r.args_start, r.args_len, &mut frame);
        let fd = a.ext(r.def.node).function;
        self.bind_generics(a, fd.generics, r, pos, &mut frame);
        self.check_steps(r.def.module, r.def.node, &frame);
        self.check_steps(r.def.module, ext, &frame);
        if fd.body != NODE_NONE {
            self.seed_body(r.def.module, r.def.node, a, &frame);
        }
        self.give_frame(frame);
    }

    fn body_idx(self: &mut Self, m: ModuleId, node: NodeId, closure: bool) i64 {
        let key = skey_mix(0, m as u64 << 32 | node as u64);
        return switch self.kept_ix.entry(key) {
            Occupied(o) => (*o.get()) as i64,
            Vacant(v) => {
                let mut kb = irl::KeptBody::empty(m, node);
                let mut ki: i64 = -1;
                if self.keep != null {
                    let kp = unsafe &mut *self.keep;
                    ki = (switch kp.ix.get(&key) {
                        Some(v2) => (*v2) as i64,
                        None => -1,
                    });
                    if ki >= 0 {
                        assert(kp.viewers == 0);
                        kb = replace(&mut kp.kept[ki as usize], irl::KeptBody::empty(m, node));
                    }
                }
                if ki < 0 {
                    self.low.retarget(m);
                    let ok = if closure {
                        self.low.lower_closure_body(node)
                    } else {
                        self.low.lower_fn(node)
                    };
                    if !ok {
                        v.insert(ki as u64);
                        return ki;
                    }
                    kb = irl::KeptBody::copy(&self.low.body, &self.low.closures);
                }
                let slot = self.wcache.len() as i64;
                if self.kept.len() < self.kept.capacity() {
                    self.kept.push(kb);
                } else {
                    self.kept_box.push(Box::new(kb));
                }
                self.wcache.push(WalkCache { built: false });
                v.insert(slot as u64);
                slot
            },
        };
    }

    pub(package) const fn spill_ptr(self: &Self) *const irp::SpillFile {
        if let Some(s) = &self.spill {
            return s.get();
        }
        if self.keep != null {
            return (unsafe &*self.keep).spill_ptr();
        }
        return null;
    }

    pub(package) fn try_claim_kept(self: &Self, ki: usize) bool {
        let v = unsafe &mut *self.kept_taken.get();
        if ki >= v.len() {
            return false;
        }
        let ptr = unsafe (v.as_mut_ptr() + ki);
        return unsafe atomic::cas_u32(ptr, 0, 1, false, 1, 0);
    }

    pub(package) const fn kept_mut(self: &mut Self, ki: usize) &mut irl::KeptBody {
        if ki < self.kept.len() {
            return self.kept.index_mut(ki);
        }
        return self.kept_box.index_mut(ki - self.kept.len()).deref_mut();
    }

    const fn kept_at(self: &Self, ki: i64) *const irl::KeptBody {
        if ki as usize < self.kept.len() {
            return self.kept.at(ki as usize);
        }
        return self.kept_box.at(ki as usize - self.kept.len()).get();
    }

    fn list_type(self: &mut Self, t: TypeId, stamp: u32) {
        if t == TYPE_NONE {
            return;
        }
        if (t & TYPE_PROV) != 0 {
            switch self.wt_seen.entry(t) {
                Occupied(mut o) => {
                    if *o.get() != stamp as u64 {
                        *o.get_mut() = stamp;
                        self.wpool.push(t);
                    }
                },
                Vacant(v) => {
                    v.insert(stamp);
                    self.wpool.push(t);
                },
            }
            return;
        }
        if t as usize >= self.wt_stamp.len() {
            self.wt_stamp.resize_default((t as usize + 1).max(self.wt_stamp.len() * 2));
        }
        if self.wt_stamp[t as usize] != stamp {
            self.wt_stamp.set(t as usize, stamp);
            self.wpool.push(t);
        }
    }

    fn walk_kept(self: &mut Self, ki: i64, a: &Ast, frame: &Vector<Subst>) {
        let sp = self.spill_ptr();
        let b_ptr: *const ir::CoreBody = if (unsafe &*self.kept_at(ki)).is_generic() {
            let kb_ptr: *mut irl::KeptBody = self.kept_mut(ki as usize);
            (unsafe &mut *kb_ptr).ensure_unpacked(sp, &mut self.walk_raw);
            (unsafe &*kb_ptr).unpacked_ref()
        } else {
            (unsafe &*self.kept_at(ki)).body_or_unpack(sp, &mut self.walk_raw, &mut self.walk_scratch)
        };
        if !self.wcache.at(ki as usize).built {
            let b = unsafe &*b_ptr;
            let stamp = ki as u32 + 1;
            self.wt_dyns.truncate(0);
            self.wt_casts.truncate(0);
            self.wt_bins.truncate(0);
            let mut w = WalkCache { built: true, tys: self.wpool.len() as u32 };
            for i in 0..b.locals_len() {
                self.list_type(b.local(i as u32).ty, stamp);
            }
            for i in 0..b.rvalues_len() {
                let rv = b.rvalue_ref(i as u32);
                self.list_type(rv.target, stamp);
                if rv.kind == ir::RV_DYN || rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ANNOTATED || rv.c == ir::IN_ANNOTATED_FNS) {
                    self.wt_dyns.push(i as u32);
                } else if rv.kind == ir::RV_BINARY && binop_dispatches(a, b, rv) {
                    self.wt_bins.push(i as u32);
                }
            }
            w.consts = self.wpool.len() as u32;
            for i in 0..b.consts_len() {
                if b.constant(i as u32).kind == ir::CK_ITEM {
                    self.wpool.push(i as u32);
                }
            }
            w.meas = self.wpool.len() as u32;
            for i in 0..b.stmts_len() {
                let st = b.stmt_ref(i as u32);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue_ref(st.rvalue);
                if measured(rv) != TYPE_NONE {
                    self.wpool.push(i as u32);
                }
                if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC && (!a.type_at(rv.target).concrete || !a.type_at(
                    b.operand(rv.a).ty,
                ).concrete) {
                    self.wt_casts.push(i as u32);
                }
            }
            w.calls = self.wpool.len() as u32;
            for i in 0..b.blocks_len() {
                let t = &b.block_ref(i as u32).term;
                if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
                    let ifc = self.iface_of.contains_key(
                        &skey_mix(0, t.callee.module as u64 << 32 | t.callee.node as u64),
                    );
                    self.wpool.push(i as u32 << 2 | ifc as u32 << 1 | self.recv_binds(t) as u32);
                }
            }
            w.dyns = self.wpool.len() as u32;
            for i in 0..self.wt_dyns.len() {
                self.wpool.push(self.wt_dyns[i]);
            }
            w.casts = self.wpool.len() as u32;
            for i in 0..self.wt_casts.len() {
                self.wpool.push(self.wt_casts[i]);
            }
            w.bins = self.wpool.len() as u32;
            for i in 0..self.wt_bins.len() {
                self.wpool.push(self.wt_bins[i]);
            }
            w.stats = self.wpool.len() as u32;
            for i in 0..b.locals_len() {
                if b.local(i as u32).storage == ir::LS_STATIC_REF && b.local(i as u32).item.node != NODE_NONE {
                    self.wpool.push(i as u32);
                }
            }
            w.end = self.wpool.len() as u32;
            self.wcache.set(ki as usize, w);
        }
        self.bodies += 1;
        let b = unsafe &*b_ptr;
        let w = *self.wcache.at(ki as usize);
        let org0 = self.cur_org;
        self.cur_org = ORG_BODY | ki as u64;
        for i in w.tys..w.consts {
            let t = self.wpool[i as usize];
            self.note_type(a, t, frame, 0);
        }
        if self.fault_hit {
            let sp = self.fault_span(b, a, frame);
            self.take_type_fault(a.module, sp);
        }
        for i in w.meas..w.calls {
            let si = self.wpool[i as usize];
            self.check_measured(b, si, a, frame);
        }
        for i in w.casts..w.bins {
            let si = self.wpool[i as usize];
            self.check_cast(b, si, a, frame);
        }
        for i in w.bins..w.stats {
            let rv = b.rvalue_ref(self.wpool[i as usize]);
            self.note_binop(a, rv, b, frame);
        }
        for i in w.stats..w.end {
            self.edge_fn(b.local(self.wpool[i as usize]).item);
        }
        for i in w.consts..w.meas {
            let c = b.constant(self.wpool[i as usize]);
            if c.targ_len() != 0 {
                self.note_call(a, c.item, b, c.targ_start(), c.targ_len(), frame, c.raw);
            } else {
                self.edge_fn(c.item);
            }
        }
        for i in w.calls..w.dyns {
            let e = self.wpool[i as usize];
            let t = &b.block_ref(e >> 2).term;
            if self.note_gen_call(a, t, b, frame) {
                continue;
            }
            let iface = (e & 2) != 0 && self.note_iface_call(a, t, b, frame);
            if !iface && t.targs_len != 0 && (e & 1) == 0 {
                self.note_call(a, t.callee, b, t.targs_start, t.targs_len, frame, t.span);
            } else if !iface && (e & 1) == 0 {
                self.edge(U_CALL | t.callee.module as u64 << 32 | t.callee.node as u64);
            }
            if (e & 1) != 0 {
                self.note_method_of(a, t, b, frame);
            }
        }
        for i in w.dyns..w.casts {
            let rv = b.rvalue_ref(self.wpool[i as usize]);
            if rv.kind == ir::RV_INTRINSIC {
                self.note_annotated_roots(a, rv.b, rv.c == ir::IN_ANNOTATED_FNS, frame);
            } else {
                self.note_dyn(a, rv, b, frame);
            }
        }
        self.cur_org = org0;
    }

    fn note_gen_call(self: &mut Self, a: &Ast, t: &ir::Terminator, b: &ir::CoreBody, frame: &Vector<Subst>) bool {
        if !self.p().has_gen_syntax || t.callee.node == NODE_NONE {
            return false;
        }
        let cext = self.p().module_ast_const(t.callee.module).container_of(t.callee.node);
        if cext == NODE_NONE || !self.p().is_gen_tmpl_ext(t.callee.module, cext) {
            return false;
        }
        let mut gty = TYPE_NONE;
        if t.args_len != 0 {
            let mut r0 = b.operand(b.oper_arg(t.args_start as usize)).ty;
            for _ in 0..4 {
                let ry = *a.type_at(r0);
                if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                    r0 = ry.as_data.elem;
                } else {
                    break;
                }
            }
            if r0 != TYPE_NONE && self.concrete_subst(a, r0, frame, 0) {
                gty = self.subst_intern(a, r0, frame, 0);
            }
        }
        if gty == TYPE_NONE && t.recv != TYPE_NONE && self.concrete_subst(a, t.recv, frame, 0) {
            gty = self.subst_intern(a, t.recv, frame, 0);
        }
        if gty == TYPE_NONE && t.dests_len != 0 {
            let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
            if dty != TYPE_NONE && self.concrete_subst(a, dty, frame, 0) {
                gty = self.subst_intern(a, dty, frame, 0);
            }
        }
        if gty == TYPE_NONE {
            return false;
        }
        let sfn = self.p().gen_fn_of(t.callee.module, t.callee.node, gty);
        if sfn.node == NODE_NONE {
            return false;
        }
        let eg = self.p().module_ast_const(t.callee.module).ext(cext).extend_def.generics.len;
        let drop_n = pick(eg < t.targs_len, eg, t.targs_len);
        let rem = t.targs_len - drop_n;
        if rem != 0 {
            self.note_call(a, sfn, b, t.targs_start + drop_n, rem, frame, t.span);
        } else {
            self.edge_fn(sfn);
        }
        return true;
    }

    fn expand_closures(self: &mut Self, bi: i64, m: ModuleId, frame: &Vector<Subst>) {
        let a = self.p().module_ast_const(m);
        let mut work = Vector::<NodeId>::new();
        let bp0 = self.kept_at(bi);
        for c in 0..(unsafe &*bp0).closures.len() {
            work.push((unsafe &*bp0).closures[c]);
        }
        let mut i: usize = 0;
        while i < work.len() {
            let ci = self.body_idx(m, work[i], true);
            i += 1;
            if ci < 0 {
                continue;
            }
            self.walk_kept(ci, a, frame);
            let bp = self.kept_at(ci);
            for c2 in 0..(unsafe &*bp).closures.len() {
                work.push((unsafe &*bp).closures[c2]);
            }
        }
    }

    pub(package) fn assert_binds(self: &mut Self, id: u32, prm: &mut Vector<NodeId>, tys: &mut Vector<TypeId>) bool {
        let r = *self.recs.at(id as usize);
        if r.kind != IG_FN && r.kind != IG_METHOD || (self.flags[id as usize] & RF_SPEC) != 0 {
            return false;
        }
        let a = self.p().module_ast_const(r.def.module);
        if !a.assert_fns.contains(&r.def.node) {
            return false;
        }
        let mut frame = self.take_frame();
        let inode = self.default_iface(&r);
        if inode != NODE_NONE {
            self.bind_default(&r, inode, &mut frame);
        } else {
            let x = self.enclosing_row(r.def);
            let mut pos: u32 = 0;
            if x != IG_NONE {
                pos = self.bind_ext_keys(x, &self.keys, r.args_start, r.args_len, &mut frame);
            }
            self.bind_generics(a, a.ext(r.def.node).function.generics, &r, pos, &mut frame);
        }
        for i in 0..frame.len() {
            prm.push(frame.at(i).pdecl);
            tys.push(frame.at(i).key.ty);
        }
        self.give_frame(frame);
        return true;
    }

    fn edge_vtable(self: &mut Self, x: u32, iface: DefId) {
        let p = self.p();
        let ia = p.module_ast_const(iface.module);
        if ia.at_const(iface.node).kind != NodeKind::NODE_INTERFACE {
            return;
        }
        let isrc = p.modules.at(iface.module as usize).source.as_str();
        let ims = ia.ext(iface.node).interface_def.items;
        for j in 0..ims.len {
            let imid = ia.list(ims)[j as usize];
            let imf = ia.at_const(imid);
            if imf.kind != NodeKind::NODE_FUNCTION || ia.ext(imid).function.generics.len != 0 {
                continue;
            }
            let isp = ia.at_const(ia.ext_name(imid)).as_data.name.text;
            self.edge_conf(x, isrc.slice(isp.start as usize, isp.end as usize), imid);
        }
    }

    fn edge_named(self: &mut Self, d: DefId, name: str) {
        let p = self.p();
        let md = self.method_named(d, name);
        if md.node != NODE_NONE {
            self.edge_fn(md);
            return;
        }
        let mut r = self.ext_first(d);
        while r != IG_NONE {
            let x = r;
            r = *self.ext_next.at(x as usize);
            let row = *self.exts.at(x as usize);
            let ea = p.module_ast_const(row.emod);
            if ea.ext(row.enode).extend_def.generics.len != 0 {
                continue;
            }
            let iface = self.ext_interface(ea, row.enode);
            if iface.node == NODE_NONE {
                continue;
            }
            let ia = p.module_ast_const(iface.module);
            if ia.at_const(iface.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let isrc = p.modules.at(iface.module as usize).source.as_str();
            let ims = ia.ext(iface.node).interface_def.items;
            for j in 0..ims.len {
                let imid = ia.list(ims)[j as usize];
                let imf = ia.at_const(imid);
                if imf.kind != NodeKind::NODE_FUNCTION || ia.ext(imid).function.body == NODE_NONE {
                    continue;
                }
                let isp = ia.at_const(ia.ext_name(imid)).as_data.name.text;
                if isrc.slice(isp.start as usize, isp.end as usize) == name {
                    self.edge(U_DEF | x as u64 << 32 | imid as u64);
                    return;
                }
            }
        }
    }

    fn note_binop(self: &mut Self, a: &Ast, rv: &ir::Rvalue, b: &ir::CoreBody, frame: &Vector<Subst>) {
        let t = rv.c as tt::TokenType;
        let name = if t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual {
            "eq"
        } else if t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual {
            "cmp"
        } else {
            t.op_method()
        };
        if name.len() == 0 || rv.a as usize >= b.operands_len() {
            return;
        }
        let mut ot = b.operand(rv.a).ty;
        for _ in 0..4 {
            if ot == TYPE_NONE {
                return;
            }
            let y = *a.type_at(ot);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            ot = y.as_data.elem;
        }
        if ot == TYPE_NONE || !self.concrete_subst(a, ot, frame, 0) {
            return;
        }
        let k = self.argkey_subst(a, ot, frame);
        let y = *a.type_at(k.ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            self.edge_named(DefId { module: y.module, node: y.as_data.decl }, name);
        }
    }

    fn edge_conf(self: &mut Self, x: u32, mname: str, imid: NodeId) {
        let row = *self.exts.at(x as usize);
        let p = self.p();
        let ea = p.module_ast_const(row.emod);
        let esrc = p.modules.at(row.emod as usize).source.as_str();
        let items = ea.ext(row.enode).extend_def.items;
        for j in 0..items.len {
            let hid = ea.list(items)[j as usize];
            let hn = ea.at_const(hid);
            if hn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let hs = ea.at_const(ea.ext_name(hid)).as_data.name.text;
            if esrc.slice(hs.start as usize, hs.end as usize) == mname {
                self.edge_fn(DefId { module: row.emod, node: hid });
                return;
            }
        }
        self.edge(U_DEF | x as u64 << 32 | imid as u64);
    }

    fn ty_targets(self: &Self, d: DefId, out: &mut Vector<u64>) {
        let p = self.p();
        let fr = self.method_named(d, "free");
        if fr.node != NODE_NONE {
            out.push(U_FN | fr.module as u64 << 32 | fr.node as u64);
        }
        let da = p.module_ast_const(d.module);
        let dn = da.at_const(d.node);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return;
        }
        let ms = da.ext(d.node).aggregate.members;
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mk = da.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD || da.ext_agg(d.node).is_tuple {
                let tn = da.member_type_node(mid, da.ext_agg(d.node).is_tuple);
                let mut t = da.type_of(mid);
                if t == TYPE_NONE && tn != NODE_NONE {
                    t = da.type_of(tn);
                }
                member_ty(da, t, out);
            } else if mk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    let pn = da.list(pl)[j as usize];
                    let mut t = da.type_of(pn);
                    if t == TYPE_NONE && da.at_const(pn).kind == NodeKind::NODE_PARAMETER {
                        t = da.type_of(da.at_const(pn).as_data.parameter.ty);
                    }
                    member_ty(da, t, out);
                }
            }
        }
    }

    /// Computes SCC-collapsed content hashes per reachability unit (`unit_key` order) so units
    /// reaching identical content through identical edges hash alike across builds.
    /// Runs iterative Tarjan SCC over explicit `esrc`/`edst` plus implicit type/call edges, then
    /// hashes sorted member content hashes and deduplicated outgoing component hashes.
    pub(package) fn reach_hashes(self: &Self, content: &Vector<u64>) Vector<u64> {
        // Expand implicit type-to-target and call-to-function edges alongside recorded unit edges.
        let n = self.unit_key.len();
        let mut xsrc = Vector::<u32>::new();
        let mut xdst = Vector::<u32>::new();
        let mut tmp = Vector::<u64>::new();
        for u in 0..n {
            let k = self.unit_key[u];
            tmp.truncate(0);
            if (k & U_KIND) == U_TY {
                self.ty_targets(DefId { module: (k >> 32 & 0xFFFF) as ModuleId, node: k as NodeId }, &mut tmp);
            } else if (k & U_KIND) == U_CALL {
                tmp.push(U_FN | k & ~U_KIND);
            }
            for j in 0..tmp.len() {
                if let Some(v) = self.unit_ix.get(&tmp[j]) {
                    xsrc.push(u as u32);
                    xdst.push(*v);
                }
            }
        }
        // Build CSR adjacency over the union of explicit and implicit edges.
        let mut off = Vector::<u32>::new();
        off.resize_default(n + 1);
        for i in 0..self.esrc.len() {
            let s = self.esrc[i] as usize + 1;
            off.set(s, off[s] + 1);
        }
        for i in 0..xsrc.len() {
            let s = xsrc[i] as usize + 1;
            off.set(s, off[s] + 1);
        }
        for i in 0..n {
            off.set(i + 1, off[i + 1] + off[i]);
        }
        let mut adj = Vector::<u32>::new();
        adj.resize_default(self.edst.len() + xdst.len());
        let mut fill = off.clone();
        for i in 0..self.esrc.len() {
            let s = self.esrc[i] as usize;
            adj.set(fill[s] as usize, self.edst[i]);
            fill.set(s, fill[s] + 1);
        }
        for i in 0..xsrc.len() {
            let s = xsrc[i] as usize;
            adj.set(fill[s] as usize, xdst[i]);
            fill.set(s, fill[s] + 1);
        }
        // Iterative Tarjan SCC; components finish in reverse topological order so `chash[comp[x]]` is ready.
        let none = 0xFFFFFFFFu32;
        let mut index = Vector::<u32>::new();
        index.assign_fill(n, none);
        let mut low = Vector::<u32>::new();
        low.resize_default(n);
        let mut comp = Vector::<u32>::new();
        comp.assign_fill(n, none);
        let mut on = Vector::<bool>::new();
        on.resize_default(n);
        let mut stack = Vector::<u32>::new();
        let mut call = Vector::<u64>::new();
        let mut next: u32 = 0;
        let mut nc: u32 = 0;
        let mut chash = Vector::<u64>::new();
        let mut members = Vector::<u64>::new();
        let mut kids = Vector::<u64>::new();
        for r in 0..n {
            if index[r] != none {
                continue;
            }
            call.push(r as u64 << 32 | off[r] as u64);
            index.set(r, next);
            low.set(r, next);
            next += 1;
            stack.push(r as u32);
            on.set(r, true);
            for _ in 0..2 * (n + adj.len()) + 1 {
                let top = switch call.last() {
                    Some(t) => *t,
                    None => {
                        break;
                    },
                };
                let v = (top >> 32) as usize;
                let e = (top & 0xFFFFFFFF) as u32;
                if e < off[v + 1] {
                    let ci = call.len() - 1;
                    call.set(ci, top + 1);
                    let w = adj[e as usize] as usize;
                    if index[w] == none {
                        index.set(w, next);
                        low.set(w, next);
                        next += 1;
                        stack.push(w as u32);
                        on.set(w, true);
                        call.push(w as u64 << 32 | off[w] as u64);
                    } else if on[w] {
                        low.set(v, low[v].min(index[w]));
                    }
                    continue;
                }
                let _ = call.pop();
                if let Some(pt) = call.last() {
                    let pv = (*pt >> 32) as usize;
                    low.set(pv, low[pv].min(low[v]));
                }
                if low[v] != index[v] {
                    continue;
                }
                // Collapse completed SCC into an order-independent hash over sorted member and child hashes.
                members.truncate(0);
                let c = nc;
                nc += 1;
                for _ in 0..n {
                    let w = stack.pop().unwrap() as usize;
                    on.set(w, false);
                    comp.set(w, c);
                    members.push(w as u64);
                    if w == v {
                        break;
                    }
                }
                kids.truncate(0);
                for q in 0..members.len() {
                    let w = members[q] as usize;
                    for e2 in off[w]..off[w + 1] {
                        let x = adj[e2 as usize] as usize;
                        if comp[x] != c {
                            kids.push(chash[comp[x] as usize]);
                        }
                    }
                }
                for q in 0..members.len() {
                    members.set(q, content[members[q] as usize]);
                }
                members.sort();
                kids.sort();
                kids.dedup();
                let mut h: u64 = 0x9E3779B97F4A7C15u64 ^ members.len() as u64;
                for q in 0..members.len() {
                    h = (h ^ members[q]).wrapping_mul(0xFF51AFD7ED558CCDu64).rotate_left(29);
                }
                h = h ^ 0xC4CEB9FE1A85EC53u64;
                for q in 0..kids.len() {
                    h = (h ^ kids[q]).wrapping_mul(0x94D049BB133111EBu64).rotate_left(31);
                }
                chash.push(h);
            }
            assert(call.len() == 0, "every unit a walk enters finishes");
        }
        let mut out = Vector::<u64>::with_capacity(n);
        for u in 0..n {
            out.push(chash[comp[u] as usize]);
        }
        return out;
    }

    pub(package) const fn units(self: &Self) &Vector<u64> {
        return &self.unit_key;
    }

    /// Closes recorded unit references from `roots` into `reached`.
    /// Direct calls to inline candidates in `inls` reach the callee's dependencies rather than the callee
    /// itself because the call splices the body (kept calls render late via `Mangler::fn_ref`).
    pub(package) fn reach(self: &mut Self, roots: &Vector<DefId>, inls: *const inl::InlineStore) {
        let _ = self.unit(U_ROOT);
        let n = self.unit_key.len();
        let mut off = Vector::<u32>::new();
        off.resize_default(n + 1);
        for i in 0..self.esrc.len() {
            off.set(self.esrc[i] as usize + 1, off[self.esrc[i] as usize + 1] + 1);
        }
        for i in 0..n {
            off.set(i + 1, off[i + 1] + off[i]);
        }
        let mut adj = Vector::<u32>::new();
        adj.resize_default(self.edst.len());
        let mut fill = off.clone();
        for i in 0..self.esrc.len() {
            let s = self.esrc[i] as usize;
            adj.set(fill[s] as usize, self.edst[i]);
            fill.set(s, fill[s] + 1);
        }
        let mut seen = Set::<u64>::new();
        let mut stack = Vector::<u64>::new();
        stack.push(U_ROOT);
        seen.insert(U_ROOT);
        for i in 0..roots.len() {
            let k = U_FN | roots.at(i).module as u64 << 32 | roots.at(i).node as u64;
            if !seen.contains(&k) {
                seen.insert(k);
                stack.push(k);
            }
        }
        let mut lazy = Vector::<u64>::new();
        while let Some(k0) = stack.pop() {
            let mut k = k0;
            lazy.truncate(0);
            if (k & U_KIND) == U_CALL {
                k = U_FN | k & ~U_KIND;
                let d = DefId { module: (k >> 32 & 0xFFFF) as ModuleId, node: k as NodeId };
                if inls == null || !unsafe (*inls).reach_skips(d) {
                    lazy.push(k);
                    k = U_CALL;
                }
            } else if (k & U_KIND) == U_FN {
                self.reached.insert(k & ~U_KIND);
            } else if (k & U_KIND) == U_TY {
                self.ty_targets(DefId { module: (k >> 32 & 0xFFFF) as ModuleId, node: k as NodeId }, &mut lazy);
            }
            switch self.unit_ix.get(&k) {
                Some(u) => {
                    for e in off[(*u) as usize]..off[(*u) as usize + 1] {
                        lazy.push(self.unit_key[adj[e as usize] as usize]);
                    }
                },
                None => {},
            }
            for i in 0..lazy.len() {
                if !seen.contains(&lazy[i]) {
                    seen.insert(lazy[i]);
                    stack.push(lazy[i]);
                }
            }
        }
    }

    pub(package) fn method_named(self: &Self, d: DefId, name: str) DefId {
        let p = self.p();
        let mut r = self.ext_first(d);
        while r != IG_NONE {
            let row = *self.exts.at(r as usize);
            r = *self.ext_next.at(r as usize);
            let ea = p.module_ast_const(row.emod);
            if ea.ext(row.enode).extend_def.generics.len != 0 {
                continue;
            }
            let esrc = p.modules.at(row.emod as usize).source.as_str();
            let items = ea.ext(row.enode).extend_def.items;
            for j in 0..items.len {
                let hid = ea.list(items)[j as usize];
                let hn = ea.at_const(hid);
                if hn.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let hs = ea.at_const(ea.ext_name(hid)).as_data.name.text;
                if esrc.slice(hs.start as usize, hs.end as usize) == name {
                    return DefId { module: row.emod, node: hid };
                }
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    /// Builds extend/interface/comptime-step indices, seeds all concrete package roots, and runs
    /// the instantiation fixpoint (`run`) to closure in deterministic module/item order.
    /// Precondition: package typechecking has frozen all module ASTs and `TypePool` entries.
    pub(package) fn collect(self: &mut Self) {
        let p = self.p();
        let empty = Vector::<Subst>::new();
        if self.keep != null {
            let nk = (unsafe &*self.keep).kept.len();
            self.kept.reserve(nk);
            self.wcache.reserve(nk);
        }
        // Index interface methods and non-template `extend` blocks with their precomputed `ExtShape`s.
        for m in 0..p.modules.len() {
            if !p.modules.at(m).has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let nid = a.list(items)[i as usize];
                if a.at_const(nid).kind == NodeKind::NODE_INTERFACE {
                    let ms = a.ext(nid).interface_def.items;
                    for j in 0..ms.len {
                        let mid = a.list(ms)[j as usize];
                        let key = skey_mix(0, m as u64 << 32 | mid as u64);
                        self.iface_of.entry(key).or_insert(nid);
                    }
                    continue;
                }
                if a.at_const(nid).kind != NodeKind::NODE_EXTEND || p.is_gen_tmpl_ext(m as ModuleId, nid) {
                    continue;
                }
                let d = self.ext_target(a, nid);
                if d.node != NODE_NONE {
                    let x = self.exts.len() as u64;
                    self.exts.push(ExtRow { dmod: d.module, ddecl: d.node, emod: m as ModuleId, enode: nid });
                    self.push_shape(a, nid);
                    let ms = a.ext(nid).extend_def.items;
                    for j in 0..ms.len {
                        let mid = a.list(ms)[j as usize];
                        self.ext_of.insert(skey_mix(0, m as u64 << 32 | mid as u64), x);
                    }
                }
            }
        }
        // Build reverse-inserted intrusive chains for per-owner comptime steps and per-target extends
        // so forward traversal preserves source declaration order.
        let mut nsteps: usize = 0;
        for m in 0..p.modules.len() {
            self.step_base.push(nsteps as u32);
            if p.modules.at(m).has_ast {
                nsteps += p.module_ast_const(m as ModuleId).csteps.len();
            }
        }
        self.step_next.resize_default(nsteps);
        for m in 0..p.modules.len() {
            if !p.modules.at(m).has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            let base = self.step_base[m];
            let mut i = a.csteps.len();
            while i > 0 {
                i -= 1;
                let st = a.csteps.at(i);
                if st.root {
                    continue;
                }
                let key = skey_mix(0, m as u64 << 32 | st.owner as u64);
                switch self.step_head.entry(key) {
                    Occupied(mut o) => {
                        self.step_next.set(base as usize + i, *o.get());
                        *o.get_mut() = base + i as u32;
                    },
                    Vacant(v) => {
                        self.step_next.set(base as usize + i, IG_NONE);
                        v.insert(base + i as u32);
                    },
                }
            }
        }
        self.ext_next.resize_default(self.exts.len());
        let mut x = self.exts.len();
        while x > 0 {
            x -= 1;
            let row = *self.exts.at(x);
            let key = skey_mix(0, row.dmod as u64 << 32 | row.ddecl as u64);
            switch self.ext_head.entry(key) {
                Occupied(mut o) => {
                    self.ext_next.set(x, *o.get());
                    *o.get_mut() = x as u32;
                },
                Vacant(v) => {
                    self.ext_next.set(x, IG_NONE);
                    v.insert(x as u32);
                },
            }
        }
        // Walk non-generic functions, methods, aggregates, consts, and exported type aliases to seed roots.
        for m in 0..p.modules.len() {
            if !p.modules.at(m).has_ast || self.module_elided(m) {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let nid = a.list(items)[i as usize];
                let n = a.at_const(nid);
                if n.kind == NodeKind::NODE_FUNCTION {
                    if a.ext(nid).function.generics.len == 0 && !a.ext(nid).function.is_extern() && !a.ext(nid).function.is_ghost() && a.ext(
                        nid,
                    ).function.body != NODE_NONE && self.seeds(m, nid) {
                        let u0 = self.enter(U_FN | m as u64 << 32 | nid as u64);
                        self.seed_body(m as ModuleId, nid, a, &empty);
                        self.cur_unit = u0;
                    }
                } else if n.kind == NodeKind::NODE_EXTEND {
                    if a.ext(nid).extend_def.generics.len != 0 || p.is_gen_tmpl_ext(m as ModuleId, nid) {
                        continue;
                    }
                    let inner = a.ext(nid).extend_def.items;
                    for j in 0..inner.len {
                        let iid = a.list(inner)[j as usize];
                        let it = a.at_const(iid);
                        if it.kind == NodeKind::NODE_FUNCTION && a.ext(iid).function.body != NODE_NONE && a.ext(iid).function.generics.len == 0 && !a.ext(
                            iid,
                        ).function.is_ghost() && self.seeds(m, iid) {
                            let u0 = self.enter(U_FN | m as u64 << 32 | iid as u64);
                            self.seed_body(m as ModuleId, iid, a, &empty);
                            self.cur_unit = u0;
                        }
                    }
                } else if (n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM) && a.ext(nid).aggregate.generics.len == 0 && !unsafe a.ext(
                    nid,
                ).aggregate.is_generative {
                    self.check_members(a, nid);
                } else if n.kind == NodeKind::NODE_CONST {
                    if !n.as_const_def().is_extern && n.as_data.const_def.value != NODE_NONE {
                        self.clow.retarget(m as ModuleId);
                        if self.clow.relower_const(nid) {
                            let cb = (&self.clow.body) as *const ir::CoreBody;
                            let u0 = self.enter(U_FN | m as u64 << 32 | nid as u64);
                            self.walk_body(unsafe &*cb, a, &empty);
                            self.cur_unit = u0;
                        }
                    }
                } else if n.kind == NodeKind::NODE_TYPE_ALIAS {
                    if vis_exported(n.as_data.type_alias.vis) && n.as_data.type_alias.ty != NODE_NONE {
                        self.note_type(a, a.type_of(n.as_data.type_alias.ty), &empty, 0);
                        self.note_type(a, a.type_of(nid), &empty, 0);
                        if self.fault_hit {
                            self.take_fault(m as ModuleId, n.span);
                        }
                    }
                }
            }
        }
        // Close worklist to fixpoint and size `kept_taken` for parallel emission handoff.
        self.run();
        if self.keep != null && self.spill.is_none() {
            self.spill = replace(&mut (unsafe &mut *self.keep).spill, Option::<Box<irp::SpillFile>>::None);
        }
        let nk_tot = self.wcache.len();
        let kt = self.kept_taken.get_mut();
        kt.clear();
        kt.reserve(nk_tot);
        for _ in 0..nk_tot {
            kt.push(0);
        }
    }

    /// Populate `kept` / `kept_ix` / `kept_taken` directly from `keep` without a full workspace
    /// `collect()`, so surgical incremental emission reuses proved facts and contract-bridge data.
    pub(package) fn load_keep(self: &mut Self, keep: &mut irl::Keep) {
        let nk = keep.kept.len();
        self.kept.reserve(nk);
        self.wcache.reserve(nk);
        self.kept_ix.reserve(nk);
        for i in 0..nk {
            let d = keep.kept.at(i).owner;
            if d.node == NODE_NONE {
                continue;
            }
            let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
            if self.kept_ix.contains_key(&key) {
                continue;
            }
            let moved = replace(keep.kept.index_mut(i), irl::KeptBody::empty(d.module, d.node));
            let slot = self.kept.len() as u64;
            self.kept.push(moved);
            self.wcache.push(WalkCache { built: false });
            self.kept_ix.insert(key, slot);
        }
        if self.spill.is_none() {
            self.spill = replace(&mut keep.spill, Option::<Box<irp::SpillFile>>::None);
        }
        keep.clear();
        let kt = self.kept_taken.get_mut();
        kt.clear();
        kt.reserve(self.kept.len());
        for _ in 0..self.kept.len() {
            kt.push(0);
        }
    }

    const fn seeds(self: &Self, m: usize, node: NodeId) bool {
        if self.keep == null || !self.p().bc_lazy(m) {
            return true;
        }
        return (unsafe &*self.keep).ix.contains_key(&skey_mix(0, m as u64 << 32 | node as u64));
    }

    const fn module_elided(self: &Self, m: usize) bool {
        if self.live == null {
            return false;
        }
        let p = self.p();
        return p.modules.at(m).prelude && !unsafe self.live[m];
    }

    fn seed_body(self: &mut Self, m: ModuleId, fnode: NodeId, a: &Ast, frame: &Vector<Subst>) {
        let bi = self.body_idx(m, fnode, false);
        if bi >= 0 {
            self.walk_kept(bi, a, frame);
            self.expand_closures(bi, m, frame);
        }
    }
}

fn binop_dispatches(a: &Ast, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
    if rv.a as usize >= b.operands_len() {
        return false;
    }
    let mut t = b.operand(rv.a).ty;
    for _ in 0..4 {
        if t == TYPE_NONE {
            return false;
        }
        let y = *a.type_at(t);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            break;
        }
        t = y.as_data.elem;
    }
    let k = a.type_at(t).kind;
    return k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM || k == TypeKind::TYPE_INSTANCE || k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC;
}

fn member_ty(a: &Ast, t: TypeId, out: &mut Vector<u64>) {
    let mut u = t;
    for _ in 0..8 {
        if u == TYPE_NONE {
            return;
        }
        let y = *a.type_at(u);
        if y.kind == TypeKind::TYPE_ARRAY {
            u = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            out.push(U_TY | y.module as u64 << 32 | y.as_data.decl as u64);
        }
        return;
    }
}

fn ty_names(a: &Ast, t: TypeId, d: DefId, depth: i32) bool {
    if t == TYPE_NONE || depth > 8 {
        return false;
    }
    let y = *a.type_at(t);
    return switch y.kind {
        TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => ty_names(a, y.as_data.elem, d, depth + 1),
        TYPE_ARRAY => ty_names(a, y.as_data.arr.elem, d, depth + 1),
        TYPE_INSTANCE => {
            let it = *a.instance(y.as_data.inst);
            let mut hit = it.module == d.module && it.decl == d.node;
            for i in 0..it.n {
                hit = hit || ty_names(a, it.args[i as usize], d, depth + 1);
            }
            hit
        },
        _ => false,
    };
}

const fn lin_identity(l: &ConstLin) i64 {
    let mut nact: u32 = 0;
    let mut hit: i64 = -1;
    for i in 0..l.n {
        if !l.c[i as usize].is_zero() {
            nact += 1;
            hit = i;
        }
    }
    if l.k.is_zero() && l.div_of() == i128::one() && nact == 1 && l.c[hit as usize] == i128::one() && l.ty == l.to {
        return hit;
    }
    return -1;
}

fn folds_const(a: &Ast, t: TypeId, depth: i32) bool {
    if t == TYPE_NONE || depth > 8 {
        return false;
    }
    let y = *a.type_at(t);
    return switch y.kind {
        TYPE_CONST_EXPR => lin_identity(a.const_lin_at(y.as_data.inst)) < 0,
        TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => folds_const(a, y.as_data.elem, depth + 1),
        TYPE_ARRAY | TYPE_SIMD | TYPE_MASK => folds_const(a, y.as_data.arr.elem, depth + 1) || y.arr_sym() && folds_const(
            a,
            y.as_data.arr.len,
            depth + 1,
        ),
        TYPE_INSTANCE | TYPE_DYN | TYPE_FUNCTION | TYPE_ASSOC => {
            let r = y.rec();
            let mut hit = false;
            if r != NO_REC {
                let it = a.instance(r);
                for i in 0..it.n {
                    hit = hit || folds_const(a, it.args[i], depth + 1);
                }
            }
            hit
        },
        _ => false,
    };
}

const fn measured(rv: &ir::Rvalue) TypeId {
    if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF) {
        return rv.b;
    }
    return TYPE_NONE;
}

fn cast_ok(p: &loader::Package, a: &Ast, s: TypeId, d: TypeId, to_fn: bool) bool {
    if s == d {
        return true;
    }
    let sy = *a.type_at(s);
    let dy = *a.type_at(d);
    if sy.is_vec() || dy.is_vec() {
        return true;
    }
    if dy.kind == TypeKind::TYPE_REFERENCE && sy.kind != TypeKind::TYPE_REFERENCE {
        return false;
    }
    let usz = Ast::builtin(BuiltinType::BT_USIZE);
    if sy.kind == TypeKind::TYPE_FUNCTION || dy.kind == TypeKind::TYPE_FUNCTION {
        return p.fn_value_type(a, s) && d == usz || to_fn && p.fn_value_type(a, d) && s == usz;
    }
    for y in [sy, dy] {
        let num = y.kind == TypeKind::TYPE_BUILTIN && y.builtin() != BuiltinType::BT_VOID;
        let ptr = y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE;
        let plain = y.kind == TypeKind::TYPE_ENUM && !p.module_ast_const(y.module).enum_has_payload(y.as_data.decl);
        if !num && !ptr && !plain {
            return false;
        }
    }
    return !(sy.kind == TypeKind::TYPE_BUILTIN && tc::bt_is_complex(sy.builtin()) && !(dy.kind == TypeKind::TYPE_BUILTIN && tc::bt_is_complex(
        dy.builtin(),
    )));
}

fn fn_ptr_bound(p: &loader::Package, a: &Ast, bs: NodeList, h: loader::LookupHit, depth: u32) bool {
    if depth > 8 {
        return false;
    }
    for i in 0..bs.len {
        let r = a.resolution_def(a.list(bs)[i as usize]);
        if r.module == h.mid && r.node == h.node {
            return true;
        }
        if r.node == NODE_NONE {
            continue;
        }
        let ia = p.module_ast_const(r.module);
        let n = ia.at_const(r.node);
        if n.kind == NodeKind::NODE_INTERFACE && fn_ptr_bound(p, ia, ia.ext(r.node).interface_def.bounds, h, depth + 1) {
            return true;
        }
    }
    return false;
}
