// The instance and reachability graph: discovers every concrete generic instantiation by walking
// lowered Core IR bodies from concrete roots, expanding generic bodies under substitution frames.
// Keys are package-stable: a declaration DefId plus the final package id of every concrete
// argument (the substituted type, interned into the package table), so records from different
// modules compare by integer. Every walk also records what its unit references (`edge`), and `reach`
// closes those references from the program's roots: the concrete functions a program uses.
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::lower as irl;
import ir::layout as lay;
import lexer::token as tok;
import lexer::token_type as tt;
import typechecker::typechecker as tc;
import ir::inline as inl;
import std::simd;
import atomic;

/// Record kinds.
pub(package) const IG_AGG: u8 = 0; // generic struct/enum instantiation
/// Instance record kinds (InstRec.kind).
pub(package) const IG_FN: u8 = 1; // generic function instantiation
pub(package) const IG_METHOD: u8 = 2; // method demanded on a generic-aggregate instance

/// The absent record index.
pub(package) const IG_NONE: u32 = 0xFFFFFFFF;

// Deepest argument nesting (element types and instance arguments) a record is expanded with. A
// generic that reaches itself with a growing type argument discovers ever deeper records; past the
// bound a record stays unexpanded, and the emitter reports the instantiation that needs it.
const ARG_NEST_MAX: u32 = 256;

/// One instance argument: the final id of its (substituted) type plus, for const-generic values,
/// the folded integer, its two's complement bits and integer type (what lets compound const-exprs
/// like `{BITS*2}` evaluate under a frame).
pub(package) struct ArgKey {
    pub(package) val: i64,
    pub(package) ty: TypeId,
    pub(package) has_val: bool,
    pub(package) bt: BuiltinType,
}

/// One discovered instance: the declaration plus its argument keys (flat pool range). Packed to
/// 32 bytes (two records per cache line): expansion and pairing iterate `recs` by value.
pub(package) struct InstRec {
    pub(package) hash: u64,
    pub(package) def: DefId,
    pub(package) args_start: u32,
    pub(package) args_len: u32,
    /// Pool anchor: the module + TypeId where this instance was first seen as a real pool type
    /// (TYPE_NONE = derived through substitution/cross product only).
    pub(package) aty: TypeId,
    pub(package) amod: ModuleId,
    pub(package) kind: u8,
    pub(package) expanded: bool,
}

// One extend targeting a declaration (built once; aggregate expansion walks its methods).
struct ExtRow {
    pub(package) dmod: ModuleId,
    pub(package) ddecl: NodeId,
    pub(package) emod: ModuleId,
    pub(package) enode: NodeId,
}

// What an extend's target syntax says about the instances it applies to, read once per `exts` row:
// `ext_applies` and `bind_ext_keys` ask per record and per call site. Packed to 24 bytes.
struct ExtShape {
    pub(package) np: u32, // `ext_arity`: the leading target arguments the extend constrains
    pub(package) pn: u32, // the target's argument count
    pub(package) xs: u32, // its first `XSlot` in `xslots` (`np` of them)
    pub(package) ss: u32, // its first `ESig` in `esigs`
    pub(package) sn: u32, // its `ESig` count
    pub(package) ident: bool, // `ext_is_identity`: applies to every instance, binding its parameters in order
    pub(package) inst: bool, // the target is an instance type
    pub(package) wide: bool, // more generic parameters than an application check tracks
    pub(package) keyed: bool, // `ext_keyed`: a use names every parameter, in order; no target instance binds them
}

// A non-generic method of an extend with a recorded signature (`Package::item_sig`): the types a
// target instance's signature propagation notes, `n` of them from `start` in the signature pool.
struct ESig {
    pub(package) iid: NodeId,
    pub(package) start: u32,
    pub(package) n: u32,
}

// One constrained target argument of an extend: its classification, the argument type as written,
// and for a parameter or a form, the parameter's declaration and value type.
struct XSlot {
    pub(package) x: XArg,
    pub(package) ty: TypeId,
    pub(package) gid: NodeId,
    pub(package) bt: BuiltinType,
}

// One substitution frame entry: generic-param decl -> the argument's key (value included for
// const params, so dependent const-exprs can fold).
struct Subst {
    pub(package) pmod: ModuleId,
    pub(package) pdecl: NodeId,
    pub(package) key: ArgKey,
}

// Per kept body: the walk-relevant items, extracted once. A body's locals and rvalues repeat the
// same interned TypeIds heavily, and generic bodies re-walk once per instantiation frame: the
// framed walks iterate this ~10x smaller list instead of the whole body. The lists lie one after
// the other in `InstGraph.wpool`: each field is the start of its list, which ends where the next
// field's list starts.
struct WalkCache {
    pub(package) built: bool,
    pub(package) tys: u32, // unique local/rvalue types, first-occurrence order
    pub(package) consts: u32, // CK_ITEM constant ids
    pub(package) meas: u32, // statement ids assigning a `sizeof`/`alignof`
    pub(package) calls: u32, // per resolved TM_CALL: block id << 2, | 2 for an interface member, | 1 when `recv_binds`
    pub(package) dyns: u32, // rvalue ids of `dyn` erasures (`RV_DYN`)
    pub(package) casts: u32, // statement ids of `as` casts whose type names a generic parameter
    pub(package) bins: u32, // rvalue ids of binary operators an aggregate operand may dispatch (`note_binop`)
    pub(package) stats: u32, // local ids naming a constant or static (`LS_STATIC_REF`)
    pub(package) end: u32,
}

/// An array length an instance folds outside 0..=4294967295: a compile error the driver reports,
/// never an emitted type.
pub(package) struct LenFault {
    pub(package) module: ModuleId, // the module `span` indexes
    pub(package) span: tok::Span, // the binding, field or expression whose type holds the length
    pub(package) msg: String,
    /// The instantiated declaration (node NODE_NONE = a concrete type, no instance) and the site
    /// that demanded it (`site.end == 0`: not known).
    pub(package) inst: DefId,
    pub(package) site_module: ModuleId,
    pub(package) site: tok::Span,
}

/// The package's closed set of generic instantiations, reached by walking every live body's
/// demands to a fixpoint; records are deduplicated by (kind, def, argument keys).
/// Hot interning, edge-recording, and walk fields are packed contiguously at the start; the two
/// large embedded `Lowerer` scratch states and cold fault/output buffers sit at the end.
pub(package) struct InstGraph {
    pub(package) pkg: *const loader::Package,
    pub(package) recs: Vector<InstRec>,
    pub(package) keys: Vector<ArgKey>, // flat argument-key pool
    index: Vector<u32>, // open addressing over recs (linear SIMD tag probe, exact compare)
    index_ctrl: Vector<u8>, // 1-byte hash tags (0 = empty, tag | 0x80 = occupied) + 16 mirrored tail bytes
    // The argument keys of the record being interned: every add() reads this buffer, so the hot
    // walk never allocates a per-record key vector.
    argbuf: Vector<ArgKey>,
    // Per record: RF_* bits. A speculative record comes from signature propagation or the demand
    // cross product (or from expanding such a record) and may never be emitted, so its length
    // faults are not errors. A demand from a root or a demanded record promotes it, and a promoted
    // record that was already walked walks again, demanded.
    flags: Vector<u8>,
    // Per record: what created it, to locate its demand site: ORG_BODY | a kept body index, ORG_MEMBER
    // | (module << 32 | member type node), or 0.
    origin: Vector<u64>,
    cur_org: u64, // the origin of records added now
    cur_rec: u32, // the record being expanded (IG_NONE = a root)
    cur_unit: u32,
    in_spec: bool, // records added now are speculative
    pub(package) overflow: bool, // budget exhausted; the report marks itself partial
    fault_hit: bool,
    step_fault: bool,
    budget: u32,
    cursor: usize, // worklist: recs[cursor..] await expansion
    // Reachability: unit keys by dense id (`UNIT_DEAD`, then `UNIT_ROOT`), the index of the keys, the
    // references between units (`esrc[i]` references `edst[i]`), the unit the walk runs in, and a
    // filter of the references just recorded (most repeat within a walk).
    unit_key: Vector<u64>,
    unit_ix: Map<u64, u32>,
    erecent: Vector<u64>,
    esrc: Vector<u32>,
    edst: Vector<u32>,
    // Final ids already fully walked by note_type under an EMPTY frame by a demanded walk: bodies
    // name the same interned types over and over, and a completed depth-0 walk covers every revisit.
    // A speculative walk sets no entry: a later demanded walk must still promote what it reaches.
    noted: Vector<bool>,
    exts: Vector<ExtRow>, // every extend in the package with a resolved target declaration
    // Indexes over `exts`: expansion asks per call site and per aggregate record, so owner and
    // target lookups must not rescan the extend list.
    ext_of: Map<u64, u64>, // (module << 32 | fnode) -> the `exts` row of its owning extend
    ext_head: Map<u64, u32>, // (target module << 32 | decl) -> its first `exts` row
    blanks: Vector<u32>, // the `exts` rows of generic extends (`ext_blanket`): no target declaration chains them
    ext_next: Vector<u32>, // per `exts` row: the next row with the same target (IG_NONE = last)
    shapes: Vector<ExtShape>, // per `exts` row
    xslots: Vector<XSlot>,
    esigs: Vector<ESig>,
    iface_of: Map<u64, u64>, // (module << 32 | member fnode) -> its interface node
    // The const-generic steps per declaring item, so a record's check reads its own steps alone:
    // (module << 32 | owner) -> the first step's global index, `step_next` chaining the rest in
    // `Ast::csteps` order. A step's global index is its module's `step_base` plus its index there.
    step_head: Map<u64, u32>,
    step_next: Vector<u32>,
    step_base: Vector<u32>,
    // Demand cross product cursors: per demanded method declaration, how many records of its
    // target's instance group it has paired.
    // Groups only grow in record order, so a round pairs each declaration with the new records
    // alone and the insertion order equals a full re-pairing's (the earlier pairs exist).
    pair_cur: Map<u64, u64>,
    // The (interface default, conforming extend, instance) walks done (`walk_defaults`).
    dwalked: Set<u64>,
    nest: Map<u64, u64>, // nest_depth's memo, keyed like the type tables (module << 32 | type)
    /// One lowering per declaration, shared by every frame that walks it (lowering ignores the
    /// frame; only walking applies it). The emitter takes these bodies instead of re-lowering.
    /// `kept_ix` maps (module << 32 | node) to a slot (`kept_mut`); 0xFFFFFFFFFFFFFFFF = lowering failed.
    pub(package) kept_ix: Map<u64, u64>,
    // Per-slot atomic claim flags (0 = unclaimed, 1 = taken), initialized after `collect()` so
    // parallel lower workers claim disjoint `kept` slots locklessly while `kept_ix` stays read-only.
    kept_taken: UnsafeCell<Vector<u32>>,
    // The bodies of the slots: `kept` holds the first ones and never grows past its reserve, then
    // `kept_box` the rest, so no body moves: a walk reads its body while the nested seeds it starts
    // add bodies.
    kept: Vector<irl::KeptBody>,
    kept_box: Vector<Box<irl::KeptBody>>,
    wcache: Vector<WalkCache>, // per slot
    wpool: Vector<u32>, // the lists of every `wcache` entry
    // The cache being built stamps every type it lists with its slot + 1: final ids in `wt_stamp`
    // (by id), provisional ones in `wt_seen`.
    wt_stamp: Vector<u32>,
    wt_seen: Map<u64, u64>,
    wt_dyns: Vector<u32>, // scratch: the cache's `dyns` list, found by the pass over the rvalues
    wt_casts: Vector<u32>, // scratch: its `casts` list, found by the pass over the statements
    wt_bins: Vector<u32>, // scratch: its `bins` list, found by the pass over the rvalues
    /// Borrowck's finished lowerings (null = none): `body_idx` moves an entry into `kept` on first
    /// demand instead of lowering the body a second time.
    keep: *mut irl::Keep,
    /// Per-module emission liveness (null = every module emits). A prelude module marked dead emits no
    /// TU, so nothing seeds from its bodies: the instances they alone reach would land in the shared
    /// type header with no code naming them.
    live: *const bool,
    redo: Vector<u32>, // promoted records to walk again
    // Cleared frames for reuse (`take_frame`): every record expansion builds a frame, and a fresh
    // one per record would be an allocation per record.
    spool: Vector<Vector<Subst>>,
    pub(package) bodies: u64, // walked body count (roots + expansions)
    pub(package) rounds: u64, // worklist drains until the demand cross product added nothing
    // Cold diagnostics, static-demand, reachability output, and large scratch Lowerers.
    pub(package) faults: Vector<LenFault>,
    // The message of a length fault a type walk found and its caller has not located yet.
    fault_msg: String,
    // `check_ty`'s finding: the aggregate member holding the length (decl node NODE_NONE = the
    // checked type itself holds it).
    chk_decl: DefId,
    chk_span: tok::Span,
    // The demanded method declarations no record names, which no round changes (`cross_demand`):
    // the methods `method_used` marks and every bodied method of a conforming extend or named
    // `free`, in that order, deduplicated, each a method of a generic extend without generics of
    // its own.
    dm_static: Vector<DefId>,
    /// The concrete functions `reach` found, as `module << 32 | node`.
    pub(package) reached: Set<u64>,
    /// The shared scratch Lowerer: every body lowers through its (capacity-retaining) pools, and
    /// only an exact-size compact copy lands in `kept`: no growth chains, no retained slack.
    low: irl::Lowerer,
    // The scratch Lowerer of the constant initializers `collect` walks: a walk can lower a body
    // through `low`, never another constant.
    clow: irl::Lowerer,
}

// Reachability unit keys, the kind in the top bits: a record (its id), a concrete function, a concrete
// aggregate's or a builtin's declaration (what using a value of it needs: its conformances, its
// `free`), a type walked under `noted` (its id), the default body a concrete conformance inherits
// (`exts` row << 32 | interface method node), the roots' own unit, and a direct call of a concrete
// function (`reach`).
const U_REC: u64 = 0;
/// The kinds of reachability unit keys (`units`, the top 3 bits): a record (the low bits its id), a
/// concrete function, an aggregate's declaration, a spliced call (the low bits `module << 32 | node`).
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
const UNIT_DEAD: u32 = 0; // records no reference
const UNIT_ROOT: u32 = 1;
const EDGE_RECENT: usize = 4096;

const ORG_BODY: u64 = 1u64 << 63;
const ORG_MEMBER: u64 = 1u64 << 62;
const RF_SPEC: u8 = 1;
const RF_WALKED: u8 = 2;
// A speculative aggregate whose layout holds an out-of-range array: it can never be emitted. Like every
// speculative aggregate, its method signatures are not expanded and it pairs with no method. A demand
// clears the bit, and the record walks again and reports its fault.
const RF_DEAD: u8 = 4;
// The most cleared frames the graph keeps for reuse.
const POOL_MAX: usize = 64;

extend InstGraph {
    /// An empty graph over `pkg`; `keep` (null = lower on demand) supplies kept lowerings and `live`
    /// (per module) selects the roots. Both must outlive the graph.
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
            budget: 64000000,
            cur_rec: IG_NONE,
            chk_decl: DefId { module: 0, node: NODE_NONE },
            cur_unit: UNIT_ROOT,
            kept_taken: UnsafeCell::<Vector<u32>>::new(Vector::<u32>::new()),
        };
    }

    // The dense id of unit `key`, interned on first use.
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

    // Run the walks that follow in unit `key`; returns the unit to restore.
    fn enter(self: &mut Self, key: u64) u32 {
        let prev = self.cur_unit;
        self.cur_unit = self.unit(key);
        return prev;
    }

    // Record that the current unit references unit `key`.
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

    // Record that the current unit references function `d` (a concrete function's body is emitted
    // only when a reached unit references it; a generic or bodyless one makes the reference inert).
    fn edge_fn(self: &mut Self, d: DefId) {
        self.edge(U_FN | d.module as u64 << 32 | d.node as u64);
    }

    // Mark every top-level item discovered by `Reflect::annotated::<A>()` or
    // `Reflect::annotated_fns::<A, F>()` as reachable from the querying unit.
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

    // An empty frame, reusing a returned one's allocation.
    fn take_frame(self: &mut Self) Vector<Subst> {
        return self.spool.pop().unwrap_or(Vector::<Subst>::new());
    }

    // Return frame `f` for reuse; the pool keeps at most POOL_MAX (the walk's nesting depth).
    fn give_frame(self: &mut Self, f: Vector<Subst>) {
        if self.spool.len() < POOL_MAX {
            let mut v = f;
            v.truncate(0);
            self.spool.push(v);
        }
    }

    /// Bytes the argument keys, records and index hold (SC_TYPE_STATS).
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

    /// Intern the record whose argument keys sit in `argbuf`; returns its id and whether it was
    /// new. Hash + equality use the argument ids only (the value is derived data riding along for
    /// frame evaluation).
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
                            // The pairings skipped it: pair every group again from its start (`add` keeps the
                            // pairs already made).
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

    // The nesting depth of `t` through element types and instance arguments, capped at
    // ARG_NEST_MAX + 1 and memoized per type, so a type DAG costs one visit per distinct type.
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

    // The final id of `t` under `frame`: a generic parameter reads its bound argument, a const
    // expression its folded value, and every compound is rebuilt with substituted children and
    // interned into the package table (the graph runs serially, so the ids it appends are
    // deterministic). A shared reference's CONST qualifier (written `&'a T`) normalizes to NONE,
    // the checker-inserted form, so the two spellings of one borrow cannot split a record.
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
        // A pattern type: its base and its pattern's bounds (`usize is 0..N`), an exclusive bound made
        // constant inclusive, as the checker's substitution leaves it.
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

    // `subst_intern` of type `y`, the record at `t` (TYPE_NONE for a record no id names: a pattern
    // type's base).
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

    // The type associated type record `ai` (an interface's `type Name;`, arguments final ids with the
    // projected type concrete) names: the `type Name = ..` of the conformance whose interface
    // arguments are `ai`'s, under the parameters its target solves, a final id (`Mangler::assoc_norm`
    // is emission's). TYPE_NONE when no conformance applies.
    fn assoc_norm_g(self: &Self, ai: &TyInstance, depth: i32) TypeId {
        let p = self.p();
        let ia = p.module_ast_const(ai.module);
        let y = *ia.type_at(ai.args[0]);
        let mut d = DefId { module: y.module, node: NODE_NONE };
        let mut keys = Vector::<ArgKey>::new();
        let mut it = TyInstance {};
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            d.node = y.as_data.decl;
        } else if ia.targs_of(ai.args[0], &mut it) {
            d = DefId { module: it.module, node: it.decl };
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
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            d = DefId { module: p.core_module, node: p.builtin_decl(y.builtin()) };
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
        // The conformances by target, then the generic ones.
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

    // The value const type `t` (a TYPE_CONST, a const parameter or a const expression) folds to under
    // `frame`, into `k` (bits and type); false when a parameter it names is unbound or a form's value
    // leaves its types.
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

    // The exact value length type `lt` folds to under `frame` (`cval_key`). A length form's value
    // is not held to the form's type here: a negative or too large length has its own error.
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

    // The error for vector or mask type `y` (of `a`) under `frame` (`vec_err`): empty when it is valid
    // or still symbolic there.
    fn vec_fault(self: &Self, a: &Ast, y: &Ty, frame: &Vector<Subst>) String {
        let mut v = i128::zero();
        if !self.concrete_subst(a, y.as_data.arr.elem, frame, 0) || !self.len_value(a, y.as_data.arr.len, frame, &mut v) {
            return String::new();
        }
        let e = *self.g().at(self.subst_intern(a, y.as_data.arr.elem, frame, 0) as usize);
        let bt = if e.kind == TypeKind::TYPE_BUILTIN {
            e.builtin()
        } else {
            BuiltinType::BT_COUNT
        };
        let tn = pick(bt == BuiltinType::BT_COUNT, "this type", bt_name(bt));
        return vec_err(y.kind == TypeKind::TYPE_MASK, bt, tn, cval_bits(v) as u64);
    }

    // Does `t` hold an array whose length folds outside 0..=4294967295 under `frame`, or a const
    // expression (a length or an argument) whose value leaves its types there?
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

    // The error for length type `lt` folding to `v` under `frame`: the length as written (its
    // canonical form) and the bindings it folded with, when it names parameters.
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

    // Spell const type `lt` (a parameter or a const expression) in its canonical form into `form`
    // and the `frame` values of the parameters it names into `binds` (` for N = 3, M = 4`); the
    // number of parameter terms.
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

    // `lin_text` of form value `l`.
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

    // Does const-expression argument `t` have a value for every parameter it names under `frame`,
    // but one outside its types (`{N * 2}` for an i64 N = 5000000000000000000)? The error lands in
    // `fault_msg`.
    fn cexpr_overflows(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>) bool {
        if !self.cexpr_ovf(a, t, frame) {
            return false;
        }
        let mut form = String::new();
        let mut binds = String::new();
        let _ = self.lin_text(a, t, frame, &mut form, &mut binds);
        // The type the value leaves: the one it computes in, else the one it stands for.
        let l = a.const_lin_at(a.type_at(t).as_data.inst);
        let mut sum = i128::zero();
        let ptr32 = self.ptr32();
        let bt = pick(self.lin_sum(l, frame, &mut sum) && bt_holds(l.ty, l.floor_of(sum), ptr32), l.to, l.ty);
        self.fault_msg = format("const expression {{{}}} overflows {}{}", form.as_str(), bt_name(bt), binds.as_str());
        return true;
    }

    // Check the const-generic steps of the item declared at `owner` in module `m` (`Ast::csteps`)
    // under `frame`: every step whose parameters the frame binds must hold. A whole expression is
    // left to the type walks, which check the type that holds it. A failing step is a fault at its
    // written span.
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

    // The error for step `s` failing with its constant and terms summing to `sum` under `frame`.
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

    // Report the type walks' pending finding at `span` of module `m`, unless a step of the record
    // already failed.
    fn take_type_fault(self: &mut Self, m: ModuleId, span: tok::Span) {
        if self.step_fault {
            self.fault_hit = false;
            self.fault_msg.clear();
            return;
        }
        self.take_fault(m, span);
    }

    // `cexpr_overflows` without the message.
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

    // The first binding past the return slots, then the first statement, of body `b` whose type
    // holds the pending length fault under `frame`; the owner declaration when neither does.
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

    // Record the pending length fault at `span` of module `m`, naming the record being expanded
    // and the site that demanded it.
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
            return; // a speculative record may never be emitted
        }
        // Two walks of one instance (a method and a default body of one conformance) find its
        // failing steps twice.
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
                let b = unsafe &(*self.kept_at((org & 0xFFFFFFFFu64) as i64)).body;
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

    // Does `t` under `frame` hold an out-of-range array length, also inside the members of the
    // generic aggregates it instantiates? Records nothing: the types a walk does not note (a
    // measured type, a concrete aggregate's members) are checked here. The finding lands in
    // `fault_msg` and `chk_*`.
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
            // A lane count whose expression overflows is that fault; any other invalid one is the vector's.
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
        // Bind the declaration's parameters to the argument VALUES (all a length reads).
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
            inner.push(Subst { pmod: it.module, pdecl: gp, key: key });
            ai += 1;
        }
        let mut sp = tok::Span { start: 0, end: 0 };
        let hit = self.check_decl(da, it.decl, &inner, depth + 1, &mut sp);
        self.give_frame(inner);
        return hit;
    }

    // `check_ty` over the member types (fields and variant payloads) of aggregate `decl` in `a`;
    // `span` receives the member that holds the length.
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

    // Locate a `check_ty` finding at member `span` of aggregate `decl` unless a deeper member holds it.
    const fn chk_at(self: &mut Self, m: ModuleId, decl: NodeId, span: tok::Span) {
        if self.chk_decl.node == NODE_NONE {
            self.chk_decl = DefId { module: m, node: decl };
            self.chk_span = span;
        }
    }

    // Record `check_ty`'s finding for a type written at `span` of module `m`: at `span` itself, or
    // at the aggregate member that holds the length with `span` as its demand site.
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

    // Check the type statement `si` of body `b` measures with `sizeof`/`alignof`, if any.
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

    // Check the cast statement `si` of body `b` under `frame`: a generic body's `as` gets its types per
    // instance, where they must form a cast the checker accepts between concrete types (`cast_ok`).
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
            tc::type_str_of(self.p(), a, src, s),
            tc::type_str_of(self.p(), a, src, d),
        );
        self.take_fault(a.module, st.span);
    }

    // Whether type `t` of `a` is a type parameter that `FnPtr` bounds, in body `owner` (a `where`
    // predicate of an enclosing extend holds inside its functions): an address casts to it under the
    // checker's `unsafe` rule.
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

    // Check the member types of concrete aggregate `decl`: the instances they hold are emitted with it.
    fn check_members(self: &mut Self, a: &Ast, decl: NodeId) {
        let empty = Vector::<Subst>::new();
        let mut sp = tok::Span { start: 0, end: 0 };
        if self.check_decl(a, decl, &empty, 0, &mut sp) {
            self.take_check(a.module, sp);
        }
    }

    // Where body `b` demands record `r`: the call of a function record, the first binding (then
    // statement) whose type names an aggregate record; an empty span when none does.
    fn demand_site(self: &Self, b: &ir::CoreBody, r: &InstRec) tok::Span {
        let a = self.p().module_ast_const(b.module);
        if r.kind != IG_AGG {
            // The call with the record's arguments, else the first call of its declaration.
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

    // The site in body `b` that demands conformance method `r` through its interface: the first
    // interface call of the method's name, else the first `dyn` erasure. None when there is neither.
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

    // The package type table (the graph is the serial stage that may append to it).
    const fn g(self: &Self) &mut TypePool {
        return unsafe &mut *self.p().tt.deref().get();
    }

    // Whether usize and isize are 32-bit on the target.
    const fn ptr32(self: &Self) bool {
        return lay::target_for(self.p().arch).ptr == 4;
    }

    // The key a const-expr resolves to under `frame`: identity forms (`{N}` in N's own type) inherit
    // the bound key verbatim; every other form (`{BITS*2}`, `{(BITS+7)/8}`, `{N}` as a wider type)
    // EVALUATES when every param has a bound value, keying exactly as the emitter's folded TYPE_CONST
    // does. ty TYPE_NONE = unbound, or a value outside the form's types.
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

    // The constant plus every term of form `l` at its bound VALUE, into `sum`; false when a parameter
    // is unbound or a step leaves i128.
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

    // The value of compound form `l` under `frame`, floored as `ConstLin::value` floors; false when
    // a parameter is unbound or the value leaves the form's types.
    fn lin_fold(self: &Self, l: &ConstLin, frame: &Vector<Subst>, out: &mut i128) bool {
        let mut sum = i128::zero();
        return self.lin_sum(l, frame, &mut sum) && l.finish(sum, self.ptr32(), out);
    }

    // The full ArgKey of `t` under `frame`: the substituted type's final id plus the folded value
    // when the argument is a const (TYPE_CONST directly, or a const-expr the frame can evaluate).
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

    // Is `t` concrete once the frame applies? (Every symbolic leaf must be bound.)
    fn concrete_subst(self: &Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) bool {
        if t == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..frame.len() {
                if frame.at(i).pmod == y.module && frame.at(i).pdecl == y.as_data.decl {
                    return true;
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

    // Register every concrete aggregate instantiation inside `t` (nested arguments included).
    // A completed empty-frame depth-0 walk of `t` covers every later occurrence (a nested revisit
    // truncates no deeper than the depth-0 walk did), so revisits skip in O(1).
    fn note_type(self: &mut Self, a: &Ast, t: TypeId, frame: &Vector<Subst>, depth: i32) {
        if t == TYPE_NONE || depth > 8 {
            return;
        }
        // Only final ids memoize: a provisional id belongs to one module's transient pool. A memoized
        // type is its own unit: every walker references it, and its first walk records what it reaches.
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
            // `[]T` is the surface spelling of prelude Slice<T> (SliceMut for `[]mut T`); the old
            // propagation records that instance, so the graph must too.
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
            // `T::Output`: whatever the conformance's type holds.
            let nt = self.subst_intern(a, t, frame, 0);
            if nt != TYPE_NONE && a.type_at(nt).kind != TypeKind::TYPE_ASSOC {
                let empty = Vector::<Subst>::new();
                self.note_type(a, nt, &empty, depth + 1);
            }
            return;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            // A value of a concrete aggregate needs what `ty_targets` lists.
            self.edge(U_TY | y.module as u64 << 32 | y.as_data.decl as u64);
            return;
        }
        if y.kind != TypeKind::TYPE_INSTANCE && y.kind != TypeKind::TYPE_DYN {
            return;
        }
        let it = *a.instance(y.as_data.inst);
        // The declaration must be a real aggregate (a `dyn fn` carries its signature only).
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
        // A speculative walk creates no record through a computed const argument: the record would
        // propagate its own signatures and fold the next width (`Vec<T, {N + 1}>` from `append`), a
        // chain only the walk budget ends. A demanded body that names the width still creates it.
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
            // A pool-concrete spelling anchors the record (frames leave symbolic types unanchored).
            self.recs[id as usize].amod = a.module;
            self.recs[id as usize].aty = t;
        }
    }

    // Walk one lowered constant initializer under `frame`: every type it stores, every resolved call,
    // every item constant. Fresh generic-fn instances queue their own expansion. Its calls run at
    // compile time, so only its function values are references (`edge_fn`): what its value can hold.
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
            // Calls inside generic functions targeting a generative struct's template extend
            // redirect to the concrete synthesized method for the grounded receiver/type args.
            if self.p().has_gen_syntax {
                let cext = self.p().module_ast_const(t.callee.module).container_of(t.callee.node);
                if cext != NODE_NONE && self.p().is_gen_tmpl_ext(t.callee.module, cext) {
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
                    if gty != TYPE_NONE {
                        let sfn = self.p().gen_fn_of(t.callee.module, t.callee.node, gty);
                        if sfn.node != NODE_NONE {
                            let eg = self.p().module_ast_const(t.callee.module).ext(cext).extend_def.generics.len;
                            let drop_n = pick(eg < t.targs_len, eg, t.targs_len);
                            let rem = t.targs_len - drop_n;
                            if rem != 0 {
                                self.note_call(a, sfn, b, t.targs_start + drop_n, rem, frame, t.span);
                            } else {
                                self.edge_fn(sfn);
                            }
                            continue;
                        }
                    }
                }
            }
            if !self.note_iface_call(a, t, b, frame) && t.targs_len != 0 && !self.recv_binds(t) {
                self.note_call(a, t.callee, b, t.targs_start, t.targs_len, frame, t.span);
            }
            self.note_method(a, t, b, frame);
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

    // A `dyn` erasure `rv` (`RV_DYN`) of a source made concrete by `frame`: the methods of the
    // source's keyed conformance to the erased interface (`ext_keyed`), which no target instance
    // pairs (`cross_demand`), walk under the conformance's arguments, as its vtable calls them.
    fn note_dyn(self: &mut Self, a: &Ast, rv: &ir::Rvalue, b: &ir::CoreBody, frame: &Vector<Subst>) {
        let p = self.p();
        let mut st = b.operand(rv.a).ty;
        let mut dt = rv.target;
        for _ in 0..4 {
            let sy = *a.type_at(st);
            if sy.kind == TypeKind::TYPE_REFERENCE || sy.kind == TypeKind::TYPE_POINTER {
                st = sy.as_data.elem;
            }
            let dy = *a.type_at(dt);
            if dy.kind == TypeKind::TYPE_REFERENCE || dy.kind == TypeKind::TYPE_POINTER {
                dt = dy.as_data.elem;
            } else if dy.kind == TypeKind::TYPE_INSTANCE && a.instance(dy.as_data.inst).n != 0 {
                // An owning box of the dyn value.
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
        let want = self.subst_intern(a, dt, frame, 0);
        let di = *a.instance(a.type_at(want).as_data.inst);
        let mut keys = Vector::<ArgKey>::new();
        let d = self.target_def_keys(a, sk.ty, frame, &mut keys);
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
                // A concrete conformance's vtable holds its methods and the defaults it inherits.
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
            return;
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
        let p = self.p();
        let y = *a.type_at(ty);
        let mut d = DefId { module: y.module, node: NODE_NONE };
        let mut it = TyInstance {};
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            d.node = y.as_data.decl;
        } else if a.targs_of(ty, &mut it) {
            d = DefId { module: it.module, node: it.decl };
            for i in 0..it.n {
                keys.push(self.argkey_subst(a, it.args[i as usize], frame));
            }
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            d = DefId { module: p.core_module, node: p.builtin_decl(y.builtin()) };
        }
        return d;
    }

    // Demand a generic-extend method from an explicit call site: the receiver operand's (peeled)
    // instance binds the extend's params; the method body walks under that frame. No extend search:
    // the checker already selected the method.
    fn note_method(self: &mut Self, a: &Ast, t: &ir::Terminator, b: &ir::CoreBody, frame: &Vector<Subst>) {
        if self.recv_binds(t) {
            self.note_method_of(a, t, b, frame);
        }
    }

    // Whether call `t` is of a member of a generic extend whose receiver binds the extend: its type
    // arguments are the member's own (`note_method`), not the extend's ones first, as a keyed extend's
    // call names them (`note_call`).
    fn recv_binds(self: &Self, t: &ir::Terminator) bool {
        let x = self.enclosing_row(t.callee);
        return (t.args_len != 0 || t.recv != TYPE_NONE) && x != IG_NONE && !self.shapes.at(x as usize).keyed;
    }

    // `note_method` for a call `t` with a receiver of a generic extend's method.
    fn note_method_of(self: &mut Self, a: &Ast, t: &ir::Terminator, b: &ir::CoreBody, frame: &Vector<Subst>) {
        // Peel the receiver to its instance: an associated function's is the qualifying instance
        // (`Terminator.recv`), a method's its first argument.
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
        // Method key: receiver-instance args, then the method's own bound args (bail on symbolic).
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

    // A call of generic interface method `t.callee` (module AST `a`, under `frame`) dispatches per
    // instance to the method of the receiver's conformance, with the call's arguments bound to that
    // method's parameters by position, or runs the interface's default body under the conformance:
    // that method's record, or the default body's (`bind_default`), once the receiver and the
    // arguments are concrete. False when the callee is no interface method.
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
            return true; // still symbolic: the enclosing instantiation walks it bound
        }
        // The method's own arguments are the call's trailing ones.
        let mut tk = Vector::<ArgKey>::new();
        for i in t.targs_len - fg.len..t.targs_len {
            let ta = b.targ_pool[(t.targs_start + i) as usize];
            if !self.concrete_subst(a, ta, frame, 0) {
                return true;
            }
            tk.push(self.argkey_subst(a, ta, frame));
        }
        let rk = self.argkey_subst(a, rt, frame);
        let mut keys = Vector::<ArgKey>::new();
        let d = self.target_def_keys(a, rk.ty, frame, &mut keys);
        let want = pick(t.iface != TYPE_NONE, self.subst_intern(a, t.iface, frame, 0), TYPE_NONE);
        let mn = ca.at_const(ca.ext_name(t.callee.node)).as_data.name.text;
        let mname = p.modules.at(t.callee.module as usize).source.as_str().slice(mn.start as usize, mn.end as usize);
        let mut r = self.ext_first(d);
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
            if ir.module != t.callee.module || ir.node != inode {
                continue;
            }
            let mut ef = Vector::<Subst>::new();
            if !self.conf_bind(ri, rk, &keys, want, &mut ef) {
                continue;
            }
            if fg.len == 0 && !self.shapes.at(ri as usize).keyed {
                // A method without parameters of its own pairs through its declaration's demand
                // (`cross_demand`); only a keyed extend, which no target instance binds, records here.
                // A concrete conformance's method, or the default body it inherits, is referenced.
                if ed.generics.len == 0 {
                    self.edge_conf(ri, mname, t.callee.node);
                }
                return true;
            }
            let dt = ea.type_of(ed.interface_type);
            if want != TYPE_NONE && (dt == TYPE_NONE || self.subst_intern(ea, dt, &ef, 1) != want) {
                continue;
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
                // The conformance's own method: the receiver's arguments (a generic extend's
                // method; every argument of a keyed extend's, in order), then the call's.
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
                return true;
            }
            if ca.ext(t.callee.node).function.body == NODE_NONE {
                return true;
            }
            // The inherited default body: the interface method's record, keyed by `Self`, the
            // conformance's interface arguments and the call's (`bind_default`).
            let base = ef.len();
            ef.push(Subst { pmod: t.callee.module, pdecl: inode, key: rk });
            if dt != TYPE_NONE {
                let di = *ea.instance(ea.type_at(dt).as_data.inst);
                let igens = ca.ext(inode).interface_def.generics;
                let mut g: u32 = 0;
                while g < igens.len && g < di.n as u32 {
                    let at = di.args[g as usize];
                    if !self.concrete_subst(ea, at, &ef, 0) {
                        return true;
                    }
                    let k0 = self.argkey_subst(ea, at, &ef);
                    ef.push(Subst { pmod: t.callee.module, pdecl: ca.list(igens)[g as usize], key: k0 });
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
            let _ = self.add(IG_METHOD, t.callee, &mut fresh);
            return true;
        }
        return true;
    }

    // A resolved call/value use of a generic function with bound arguments.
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
                // Still symbolic here; the enclosing instantiation walks it bound.
                return;
            }
            let k0 = self.argkey_subst(a, t, frame);
            self.argbuf.push(k0);
        }
        if self.p().module_ast_const(callee.module).at_const(callee.node).kind == NodeKind::NODE_CONST {
            // A generic extend's constant is static data evaluated at compile time: no body emits,
            // but its written const-generic expressions compute under the instance its arguments
            // (the target's, in order) name.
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

    /// Expand queued records to a fixed point, alternating the worklist with the demand cross
    /// product: method demand is PER DECLARATION (one call to `.at` on any Vector<X> emits `at` for
    /// every reachable Vector instance: the established method_used semantics), so each demanded
    /// non-generic method pairs with every instance of its extend's target.
    pub(package) fn run(self: &mut Self) {
        self.static_demand();
        loop {
            self.rounds += 1;
            self.drain();
            let before = self.recs.len();
            self.in_spec = true;
            self.cross_demand();
            self.in_spec = false;
            if self.recs.len() == before && self.cursor >= self.recs.len() {
                break;
            }
        }
    }

    // Pair every demanded method DECL with every instance of its extend's target (bounds filtering
    // stays with the emitter: the graph is a superset, which is the diff direction that matters).
    // Three demand sources need no call site: `free` (RAII inserts the calls after lowering),
    // interface DEFAULT bodies (one walk per conforming instance, unconditionally: `cross_defaults`),
    // and dyn-vtable methods (every interface method of a dyn-erased source type).
    fn cross_demand(self: &mut Self) {
        // Demanded method decls, deduped: the records' first, then `dm_static`.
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
        // AGG rec ids grouped per declaration (ascending), so each pairing walks only its
        // target's group; METHOD adds below never change AGG membership.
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
            // A demanded method with own generics pairs only through explicit (instance, targs).
            if a.ext(md.node).function.generics.len != 0 {
                continue;
            }
            let row = *self.exts.at(x as usize);
            let ck = skey_mix(skey_mix(0, md.module as u64 << 32 | md.node as u64), 1);
            self.pair_group(&gk, &groups, DefId { module: row.dmod, node: row.ddecl }, ck, md, x);
        }
    }

    // Fill `dm_static`. The checker's own demand record is the authority: method_used marks every
    // method a body referenced (the typed fact the emitter gates on), and every extend method named
    // `free` is glue demand (RAII inserts those calls after lowering; drop elaboration later refines
    // this with move analysis). A declaration `cross_demand` would skip is left out.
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
            // An interface-conforming extend emits EVERY bodied method per instance (so a demanded
            // interface method's override is always demanded); the method_used gate applies only
            // to plain extends.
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

    // Pair decl `def` with every instance of aggregate `target` that cross-product cursor `ck` has
    // not paired yet and that the extend of `exts` row `x` applies to.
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
            // A speculative instance pairs with no method until a demand promotes it; the promotion
            // resets the cursors.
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
            // A pairing is the planner's superset, not a reference: the record's walk counts only
            // when a call names it. `free` is the exception: drop elaboration inserts its calls
            // without a call site (matching `ty_targets` for non-generic aggregates).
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

    // Interface default bodies: every extend that conforms `Target as Iface` emits one copy of each
    // default-bodied interface method per Target instance, walked by `walk_defaults`. A call with
    // the method's own arguments records its instance (`note_iface_call`).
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
            // Default-bodied interface methods the extend does NOT override.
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

    // Walk default body `imid` of interface `iface` once for every demanded instance of extend
    // `row`'s target that the extend applies to (the target itself when it is not generic):
    // its steps are checked and the instances it names recorded under that conformance's frame.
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
            // A walk for the checks: a call of the default records its own instance.
            let u0 = self.cur_unit;
            self.cur_unit = UNIT_DEAD;
            self.walk_default(x, iface, imid, rec.args_start, rec.args_len, id);
            self.cur_unit = u0;
        }
    }

    // Walk default body `imid` of interface `iface` for the instance of extend `row`'s target whose
    // arguments are the `n` keys from `start` (record `rec`, IG_NONE for a non-generic target): the
    // frame binds the extend's parameters, `Self` and the interface's parameters to the arguments
    // the conformance writes.
    fn walk_default(self: &mut Self, x: u32, iface: DefId, imid: NodeId, start: u32, n: u32, rec: u32) {
        let mut frame = self.take_frame();
        let mut iargs = self.take_frame();
        self.walk_default_in(x, iface, imid, start, n, rec, &mut frame, &mut iargs);
        self.give_frame(iargs);
        self.give_frame(frame);
    }

    // `walk_default` through cleared frames: `frame`, and `iargs` for the interface's arguments.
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
            // A plain path is typed on its declaration.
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
                    // The conformance's own argument fails for this instance.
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

    // Expand queued records: lower each generic body once and walk it under the record's frame.
    // Recursive instantiation terminates through the interning table.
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
                // A promoted record walks again (once: promotion is one-way).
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

    // Expand record `id`: an aggregate's fields and method signatures, a function's or method's body.
    fn expand(self: &mut Self, id: u32) {
        let r = *self.recs.at(id as usize);
        self.cur_rec = id;
        self.in_spec = (self.flags[id as usize] & RF_SPEC) != 0;
        self.step_fault = false;
        if r.kind == IG_AGG {
            self.expand_fields(&r);
            // A speculative aggregate's method signatures are expanded when a demand promotes it
            // (`add` queues its walk again): expanding them now would chase `X<&T>` from `X<T>`
            // through every speculative depth.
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
        // An extend member reached as a plain call (assoc fns, turbofish method values) still
        // binds the extend's params through its leading argument keys.
        if r.kind == IG_METHOD || r.kind == IG_FN && self.enclosing_row(r.def) != IG_NONE {
            self.expand_method(&r);
            return;
        }
        if r.kind != IG_FN {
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

    // The declaration an extend targets (the path node's resolution, else its last part's).
    const fn ext_target(self: &Self, a: &Ast, ext: NodeId) DefId {
        let tt = a.ext(ext).extend_def.target_type;
        if tt == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.path_def(tt);
    }

    // A fresh aggregate instantiation reaches its FIELD types: `Vector<String>` demands String and
    // the nested `RawParts<String>` the old propagation records through reintern_nested_type. Field
    // types are written over the declaration's params, so the record's keys bind them positionally.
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

    // Mark the speculative record being expanded dead when its member type `t` under `frame` holds an
    // out-of-range array: directly (the walk's pending fault) or inside an aggregate it instantiates.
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

    // The interface an extend conforms to, resolved (module-qualified); node NODE_NONE when plain.
    const fn ext_interface(self: &Self, a: &Ast, ext: NodeId) DefId {
        let it = a.ext(ext).extend_def.interface_type;
        if it == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.path_def(it);
    }

    // Signature-level propagation (established reintern_method_signature_deps semantics): every
    // method SIGNATURE of every extend targeting a reachable instance contributes its substituted
    // types (Option<&T> from `first`, iterators from `iter`) regardless of demand.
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

    // Read extend `ext` of `a` (the row `exts` just took) into its `ExtShape` and `XSlot`s.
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
        // Signatures come from the package item metadata (params then returns, owner-pool TypeIds),
        // not from re-walking the item's syntax; non-function items record none, and generic methods
        // substitute per explicit (instance, targs) pair.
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

    // Bind the generic params of the extend of `exts` row `x` through its target's arguments to the
    // `n` keys of `keys` from `start` on (an instance of its target), into `frame`: each argument the
    // target constrains binds by its kind (`xarg_of`), a bare parameter to its key and a form's
    // parameter to the value that inverts it. Returns the target's argument count (where a method's
    // own keys start).
    fn bind_ext_keys(self: &Self, x: u32, keys: &Vector<ArgKey>, start: u32, n: u32, frame: &mut Vector<Subst>) u32 {
        let sh = *self.shapes.at(x as usize);
        if sh.keyed {
            // The keys are the extend's arguments, in order, then the member's own.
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

    // Bind the generic params of a conformance row `x` through its target's arguments to the `n` keys
    // of `keys` from `start` on (an instance of its target), as a non-keyed extend's `bind_ext_keys`
    // does; the target's argument count.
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

    // Bind conformance row `x` for a receiver of key `rk` (its instance's keys `keys`) whose call or
    // associated type goes through interface instance `want` (a final `dyn I<..>` id; TYPE_NONE when
    // unknown) into `frame`: a generic extend's target parameter to the receiver, a target's other
    // parameters through its instance, and the ones only the interface's arguments name by unifying
    // those with `want` (`gunify`). False when the row does not apply or a parameter stays unbound.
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

    // Whether the bounds of `exts` row `x`'s parameters hold for their values in `frame`
    // (`Package::ext_bounds_concrete`): of conformances whose arguments fit, the one whose bounds hold
    // is the instance's, as the checker and the emitter decide.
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

    // Bind the parameters `gens` (module `em`) that pattern type `pt` (of `ea`) names so that it is
    // final type `wt`, into `frame`: a parameter takes the type (or must already be it); an instance,
    // `dyn`, vector, mask, array, slice, reference or pointer matches part by part (a concrete array's
    // count is a constant of the length parameter's type); any other type substitutes to `wt`. False
    // when they cannot match.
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

    // Whether the extend of `exts` row `x` applies to the instance of its target whose arguments are
    // the `n` keys of `keys` from `start` on: every argument the target constrains matches
    // (`xarg_of`), a form exactly and in its parameter's type, a parameter bound twice to one key.
    fn ext_applies(self: &Self, x: u32, keys: &Vector<ArgKey>, start: u32, n: u32) bool {
        let sh = *self.shapes.at(x as usize);
        if sh.keyed {
            // No target instance's keys bind a keyed extend (`ext_keyed`): only its uses do.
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

    // Bind the non-lifetime generic params `gs` of record `r`'s declaration (in AST `a`) to the
    // record's keys from position `pos` on, into `frame`.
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

    // The interface whose default method record `r` instantiates (`note_iface_call`), else NODE_NONE.
    fn default_iface(self: &Self, r: &InstRec) NodeId {
        if r.kind != IG_METHOD {
            return NODE_NONE;
        }
        return switch self.iface_of.get(&skey_mix(0, r.def.module as u64 << 32 | r.def.node as u64)) {
            Some(v) => (*v) as NodeId,
            None => NODE_NONE,
        };
    }

    // Bind default method record `r` of interface `inode` into `frame`: its keys are `Self`, the
    // conformance's interface arguments, then the method's own parameters.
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

    // The first `exts` row whose extend targets `d` (IG_NONE = none); `ext_next` chains the rest
    // in `exts` order.
    fn ext_first(self: &Self, d: DefId) u32 {
        return switch self.ext_head.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => IG_NONE,
        };
    }

    // The `exts` row of the generic extend a method decl belongs to, or IG_NONE.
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

    // Walk a demanded method's body: the receiver-instance keys bind the extend's params (through
    // the target's argument positions), the trailing keys bind the method's own params.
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

    // The `kept` index of `(m, node)`'s lowering, lowering it on first demand; -1 = cannot lower.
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

    /// Atomically claim slot `ki` for exclusive destructive take. Returns true at most once per slot.
    pub(package) fn try_claim_kept(self: &Self, ki: usize) bool {
        let v = unsafe &mut *self.kept_taken.get();
        if ki >= v.len() {
            return false;
        }
        let ptr = unsafe (v.as_mut_ptr() + ki);
        return unsafe atomic::cas_u32(ptr, 0, 1, false, 1, 0);
    }

    /// The body of slot `ki` (a `kept_ix` value).
    pub(package) const fn kept_mut(self: &mut Self, ki: usize) &mut irl::KeptBody {
        if ki < self.kept.len() {
            return self.kept.index_mut(ki);
        }
        return self.kept_box.index_mut(ki - self.kept.len()).deref_mut();
    }

    // The body of slot `ki`, which stays in place while bodies are added.
    const fn kept_at(self: &Self, ki: i64) *const irl::KeptBody {
        if ki as usize < self.kept.len() {
            return self.kept.at(ki as usize);
        }
        return self.kept_box.at(ki as usize - self.kept.len()).get();
    }

    // List type `t` in the walk cache being built for slot `stamp - 1`, unless it is listed already.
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

    // Walk kept body `ki` under `frame` through its walk cache (built on first use).
    fn walk_kept(self: &mut Self, ki: i64, a: &Ast, frame: &Vector<Subst>) {
        let bp = self.kept_at(ki);
        if !self.wcache.at(ki as usize).built {
            let b = unsafe &(*bp).body;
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
        let b = unsafe &(*bp).body;
        // A copy: the walk below may build other bodies' caches, which grows `wcache` and `wpool`.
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
            // A constant's or static's data can hold function values (`walk_body`).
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

    // Walk the closures kept body `bi` holds under `frame`.
    fn expand_closures(self: &mut Self, bi: i64, m: ModuleId, frame: &Vector<Subst>) {
        let a = self.p().module_ast_const(m);
        // A worklist to any depth: every closure a kept body holds is walked, and the closures IT
        // holds join the list, so a closure nested three deep is demanded here like its parents
        // (the emitter lowers what the graph never demanded from scratch, after the body arena is
        // gone). Bounded by the closure nodes of the body. Raw borrow: walk_body never touches
        // `kept`, but body_idx can grow it, so the nested ids are copied out first.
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

    /// Whether record `id` is a demanded instance of a generic function or method whose body holds a
    /// static_assert (`Ast.assert_fns`); `prm` and `tys` then receive its parameter bindings.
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

    /// Seed every concrete body of every emitted module (functions, methods, constant initializers)
    /// and run the expansion worklist to its fixed point.
    // Reference every method of the concrete conformance of `exts` row `x` to interface `iface`: its
    // own functions and the default bodies it inherits, the entries of its vtable.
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
            if imf.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let isp = ia.at_const(ia.ext_name(imid)).as_data.name.text;
            self.edge_conf(x, isrc.slice(isp.start as usize, isp.end as usize), imid);
        }
    }

    // Reference the method an operator on a value of concrete aggregate `d` dispatches to (`==` and
    // `!=` through `eq`, the ordering through `cmp`, the others through their operator method): the
    // first non-generic extend's function of that name, else the default body a conformance inherits.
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

    // A binary operator `rv` of a body under `frame` whose operand is a concrete aggregate dispatches
    // to that aggregate's operator method (`edge_named`).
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

    // Reference method `mname` of the concrete conformance of `exts` row `x`: its own function, or the
    // default body of interface method `imid` that it inherits.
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

    // What destroying a value of concrete aggregate `d` runs, appended to `out` as unit keys: its
    // `free`, and the destruction of its members (`member_ty`). The members' instances join through the
    // records the walks create; a function only the emitter names is its own late demand.
    fn ty_targets(self: &Self, d: DefId, out: &mut Vector<u64>) {
        let p = self.p();
        let fr = self.method_named(d, "free");
        if fr.node != NODE_NONE {
            out.push(U_FN | fr.module as u64 << 32 | fr.node as u64);
        }
        // The members a destruction frees: concrete aggregates by value, through arrays.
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

    /// Per reachability unit (`unit_key` order), a hash of what it reaches: its own `content` (by unit,
    /// the caller's: a function's text, say) with the hashes of the units it references (`edge`, a
    /// type's destruction and conformance targets, `ty_targets`, a spliced call's callee), over strongly
    /// connected components, so units that reach the same contents through the same references hash
    /// alike in any build (`units` gives the keys).
    pub(package) fn reach_hashes(self: &Self, content: &Vector<u64>) Vector<u64> {
        let n = self.unit_key.len();
        // The references by unit (a counting sort), and the implicit ones (kept separately to avoid
        // cloning `self.esrc`/`self.edst`).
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
        // Tarjan's components, iteratively: each finishes after the ones it reaches.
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
        let mut call = Vector::<u64>::new(); // unit << 32 | next edge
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
            // Each step enters a unit, takes one edge or leaves a unit: bounded by the units and the edges.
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
                // A component: its members' contents and the components they reach, each sorted.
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

    /// The reachability units' keys (`reach_hashes` order), the kind in the top 3 bits (`UK_*`, and a
    /// walked type, an inherited default and the roots).
    pub(package) const fn units(self: &Self) &Vector<u64> {
        return &self.unit_key;
    }

    /// Close the references the walks recorded from the program's roots: the functions and constants
    /// `roots` names and every unit the walks recorded outside a unit of their own. Fills `reached` with
    /// the concrete functions found. A direct call of an inline candidate of `inls` (null: the inliner
    /// is off) reaches what the callee references, not the callee: the call splices its body. A call
    /// the inliner keeps (its budget, depth or features) spells the callee, which the emitter then
    /// renders late (`Mangler::fn_ref`).
    pub(package) fn reach(self: &mut Self, roots: &Vector<DefId>, inls: *const inl::InlineStore) {
        let _ = self.unit(U_ROOT);
        let n = self.unit_key.len();
        // The references by source unit (a counting sort).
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
        // A unit no walk ran in has no recorded references (a declaration, an unwalked function).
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

    /// The method named `name` that a non-generic extend of declaration `d` defines, or NODE_NONE.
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

    pub(package) fn collect(self: &mut Self) {
        let p = self.p();
        let empty = Vector::<Subst>::new();
        if self.keep != null {
            // Every kept body moves in here: size the vectors once instead of doubling them
            // through a chain of multi-megabyte reallocations (`kept` never grows past it).
            let nk = (unsafe &*self.keep).kept.len();
            self.kept.reserve(nk);
            self.wcache.reserve(nk);
        }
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
                        // The first interface listing a member owns it, as `iface_of_member` finds.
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
        // Chain each item's steps back to front, so each chain lists its steps in `csteps` order.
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
        // Chain the rows per target back to front, so each chain lists its rows in `exts` order.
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
                        // Generic-extend methods run under their instances' frames.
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
                    // A concrete aggregate is emitted whether or not a body names it, and with it
                    // the instances its members hold.
                    self.check_members(a, nid);
                } else if n.kind == NodeKind::NODE_CONST {
                    if !n.as_const_def().is_extern && n.as_data.const_def.value != NODE_NONE {
                        self.clow.retarget(m as ModuleId);
                        if self.clow.relower_const(nid) {
                            // Raw borrow: the walk never lowers through `clow`. The constant is its own
                            // unit: a body that names it references it.
                            let cb = (&self.clow.body) as *const ir::CoreBody;
                            let u0 = self.enter(U_FN | m as u64 << 32 | nid as u64);
                            self.walk_body(unsafe &*cb, a, &empty);
                            self.cur_unit = u0;
                        }
                    }
                } else if n.kind == NodeKind::NODE_TYPE_ALIAS {
                    // an exported alias of a concrete instantiation (`pub type u128 = UInt<128>`)
                    // is API surface: the instance is reachable without any body naming it.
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
        self.run();
        let nk_tot = self.wcache.len();
        let kt = self.kept_taken.get_mut();
        kt.clear();
        kt.reserve(nk_tot);
        for _ in 0..nk_tot {
            kt.push(0);
        }
    }

    // Whether the collection seeds function `node` of module `m`: every one but those of a lazy module
    // (`Package::bc_lazy`) the borrow pass did not keep, which no kept body calls. A reference the walks
    // record reaches one, and its body lowers then (`body_idx`).
    const fn seeds(self: &Self, m: usize, node: NodeId) bool {
        if self.keep == null || !self.p().bc_lazy(m) {
            return true;
        }
        return (unsafe &*self.keep).ix.contains_key(&skey_mix(0, m as u64 << 32 | node as u64));
    }

    // True for a prelude module the emitter skips (see `live`).
    const fn module_elided(self: &Self, m: usize) bool {
        if self.live == null {
            return false;
        }
        let p = self.p();
        return p.modules.at(m).prelude && !unsafe self.live[m];
    }

    // Walk function `fnode`'s body (lowered on first demand) and its closures under `frame`.
    fn seed_body(self: &mut Self, m: ModuleId, fnode: NodeId, a: &Ast, frame: &Vector<Subst>) {
        let bi = self.body_idx(m, fnode, false);
        if bi >= 0 {
            self.walk_kept(bi, a, frame);
            self.expand_closures(bi, m, frame);
        }
    }
}

// Whether binary operator `rv` of body `b` (tree `a`) may dispatch to an operator method: its left
// operand is not a builtin scalar, pointer to one or `str` (an aggregate, or a type a frame binds).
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

// The unit of member type `t` of an aggregate in `a` that the aggregate's destruction reaches: a
// concrete aggregate held by value, also as an array element.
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

// Does `t` name an instance of aggregate `d` (through elements and instance arguments)?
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

// The parameter index of identity form `l` (one coefficient-1 parameter, no constant, no divisor,
// no retyping), else -1.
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

// Whether `t` spells a computed const argument (`{N + 1}`, `{BITS * 2}`) anywhere.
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

// The type `sizeof`/`alignof` rvalue `rv` measures (TYPE_NONE for any other rvalue).
const fn measured(rv: &ir::Rvalue) TypeId {
    if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF) {
        return rv.b;
    }
    return TYPE_NONE;
}

// Whether `as` from concrete `s` to `d` (types of `a`) is a cast the checker accepts: between numbers,
// `bool`s, plain enums and pointers, vectors lane by lane, and between a function pointer and `usize`
// (to a function pointer
// only when `to_fn`: the target is a `F: FnPtr` parameter, whose `unsafe` the checker required).
fn cast_ok(p: &loader::Package, a: &Ast, s: TypeId, d: TypeId, to_fn: bool) bool {
    if s == d {
        return true;
    }
    let sy = *a.type_at(s);
    let dy = *a.type_at(d);
    if sy.is_vec() || dy.is_vec() {
        return true; // lane by lane (`Simd::cast`), checked by the vector operation's own rules
    }
    // A reference comes from a reference only: from an address or a raw pointer it would need the
    // `unsafe` a generic body's cast cannot have shown.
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
    // A complex number casts only to a complex number.
    return !(sy.kind == TypeKind::TYPE_BUILTIN && tc::bt_is_complex(sy.builtin()) && !(dy.kind == TypeKind::TYPE_BUILTIN && tc::bt_is_complex(
        dy.builtin(),
    )));
}

// Whether bound list `bs` of `a` names `FnPtr` (`h`), directly or through an interface's own bounds (its
// superinterfaces), at most 8 levels deep.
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
