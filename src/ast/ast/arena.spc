// AST arena, body storage, literal helpers, and persistence impls.
import ast::ast::core as *;
import ast::ast::types as *;
import atomic;
import sc_runtime;
import std::mem::cell;
import std::parallel::sync as psy;
import std::spec::seq as *;
import std::parallel::runtime as prt;
import lexer::token as tok;
import lexer::token_type as tt;
import utils::persist as *;

/// Syntax and per-node side tables for releasable (non-generic, non-`const fn`) bodies; ids carry
/// `NODE_BODY`. Freed by `Ast::release_bodies` after the last syntax consumer; later reads abort.
@derive(Persist)
pub(package) struct BodyArena {
    pub(package) nodes: SplitVec<Node>,
    pub(package) ext: SplitVec<NodeExt>,
    pub(package) children: SplitVec<u32>,
    pub(package) types: SplitVec<u32>,
    pub(package) resolutions: SplitVec<DefId>,
    pub(package) mono_at: Vector<u32>,
    pub(package) dyn_at: Vector<u32>,
    pub(package) deref_at: Vector<u32>,
    pub(package) released: bool,
}

extend BodyArena as Free {
    pub fn free(self: &mut Self) {
        self.nodes.free();
        self.ext.free();
        self.children.free();
        self.types.free();
        self.resolutions.free();
        self.mono_at.free();
        self.dyn_at.free();
        self.deref_at.free();
    }
}

extend BodyArena {
    pub(package) fn new() BodyArena {
        return BodyArena {
            nodes: SplitVec::<Node>::new(),
            ext: SplitVec::<NodeExt>::new(),
            children: SplitVec::<u32>::new(),
            types: SplitVec::<u32>::new(),
            resolutions: SplitVec::<DefId>::new(),
        };
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.nodes.retained() + self.ext.retained() + self.children.retained() + self.types.retained() + self.resolutions.retained() + self.mono_at.capacity() * 4 + self.dyn_at.capacity() * 4 + self.deref_at.capacity() * 4;
    }
}

const WL_SPIN: u32 = 4096;

/// Complete per-module AST, dual node arenas (`nodes` + releasable `b`), local/shared `TypePool`,
/// resolution/type side tables, attributes, contracts, and synchronization state.
/// Declarations and pinned generic bodies live in `nodes` (`id < decl_end` or `!in_body(id)`);
/// concrete function bodies live in `b` (`NODE_BODY` bit 30 set) and are freed by `release_bodies`.
/// During parallel checking/lowering, `ilock_*` serializes type-pool interning and `wl_*` guards
/// cross-module lazy side-table writes.
@derive(Persist)
pub(package) struct Ast {
    pub(package) nodes: SplitVec<Node>,
    pub(package) ext: SplitVec<NodeExt>,
    pub(package) names_vectors: bool,
    pub(package) children: SplitVec<u32>,
    pub(package) b: BodyArena,
    pub(package) sink_body: bool,
    pub(package) scratch: Vector<u32>,
    pub(package) ilock_on: bool,
    pub(package) ilock_sem: psy::Semaphore,
    pub(package) ilock_state: UnsafeCell<u64>,
    pub(package) ilock_owner: UnsafeCell<usize>,
    pub(package) ilock_depth: cell::Cell<u32>,
    pub(package) wl_sem: psy::Semaphore,
    pub(package) wl_state: UnsafeCell<u64>,
    pub(package) wl_owner: usize,
    pub(package) wl_want: i32,
    // Kept as 8-byte `DefId` (not split 6-byte arrays): `resolution_def` is the hottest lookup
    // and splitting added a second cache line (~8 Mcyc regression for 0.78 MiB saved).
    pub(package) resolutions: SplitVec<DefId>,
    pub(package) pool: TypePool,
    pub(package) gt: PoolPtr,
    pub(package) used: Vector<TypeId>,
    pub(package) used_inst: Vector<u32>,
    pub(package) used_bits: Vector<u64>,
    pub(package) used_spec: Vector<u64>,
    pub(package) types: SplitVec<u32>,
    pub(package) mono: Vector<MonoUse>,
    pub(package) proj_obs: Vector<ProjOb>,
    pub(package) ob_seen: Map<u32, u32>,
    pub(package) frame_uses: Vector<FrameUse>,
    pub(package) frame_at: Map<u32, u32>,
    pub(package) dmd_uses: Vector<ProjOb>,
    pub(package) ob_guards: Vector<GuardEnt>,
    pub(package) mono_at: Vector<u32>,
    pub(package) method_refs: Vector<MethodRef>,
    pub(package) wide_lits: Vector<WideLit>,
    pub(package) coerces: Vector<CoerceUse>,
    pub(package) coerce_at: Map<u32, u32>,
    pub(package) bound_calls: Vector<BoundCall>,
    pub(package) bound_call_at: Map<u32, u32>,
    pub(package) seq_pats: Vector<SeqPatUse>,
    pub(package) seq_pat_at: Map<u32, u32>,
    pub(package) match_views: Vector<MatchViewUse>,
    pub(package) match_view_at: Map<u32, u32>,
    pub(package) dyn_uses: Vector<DynUse>,
    pub(package) dyn_at: Vector<u32>,
    pub(package) deref_uses: Vector<DerefUse>,
    pub(package) deref_at: Vector<u32>,
    pub(package) attrs: Vector<Attr>,
    attr_ix: Map<u64, u32>,
    attr_vals: Vector<AttrVal>,
    pub(package) metas: Vector<MetaAttr>,
    pub(package) custom_attrs: Vector<CustomAttr>,
    pub(package) lifetime_decls: Vector<LifetimeDecl>,
    pub(package) lifetime_at: Map<u32, u32>,
    pub(package) member_of: Map<NodeId, NodeId>,
    pub(package) ghost_at: Map<NodeId, NodeList>,
    pub(package) ghost_field: Map<NodeId, bool>,
    pub(package) where_bounds: Vector<WhereBound>,
    pub(package) contracts: Vector<Contract>,
    contract_at: Map<NodeId, u64>,
    pub(package) assert_fns: Vector<NodeId>,
    pub(package) feature_calls: Vector<FeatureCall>,
    pub(package) feature_rows: Vector<FeatureRow>,
    pub(package) unsafe_lints: Vector<UnsafeLint>,
    pub(package) unsafe_e0507_used: Vector<u32>,
    pub(package) parfor_disjoint_fails: Vector<ParforDisjointFail>,
    pub(package) has_c_value: bool,
    pub(package) has_member_pins: bool,
    pub(package) has_gen_syntax: bool,
    pub(package) call_info: Map<u32, u64>,
    pub(package) path_bindings: Map<u32, NodeList>,
    pub(package) call_lts: Vector<u64>,
    pub(package) call_lt_at: Map<u64, u32>,
    pub(package) op_method: Map<u32, u64>,
    pub(package) checked_index: Set<u32>,
    pub(package) bare_taken: Set<u32>,
    pub(package) tlog_on: bool,
    pub(package) tlog: Vector<u64>,
    pub(package) simp_cands: Vector<SimpCand>,
    pub(package) simp_errs: Vector<u32>,
    pub(package) pat_vals: Map<u32, u64>,
    pub(package) seeds: Vector<Seed>,
    pub(package) gen_field_refs: Vector<GenFieldRef>,
    pub(package) gen_method_refs: Vector<GenMethodRef>,
    pub(package) annotated_queries: Vector<AnnQuery>,
    pub(package) soa_col_projs: Vector<SoaColProj>,
    pub(package) soa_elems: Vector<SoaElemUse>,
    pub(package) soa_fors: Vector<SoaForLoop>,
    pub(package) caller_loc_calls: Vector<CallerLocCall>,
    pub(package) call_info_rel: Released,
    pub(package) mono_rel: Released,
    pub(package) method_refs_rel: Released,
    pub(package) seeds_rel: Released,
    pub(package) mono_live: Vector<TypeId>,
    pub(package) body_spans: Map<u32, u64>,
    pub(package) closure_facts: Vector<ClosureFact>,
    pub(package) cap_facts: Vector<CapFact>,
    pub(package) closure_lts: Vector<u64>,
    pub(package) closure_at: Map<u32, u32>,
    pub(package) free_touched: Vector<u64>,
    pub(package) ghost_refs: Vector<u64>,
    pub(package) ghost_types: Vector<u64>,
    pub(package) last_use: Vector<NodeId>,
    pub(package) root: NodeId,
    pub(package) decl_end: u32,
    pub(package) module: ModuleId,
    pub(package) sugar_marks: u32,
    pub(package) hir_base: u32,
    pub(package) hir_body: u32,
    pub(package) shape_hash: u64,
    pub(package) shape_nodes: u32,
    pub(package) shape_children: u32,
    pub(package) bc_sites: Vector<NodeId>,
    pub(package) bc_errs: Vector<BcErr>,
    pub(package) bc_cuts: Vector<BcCut>,
    pub(package) bc_dead: Vector<tok::Span>,
    pub(package) bc_names: Vector<u64>,
    pub(package) csteps: Vector<ConstStep>,
    csteps_n: usize,
}

// Bootstrap constraint: the release compiler omits untyped fields in synthesized destructors,
// leaking `call_info`, `op_method`, and `pat_vals` without this manual `Free` impl.
extend Ast as Free {
    pub fn free(self: &mut Self) {
        self.nodes.free();
        self.ext.free();
        self.children.free();
        self.b.free();
        self.scratch.free();
        self.ilock_sem.free();
        self.wl_sem.free();
        self.resolutions.free();
        self.pool.free();
        self.used.free();
        self.used_inst.free();
        self.used_bits.free();
        self.used_spec.free();
        self.types.free();
        self.mono.free();
        self.proj_obs.free();
        self.frame_uses.free();
        self.frame_at.free();
        self.dmd_uses.free();
        self.ob_guards.free();
        self.mono_at.free();
        self.method_refs.free();
        self.wide_lits.free();
        self.coerces.free();
        self.coerce_at.free();
        self.bound_calls.free();
        self.bound_call_at.free();
        self.seq_pats.free();
        self.seq_pat_at.free();
        self.match_views.free();
        self.match_view_at.free();
        self.dyn_uses.free();
        self.dyn_at.free();
        self.deref_uses.free();
        self.deref_at.free();
        self.attrs.free();
        self.metas.free();
        self.custom_attrs.free();
        self.lifetime_decls.free();
        self.lifetime_at.free();
        self.attr_ix.free();
        self.attr_vals.free();
        self.member_of.free();
        self.ghost_at.free();
        self.ghost_field.free();
        self.where_bounds.free();
        self.contracts.free();
        self.contract_at.free();
        self.assert_fns.free();
        self.feature_calls.free();
        self.unsafe_lints.free();
        self.unsafe_e0507_used.free();
        self.parfor_disjoint_fails.free();
        self.call_info.free();
        self.path_bindings.free();
        self.call_lts.free();
        self.call_lt_at.free();
        self.op_method.free();
        self.checked_index.free();
        self.bare_taken.free();
        self.tlog.free();
        self.simp_cands.free();
        self.simp_errs.free();
        self.pat_vals.free();
        self.seeds.free();
        self.closure_facts.free();
        self.closure_lts.free();
        self.cap_facts.free();
        self.closure_at.free();
        self.free_touched.free();
        self.ghost_refs.free();
        self.ghost_types.free();
        self.bc_sites.free();
        self.bc_errs.free();
        self.bc_cuts.free();
        self.bc_dead.free();
        self.bc_names.free();
        self.body_spans.free();
        self.csteps.free();
    }
}

extend Ast {
    pub(package) const fn bc_removed_name(self: &Self, name: str) bool {
        return self.bc_names.len() != 0 && self.bc_names.binary_search(&fnv(name)).is_ok();
    }

    pub(package) fn written_span(self: &Self, b: NodeId) tok::Span {
        for i in 0..self.bc_cuts.len() {
            if self.bc_cuts[i].node == b {
                return self.bc_cuts[i].span;
            }
        }
        return self.at_const(b).span;
    }

    pub(package) fn settle_dead(self: &mut Self) {
        self.bc_dead.sort_by(
            |x: &tok::Span, y: &tok::Span| if x.start != y.start {
                x.start.cmp(&y.start)
            } else {
                y.end.cmp(&x.end)
            },
        );
        let mut w: usize = 0;
        for i in 0..self.bc_dead.len() {
            let s = self.bc_dead[i];
            if w == 0 || s.end > self.bc_dead[w - 1].end {
                self.bc_dead.set(w, s);
                w += 1;
            }
        }
        self.bc_dead.truncate(w);
    }

    pub(package) const fn bc_cut_at(self: &Self, id: NodeId, sp: tok::Span) bool {
        for i in 0..self.bc_cuts.len() {
            let c = self.bc_cuts[i];
            if c.node == id || c.span.start >= sp.start && c.span.end <= sp.end {
                return true;
            }
        }
        return false;
    }

    pub(package) fn new(token_count: usize) Ast {
        let mut a = Ast {
            nodes: SplitVec::<Node>::new(),
            ext: SplitVec::<NodeExt>::new(),
            children: SplitVec::<u32>::new(),
            b: BodyArena::new(),
            ilock_sem: psy::Semaphore::new(0),
            ilock_state: UnsafeCell::<u64>::new(0),
            ilock_owner: UnsafeCell::<usize>::new(0),
            ilock_depth: cell::Cell::<u32>::new(0),
            wl_sem: psy::Semaphore::new(0),
            wl_state: UnsafeCell::<u64>::new(0),
            resolutions: SplitVec::<DefId>::new(),
            types: SplitVec::<u32>::new(),
            pool: TypePool::new(),
        };
        a.nodes.reserve(token_count * 3 / 16);
        a.b.nodes.reserve(token_count * 3 / 4);
        a.children.reserve(token_count / 12);
        a.b.children.reserve(token_count / 6);
        a.nodes.push(Node { kind: NODE_NONE_KIND });
        return a;
    }

    pub(package) fn add(self: &mut Self, node: Node) NodeId {
        if self.sink_body {
            return self.b.nodes.push_idx(node) as NodeId | NODE_BODY;
        }
        return self.nodes.push_idx(node) as NodeId;
    }

    pub(package) fn add_ext(self: &mut Self, kind: NodeKind, span: tok::Span, data: NodeExt) NodeId {
        let sv = if self.sink_body {
            &mut self.b.ext
        } else {
            &mut self.ext
        };
        let x = sv.len() as u32;
        let name = switch kind {
            NODE_FUNCTION => data.function.name,
            NODE_STRUCT | NODE_ENUM => data.aggregate.name,
            NODE_INTERFACE => data.interface_def.name,
            NODE_GENERIC_PARAM => data.generic_param.name,
            _ => NODE_NONE,
        };
        sv.push(data);
        return self.add(Node { kind: kind, span: span, as_data: NodeAs { ext: ExtRef { name: name, at: x } } });
    }

    @always_inline
    pub(package) const fn in_body(id: NodeId) bool {
        return (id & NODE_BODY) != 0;
    }

    pub(package) const fn past_decls(self: &Self, id: NodeId) bool {
        return self.decl_end != 0 && !Ast::in_body(id) && id >= self.decl_end;
    }

    @always_inline
    pub(package) const fn nnodes(self: &Self) usize {
        return self.nodes.len() + self.b.nodes.len();
    }
    @always_inline
    pub(package) const fn nth_id(self: &Self, k: usize) NodeId {
        return Ast::nth_id_n(self.nodes.len(), k);
    }
    @always_inline
    pub(package) const fn nth_id_n(nb: usize, k: usize) NodeId {
        if k < nb {
            return k as NodeId;
        }
        return (k - nb) as NodeId | NODE_BODY;
    }
    @always_inline
    pub(package) const fn dense(self: &Self, id: NodeId) usize {
        if (id & NODE_BODY) != 0 {
            return self.nodes.len() + (id & NODE_BODY_MASK) as usize;
        }
        return id as usize;
    }
    pub(package) fn where_scope(self: &Self, w: usize, gp: NodeId, at: NodeId) u8 {
        let wb = *self.where_bounds.at(w);
        if self.resolution(self.at_const(wb.pred).as_data.where_predicate.ty) != gp {
            return WHERE_NONE;
        }
        let fd = self.at_const(wb.func);
        let gens = self.ext(wb.func).function.generics;
        for i in 0..gens.len {
            if self.list(gens)[i as usize] == gp {
                return WHERE_OWN;
            }
        }
        if at == NODE_NONE || !self.valid(at) {
            return WHERE_OUT;
        }
        let s = self.at_const(at).span.start;
        if fd.span.start <= s && s < fd.span.end {
            return WHERE_IN;
        }
        return WHERE_OUT;
    }

    @always_inline
    pub(package) const fn valid(self: &Self, id: NodeId) bool {
        if (id & NODE_BODY) != 0 {
            return (id & NODE_BODY_MASK) as usize < self.b.nodes.len();
        }
        return id as usize < self.nodes.len();
    }

    pub(package) const fn freeze_nodes(self: &mut Self) {
        self.nodes.freeze();
        self.ext.freeze();
        self.children.freeze();
        self.b.nodes.freeze();
        self.b.ext.freeze();
        self.b.children.freeze();
    }
    pub(package) fn thaw_nodes(self: &mut Self) {
        self.nodes.thaw();
        self.ext.thaw();
        self.children.thaw();
        self.b.nodes.thaw();
        self.b.ext.thaw();
        self.b.children.thaw();
    }
    pub(package) const fn freeze_resolutions(self: &mut Self) {
        self.resolutions.freeze();
        self.b.resolutions.freeze();
        self.types.freeze();
        self.b.types.freeze();
    }
    pub(package) fn thaw_resolutions(self: &mut Self) {
        self.resolutions.thaw();
        self.b.resolutions.thaw();
        self.types.thaw();
        self.b.types.thaw();
    }

    pub(package) fn span_of_node(self: &Self, id: NodeId) tok::Span {
        if self.valid(id) {
            return self.at_const(id).span;
        }
        if let Some(sp) = self.body_spans.get(&id) {
            return tok::Span::new((*sp >> 32) as u32, (*sp & 0xFFFFFFFFu64) as u32);
        }
        return tok::Span::new(0, 0);
    }

    /// Free the releasable body arena after saving spans needed post-release into `body_spans`.
    /// Any subsequent read of a `NODE_BODY` id aborts on bounds.
    pub(package) fn release_bodies(self: &mut Self) {
        if !self.b.released && self.b.nodes.len() != 0 {
            let nb = pick(self.decl_end != 0, self.decl_end as usize, self.nodes.len());
            for id in 0..nb {
                if self.at_const(id as NodeId).kind == NodeKind::NODE_FUNCTION {
                    let b = self.ext(id as NodeId).function.body;
                    if b != NODE_NONE && Ast::in_body(b) && self.valid(b) {
                        let bs = self.at_const(b).span;
                        self.body_spans.insert(b, bs.start as u64 << 32 | bs.end as u64);
                    }
                }
            }
            for i in 0..self.contracts.len() {
                let c = *self.contracts.at(i);
                if c.expr != NODE_NONE && Ast::in_body(c.expr) && self.valid(c.expr) {
                    let sp = self.at_const(c.expr).span;
                    self.body_spans.insert(c.expr, sp.start as u64 << 32 | sp.end as u64);
                }
                if c.owner != NODE_NONE && Ast::in_body(c.owner) && self.valid(c.owner) {
                    let sp = self.at_const(c.owner).span;
                    self.body_spans.insert(c.owner, sp.start as u64 << 32 | sp.end as u64);
                }
            }
            for i in 0..self.closure_facts.len() {
                let cid = self.closure_facts.at(i).node;
                if cid != NODE_NONE && Ast::in_body(cid) && self.valid(cid) {
                    let sp = self.at_const(cid).span;
                    self.body_spans.insert(cid, sp.start as u64 << 32 | sp.end as u64);
                }
            }
        }
        self.b.free();
        self.b = BodyArena::new();
        self.b.released = true;
        let mut w: usize = 0;
        for i in 0..self.seeds.len() {
            let sd = *self.seeds.at(i);
            if !Ast::in_body(sd.at) {
                self.seeds.set(w, sd);
                w += 1;
            }
        }
        self.seeds.truncate(w);
    }

    /// Drop transient typecheck/borrowck/lint tables and strip `NODE_BODY` entries from surviving
    /// side tables once a module's concrete bodies have been lowered and released.
    /// Deterministic: deduplicates and sorts `method_refs` by `(owner, callee.module, callee.node)`
    /// before shrinking retained containers to fit.
    pub(package) fn compact_closed(self: &mut Self) {
        // Release transient analysis, lint, closure, and obligation tables no longer read post-lowering.
        self.scratch = Vector::<u32>::new();
        self.tlog = Vector::<u64>::new();
        self.simp_cands = Vector::<SimpCand>::new();
        self.simp_errs = Vector::<u32>::new();
        self.last_use = Vector::<NodeId>::new();
        self.closure_facts = Vector::<ClosureFact>::new();
        self.cap_facts = Vector::<CapFact>::new();
        self.closure_lts = Vector::<u64>::new();
        self.closure_at = Map::<u32, u32>::new();
        self.free_touched = Vector::<u64>::new();
        self.used = Vector::<TypeId>::new();
        self.used_inst = Vector::<u32>::new();
        self.used_bits = Vector::<u64>::new();
        self.used_spec = Vector::<u64>::new();
        self.checked_index = Set::<u32>::new();
        self.bare_taken = Set::<u32>::new();
        self.feature_calls = Vector::<FeatureCall>::new();
        self.feature_rows = Vector::<FeatureRow>::new();
        self.unsafe_lints = Vector::<UnsafeLint>::new();
        self.unsafe_e0507_used = Vector::<u32>::new();
        self.parfor_disjoint_fails = Vector::<ParforDisjointFail>::new();
        self.proj_obs = Vector::<ProjOb>::new();
        self.ob_seen = Map::<u32, u32>::new();
        self.frame_uses = Vector::<FrameUse>::new();
        self.frame_at = Map::<u32, u32>::new();
        self.dmd_uses = Vector::<ProjOb>::new();
        self.ob_guards = Vector::<GuardEnt>::new();
        self.call_lts = Vector::<u64>::new();
        self.call_lt_at = Map::<u64, u32>::new();
        self.ghost_refs = Vector::<u64>::new();
        self.ghost_types = Vector::<u64>::new();
        // When `BodyArena` is already freed, filter `NODE_BODY` entries out of retained side maps/vectors.
        if self.b.released {
            if self.contracts.len() == 0 {
                self.body_spans = Map::<u32, u64>::new();
            } else if self.body_spans.len() != 0 {
                let mut bs = Map::<u32, u64>::new();
                for i in 0..self.contracts.len() {
                    let c = *self.contracts.at(i);
                    if c.expr != NODE_NONE && Ast::in_body(c.expr) {
                        if let Some(v) = self.body_spans.get(&c.expr) {
                            bs.insert(c.expr, *v);
                        }
                    }
                    if c.owner != NODE_NONE && Ast::in_body(c.owner) {
                        if let Some(v) = self.body_spans.get(&c.owner) {
                            bs.insert(c.owner, *v);
                        }
                    }
                }
                self.body_spans = bs;
            }
            let mut ci = Map::<u32, u64>::new();
            for k in self.call_info.keys() {
                if !Ast::in_body(*k) {
                    ci.insert(*k, *self.call_info.get(k).unwrap());
                }
            }
            self.call_info = ci;
            let mut om = Map::<u32, u64>::new();
            for k in self.op_method.keys() {
                if !Ast::in_body(*k) {
                    om.insert(*k, *self.op_method.get(k).unwrap());
                }
            }
            self.op_method = om;
            let mut pv = Map::<u32, u64>::new();
            for k in self.pat_vals.keys() {
                if !Ast::in_body(*k) {
                    pv.insert(*k, *self.pat_vals.get(k).unwrap());
                }
            }
            self.pat_vals = pv;
            let mut mk = Vector::<MonoUse>::new();
            let mut m_max: usize = 0;
            for i in 0..self.mono.len() {
                let u = *self.mono.at(i);
                if !Ast::in_body(u.node) && u.node as usize < self.mono_at.len() && self.mono_at[u.node as usize] == i as u32 + 1 {
                    self.mono_at[u.node as usize] = mk.len() as u32 + 1;
                    if u.node as usize + 1 > m_max {
                        m_max = u.node as usize + 1;
                    }
                    mk.push(u);
                }
            }
            self.mono = mk;
            if self.mono.len() == 0 {
                self.mono_at = Vector::<u32>::new();
            } else {
                self.mono.shrink_to_fit();
                self.mono_at.truncate(m_max);
                self.mono_at.shrink_to_fit();
            }
            let mut dk = Vector::<DynUse>::new();
            let mut d_max: usize = 0;
            for i in 0..self.dyn_uses.len() {
                let u = *self.dyn_uses.at(i);
                if !Ast::in_body(u.node) && u.node as usize < self.dyn_at.len() && self.dyn_at[u.node as usize] == i as u32 + 1 {
                    self.dyn_at[u.node as usize] = dk.len() as u32 + 1;
                    if u.node as usize + 1 > d_max {
                        d_max = u.node as usize + 1;
                    }
                    dk.push(u);
                }
            }
            self.dyn_uses = dk;
            if self.dyn_uses.len() == 0 {
                self.dyn_at = Vector::<u32>::new();
            } else {
                self.dyn_uses.shrink_to_fit();
                self.dyn_at.truncate(d_max);
                self.dyn_at.shrink_to_fit();
            }
            let mut rk = Vector::<DerefUse>::new();
            let mut r_max: usize = 0;
            for i in 0..self.deref_uses.len() {
                let u = *self.deref_uses.at(i);
                if !Ast::in_body(u.node) && u.node as usize < self.deref_at.len() && self.deref_at[u.node as usize] == i as u32 + 1 {
                    self.deref_at[u.node as usize] = rk.len() as u32 + 1;
                    if u.node as usize + 1 > r_max {
                        r_max = u.node as usize + 1;
                    }
                    rk.push(u);
                }
            }
            self.deref_uses = rk;
            if self.deref_uses.len() == 0 {
                self.deref_at = Vector::<u32>::new();
            } else {
                self.deref_uses.shrink_to_fit();
                self.deref_at.truncate(r_max);
                self.deref_at.shrink_to_fit();
            }
            let mut ck = Vector::<CoerceUse>::new();
            let mut cm = Map::<u32, u32>::new();
            for i in 0..self.coerces.len() {
                let u = *self.coerces.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.coerce_at.get(&u.node) {
                        if *p == i as u32 {
                            cm.insert(u.node, ck.len() as u32);
                            ck.push(u);
                        }
                    }
                }
            }
            self.coerces = ck;
            self.coerce_at = cm;
            let mut bk = Vector::<BoundCall>::new();
            let mut bm = Map::<u32, u32>::new();
            for i in 0..self.bound_calls.len() {
                let u = *self.bound_calls.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.bound_call_at.get(&u.node) {
                        if *p == i as u32 {
                            bm.insert(u.node, bk.len() as u32);
                            bk.push(u);
                        }
                    }
                }
            }
            self.bound_calls = bk;
            self.bound_call_at = bm;
            let mut sk = Vector::<SeqPatUse>::new();
            let mut sm = Map::<u32, u32>::new();
            for i in 0..self.seq_pats.len() {
                let u = *self.seq_pats.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.seq_pat_at.get(&u.node) {
                        if *p == i as u32 {
                            sm.insert(u.node, sk.len() as u32);
                            sk.push(u);
                        }
                    }
                }
            }
            self.seq_pats = sk;
            self.seq_pat_at = sm;
            let mut mvk = Vector::<MatchViewUse>::new();
            let mut mvm = Map::<u32, u32>::new();
            for i in 0..self.match_views.len() {
                let u = *self.match_views.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.match_view_at.get(&u.node) {
                        if *p == i as u32 {
                            mvm.insert(u.node, mvk.len() as u32);
                            mvk.push(u);
                        }
                    }
                }
            }
            self.match_views = mvk;
            self.match_view_at = mvm;
            let mut wk = Vector::<WideLit>::new();
            for i in 0..self.wide_lits.len() {
                let u = *self.wide_lits.at(i);
                if !Ast::in_body(u.node) {
                    wk.push(u);
                }
            }
            self.wide_lits = wk;
            self.coerces.shrink_to_fit();
            self.bound_calls.shrink_to_fit();
            self.seq_pats.shrink_to_fit();
            self.match_views.shrink_to_fit();
            self.wide_lits.shrink_to_fit();
        }
        // Shrink retained declaration tables and canonically sort+deduplicate `method_refs`.
        self.attrs.shrink_to_fit();
        self.attr_vals.shrink_to_fit();
        self.metas.shrink_to_fit();
        self.custom_attrs.shrink_to_fit();
        self.lifetime_decls.shrink_to_fit();
        self.where_bounds.shrink_to_fit();
        self.contracts.shrink_to_fit();
        self.seeds.shrink_to_fit();
        if self.method_refs.len() > 1 {
            self.method_refs.sort_by(
                |a: &MethodRef, b: &MethodRef| {
                    if a.owner != b.owner {
                        return pick(a.owner < b.owner, -1, 1);
                    }
                    if a.callee.module != b.callee.module {
                        return pick(a.callee.module < b.callee.module, -1, 1);
                    }
                    if a.callee.node != b.callee.node {
                        return pick(a.callee.node < b.callee.node, -1, 1);
                    }
                    return 0;
                },
            );
            let mut mw: usize = 1;
            for i in 1..self.method_refs.len() {
                let prev = *self.method_refs.at(mw - 1);
                let cur = *self.method_refs.at(i);
                if cur.owner != prev.owner || cur.callee.module != prev.callee.module || cur.callee.node != prev.callee.node {
                    self.method_refs.set(mw, cur);
                    mw += 1;
                }
            }
            self.method_refs.truncate(mw);
        }
        self.method_refs.shrink_to_fit();
        self.nodes.shrink_to_fit();
        self.ext.shrink_to_fit();
        self.children.shrink_to_fit();
        self.resolutions.shrink_to_fit();
        self.types.shrink_to_fit();
    }

    pub(package) fn repack_small(self: &mut Self) {
        self.nodes.repack_small();
        self.ext.repack_small();
        self.children.repack_small();
        self.resolutions.repack_small();
        self.types.repack_small();
        repack_small_vec(&mut self.mono);
        repack_small_vec(&mut self.mono_at);
        repack_small_vec(&mut self.method_refs);
        repack_small_vec(&mut self.wide_lits);
        repack_small_vec(&mut self.coerces);
        repack_small_vec(&mut self.bound_calls);
        repack_small_vec(&mut self.seq_pats);
        repack_small_vec(&mut self.match_views);
        repack_small_vec(&mut self.dyn_uses);
        repack_small_vec(&mut self.dyn_at);
        repack_small_vec(&mut self.deref_uses);
        repack_small_vec(&mut self.deref_at);
        repack_small_vec(&mut self.attrs);
        repack_small_vec(&mut self.attr_vals);
        repack_small_vec(&mut self.metas);
        repack_small_vec(&mut self.custom_attrs);
        repack_small_vec(&mut self.lifetime_decls);
        repack_small_vec(&mut self.where_bounds);
        repack_small_vec(&mut self.contracts);
        repack_small_vec(&mut self.assert_fns);
        repack_small_vec(&mut self.seeds);
        repack_small_vec(&mut self.gen_field_refs);
        repack_small_vec(&mut self.gen_method_refs);
        repack_small_vec(&mut self.annotated_queries);
        repack_small_vec(&mut self.soa_col_projs);
        repack_small_vec(&mut self.soa_elems);
        repack_small_vec(&mut self.soa_fors);
        repack_small_vec(&mut self.caller_loc_calls);
        repack_small_vec(&mut self.mono_live);
        repack_small_map(&mut self.coerce_at);
        repack_small_map(&mut self.bound_call_at);
        repack_small_map(&mut self.seq_pat_at);
        repack_small_map(&mut self.match_view_at);
        repack_small_map(&mut self.attr_ix);
        repack_small_map(&mut self.lifetime_at);
        repack_small_map(&mut self.member_of);
        repack_small_map(&mut self.ghost_at);
        repack_small_map(&mut self.ghost_field);
        repack_small_map(&mut self.contract_at);
        repack_small_map(&mut self.call_info);
        repack_small_map(&mut self.path_bindings);
        repack_small_map(&mut self.op_method);
        repack_small_map(&mut self.pat_vals);
        repack_small_map(&mut self.body_spans);
    }

    pub(package) fn release_all(self: &mut Self) {
        let old = replace(self, Ast::new(0));
        self.nodes.clear();
        self.b.released = true;
        self.module = old.module;
        self.root = old.root;
        self.decl_end = old.decl_end;
        self.names_vectors = old.names_vectors;
        self.sink_body = old.sink_body;
        self.has_c_value = old.has_c_value;
        self.has_member_pins = old.has_member_pins;
        self.has_gen_syntax = old.has_gen_syntax;
        self.sugar_marks = old.sugar_marks;
        self.hir_base = old.hir_base;
        self.hir_body = old.hir_body;
    }

    pub(package) fn release_body_facts(self: &mut Self) {
        assert(
            self.b.released && !self.call_info_rel.on && !self.mono_rel.on,
            "body facts release once, after the bodies",
        );
        let mut ci = Map::<u32, u64>::new();
        for k in self.call_info.keys() {
            if !Ast::in_body(*k) {
                ci.insert(*k, *self.call_info.get(k).unwrap());
            }
        }
        self.call_info_rel = Released { on: true, pre: self.call_info.len() as u32, post: ci.len() as u32 };
        self.call_info = ci;
        let mut kept = Vector::<MonoUse>::new();
        for i in 0..self.mono.len() {
            let u = *self.mono.at(i);
            if Ast::in_body(u.node) {
                for k in 0..u.n {
                    self.mono_live.push(u.args[k as usize]);
                }
                continue;
            }
            if self.mono_at[u.node as usize] == i as u32 + 1 {
                self.mono_at[u.node as usize] = kept.len() as u32 + 1;
            }
            kept.push(u);
        }
        self.mono_live.sort();
        let mut w: usize = 0;
        for i in 0..self.mono_live.len() {
            if w == 0 || self.mono_live[w - 1] != self.mono_live[i] {
                self.mono_live.set(w, self.mono_live[i]);
                w += 1;
            }
        }
        self.mono_live.truncate(w);
        self.mono_rel = Released { on: true, pre: self.mono.len() as u32, post: kept.len() as u32 };
        self.mono = kept;
    }

    pub(package) fn release_checked_tables(self: &mut Self) {
        assert(!self.method_refs_rel.on && !self.seeds_rel.on, "the checked tables release once");
        self.method_refs_rel = Released { on: true, pre: self.method_refs.len() as u32, post: 0 };
        self.method_refs = Vector::<MethodRef>::new();
        self.seeds_rel = Released { on: true, pre: self.seeds.len() as u32, post: 0 };
        self.seeds = Vector::<Seed>::new();
        self.scratch = Vector::<u32>::new();
        self.tlog = Vector::<u64>::new();
        self.simp_cands = Vector::<SimpCand>::new();
        self.simp_errs = Vector::<u32>::new();
        self.last_use = Vector::<NodeId>::new();
        self.checked_index = Set::<u32>::new();
        self.bare_taken = Set::<u32>::new();
        self.feature_calls = Vector::<FeatureCall>::new();
        self.feature_rows = Vector::<FeatureRow>::new();
        self.unsafe_lints = Vector::<UnsafeLint>::new();
        self.unsafe_e0507_used = Vector::<u32>::new();
        self.parfor_disjoint_fails = Vector::<ParforDisjointFail>::new();
        self.proj_obs = Vector::<ProjOb>::new();
        self.ob_seen = Map::<u32, u32>::new();
        self.frame_uses = Vector::<FrameUse>::new();
        self.frame_at = Map::<u32, u32>::new();
        self.dmd_uses = Vector::<ProjOb>::new();
        self.ob_guards = Vector::<GuardEnt>::new();
        self.call_lts = Vector::<u64>::new();
        self.call_lt_at = Map::<u64, u32>::new();
        self.bc_sites = Vector::<NodeId>::new();
        self.bc_errs = Vector::<BcErr>::new();
        self.bc_cuts = Vector::<BcCut>::new();
        self.bc_names = Vector::<u64>::new();
    }

    pub(package) fn call_info_of(self: &Self, n: NodeId) Option<u64> {
        assert(!self.call_info_rel.on || !Ast::in_body(n), "call_info of a released body node");
        return switch self.call_info.get(&n) {
            Some(v) => Some(*v),
            None => Option::<u64>::None,
        };
    }

    pub(package) fn set_call_info(self: &mut Self, n: NodeId, v: u64) {
        assert(!self.call_info_rel.on, "call_info is released");
        self.call_info.insert(n, v);
    }

    pub(package) fn method_refs_live(self: &Self) &Vector<MethodRef> {
        assert(!self.method_refs_rel.on, "method_refs is released");
        return &self.method_refs;
    }

    pub(package) fn push_method_ref(self: &mut Self, r: MethodRef) {
        assert(!self.method_refs_rel.on, "method_refs is released");
        self.method_refs.push(r);
    }

    pub(package) const fn mark(self: &Self) u32 {
        return self.scratch.len() as u32;
    }
    pub(package) fn push(self: &mut Self, id: NodeId) {
        self.scratch.push(id);
    }

    @always_inline
    pub(package) fn commit(self: &mut Self, mark: u32) NodeList {
        let need = self.scratch.len() - mark as usize;
        let list = if self.sink_body {
            let start = self.b.children.run_start(need, 0);
            for i in mark as usize..self.scratch.len() {
                self.b.children.push(self.scratch[i]);
            }
            NodeList { start: start as u32 | NODE_BODY, len: need as u32 }
        } else {
            let start = self.children.run_start(need, 0);
            for i in mark as usize..self.scratch.len() {
                self.children.push(self.scratch[i]);
            }
            NodeList { start: start as u32, len: need as u32 }
        };
        self.scratch.truncate(mark as usize);
        return list;
    }

    pub(package) fn init_resolutions(self: &mut Self) {
        self.resolutions.reset_default(self.nodes.len());
        self.b.resolutions.reset_default(self.b.nodes.len());
        assert(!self.seeds_rel.on, "seeds is released");
        for i in 0..self.seeds.len() {
            let sd = *self.seeds.at(i);
            self.set_resolution_def(sd.at, sd.def);
        }
        self.closure_lts.clear();
        self.ghost_refs.clear();
        self.ghost_types.clear();
    }

    pub(package) fn grow_resolutions(self: &mut Self) {
        while self.resolutions.len() < self.nodes.len() {
            self.resolutions.push(DefId { module: 0, node: NODE_NONE });
        }
        while self.b.resolutions.len() < self.b.nodes.len() {
            self.b.resolutions.push(DefId { module: 0, node: NODE_NONE });
        }
    }

    pub(package) fn grow_sidetables(self: &mut Self) {
        self.grow_resolutions();
        while self.types.len() < self.nodes.len() {
            self.types.push(TYPE_NONE);
        }
        while self.b.types.len() < self.b.nodes.len() {
            self.b.types.push(TYPE_NONE);
        }
    }

    pub(package) fn init_types(self: &mut Self) {
        let pinned = self.types.frozen();
        self.types.clear();
        self.b.types.clear();
        self.types.resize_default(self.nodes.len());
        self.b.types.resize_default(self.b.nodes.len());
        if pinned {
            self.types.freeze();
            self.b.types.freeze();
        }
        self.closure_facts.clear();
        self.cap_facts.clear();
        self.closure_at.clear();
        self.free_touched.clear();
        self.pool.clear();
        self.used.clear();
        self.used_inst.clear();
        self.used_bits.clear();
        self.used_spec.clear();
        self.proj_obs.clear();
        self.ob_seen.clear();
        self.dmd_uses.clear();
        self.method_refs.clear();
        self.wide_lits.clear();
        if self.gt.p == null {
            self.pool.seed();
        }
    }

    /// Canonicalize `t` through a zeroed union copying only the active arm so byte-wise equality
    /// and hashing never observe uninitialized union padding.
    pub(package) const fn ty_canon(t: &Ty) Ty {
        let mut c = Ty {
            kind: t.kind,
            qualifier: t.qualifier,
            concrete: t.concrete,
            module: t.module,
            as_data: TyAs { value: 0 },
        };
        if t.kind == TypeKind::TYPE_CONST {
            c.as_data.value = t.as_data.value;
        } else if t.has_pat() {
            c.as_data.pat = t.as_data.pat;
        } else if t.arr_like() || t.kind == TypeKind::TYPE_PATTERN {
            c.as_data.arr = t.as_data.arr;
        } else if t.kind == TypeKind::TYPE_FIELD_PROJECTION {
            c.as_data.proj = t.as_data.proj;
        } else if t.fn_sig() || t.fn_inst() {
            c.as_data.fnp = t.as_data.fnp;
        } else if t.kind != TypeKind::TYPE_ERROR && t.kind != TypeKind::TYPE_NEVER {
            c.as_data.decl = t.as_data.decl;
        }
        return c;
    }

    pub(package) fn itok() usize {
        let c = (unsafe sc_runtime::sc_rt_tls_get()) as usize;
        if c == 0 {
            return 1;
        }
        return c;
    }

    @noinline
    fn lock_state_enter_slow(state: *mut u64, sem: &psy::Semaphore) {
        loop {
            let s = unsafe atomic::load_u64(state, 0);
            if (s & 1) == 0 {
                if unsafe atomic::cas_u64(state, s, s | 1, true, 1, 0) {
                    return;
                }
                continue;
            }
            if unsafe atomic::cas_u64(state, s, s + 2, true, 0, 0) {
                sem.acquire_masked();
            }
        }
    }

    @noinline
    fn lock_state_leave_slow(state: *mut u64, sem: &psy::Semaphore) {
        loop {
            let s = unsafe atomic::load_u64(state, 0);
            if s == 1 {
                if unsafe atomic::cas_u64(state, 1, 0, true, 2, 0) {
                    return;
                }
                continue;
            }
            if unsafe atomic::cas_u64(state, s, s - 3, true, 2, 0) {
                sem.release();
                return;
            }
        }
    }

    fn ilock_enter(self: &Self) {
        if !self.ilock_on {
            return;
        }
        let tok = Ast::itok();
        if unsafe atomic::load_usize(self.ilock_owner.get(), 0) == tok {
            self.ilock_depth.set(self.ilock_depth.get() + 1);
            return;
        }
        if !unsafe atomic::cas_u64(self.ilock_state.get(), 0, 1, false, 1, 0) {
            Ast::lock_state_enter_slow(self.ilock_state.get(), &self.ilock_sem);
        }
        unsafe atomic::store_usize(self.ilock_owner.get(), tok, 0);
        self.ilock_depth.set(1);
    }

    fn ilock_leave(self: &Self) {
        if !self.ilock_on {
            return;
        }
        self.ilock_depth.set(self.ilock_depth.get() - 1);
        if self.ilock_depth.get() == 0 {
            unsafe atomic::store_usize(self.ilock_owner.get(), 0, 0);
            if !unsafe atomic::cas_u64(self.ilock_state.get(), 1, 0, false, 2, 0) {
                Ast::lock_state_leave_slow(self.ilock_state.get(), &self.ilock_sem);
            }
        }
    }

    pub(package) fn wl_enter(self: &mut Self) {
        if !unsafe atomic::cas_u64(self.wl_state.get(), 0, 1, false, 1, 0) {
            Ast::lock_state_enter_slow(self.wl_state.get(), &self.wl_sem);
        }
        unsafe atomic::store_usize(&mut self.wl_owner, Ast::itok(), 0);
    }

    pub(package) fn wl_leave(self: &mut Self) {
        unsafe atomic::store_usize(&mut self.wl_owner, 0, 0);
        if !unsafe atomic::cas_u64(self.wl_state.get(), 1, 0, false, 2, 0) {
            Ast::lock_state_leave_slow(self.wl_state.get(), &self.wl_sem);
        }
    }

    pub(package) fn wl_wait(self: &mut Self) {
        unsafe atomic::add_i32(&mut self.wl_want, 1, 3);
        self.wl_enter();
        unsafe atomic::sub_i32(&mut self.wl_want, 1, 3);
    }

    /// Hand off the module write lock when the constant engine waits (`wl_want > 0`), yielding so
    /// the woken engine acquires the lock before this checker re-enters.
    pub(package) fn wl_yield(self: &mut Self) {
        if unsafe atomic::load_i32(&self.wl_want, 1) == 0 || !self.wl_held() {
            return;
        }
        self.wl_leave();
        for _ in 0..WL_SPIN {
            if unsafe atomic::load_i32(&self.wl_want, 1) == 0 || unsafe atomic::load_usize(&self.wl_owner, 1) != 0 {
                break;
            }
            prt::yield_now();
        }
        self.wl_enter();
    }

    pub(package) fn wl_held(self: &Self) bool {
        return unsafe atomic::load_usize(&self.wl_owner, 0) == Ast::itok();
    }

    pub(package) fn publish_step(self: &mut Self, s: ConstStep) {
        self.ilock_enter();
        self.csteps.push(s);
        unsafe atomic::store_usize(&mut self.csteps_n, self.csteps.len(), 2);
        self.ilock_leave();
    }

    pub(package) fn clear_steps(self: &mut Self) {
        self.ilock_enter();
        self.csteps.clear();
        unsafe atomic::store_usize(&mut self.csteps_n, 0, 2);
        self.ilock_leave();
    }

    pub(package) fn steps_of(self: &mut Self, owner: NodeId, out: &mut Vector<ConstStep>) {
        out.clear();
        if unsafe atomic::load_usize(&self.csteps_n, 1) == 0 {
            return;
        }
        self.ilock_enter();
        for i in 0..self.csteps.len() {
            if self.csteps.at(i).owner == owner {
                out.push(*self.csteps.at(i));
            }
        }
        self.ilock_leave();
    }

    @always_inline
    pub(package) const fn gt_ref(self: &Self) Option<&TypePool> {
        if self.gt.p == null {
            return None;
        }
        return Some(unsafe &*self.gt.p);
    }

    @always_inline
    pub(package) const fn gt_mut(self: &mut Self) Option<&mut TypePool> {
        if self.gt.p == null {
            return None;
        }
        return Some(unsafe &mut *self.gt.p);
    }

    const fn ty_has_prov(t: &Ty) bool {
        if t.has_pat() && (t.pat() & TYPE_PROV) != 0 {
            return true;
        }
        let k = t.kind;
        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            return (t.as_data.elem & TYPE_PROV) != 0;
        }
        if t.arr_like() || k == TypeKind::TYPE_PATTERN {
            if (t.as_data.arr.elem & TYPE_PROV) != 0 {
                return true;
            }
            if (t.arr_sym() || k == TypeKind::TYPE_SIMD || k == TypeKind::TYPE_MASK || k == TypeKind::TYPE_PATTERN) && (t.as_data.arr.len & TYPE_PROV) != 0 {
                return true;
            }
            return false;
        }
        if k == TypeKind::TYPE_INSTANCE || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_DYN {
            let r = t.rec();
            return r != NO_REC && (r & TYPE_PROV) != 0;
        }
        if k == TypeKind::TYPE_CONST_EXPR {
            return (t.as_data.inst & TYPE_PROV) != 0;
        }
        return false;
    }

    fn try_find_global_ty(self: &Self, t: &Ty) i64 {
        let go = self.gt_ref();
        if go.is_none() {
            return -1;
        }
        let g = go.unwrap();
        if g.open || Ast::ty_has_prov(t) {
            return -1;
        }
        let mut nt = Ast::ty_canon(t);
        nt.concrete = self.tc_decide(*t);
        let hit = g.find_ty(&nt);
        if hit < 0 {
            return -1;
        }
        let w = hit as usize >> 6;
        if w >= self.used_bits.len() {
            return -1;
        }
        let word = unsafe atomic::load_u64(self.used_bits.as_ptr() + w, 0);
        if (word & 1u64 << (hit & 63) as u64) == 0 {
            return -1;
        }
        return hit;
    }

    pub(package) fn intern_type(self: &mut Self, t: Ty) TypeId {
        if self.ilock_on {
            let k = t.kind;
            if (k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE) && t.as_data.elem == TYPE_ERROR || t.arr_like() && (t.as_data.arr.elem == TYPE_ERROR || t.arr_sym() && t.as_data.arr.len == TYPE_ERROR) {
                return TYPE_ERROR;
            }
            let hit = self.try_find_global_ty(&t);
            if hit >= 0 {
                if unsafe TS_ON {
                    ts_add(TS_INTERN, 1);
                }
                return hit as TypeId;
            }
        }
        self.ilock_enter();
        let r = self.intern_type_i(t);
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_const_lin(self: &mut Self, l: &ConstLin) TypeId {
        self.ilock_enter();
        let r = self.intern_const_lin_i(l);
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_instance(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        if self.ilock_on {
            if let Some(g) = self.gt_ref() {
                if !g.open {
                    let mut m = args.len();
                    if m > 8 {
                        m = 8;
                    }
                    let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
                    let mut prov = false;
                    for j in 0..m {
                        let a = args[j];
                        if a == TYPE_ERROR {
                            return TYPE_ERROR;
                        }
                        if (a & TYPE_PROV) != 0 {
                            prov = true;
                        }
                        it.args[j] = a;
                    }
                    if !prov {
                        let v = g.vec_of(module, decl, args);
                        if v.kind != TypeKind::TYPE_ERROR {
                            let hit = self.try_find_global_ty(&v);
                            if hit >= 0 {
                                if unsafe TS_ON {
                                    ts_add(TS_INTERN, 1);
                                }
                                return hit as TypeId;
                            }
                        } else {
                            let idx = g.find_inst(&it);
                            if idx >= 0 {
                                let ty = Ty { kind: TYPE_INSTANCE, module: module, as_data: TyAs { inst: idx as u32 } };
                                let hit = self.try_find_global_ty(&ty);
                                if hit >= 0 {
                                    if unsafe TS_ON {
                                        ts_add(TS_INST, 1);
                                        ts_add(TS_INTERN, 1);
                                    }
                                    return hit as TypeId;
                                }
                            }
                        }
                    }
                }
            }
        }
        self.ilock_enter();
        let r = self.intern_instance_i(module, decl, args);
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_dyn(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId, qual: u8) TypeId {
        if self.ilock_on && decl != NODE_NONE {
            if let Some(g) = self.gt_ref() {
                if !g.open {
                    let mut m = args.len();
                    if m > 8 {
                        m = 8;
                    }
                    let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
                    let mut prov = false;
                    for j in 0..m {
                        let a = args[j];
                        if a == TYPE_ERROR {
                            return TYPE_ERROR;
                        }
                        if (a & TYPE_PROV) != 0 {
                            prov = true;
                        }
                        it.args[j] = a;
                    }
                    if !prov {
                        let idx = g.find_inst(&it);
                        if idx >= 0 {
                            let ty = Ty {
                                kind: TYPE_DYN,
                                qualifier: qual,
                                module: module,
                                as_data: TyAs { inst: idx as u32 },
                            };
                            let hit = self.try_find_global_ty(&ty);
                            if hit >= 0 {
                                if unsafe TS_ON {
                                    ts_add(TS_INST, 1);
                                    ts_add(TS_INTERN, 1);
                                }
                                return hit as TypeId;
                            }
                        }
                    }
                }
            }
        }
        self.ilock_enter();
        let r = self.intern_dyn_i(module, decl, args, qual);
        self.ilock_leave();
        return r;
    }

    pub(package) const fn used_mark(self: &Self) u64 {
        return self.used.len() as u64 << 32 | self.used_inst.len() as u64;
    }

    /// Roll back `used` entries recorded by a speculative stage; provisional ids stay in `pool`
    /// and are marked in `used_spec` so a subsequent real intern re-records them.
    pub(package) fn used_rollback(self: &mut Self, mark: u64) {
        let n0 = (mark >> 32) as usize;
        for i in n0..self.used.len() {
            let id = self.used[i];
            let k = (id & TYPE_PROV_MASK) as usize;
            if (id & TYPE_PROV) == 0 {
                self.used_bits[k / 64] = self.used_bits[k / 64] & ~(1u64 << (k % 64) as u64);
                continue;
            }
            while k / 64 >= self.used_spec.len() {
                self.used_spec.push(0);
            }
            self.used_spec[k / 64] = self.used_spec[k / 64] | 1u64 << (k % 64) as u64;
        }
        self.used.truncate(n0);
        self.used_inst.truncate((mark & 0xFFFFFFFF) as usize);
    }

    const fn spec_take(self: &mut Self, id: TypeId) bool {
        let k = (id & TYPE_PROV_MASK) as usize;
        if k / 64 >= self.used_spec.len() || (self.used_spec[k / 64] >> (k % 64) as u64 & 1) == 0 {
            return false;
        }
        self.used_spec[k / 64] = self.used_spec[k / 64] & ~(1u64 << (k % 64) as u64);
        return true;
    }

    fn mark_used(self: &mut Self, id: TypeId) {
        let w = (id >> 6) as usize;
        if w >= self.used_bits.len() {
            self.used_bits.resize_default(w + 1);
        }
        let bit = 1u64 << (id & 63) as u64;
        if (self.used_bits[w] & bit) != 0 {
            return;
        }
        unsafe atomic::store_u64(self.used_bits.as_mut_ptr() + w, self.used_bits[w] | bit, 0);
        self.used.push(id);
        if let Some(g) = self.gt_ref() {
            let y = *g.at(id as usize);
            if y.kind == TypeKind::TYPE_INSTANCE {
                self.used_inst.push(y.as_data.inst);
            }
        }
    }

    // Intern `t` into `gt` (when open or already present) or into this module's provisional pool
    // (`TYPE_PROV`); `TYPE_ERROR` absorbs parent constructors.
    fn intern_type_i(self: &mut Self, t: Ty) TypeId {
        let k = t.kind;
        if (k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE) && t.as_data.elem == TYPE_ERROR || t.arr_like() && (t.as_data.arr.elem == TYPE_ERROR || t.arr_sym() && t.as_data.arr.len == TYPE_ERROR) {
            return TYPE_ERROR;
        }
        let mut nt = Ast::ty_canon(&t);
        nt.concrete = self.tc_decide(t);
        if unsafe TS_ON {
            ts_add(TS_INTERN, 1);
        }
        let mut hit: i64 = -1;
        let mut opened: i64 = -1;
        if let Some(g) = self.gt_mut() {
            hit = g.find_ty(&nt);
            if hit < 0 && g.open {
                opened = g.insert_ty(nt);
            }
        } else {
            return self.pool.insert_ty(nt);
        }
        if hit >= 0 {
            self.mark_used(hit as TypeId);
            return hit as TypeId;
        }
        if opened >= 0 {
            self.mark_used(opened as TypeId);
            return opened as TypeId;
        }
        let before = self.pool.len();
        let id = self.pool.insert_ty(nt) | TYPE_PROV;
        if self.pool.len() != before || self.used_spec.len() != 0 && self.spec_take(id) {
            self.used.push(id);
            if nt.kind == TypeKind::TYPE_INSTANCE {
                self.used_inst.push(nt.as_data.inst);
            }
        }
        return id;
    }

    fn intern_const_lin_i(self: &mut Self, l: &ConstLin) TypeId {
        let mut nz: i32 = 0;
        for i in 0..l.n {
            if !l.c[i as usize].is_zero() {
                nz = nz + 1;
            }
        }
        if nz == 0 {
            return self.const_value(cval_bits(l.value()), l.to);
        }
        let mut ci: u32 = 0;
        let mut prov = false;
        if let Some(g) = self.gt_mut() {
            let hit = g.find_clin(l);
            if hit >= 0 {
                ci = hit as u32;
            } else if g.open {
                ci = g.insert_clin(l);
            } else {
                prov = true;
            }
        } else {
            ci = self.pool.insert_clin(l);
        }
        if prov {
            ci = self.pool.insert_clin(l) | TYPE_PROV;
        }
        return self.intern_type(Ty { kind: TYPE_CONST_EXPR, module: 0, as_data: TyAs { inst: ci } });
    }

    pub(package) const fn const_lin_at(self: &Self, i: u32) &ConstLin {
        if (i & TYPE_PROV) == 0 {
            if let Some(g) = self.gt_ref() {
                return g.const_lin_at(i as usize);
            }
        }
        return self.pool.const_lin_at((i & TYPE_PROV_MASK) as usize);
    }

    pub(package) const fn wide_lit_of(self: &Self, id: NodeId) i64 {
        for i in 0..self.wide_lits.len() {
            if self.wide_lits.at(i).node == id {
                return i as i64;
            }
        }
        return 0 - 1;
    }

    fn intern_instance_i(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        if rec_has_error(&it) {
            return TYPE_ERROR;
        }
        if let Some(g) = self.gt_ref() {
            let v = g.vec_of(module, decl, args);
            if v.kind != TypeKind::TYPE_ERROR {
                return self.intern_type(v);
            }
        }
        if unsafe TS_ON {
            ts_add(TS_INST, 1);
        }
        let idx = self.intern_rec(&it);
        return self.intern_type(Ty { kind: TYPE_INSTANCE, module: module, as_data: TyAs { inst: idx } });
    }

    fn intern_rec(self: &mut Self, it: &TyInstance) u32 {
        if let Some(g) = self.gt_mut() {
            let hit = g.find_inst(it);
            if hit >= 0 {
                return hit as u32;
            }
            if g.open {
                return g.insert_inst(it);
            }
        } else {
            return self.pool.insert_inst(it);
        }
        return self.pool.insert_inst(it) | TYPE_PROV;
    }

    pub(package) fn intern_fn_sig(self: &mut Self, slots: []TypeId, nret: u32, np: u32, is_move: bool, lts: u64) TypeId {
        let q = pick(is_move, FN_SIG | FN_MOVE, FN_SIG);
        self.ilock_enter();
        let r = self.intern_sig_i(slots, nret, np, q, lts);
        self.ilock_leave();
        return r;
    }

    fn intern_sig_i(self: &mut Self, slots: []TypeId, nret: u32, np: u32, q: u8, lts: u64) TypeId {
        let total = nret + np + lts_slots(lts);
        let mut it = TyInstance { module: nret as ModuleId, decl: np, n: 0, lts: lts };
        if total <= 8 {
            it.n = total as u8;
            for j in 0..total as usize {
                it.args[j] = slots[j];
            }
        } else {
            it.n = 8;
            for j in 0..7usize {
                it.args[j] = slots[j];
            }
            it.args[7] = self.intern_sig_i(slots[7..slots.len()], 0, total - 7, FN_SIG, 0);
        }
        return self.intern_sig_rec(&it, q);
    }

    pub(package) fn intern_closure_inst(self: &mut Self, module: ModuleId, decl: NodeId, owner: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: owner, n: m as u8 };
        for j in 0..m {
            let a = args[j];
            if a == TYPE_ERROR {
                return TYPE_ERROR;
            }
            it.args[j] = a;
        }
        self.ilock_enter();
        let idx = self.intern_rec(&it);
        let r = self.intern_type(
            Ty {
                kind: TYPE_FUNCTION,
                qualifier: FN_INST,
                module: module,
                as_data: TyAs { fnp: TyFn { decl: decl, sig: idx } },
            },
        );
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_sig_rec(self: &mut Self, it: &TyInstance, q: u8) TypeId {
        if rec_has_error(it) {
            return TYPE_ERROR;
        }
        let r0 = *self.type_at(it.args[0]);
        if it.module == 1 && r0.kind == TypeKind::TYPE_BUILTIN && r0.builtin() == BuiltinType::BT_VOID {
            let mut ps = Vector::<TypeId>::with_capacity((rec_len(it) - 1) as usize);
            for i in 1..rec_len(it) {
                ps.push(self.rec_slot(it, i));
            }
            self.ilock_enter();
            let r = self.intern_sig_i(&ps, 0, it.decl, q, it.lts);
            self.ilock_leave();
            return r;
        }
        self.ilock_enter();
        let idx = self.intern_rec(it);
        let r = self.intern_type(
            Ty { kind: TYPE_FUNCTION, qualifier: q, as_data: TyAs { fnp: TyFn { decl: NODE_NONE, sig: idx } } },
        );
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_dyn_fn(self: &mut Self, sig: TypeId, qual: u8) TypeId {
        if sig == TYPE_ERROR {
            return TYPE_ERROR;
        }
        self.ilock_enter();
        let mut it = TyInstance { module: 0, decl: NODE_NONE, n: 1 };
        it.args[0] = sig;
        let idx = self.intern_rec(&it);
        let r = self.intern_type(Ty { kind: TYPE_DYN, qualifier: qual, as_data: TyAs { inst: idx } });
        self.ilock_leave();
        return r;
    }

    pub(package) const fn dyn_fn_sig(self: &Self, dy: &Ty) TypeId {
        let it = self.instance(dy.as_data.inst);
        if it.decl != NODE_NONE {
            return TYPE_NONE;
        }
        return it.args[0];
    }

    pub(package) const fn sig_len(self: &Self, y: &Ty, ret: bool) u32 {
        let it = self.instance(y.as_data.fnp.sig);
        if ret {
            return it.module;
        }
        return it.decl;
    }

    pub(package) const fn sig_at(self: &Self, y: &Ty, ret: bool, i: u32) TypeId {
        let it = self.instance(y.as_data.fnp.sig);
        if ret {
            return self.rec_slot(it, i);
        }
        return self.rec_slot(it, i + it.module as u32);
    }

    pub(package) const fn sig_lt_len(self: &Self, y: &Ty) u32 {
        let lts = self.instance(y.as_data.fnp.sig).lts;
        if (lts & 15u64) != 0 {
            return (lts & 15u64) as u32;
        }
        if (lts & 255u64) == LTS_EXT {
            return (lts >> 8) as u32;
        }
        return 0;
    }

    pub(package) const fn sig_lt_class(self: &Self, y: &Ty, k: u32) u8 {
        let it = self.instance(y.as_data.fnp.sig);
        if (it.lts & 255u64) != LTS_EXT {
            return lts_class(it.lts, k);
        }
        let w = self.type_at(self.rec_slot(it, it.module as u32 + it.decl + k / 8)).as_data.value as u64;
        return (w >> (8 * (k % 8)) as u64 & 255u64) as u8;
    }

    pub(package) fn lts_encode(self: &mut Self, cls: &Vector<u8>, nres: u32, slots: &mut Vector<TypeId>) u64 {
        if lt_default(cls, nres) {
            return 0;
        }
        if cls.contains(&LC_TOO_MANY) {
            return LTS_WIDE;
        }
        let n = cls.len() as u32;
        let mut packs = n <= LTS_MAX;
        for k in 0..cls.len() {
            let c = cls[k];
            packs = packs && (c < LC_GROUP + LP_GROUPS || c >= LC_OUTER && c < LC_OUTER + LP_GROUPS);
        }
        let mut lts: u64 = n;
        if packs {
            for k in 0..n {
                let mut c = cls[k as usize];
                if c >= LC_OUTER {
                    c = c - LC_OUTER + LP_OUTER;
                }
                lts = lts | c as u64 << (4 + 4 * k) as u64;
            }
            return lts;
        }
        let mut w: u64 = 0;
        for k in 0..n {
            w = w | cls[k as usize] as u64 << (8 * (k % 8)) as u64;
            if k % 8 == 7 || k + 1 == n {
                slots.push(self.const_value(w as i64, BuiltinType::BT_U64));
                w = 0;
            }
        }
        return LTS_EXT | n as u64 << 8;
    }

    pub(package) const fn rec_slot(self: &Self, it0: &TyInstance, i: u32) TypeId {
        let mut it = *it0;
        let mut k = i;
        while k >= 7 && rec_len(&it) > 8 {
            it = *self.instance(self.type_at(it.args[7]).as_data.fnp.sig);
            k = k - 7;
        }
        return it.args[k as usize];
    }

    fn intern_dyn_i(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId, qual: u8) TypeId {
        if decl == NODE_NONE {
            return self.intern_dyn_fn(args[0], qual);
        }
        let ii = self.intern_instance(module, decl, args);
        if ii == TYPE_ERROR {
            return TYPE_ERROR;
        }
        let idx = self.type_at(ii).as_data.inst;
        return self.intern_type(Ty { kind: TYPE_DYN, qualifier: qual, module: module, as_data: TyAs { inst: idx } });
    }

    pub(package) fn intern_assoc(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        if rec_has_error(&it) {
            return TYPE_ERROR;
        }
        self.ilock_enter();
        let idx = self.intern_rec(&it);
        let r = self.intern_type(Ty { kind: TYPE_ASSOC, module: module, as_data: TyAs { inst: idx } });
        self.ilock_leave();
        return r;
    }

    pub(package) const fn dyn_decl_of(self: &Self, dy: &Ty) NodeId {
        return self.instance(dy.as_data.inst).decl;
    }

    pub(package) const fn instance(self: &Self, index: u32) &TyInstance {
        if (index & TYPE_PROV) == 0 {
            if let Some(g) = self.gt_ref() {
                return g.instance(index as usize);
            }
        }
        let k = (index & TYPE_PROV_MASK) as usize;
        assert(
            k < self.pool.ninst(),
            "provisional instance id outside this module's pool (another module's, or published)",
        );
        return self.pool.instance(k);
    }

    /// Remap all provisional `TYPE_PROV` ids and instance indices to final package ids via `map`
    /// and `imap`, rebuild `used_bits`, and clear the provisional pool.
    pub(package) fn publish_remap(self: &mut Self, map: &Vector<TypeId>, imap: &Vector<u32>) {
        remap_types_vec(&mut self.types, map);
        remap_types_vec(&mut self.b.types, map);
        for i in 0..self.cap_facts.len() {
            let c = self.cap_facts.index_mut(i);
            c.ty = pub_map1(map, c.ty);
        }
        for i in 0..self.mono.len() {
            let u = self.mono.index_mut(i);
            for k in 0..u.n {
                u.args[k as usize] = pub_map1(map, u.args[k as usize]);
            }
        }
        for i in 0..self.method_refs.len() {
            let r = self.method_refs.index_mut(i);
            r.recv = pub_map1(map, r.recv);
        }
        for i in 0..self.wide_lits.len() {
            let w = self.wide_lits.index_mut(i);
            w.ty = pub_map1(map, w.ty);
        }
        for i in 0..self.coerces.len() {
            let c = self.coerces.index_mut(i);
            c.target = pub_map1(map, c.target);
        }
        for i in 0..self.proj_obs.len() {
            pub_map_ob(map, self.proj_obs.index_mut(i));
        }
        for i in 0..self.dmd_uses.len() {
            pub_map_ob(map, self.dmd_uses.index_mut(i));
        }
        for i in 0..self.frame_uses.len() {
            let f = self.frame_uses.index_mut(i);
            for k in 0..f.n {
                f.args[k] = pub_map1(map, f.args[k]);
            }
        }
        for i in 0..self.bound_calls.len() {
            let c = self.bound_calls.index_mut(i);
            c.iface = pub_map1(map, c.iface);
        }
        for i in 0..self.seq_pats.len() {
            let s = self.seq_pats.index_mut(i);
            s.recv_ty = pub_map1(map, s.recv_ty);
            s.elem_ty = pub_map1(map, s.elem_ty);
            s.rest_ty = pub_map1(map, s.rest_ty);
            s.range_ty = pub_map1(map, s.range_ty);
            s.index_bc = pub_map1(map, s.index_bc);
        }
        for i in 0..self.match_views.len() {
            let mv = self.match_views.index_mut(i);
            mv.recv_ty = pub_map1(map, mv.recv_ty);
            mv.view_ty = pub_map1(map, mv.view_ty);
        }
        for i in 0..self.dyn_uses.len() {
            let d = self.dyn_uses.index_mut(i);
            d.src = pub_map1(map, d.src);
            d.dyn_ty = pub_map1(map, d.dyn_ty);
            d.alloc = pub_map1(map, d.alloc);
        }
        for i in 0..self.deref_uses.len() {
            let d = self.deref_uses.index_mut(i);
            d.target = pub_map1(map, d.target);
            for k in 0..d.n {
                d.recv[k as usize] = pub_map1(map, d.recv[k as usize]);
            }
        }
        for i in 0..self.used.len() {
            self.used[i] = pub_map1(map, self.used[i]);
        }
        for i in 0..self.gen_field_refs.len() {
            let g = self.gen_field_refs.index_mut(i);
            g.inst_ty = pub_map1(map, g.inst_ty);
        }
        for i in 0..self.gen_method_refs.len() {
            let g = self.gen_method_refs.index_mut(i);
            g.inst_ty = pub_map1(map, g.inst_ty);
        }
        for i in 0..self.custom_attrs.len() {
            let ca = self.custom_attrs.index_mut(i);
            ca.owner_ty = pub_map1(map, ca.owner_ty);
        }
        for i in 0..self.annotated_queries.len() {
            let q = self.annotated_queries.index_mut(i);
            q.attr_ty = pub_map1(map, q.attr_ty);
            q.fn_ty = pub_map1(map, q.fn_ty);
        }
        for i in 0..self.soa_col_projs.len() {
            let s = self.soa_col_projs.index_mut(i);
            s.elem_ty = pub_map1(map, s.elem_ty);
            s.field_ty = pub_map1(map, s.field_ty);
        }
        for i in 0..self.soa_elems.len() {
            let e = self.soa_elems.index_mut(i);
            e.elem_ty = pub_map1(map, e.elem_ty);
            e.w_ty = pub_map1(map, e.w_ty);
            e.recv_ty = pub_map1(map, e.recv_ty);
        }
        for i in 0..self.soa_fors.len() {
            let f = self.soa_fors.index_mut(i);
            f.elem_ty = pub_map1(map, f.elem_ty);
            f.w_ty = pub_map1(map, f.w_ty);
            f.recv_ty = pub_map1(map, f.recv_ty);
        }
        for i in 0..self.used_inst.len() {
            let ii = self.used_inst[i];
            if (ii & TYPE_PROV) != 0 {
                self.used_inst[i] = imap[(ii & TYPE_PROV_MASK) as usize];
            }
        }
        self.used_bits.clear();
        let mut max_w: usize = 0;
        for i in 0..self.used.len() {
            let w = (self.used[i] >> 6) as usize;
            if w > max_w {
                max_w = w;
            }
        }
        if self.used.len() != 0 {
            self.used_bits.resize_default(max_w + 1);
            for i in 0..self.used.len() {
                let id = self.used[i];
                let w = (id >> 6) as usize;
                self.used_bits[w] = self.used_bits[w] | 1u64 << (id & 63) as u64;
            }
        }
        self.used_spec.clear();
        self.pool.free();
        self.pool = TypePool::new();
    }

    pub(package) const fn has_provisional(self: &Self) bool {
        for i in 0..self.types.len() {
            if (*self.types.at(i) & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.b.types.len() {
            if (*self.b.types.at(i) & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.cap_facts.len() {
            if (self.cap_facts.at(i).ty & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.used.len() {
            if (self.used[i] & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.mono.len() {
            let u = self.mono.at(i);
            for k in 0..u.n {
                if (u.args[k as usize] & TYPE_PROV) != 0 {
                    return true;
                }
            }
        }
        for i in 0..self.method_refs.len() {
            if (self.method_refs.at(i).recv & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.dyn_uses.len() {
            if (self.dyn_uses.at(i).dyn_ty & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.bound_calls.len() {
            if (self.bound_calls.at(i).iface & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.seq_pats.len() {
            let s = self.seq_pats.at(i);
            if (s.recv_ty & TYPE_PROV) != 0 || (s.elem_ty & TYPE_PROV) != 0 || (s.rest_ty & TYPE_PROV) != 0 || (s.range_ty & TYPE_PROV) != 0 || (s.index_bc & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.match_views.len() {
            let mv = self.match_views.at(i);
            if (mv.recv_ty & TYPE_PROV) != 0 || (mv.view_ty & TYPE_PROV) != 0 {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn ntypes(self: &Self) usize {
        if self.gt.p == null {
            return self.pool.len();
        }
        return self.used.len();
    }

    pub(package) const fn used_type(self: &Self, i: usize) TypeId {
        if self.gt.p == null {
            return i as TypeId;
        }
        return self.used[i];
    }

    pub(package) const fn ninstances(self: &Self) usize {
        if self.gt.p == null {
            return self.pool.ninst();
        }
        return self.used_inst.len();
    }

    pub(package) const fn used_instance(self: &Self, i: usize) &TyInstance {
        if self.gt.p == null {
            return self.pool.instance(i);
        }
        return self.instance(self.used_inst[i]);
    }

    pub(package) const fn type_valid(self: &Self, t: TypeId) bool {
        if let Some(g) = self.gt_ref() {
            if (t & TYPE_PROV) != 0 {
                return (t & TYPE_PROV_MASK) as usize < self.pool.len();
            }
            return t as usize < g.len();
        }
        return t as usize < self.pool.len();
    }

    pub(package) const fn type_bound(self: &Self) usize {
        if self.gt.p == null {
            return self.pool.len();
        }
        return 0xFFFFFFFF;
    }

    pub(package) const fn instance_valid(self: &Self, i: u32) bool {
        if let Some(g) = self.gt_ref() {
            if (i & TYPE_PROV) != 0 {
                return (i & TYPE_PROV_MASK) as usize < self.pool.ninst();
            }
            return i as usize < g.ninst();
        }
        return i as usize < self.pool.ninst();
    }

    pub(package) fn const_value(self: &mut Self, bits: i64, bt: BuiltinType) TypeId {
        return self.intern_type(Ty { kind: TYPE_CONST, qualifier: bt as u8, module: 0, as_data: TyAs { value: bits } });
    }

    pub(package) fn intern_array(self: &mut Self, k: TypeKind, elem: TypeId, lt: TypeId) TypeId {
        let ly = *self.type_at(lt);
        return self.intern_type(array_ty(k, elem, lt, &ly));
    }

    pub(package) const fn targs_of(self: &Self, t: TypeId, out: &mut TyInstance) bool {
        let y = self.type_at(t);
        if y.kind == TypeKind::TYPE_INSTANCE {
            *out = *self.instance(y.as_data.inst);
            return true;
        }
        if !y.is_vec() {
            return false;
        }
        let simd = y.kind == TypeKind::TYPE_SIMD;
        let d = switch self.gt_ref() {
            Some(g) => pick(simd, g.simd, g.mask),
            None => DefId {},
        };
        *out = TyInstance { module: d.module, decl: d.node, n: pick(simd, 2, 1) as u8 };
        out.args[0] = pick(simd, y.as_data.arr.elem, y.as_data.arr.len);
        out.args[1] = pick(simd, y.as_data.arr.len, TYPE_NONE);
        return true;
    }

    pub(package) const fn lanes(self: &Self, y: &Ty) u64 {
        let ly = self.type_at(y.as_data.arr.len);
        return pick(ly.kind == TypeKind::TYPE_CONST, ly.as_data.value as u64, 0);
    }

    pub(package) fn set_lifetimes(self: &mut Self, owner: NodeId, list: NodeList) {
        if list.len == 0 {
            return;
        }
        if !self.lifetime_at.contains_key(&owner) {
            self.lifetime_at.insert(owner, self.lifetime_decls.len() as u32);
        }
        self.lifetime_decls.push(LifetimeDecl { owner: owner, list: list });
    }

    pub(package) fn set_contracts(self: &mut Self, owner: NodeId, cs: &Vector<Contract>) {
        if cs.len() == 0 {
            return;
        }
        let start = self.contracts.len() as u64;
        for i in 0..cs.len() {
            let mut c = *cs.at(i);
            c.owner = owner;
            self.contracts.push(c);
        }
        let end = self.contracts.len() as u64;
        self.contract_at.insert(owner, start << 32 | end);
    }

    @always_inline
    pub(package) fn contracts_of(self: &Self, owner: NodeId) (u32, u32) {
        if self.contracts.len() == 0 {
            return 0, 0;
        }
        return self.contracts_of_slow(owner);
    }

    fn contracts_of_slow(self: &Self, owner: NodeId) (u32, u32) {
        return switch self.contract_at.get(&owner) {
            Some(r) => ((*r >> 32) as u32, (*r) as u32),
            None => (0, 0),
        };
    }

    pub(package) fn set_ghosts(self: &mut Self, owner: NodeId, list: NodeList) {
        if list.len != 0 {
            self.ghost_at.insert(owner, list);
            for j in 0..list.len {
                self.ghost_field.insert(self.list(list)[j as usize], true);
            }
        }
    }

    pub(package) fn is_ghost_field(self: &Self, n: NodeId) bool {
        return self.ghost_field.contains_key(&n);
    }

    pub(package) fn ghosts_of(self: &Self, owner: NodeId) NodeList {
        return switch self.ghost_at.get(&owner) {
            Some(l) => *l,
            None => NodeList { start: 0, len: 0 },
        };
    }

    pub(package) fn lifetimes_of(self: &Self, owner: NodeId) NodeList {
        return switch self.lifetime_at.get(&owner) {
            Some(i) => self.lifetime_decls.at((*i) as usize).list,
            None => NodeList { start: 0, len: 0 },
        };
    }

    pub(package) fn add_attr(self: &mut Self, attr: Attr) {
        let key = attr.owner as u64 << 8 | attr.kind as u64;
        if !self.attr_ix.contains_key(&key) {
            self.attr_ix.insert(key, self.attrs.len() as u32);
        }
        if attr.expr {
            self.attr_vals.push(AttrVal { attr: self.attrs.len() as u32 });
        }
        self.attrs.push(attr);
    }

    const fn attr_val_ix(self: &Self, i: u32) usize {
        let mut lo: usize = 0;
        let mut hi = self.attr_vals.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.attr_vals[mid].attr < i {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        assert(
            lo < self.attr_vals.len() && self.attr_vals[lo].attr == i,
            "a constant-expression attribute has a value record",
        );
        return lo;
    }

    pub(package) const fn attr_expr_at(self: &Self, owner: NodeId, i: usize) Option<&Attr> {
        let ks: Slice<'static, AttrKind> = ATTR_EXPR_KINDS;
        if let Some(at) = self.attr_ref(owner, ks[i]) {
            if at.expr {
                return Some(at);
            }
        }
        return None;
    }

    pub(package) const fn attr_value(self: &Self, owner: NodeId, kind: AttrKind) AttrVal {
        return self.attr_value_of(*self.attr_ix.get(&(owner as u64 << 8 | kind as u64)).unwrap());
    }

    pub(package) const fn attr_value_of(self: &Self, i: u32) AttrVal {
        return self.attr_vals[self.attr_val_ix(i)];
    }

    pub(package) fn set_attr_value(self: &mut Self, owner: NodeId, kind: AttrKind, ok: bool, v: u64, w: [u64; 2]) {
        let i = *self.attr_ix.get(&(owner as u64 << 8 | kind as u64)).unwrap();
        let k = self.attr_val_ix(i);
        self.attr_vals.set(k, AttrVal { attr: i, ok: ok, v: v, w: w });
    }

    pub(package) const fn type_concrete(self: &Self, t: TypeId) bool {
        return self.type_at(t).concrete;
    }
    fn tc_decide(self: &Self, ty: Ty) bool {
        if ty.has_pat() && !self.type_concrete(ty.pat()) {
            return false;
        }
        return switch ty.kind {
            TYPE_GENERIC | TYPE_CONST_EXPR | TYPE_FIELD_PROJECTION | TYPE_ASSOC => false,
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => self.type_concrete(ty.as_data.elem),
            TYPE_ARRAY => !ty.arr_sym() && self.type_concrete(ty.as_data.arr.elem),
            TYPE_SIMD | TYPE_MASK => self.type_concrete(ty.as_data.arr.elem) && self.type_concrete(ty.as_data.arr.len),
            TYPE_PATTERN => (ty.as_data.arr.elem == TYPE_NONE || self.type_concrete(ty.as_data.arr.elem)) && (ty.as_data.arr.len == TYPE_NONE || self.type_concrete(
                ty.as_data.arr.len,
            )),
            TYPE_INSTANCE | TYPE_FUNCTION | TYPE_DYN => {
                let r = ty.rec();
                if r != NO_REC {
                    let it = self.instance(r);
                    for i in 0..it.n {
                        if !self.type_concrete(it.args[i]) {
                            return false;
                        }
                    }
                }
                true
            },
            _ => true,
        };
    }

    /// Re-intern `src`'s type `t` into this module; published final ids pass through unchanged.
    pub(package) fn reintern(self: &mut Self, src: &Ast, t: TypeId) TypeId {
        if t == TYPE_NONE || self.gt.p != null && (t & TYPE_PROV) == 0 {
            return t;
        }
        let mut t0: u64 = 0;
        if unsafe TS_ON {
            ts_add(TS_REINTERN, 1);
            if unsafe TS_DEPTH == 0 {
                t0 = ts_now();
            }
            unsafe TS_DEPTH += 1;
        }
        let ty = *src.type_at(t);
        let mut r = switch ty.kind {
            TYPE_PATTERN => {
                let mut nt = ty;
                if ty.as_data.arr.elem != TYPE_NONE {
                    nt.as_data.arr.elem = self.reintern(src, ty.as_data.arr.elem);
                }
                if ty.as_data.arr.len != TYPE_NONE {
                    nt.as_data.arr.len = self.reintern(src, ty.as_data.arr.len);
                }
                self.intern_type(nt)
            },
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE | TYPE_ARRAY | TYPE_SIMD | TYPE_MASK => {
                let mut nt = ty;
                nt.as_data.elem = self.reintern(src, ty.as_data.elem);
                if ty.arr_sym() {
                    nt.as_data.arr.len = self.reintern(src, ty.as_data.arr.len);
                }
                self.intern_type(nt)
            },
            TYPE_INSTANCE => {
                let inst = *src.instance(ty.as_data.inst);
                let mut na: [TypeId; 8] = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
                for i in 0..inst.n {
                    na[i] = self.reintern(src, inst.args[i]);
                }
                self.intern_instance(inst.module, inst.decl, na[0..inst.n as usize])
            },
            TYPE_FIELD_PROJECTION => {
                let mut nt = ty;
                nt.as_data.proj.owner = self.reintern(src, ty.as_data.proj.owner);
                self.intern_type(nt)
            },
            TYPE_ASSOC => {
                let inst = *src.instance(ty.as_data.inst);
                let mut na: [TypeId; 8] = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
                for i in 0..inst.n {
                    na[i] = self.reintern(src, inst.args[i]);
                }
                self.intern_assoc(inst.module, inst.decl, na[0..inst.n as usize])
            },
            TYPE_DYN => {
                let inst = *src.instance(ty.as_data.inst);
                let mut na: [TypeId; 8] = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
                for i in 0..inst.n {
                    na[i] = self.reintern(src, inst.args[i]);
                }
                let r9 = if inst.decl == NODE_NONE {
                    self.intern_dyn_fn(na[0], ty.qualifier)
                } else {
                    let ii = self.intern_instance(inst.module, inst.decl, na[0..inst.n as usize]);
                    let mut nd = ty;
                    nd.as_data.inst = self.type_at(ii).as_data.inst;
                    self.intern_type(nd)
                };
                r9
            },
            TYPE_FUNCTION => {
                let mut it = TyInstance { module: 0, decl: NODE_NONE, n: 0 };
                if ty.fn_sig() || ty.fn_inst() {
                    it = *src.instance(ty.as_data.fnp.sig);
                    for i in 0..it.n {
                        it.args[i] = self.reintern(src, it.args[i]);
                    }
                }
                let r9 = if ty.fn_sig() {
                    self.intern_sig_rec(&it, ty.qualifier)
                } else if ty.fn_inst() {
                    self.intern_closure_inst(ty.module, ty.as_data.fnp.decl, it.decl, it.args[0..it.n as usize])
                } else {
                    self.intern_type(ty)
                };
                r9
            },
            _ => self.intern_type(ty),
        };
        if ty.has_pat() {
            r = self.with_pat(r, self.reintern(src, ty.pat()));
        }
        if unsafe TS_ON {
            unsafe TS_DEPTH -= 1;
            if t0 != 0 {
                ts_add(TS_REINTERN_NS, ts_now() - t0);
            }
        }
        return r;
    }

    pub(package) fn with_pat(self: &mut Self, t: TypeId, p: TypeId) TypeId {
        let mut y = *self.type_at(t);
        if p == TYPE_NONE {
            if !y.has_pat() {
                return t;
            }
            y.qualifier = y.qualifier & ~TQ_PAT;
            y.as_data.pat.slot = TYPE_NONE;
            return self.intern_type(y);
        }
        y.qualifier = y.qualifier | TQ_PAT;
        y.as_data.pat.slot = p;
        return self.intern_type(y);
    }

    pub(package) fn pat_base(self: &mut Self, t: TypeId) TypeId {
        if t == TYPE_NONE || !self.type_at(t).has_pat() {
            return t;
        }
        return self.with_pat(t, TYPE_NONE);
    }

    pub(package) fn set_type_args(self: &mut Self, node: NodeId, args: []TypeId) {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        assert(!self.mono_rel.on, "mono is released");
        let mut u = MonoUse { node: node, n: m as u8 };
        for i in 0..m {
            u.args[i] = args[i];
        }
        self.mono.push(u);
        let v = self.mono.len() as u32;
        if (node & NODE_BODY) != 0 {
            let k = (node & NODE_BODY_MASK) as usize;
            ensure_u32_len(&mut self.b.mono_at, self.b.nodes.len(), k + 1);
            self.b.mono_at[k] = v;
        } else {
            ensure_u32_len(&mut self.mono_at, self.nodes.len(), node as usize + 1);
            self.mono_at[node as usize] = v;
        }
    }

    pub(package) fn mono_slot(self: &Self, node: NodeId) u32 {
        assert(!self.mono_rel.on || !Ast::in_body(node), "mono of a released body node");
        return slot_of(&self.mono_at, &self.b.mono_at, node);
    }

    pub(package) fn type_args(self: &Self, node: NodeId) *const MonoUse {
        assert(!self.mono_rel.on || !Ast::in_body(node), "mono of a released body node");
        let idx = slot_of(&self.mono_at, &self.b.mono_at, node);
        if idx == 0 {
            return null;
        }
        return self.mono.at((idx - 1) as usize);
    }

    pub(package) fn type_args_ref(self: &Self, node: NodeId) Option<&MonoUse> {
        assert(!self.mono_rel.on || !Ast::in_body(node), "mono of a released body node");
        let idx = slot_of(&self.mono_at, &self.b.mono_at, node);
        if idx == 0 {
            return None;
        }
        return Some(self.mono.at((idx - 1) as usize));
    }

    pub(package) fn forget_facts(self: &mut Self, n: NodeId) {
        let mi = slot_of(&self.mono_at, &self.b.mono_at, n);
        if mi != 0 {
            self.mono.index_mut(mi as usize - 1).n = 0;
        }
        let k = (n & NODE_BODY_MASK) as usize;
        let (ma, da, ya) = if (n & NODE_BODY) != 0 {
            (&mut self.b.mono_at, &mut self.b.deref_at, &mut self.b.dyn_at)
        } else {
            (&mut self.mono_at, &mut self.deref_at, &mut self.dyn_at)
        };
        if k < ma.len() {
            ma.set(k, 0);
        }
        if k < da.len() {
            da.set(k, 0);
        }
        if k < ya.len() {
            ya.set(k, 0);
        }
        let _ = self.coerce_at.remove(&n);
        let _ = self.bound_call_at.remove(&n);
        let _ = self.seq_pat_at.remove(&n);
        let _ = self.match_view_at.remove(&n);
        let _ = self.op_method.remove(&n);
        let _ = self.call_info.remove(&n);
        let _ = self.checked_index.remove(&n);
        let _ = self.pat_vals.remove(&n);
    }

    pub(package) fn set_coerce(self: &mut Self, node: NodeId, target: TypeId, method: DefId) {
        self.coerces.push(CoerceUse { node: node, target: target, method: method });
        self.coerce_at.insert(node, self.coerces.len() as u32 - 1);
    }

    pub(package) fn set_bound_call(self: &mut Self, node: NodeId, iface: TypeId) {
        self.bound_calls.push(BoundCall { node: node, iface: iface });
        self.bound_call_at.insert(node, self.bound_calls.len() as u32 - 1);
    }

    pub(package) const fn bound_call_of(self: &Self, node: NodeId) TypeId {
        if let Some(i) = self.bound_call_at.get(&node) {
            return self.bound_calls.at((*i) as usize).iface;
        }
        return TYPE_NONE;
    }

    pub(package) fn set_seq_pat(self: &mut Self, sp: SeqPatUse) {
        self.seq_pats.push(sp);
        self.seq_pat_at.insert(sp.node, self.seq_pats.len() as u32 - 1);
    }

    pub(package) const fn seq_pat_of(self: &Self, node: NodeId) *const SeqPatUse {
        if let Some(i) = self.seq_pat_at.get(&node) {
            return self.seq_pats.at((*i) as usize);
        }
        return null;
    }

    pub(package) fn set_match_view(self: &mut Self, mv: MatchViewUse) {
        self.match_views.push(mv);
        self.match_view_at.insert(mv.node, self.match_views.len() as u32 - 1);
    }

    pub(package) const fn match_view_of(self: &Self, node: NodeId) *const MatchViewUse {
        if let Some(i) = self.match_view_at.get(&node) {
            return self.match_views.at((*i) as usize);
        }
        return null;
    }

    pub(package) const fn coerce_of(self: &Self, node: NodeId) *const CoerceUse {
        if let Some(i) = self.coerce_at.get(&node) {
            return self.coerces.at((*i) as usize);
        }
        return null;
    }

    pub(package) fn add_dyn_use(self: &mut Self, node: NodeId, src: TypeId, dyn_ty: TypeId) {
        self.add_dyn_use_alloc(node, src, dyn_ty, TYPE_NONE);
    }
    pub(package) fn add_dyn_use_alloc(self: &mut Self, node: NodeId, src: TypeId, dyn_ty: TypeId, alloc: TypeId) {
        self.dyn_uses.push(DynUse { node: node, src: src, dyn_ty: dyn_ty, alloc: alloc });
        let v = self.dyn_uses.len() as u32;
        if (node & NODE_BODY) != 0 {
            let k = (node & NODE_BODY_MASK) as usize;
            ensure_u32_len(&mut self.b.dyn_at, self.b.nodes.len(), k + 1);
            self.b.dyn_at[k] = v;
        } else {
            ensure_u32_len(&mut self.dyn_at, self.nodes.len(), node as usize + 1);
            self.dyn_at[node as usize] = v;
        }
    }

    pub(package) const fn dyn_use_at(self: &Self, node: NodeId) *const DynUse {
        let idx = slot_of(&self.dyn_at, &self.b.dyn_at, node);
        if idx == 0 {
            return null;
        }
        return self.dyn_uses.at((idx - 1) as usize);
    }

    pub(package) fn add_deref_use(self: &mut Self, du: &DerefUse) {
        self.deref_uses.push(*du);
        let v = self.deref_uses.len() as u32;
        let node = du.node;
        if (node & NODE_BODY) != 0 {
            let k = (node & NODE_BODY_MASK) as usize;
            ensure_u32_len(&mut self.b.deref_at, self.b.nodes.len(), k + 1);
            self.b.deref_at[k] = v;
        } else {
            ensure_u32_len(&mut self.deref_at, self.nodes.len(), node as usize + 1);
            self.deref_at[node as usize] = v;
        }
    }

    pub(package) const fn deref_use_at(self: &Self, node: NodeId) *const DerefUse {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return null;
        }
        return self.deref_uses.at((idx - 1) as usize);
    }

    pub(package) const fn deref_use_ref(self: &Self, node: NodeId) Option<&DerefUse> {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return None;
        }
        return Some(self.deref_uses.at((idx - 1) as usize));
    }

    pub(package) const fn deref_use_mut(self: &mut Self, node: NodeId) *mut DerefUse {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return null;
        }
        return self.deref_uses.index_mut((idx - 1) as usize);
    }

    pub(package) const fn deref_use_mut_ref(self: &mut Self, node: NodeId) Option<&mut DerefUse> {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return None;
        }
        return Some(self.deref_uses.index_mut((idx - 1) as usize));
    }

    @always_inline
    pub(package) const fn at(self: &mut Self, id: NodeId) &mut Node {
        let sv = if (id & NODE_BODY) != 0 {
            &mut self.b.nodes
        } else {
            &mut self.nodes
        };
        return sv.index_mut((id & NODE_BODY_MASK) as usize);
    }
    @always_inline
    pub(package) const fn at_const(self: &Self, id: NodeId) &Node {
        let sv = if (id & NODE_BODY) != 0 {
            &self.b.nodes
        } else {
            &self.nodes
        };
        return sv.at((id & NODE_BODY_MASK) as usize);
    }
    @always_inline
    pub(package) const fn ext(self: &Self, id: NodeId) &NodeExt {
        let n = self.at_const(id);
        if !ext_kind(n.kind) {
            panic("Ast::ext: a node of this kind keeps its payload inline");
        }
        let sv = if (id & NODE_BODY) != 0 {
            &self.b.ext
        } else {
            &self.ext
        };
        return sv.at(n.as_data.ext.at as usize);
    }

    @always_inline
    pub(package) const fn ext_agg(self: &Self, id: NodeId) AggregateData {
        let k = self.at_const(id).kind;
        if k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM {
            panic("Ast::ext_agg: wrong node kind");
        }
        return unsafe self.ext(id).aggregate;
    }

    @always_inline
    pub(package) const fn ext_extend(self: &Self, id: NodeId) ExtendData {
        if self.at_const(id).kind != NodeKind::NODE_EXTEND {
            panic("Ast::ext_extend: wrong node kind");
        }
        return unsafe self.ext(id).extend_def;
    }

    @always_inline
    pub(package) const fn ext_for(self: &Self, id: NodeId) ForData {
        let k = self.at_const(id).kind;
        if k != NodeKind::NODE_FOR && k != NodeKind::NODE_INLINE_FOR && k != NodeKind::NODE_PARALLEL_FOR && k != NodeKind::NODE_FORALL && k != NodeKind::NODE_EXISTS && k != NodeKind::NODE_FIELD_FOR {
            panic("Ast::ext_for: wrong node kind");
        }
        return unsafe self.ext(id).for_stmt;
    }

    @always_inline
    pub(package) const fn ext_gparam(self: &Self, id: NodeId) GenericParamData {
        if self.at_const(id).kind != NodeKind::NODE_GENERIC_PARAM {
            panic("Ast::ext_gparam: wrong node kind");
        }
        return unsafe self.ext(id).generic_param;
    }

    @always_inline
    pub(package) const fn ext_closure(self: &Self, id: NodeId) ClosureData {
        if self.at_const(id).kind != NodeKind::NODE_CLOSURE {
            panic("Ast::ext_closure: wrong node kind");
        }
        return unsafe self.ext(id).closure;
    }
    pub(package) fn type_bindings(self: &Self, id: NodeId) NodeList {
        if self.path_bindings.len() == 0 {
            return NodeList { start: 0, len: 0 };
        }
        return switch self.path_bindings.get(&id) {
            Some(l) => *l,
            None => NodeList { start: 0, len: 0 },
        };
    }
    @always_inline
    pub(package) const fn ext_name(self: &Self, id: NodeId) NodeId {
        let n = self.at_const(id);
        let k = n.kind;
        if k != NodeKind::NODE_FUNCTION && k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM && k != NodeKind::NODE_INTERFACE && k != NodeKind::NODE_GENERIC_PARAM {
            panic("Ast::ext_name: a node of this kind has no out-of-line name");
        }
        return n.as_data.ext.name;
    }
    @always_inline
    pub(package) const fn ext_mut(self: &mut Self, id: NodeId) &mut NodeExt {
        if !ext_kind(self.at_const(id).kind) {
            panic("Ast::ext_mut: a node of this kind keeps its payload inline");
        }
        let x = self.at_const(id).as_data.ext.at as usize;
        let sv = if (id & NODE_BODY) != 0 {
            &mut self.b.ext
        } else {
            &mut self.ext
        };
        return sv.index_mut(x);
    }
    @always_inline
    pub(package) const fn list(self: &Self, list: NodeList) []NodeId {
        let sv = if (list.start & NODE_BODY) != 0 {
            &self.b.children
        } else {
            &self.children
        };
        return sv.slice_at((list.start & NODE_BODY_MASK) as usize, list.len as usize);
    }
    pub(package) const fn enum_tag_is_byte(self: &Self, decl: NodeId) bool {
        let ms = self.ext(decl).aggregate.members;
        let mut n: u32 = 0;
        for i in 0..ms.len {
            let vid = self.list(ms)[i as usize];
            if self.at_const(vid).kind != NodeKind::NODE_VARIANT {
                continue;
            }
            if self.at_const(vid).as_data.variant.value != NODE_NONE {
                return false;
            }
            n += 1;
        }
        return n <= 256;
    }
    pub(package) const fn niche_shape(self: &Self, decl: NodeId, some: &mut NodeId, none: &mut NodeId) bool {
        if self.ext_agg(decl).is_extern {
            return false;
        }
        let ms = self.ext(decl).aggregate.members;
        *some = NODE_NONE;
        *none = NODE_NONE;
        let mut cnt: u32 = 0;
        for i in 0..ms.len {
            let vid = self.list(ms)[i as usize];
            let v = self.at_const(vid);
            if v.kind != NodeKind::NODE_VARIANT {
                continue;
            }
            cnt += 1;
            if v.as_data.variant.value != NODE_NONE {
                return false;
            }
            if v.as_data.variant.payload.len == 0 {
                *none = vid;
            } else if v.as_data.variant.payload.len == 1 {
                *some = vid;
            }
        }
        return cnt == 2 && *some != NODE_NONE && *none != NODE_NONE;
    }
    pub(package) const fn set_resolution(self: &mut Self, ref_id: NodeId, decl: NodeId) {
        self.set_resolution_def(ref_id, DefId { module: self.module, node: decl });
    }
    pub(package) const fn resolution(self: &Self, ref_id: NodeId) NodeId {
        return self.resolution_def(ref_id).node;
    }
    @always_inline
    pub(package) const fn resolution_def(self: &Self, ref_id: NodeId) DefId {
        let sv = if (ref_id & NODE_BODY) != 0 {
            &self.b.resolutions
        } else {
            &self.resolutions
        };
        return sv.get_or((ref_id & NODE_BODY_MASK) as usize, DefId { module: 0, node: NODE_NONE });
    }
    @always_inline
    pub(package) const fn set_resolution_def(self: &mut Self, ref_id: NodeId, decl: DefId) {
        let sv = if (ref_id & NODE_BODY) != 0 {
            &mut self.b.resolutions
        } else {
            &mut self.resolutions
        };
        sv.set((ref_id & NODE_BODY_MASK) as usize, decl);
    }
    pub(package) fn seed_resolution(self: &mut Self, ref_id: NodeId, decl: DefId) {
        assert(!self.seeds_rel.on, "seeds is released");
        self.set_resolution_def(ref_id, decl);
        self.seeds.push(Seed { at: ref_id, def: decl });
    }

    pub(package) fn record_closure(
        self: &mut Self,
        node: NodeId,
        is_closure: bool,
        nparams: u32,
        nrets: u32,
        mut_caps: u64,
        ref_caps: u64,
        entries: Vector<CapFact>,
    ) {
        self.ilock_enter();
        let start = self.cap_facts.len() as u32;
        let n = entries.len() as u32 - nparams - nrets;
        for i in 0..entries.len() {
            self.cap_facts.push(*entries.at(i));
        }
        let f = ClosureFact {
            node: node,
            is_closure: is_closure,
            nparams: nparams,
            nrets: nrets,
            ncaps: n,
            cap_start: start,
            mut_caps: mut_caps,
            ref_caps: ref_caps,
        };
        switch self.closure_at.get(&node) {
            Some(i) => {
                let k = *i;
                self.closure_facts.set(k as usize, f);
            },
            None => {
                self.closure_at.insert(node, self.closure_facts.len() as u32);
                self.closure_facts.push(f);
            },
        }
        self.ilock_leave();
    }

    pub(package) fn set_closure_caps(self: &mut Self, node: NodeId, mut_caps: u64, ref_caps: u64) bool {
        self.ilock_enter();
        let mut ok = false;
        if let Some(cf) = self.closure_fact_mut_ref(node) {
            cf.mut_caps = mut_caps;
            cf.ref_caps = ref_caps;
            ok = true;
        }
        self.ilock_leave();
        return ok;
    }

    pub(package) fn closure_env(self: &Self, node: NodeId, tys: &mut Vector<TypeId>, by_ref: &mut u64) bool {
        self.ilock_enter();
        let mut ok = false;
        if let Some(cf) = self.closure_fact_ref(node) {
            if cf.ncaps != 0 {
                ok = true;
                let caps = self.caps_slice(cf);
                for k in 0..cf.ncaps as usize {
                    tys.push(caps[k].ty);
                }
                *by_ref = cf.mut_caps | cf.ref_caps;
            }
        }
        self.ilock_leave();
        return ok;
    }

    pub(package) fn record_free_touch(self: &mut Self, fnid: NodeId, decl: NodeId) {
        let key = fnid as u64 << 32 | decl as u64;
        let mut i = self.free_touched.len();
        while i > 0 && self.free_touched[i - 1] >> 32 == fnid as u64 {
            if self.free_touched[i - 1] == key {
                return;
            }
            i -= 1;
        }
        self.free_touched.push(key);
    }
    pub(package) const fn free_touches(self: &Self, fnid: NodeId, decl: NodeId) bool {
        let key = fnid as u64 << 32 | decl as u64;
        for i in 0..self.free_touched.len() {
            if self.free_touched[i] == key {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn closure_fact_ref(self: &Self, node: NodeId) Option<&ClosureFact> {
        return switch self.closure_at.get(&node) {
            Some(i) => Some(self.closure_facts.at((*i) as usize)),
            None => None,
        };
    }
    pub(package) fn closure_fact_mut_ref(self: &mut Self, node: NodeId) Option<&mut ClosureFact> {
        return switch self.closure_at.get(&node) {
            Some(i) => {
                let k = *i;
                Some(self.closure_facts.index_mut(k as usize))
            },
            None => None,
        };
    }
    pub(package) const fn caps_slice(self: &Self, f: &ClosureFact) []CapFact {
        let s = f.cap_start as usize;
        let n = (f.ncaps + f.nparams + f.nrets) as usize;
        return self.cap_facts.as_slice()[s..s + n];
    }

    pub(package) const fn peel(self: &Self, id: NodeId, casts: bool) NodeId {
        let mut e = id;
        loop {
            let n = self.at_const(e);
            if casts && n.kind == NodeKind::NODE_CAST {
                e = n.as_data.cast.expression;
            } else if n.kind == NodeKind::NODE_UNARY && (n.as_unary().op == tt::TokenType::Move || n.as_unary().op == tt::TokenType::Unsafe) {
                e = n.as_data.unary.operand;
            } else {
                return e;
            }
        }
    }

    pub(package) const fn sig_lists(self: &Self, id: NodeId, ps: &mut NodeList, rs: &mut NodeList) bool {
        let n = self.at_const(id);
        if n.kind == NodeKind::NODE_FUNCTION {
            *ps = self.ext(id).function.params;
            *rs = self.ext(id).function.returns;
        } else if n.kind == NodeKind::NODE_CLOSURE {
            *ps = self.ext(id).closure.params;
            *rs = self.ext(id).closure.returns;
        } else if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            *ps = n.as_data.function_type.params;
            *rs = n.as_data.function_type.returns;
        } else {
            return false;
        }
        return true;
    }

    pub(package) const fn is_const_expr_arg(self: &Self, id: NodeId) bool {
        let k = self.at_const(id).kind;
        return k != NodeKind::NODE_TYPE_PATH && k != NodeKind::NODE_POINTER_TYPE && k != NodeKind::NODE_REFERENCE_TYPE && k != NodeKind::NODE_SLICE_TYPE && k != NodeKind::NODE_ARRAY_TYPE && k != NodeKind::NODE_FUNCTION_TYPE && k != NodeKind::NODE_DYN_TYPE && k != NodeKind::NODE_TUPLE_TYPE && k != NodeKind::NODE_PATTERN_TYPE && k != NodeKind::NODE_LIFETIME && k != NodeKind::NODE_LITERAL && k != NodeKind::NODE_BOOL_TYPE && k != NodeKind::NODE_FIELD_TYPE;
    }

    pub(package) const fn slot_type_node(self: &Self, slot: NodeId) NodeId {
        let n = self.at_const(slot);
        if n.kind == NodeKind::NODE_PARAMETER {
            return n.as_data.parameter.ty;
        }
        return slot;
    }

    pub(package) const fn path_def(self: &Self, tn: NodeId) DefId {
        let d = self.resolution_def(tn);
        if d.node != NODE_NONE || self.at_const(tn).kind != NodeKind::NODE_TYPE_PATH {
            return d;
        }
        let parts = self.at_const(tn).as_data.type_path.parts;
        if parts.len == 0 {
            return d;
        }
        return self.resolution_def(self.list(parts)[(parts.len - 1) as usize]);
    }

    pub(package) const fn container_of(self: &Self, fnode: NodeId) NodeId {
        return switch self.member_of.get(&fnode) {
            Some(c) => *c,
            None => NODE_NONE,
        };
    }

    pub(package) const fn extend_arity(self: &Self, fnode: NodeId) i32 {
        let c = self.container_of(fnode);
        if c == NODE_NONE || self.at_const(c).kind != NodeKind::NODE_EXTEND {
            return -1;
        }
        return self.ext(c).extend_def.generics.len as i32;
    }

    pub(package) fn fn_enclosing_generics(self: &Self, fn_node: NodeId, out: &mut [NodeId; 8]) u32 {
        if fn_node == NODE_NONE || self.at_const(fn_node).kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let mut n: u32 = 0;
        let cont = self.container_of(fn_node);
        if cont != NODE_NONE {
            let ck = self.at_const(cont).kind;
            if ck == NodeKind::NODE_EXTEND {
                let eg = self.ext(cont).extend_def.generics;
                for i in 0..eg.len {
                    let gp = self.list(eg)[i as usize];
                    if !self.ext_gparam(gp).is_lifetime {
                        if n < 8 {
                            out[n as usize] = gp;
                        }
                        n += 1;
                    }
                }
            } else if ck == NodeKind::NODE_INTERFACE {
                if n < 8 {
                    out[n as usize] = cont;
                }
                n += 1;
                let ig = self.ext(cont).interface_def.generics;
                for i in 0..ig.len {
                    let gp = self.list(ig)[i as usize];
                    if !self.ext_gparam(gp).is_lifetime {
                        if n < 8 {
                            out[n as usize] = gp;
                        }
                        n += 1;
                    }
                }
            }
        }
        let fg = self.ext(fn_node).function.generics;
        for i in 0..fg.len {
            let gp = self.list(fg)[i as usize];
            if !self.ext_gparam(gp).is_lifetime {
                if n < 8 {
                    out[n as usize] = gp;
                }
                n += 1;
            }
        }
        return n;
    }

    pub(package) fn set_members(self: &mut Self, container: NodeId, items: NodeList) {
        for i in 0..items.len {
            let m = self.list(items)[i as usize];
            if container == NODE_NONE {
                let _ = self.member_of.remove(&m);
            } else {
                self.member_of.insert(m, container);
            }
            let mk = self.at_const(m).kind;
            if mk == NodeKind::NODE_FIELD_FOR {
                let body = self.ext_for(m).body;
                if body != NODE_NONE {
                    let stmts = self.at_const(body).as_data.block.statements;
                    self.set_members(container, stmts);
                }
            } else if mk == NodeKind::NODE_FIELD_IF {
                let ifs = self.at_const(m).as_data.if_stmt;
                if ifs.then_branch != NODE_NONE {
                    let stmts = self.at_const(ifs.then_branch).as_data.block.statements;
                    self.set_members(container, stmts);
                }
                if ifs.else_branch != NODE_NONE {
                    if self.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                        self.set_member_if(container, ifs.else_branch);
                    } else {
                        let stmts = self.at_const(ifs.else_branch).as_data.block.statements;
                        self.set_members(container, stmts);
                    }
                }
            }
        }
    }

    fn set_member_if(self: &mut Self, container: NodeId, id: NodeId) {
        if container == NODE_NONE {
            let _ = self.member_of.remove(&id);
        } else {
            self.member_of.insert(id, container);
        }
        let ifs = self.at_const(id).as_data.if_stmt;
        if ifs.then_branch != NODE_NONE {
            let stmts = self.at_const(ifs.then_branch).as_data.block.statements;
            self.set_members(container, stmts);
        }
        if ifs.else_branch != NODE_NONE {
            if self.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.set_member_if(container, ifs.else_branch);
            } else {
                let stmts = self.at_const(ifs.else_branch).as_data.block.statements;
                self.set_members(container, stmts);
            }
        }
    }

    pub(package) const fn attr_of(self: &Self, owner: NodeId, kind: AttrKind) *const Attr {
        return switch self.attr_ix.get(&(owner as u64 << 8 | kind as u64)) {
            Some(i) => self.attrs.at((*i) as usize),
            None => null,
        };
    }

    pub(package) const fn attr_ref(self: &Self, owner: NodeId, kind: AttrKind) Option<&Attr> {
        return switch self.attr_ix.get(&(owner as u64 << 8 | kind as u64)) {
            Some(i) => Some(self.attrs.at((*i) as usize)),
            None => None,
        };
    }

    pub(package) const fn build_gated(self: &Self, item: NodeId) bool {
        let c = self.container_of(item);
        return self.gate_on(item) || c != NODE_NONE && self.gate_on(c);
    }

    const fn gate_on(self: &Self, id: NodeId) bool {
        return self.attr_of(id, AttrKind::ATTR_PLATFORM) != null || self.attr_of(id, AttrKind::ATTR_ARCH) != null || self.attr_of(
            id,
            AttrKind::ATTR_WHEN,
        ) != null;
    }

    pub(package) const fn unsafe_claims(self: &Self, owner: NodeId) u32 {
        return switch self.attr_ref(owner, AttrKind::ATTR_UNSAFE) {
            Some(at) => at.arg,
            None => 0u32,
        };
    }

    pub(package) const fn enum_has_payload(self: &Self, decl: NodeId) bool {
        let ms = self.ext(decl).aggregate.members;
        for i in 0..ms.len {
            if self.at_const(self.list(ms)[i as usize]).as_data.variant.payload.len != 0 {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn enum_int(self: &Self, decl: NodeId) u8 {
        let agg = self.ext_agg(decl);
        if self.enum_explicit(decl) {
            return agg.discr_int;
        }
        return discr_int(0, agg.members.len as i64 - 1);
    }

    pub(package) const fn enum_explicit(self: &Self, decl: NodeId) bool {
        let ms = self.ext(decl).aggregate.members;
        for i in 0..ms.len {
            if self.at_const(self.list(ms)[i as usize]).as_data.variant.value != NODE_NONE {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn member_type_node(self: &Self, mid: NodeId, is_tuple: bool) NodeId {
        let n = self.at_const(mid);
        if n.kind == NodeKind::NODE_FIELD {
            return n.as_data.field.ty;
        }
        return pick(is_tuple, mid, NODE_NONE);
    }

    @always_inline
    pub(package) const fn member_ty(self: &Self, mid: NodeId) TypeId {
        let t = self.type_of(mid);
        if t != TYPE_NONE {
            return t;
        }
        let n = self.at_const(mid);
        if n.kind == NodeKind::NODE_FIELD {
            return self.type_of(n.as_data.field.ty);
        }
        return TYPE_NONE;
    }

    pub(package) const fn item_name(self: &Self, decl: NodeId) NodeId {
        let n = self.at_const(decl);
        return switch n.kind {
            NODE_FUNCTION => self.ext_name(decl),
            NODE_STRUCT | NODE_ENUM => self.ext_name(decl),
            NODE_INTERFACE => self.ext_name(decl),
            NODE_TYPE_ALIAS => n.as_data.type_alias.name,
            NODE_CONST => n.as_data.const_def.name,
            _ => NODE_NONE,
        };
    }

    pub(package) const fn decl_name_span(self: &Self, decl: NodeId) tok::Span {
        let n = self.at_const(decl);
        if n.kind == NodeKind::NODE_LET {
            return self.at_const(n.as_data.let_stmt.name).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_PARAMETER {
            return self.at_const(n.as_data.parameter.name).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_FOR || n.kind == NodeKind::NODE_INLINE_FOR {
            let b = self.at_const(self.ext(decl).for_stmt.binding);
            if b.kind == NodeKind::NODE_IDENTIFIER {
                return b.as_data.name.text;
            }
            if b.kind == NodeKind::NODE_PATTERN_NAME && b.as_data.pattern.children.len == 0 {
                return self.at_const(b.as_data.pattern.name).as_data.name.text;
            }
            return tok::Span { start: 0, end: 0 };
        }
        if n.kind == NodeKind::NODE_PATTERN_NAME {
            return self.at_const(n.as_data.pattern.name).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_IDENTIFIER {
            return n.as_data.name.text;
        }
        return tok::Span { start: 0, end: 0 };
    }
    pub(package) const fn is_free_call(self: &Self, id: NodeId, src: str) bool {
        let d = self.at_const(id).as_data.call;
        if d.args.len != 0 {
            return false;
        }
        let c = self.at_const(d.callee);
        if c.kind != NodeKind::NODE_MEMBER || c.as_member().path {
            return false;
        }
        let msp = self.at_const(c.as_data.member.member).as_data.name.text;
        if (msp.end - msp.start) as usize != 4 {
            return false;
        }
        return src.slice(msp.start as usize, msp.end as usize) == "free";
    }
    pub(package) const fn builtin(b: BuiltinType) TypeId {
        return b as TypeId + 1;
    }
    @always_inline
    pub(package) const fn set_type(self: &mut Self, n: NodeId, t: TypeId) {
        if self.tlog_on {
            self.tlog.push(n as u64 << 32 | self.type_of(n) as u64);
        }
        let tv = if (n & NODE_BODY) != 0 {
            &mut self.b.types
        } else {
            &mut self.types
        };
        tv.set((n & NODE_BODY_MASK) as usize, t);
    }
    @always_inline
    pub(package) const fn type_of(self: &Self, n: NodeId) TypeId {
        let tv = if (n & NODE_BODY) != 0 {
            &self.b.types
        } else {
            &self.types
        };
        return tv.get_or((n & NODE_BODY_MASK) as usize, TYPE_NONE);
    }
    pub(package) const fn type_at(self: &Self, t: TypeId) &Ty {
        if (t & TYPE_PROV) == 0 {
            if let Some(g) = self.gt_ref() {
                return g.at(t as usize);
            }
        }
        let k = (t & TYPE_PROV_MASK) as usize;
        assert(k < self.pool.len(), "provisional type id outside this module's pool (another module's, or published)");
        return self.pool.at(k);
    }

    pub(package) const fn retained_bytes(self: &Self) usize {
        return self.nodes.retained() + self.ext.retained() + self.children.retained() + self.b.retained() + self.scratch.capacity() * 4 + self.resolutions.retained() + self.pool.retained() + self.used.capacity() * 4 + self.used_inst.capacity() * 4 + self.used_bits.capacity() * 8 + self.types.retained() + self.mono.capacity() * sizeof(MonoUse) + self.mono_at.capacity() * 4 + self.dyn_uses.capacity() * sizeof(DynUse) + self.dyn_at.capacity() * 4 + self.deref_uses.capacity() * sizeof(DerefUse) + self.deref_at.capacity() * 4 + self.attrs.capacity() * sizeof(Attr) + self.attr_vals.capacity() * sizeof(AttrVal) + self.metas.capacity() * sizeof(MetaAttr) + self.custom_attrs.capacity() * sizeof(CustomAttr) + self.coerces.capacity() * sizeof(CoerceUse) + self.bound_calls.capacity() * sizeof(BoundCall) + self.method_refs.capacity() * sizeof(MethodRef) + self.wide_lits.capacity() * sizeof(WideLit) + self.proj_obs.capacity() * sizeof(ProjOb) + self.dmd_uses.capacity() * sizeof(ProjOb) + self.frame_uses.capacity() * sizeof(FrameUse) + self.ob_guards.capacity() * sizeof(GuardEnt) + self.lifetime_decls.capacity() * sizeof(LifetimeDecl) + self.where_bounds.capacity() * sizeof(WhereBound) + self.seeds.capacity() * sizeof(Seed) + self.closure_facts.capacity() * sizeof(ClosureFact) + self.cap_facts.capacity() * sizeof(CapFact) + self.closure_lts.capacity() * 8 + self.free_touched.capacity() * 8 + (self.ghost_refs.capacity() + self.ghost_types.capacity()) * 8;
    }

    pub(package) fn syntax_stats(self: &Self, out: &mut SyntaxStats) {
        let nodes_cap = self.nodes.retained() + self.ext.retained() + self.b.nodes.retained() + self.b.ext.retained();
        let children_cap = self.children.retained() + self.b.children.retained();
        let resolutions = self.resolutions.retained() + self.b.resolutions.retained();
        let types = self.types.retained() + self.b.types.retained();
        out.nodes += self.nnodes();
        out.body_nodes += self.b.nodes.len();
        out.nodes_cap += nodes_cap;
        out.children += self.children.len() + self.b.children.len();
        out.body_children += self.b.children.len();
        out.children_cap += children_cap;
        out.resolutions += resolutions;
        out.types += types;
        out.pool += self.pool.retained();
        out.tables += self.retained_bytes() - nodes_cap - children_cap - resolutions - types - self.pool.retained();
        if self.nodes.len() == 0 {
            return;
        }
        let items = self.at_const(self.root).as_data.program.items;
        for i in 0..items.len {
            let id = self.list(items)[i as usize];
            let k = self.at_const(id).kind;
            if k == NodeKind::NODE_FUNCTION {
                if self.ext(id).function.body != NODE_NONE {
                    out.bodies += 1;
                }
            } else if k == NodeKind::NODE_EXTEND || k == NodeKind::NODE_INTERFACE {
                let members = if k == NodeKind::NODE_EXTEND {
                    self.ext(id).extend_def.items
                } else {
                    self.ext(id).interface_def.items
                };
                for j in 0..members.len {
                    let m = self.list(members)[j as usize];
                    if self.at_const(m).kind == NodeKind::NODE_FUNCTION && self.ext(m).function.body != NODE_NONE {
                        out.bodies += 1;
                    }
                }
            }
        }
    }

    @always_inline
    pub(package) const fn has_soa_syntax(self: &Self) bool {
        return self.soa_col_projs.len() != 0 || self.soa_elems.len() != 0 || self.soa_fors.len() != 0;
    }

    pub(package) const fn soa_col_proj_idx(self: &Self, node: NodeId) i32 {
        let mut i = self.soa_col_projs.len();
        while i > 0 {
            i -= 1;
            if self.soa_col_projs[i].node == node {
                return i as i32;
            }
        }
        return -1;
    }

    pub(package) const fn soa_elem_idx(self: &Self, node: NodeId) i32 {
        let mut i = self.soa_elems.len();
        while i > 0 {
            i -= 1;
            if self.soa_elems[i].node == node {
                return i as i32;
            }
        }
        return -1;
    }

    pub(package) const fn soa_for_idx(self: &Self, node: NodeId) i32 {
        let mut i = self.soa_fors.len();
        while i > 0 {
            i -= 1;
            if self.soa_fors[i].node == node {
                return i as i32;
            }
        }
        return -1;
    }
}

/// Diagnostic memory and node-count breakdown collected by `Ast::stats` for `--stats`.
pub(package) struct SyntaxStats {
    pub(package) nodes: usize,
    pub(package) body_nodes: usize,
    pub(package) bodies: usize,
    pub(package) children: usize,
    pub(package) body_children: usize,
    pub(package) nodes_cap: usize,
    pub(package) children_cap: usize,
    pub(package) resolutions: usize,
    pub(package) types: usize,
    pub(package) pool: usize,
    pub(package) tables: usize,
}

@always_inline
const fn slot_of(v: &Vector<u32>, vb: &Vector<u32>, node: NodeId) u32 {
    let tv = pick((node & NODE_BODY) != 0, vb, v);
    let k = (node & NODE_BODY_MASK) as usize;
    if k >= tv.len() {
        return 0;
    }
    return tv[k];
}

fn ensure_u32_len(v: &mut Vector<u32>, nodes_len: usize, need: usize) {
    let want = need.max(nodes_len);
    if v.len() >= want {
        return;
    }
    if v.len() == 0 {
        v.reserve_exact(want + 64);
    }
    v.resize_default(want);
}

fn remap_types_vec(sv: &mut SplitVec<TypeId>, map: &Vector<TypeId>) {
    let mp = map.as_slice();
    let bl = sv.base.len();
    let bp = sv.base.as_mut_slice();
    for i in 0..bl {
        let t = bp[i];
        if (t & TYPE_PROV) != 0 {
            bp[i] = mp[(t & TYPE_PROV_MASK) as usize];
        }
    }
    if sv.split != SV_UNFROZEN {
        let ol = sv.ovf.len();
        for i in 0..ol {
            let p = sv.ovf.index_mut(i);
            let t = *p;
            if (t & TYPE_PROV) != 0 {
                *p = mp[(t & TYPE_PROV_MASK) as usize];
            }
        }
    }
}

pub(package) const fn ast_numeric_suffix(src: str, start: u32, end: u32, sfx_start: &mut u32) BuiltinType {
    let len = end - start;
    if len <= 2 {
        return BT_COUNT;
    }
    let last = src[(end - 1) as usize];
    if last == b'8' {
        let c = src[(end - 2) as usize];
        if c == b'i' {
            *sfx_start = end - 2;
            return BT_I8;
        }
        if c == b'u' {
            *sfx_start = end - 2;
            return BT_U8;
        }
        return BT_COUNT;
    }
    if last == b'6' {
        if len > 3 && src[(end - 2) as usize] == b'1' {
            let c = src[(end - 3) as usize];
            if c == b'i' {
                *sfx_start = end - 3;
                return BT_I16;
            }
            if c == b'u' {
                *sfx_start = end - 3;
                return BT_U16;
            }
        }
        return BT_COUNT;
    }
    if last == b'2' || last == b'4' {
        let d2 = if last == b'2' {
            b'3'
        } else {
            b'6'
        };
        if len > 3 && src[(end - 2) as usize] == d2 {
            let c = src[(end - 3) as usize];
            if c == b'i' {
                *sfx_start = end - 3;
                return pick(last == b'2', BuiltinType::BT_I32, BuiltinType::BT_I64);
            }
            if c == b'u' {
                *sfx_start = end - 3;
                return pick(last == b'2', BuiltinType::BT_U32, BuiltinType::BT_U64);
            }
            if c == b'f' {
                let hex = src[start as usize] == b'0' && (src[(start + 1) as usize] | 0x20u8) == b'x';
                let mut ok = !hex;
                if hex {
                    let mut i = start + 2;
                    while i < end - 3 {
                        if (src[i as usize] | 0x20u8) == b'p' {
                            ok = true;
                            break;
                        }
                        i += 1;
                    }
                }
                if ok {
                    *sfx_start = end - 3;
                    return pick(last == b'2', BuiltinType::BT_F32, BuiltinType::BT_F64);
                }
            }
        }
        return BT_COUNT;
    }
    if last == b'e' && len > 5 && src[(end - 2) as usize] == b'z' && src[(end - 3) as usize] == b'i' && src[(end - 4) as usize] == b's' {
        let c = src[(end - 5) as usize];
        if c == b'i' {
            *sfx_start = end - 5;
            return BT_ISIZE;
        }
        if c == b'u' {
            *sfx_start = end - 5;
            return BT_USIZE;
        }
    }
    return BT_COUNT;
}

pub(package) fn float_literal_value(src: str, raw: tok::Span, single: bool) Option<f64> {
    let mut end = raw.end;
    let _ = ast_numeric_suffix(src, raw.start, raw.end, &mut end);
    let mut txt = src.slice(raw.start as usize, end as usize);
    let mut clean = String::new();
    if txt.contains("_") {
        for i in 0..txt.len() {
            if txt[i] != b'_' {
                clean.push_byte(txt[i]);
            }
        }
        txt = clean.as_str();
    }
    if txt.len() > 2 && txt[0] == b'0' && (txt[1] | 0x20u8) == b'x' {
        return hex_float_value(txt.slice(2, txt.len()), single);
    }
    if single {
        return switch txt.parse_f32() {
            Some(v) => Some(v),
            None => Option::<f64>::None,
        };
    }
    return txt.parse_f64();
}

const fn hex_float_value(t: str, single: bool) Option<f64> {
    let mut mant: u64 = 0;
    let mut e: i64 = 0;
    let mut sticky = false;
    let mut dot = false;
    let mut any = false;
    let mut i: usize = 0;
    while i < t.len() && (t[i] | 0x20u8) != b'p' {
        let c = t[i];
        i += 1;
        if c == b'.' && !dot {
            dot = true;
            continue;
        }
        let lc = c | 0x20u8;
        let d: u64 = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if lc >= b'a' && lc <= b'f' {
            (lc - b'a') as u64 + 10
        } else {
            return None;
        };
        any = true;
        if mant < 1u64 << 60 {
            mant = mant * 16 + d;
            if dot {
                e -= 4;
            }
        } else {
            sticky = sticky || d != 0;
            if !dot {
                e += 4;
            }
        }
    }
    if !any || i + 1 >= t.len() {
        return None;
    }
    i += 1;
    let neg = t[i] == b'-';
    if t[i] == b'-' || t[i] == b'+' {
        i += 1;
    }
    if i >= t.len() {
        return None;
    }
    let mut pe: i64 = 0;
    while i < t.len() {
        if t[i] < b'0' || t[i] > b'9' {
            return None;
        }
        if pe < 100000 {
            pe = pe * 10 + (t[i] - b'0') as i64;
        }
        i += 1;
    }
    e += if neg {
        0 - pe
    } else {
        pe
    };
    if mant == 0 {
        return Some(0.0);
    }
    if sticky {
        mant |= 1;
    }
    let prec: i64 = pick(single, 24, 53);
    let emin: i64 = pick(single, -126, -1022);
    let emax: i64 = pick(single, 127, 1023);
    let bits = 64 - mant.leading_zeros() as i64;
    let lead = e + bits - 1;
    let mut keep = prec;
    if lead < emin {
        keep = prec - (emin - lead);
    }
    let drop = bits - keep;
    if drop > 64 {
        return Some(0.0);
    }
    if drop > 0 {
        let q = if drop == 64 {
            0u64
        } else {
            mant >> drop as u64
        };
        let rem = mant - if drop == 64 {
            0u64
        } else {
            q << drop as u64
        };
        let half = 1u64 << (drop - 1) as u64;
        mant = q;
        if rem > half || rem == half && (q & 1) == 1 {
            mant += 1;
        }
        e += drop;
    }
    if mant == 0 {
        return Some(0.0);
    }
    if e + (64 - mant.leading_zeros() as i64) - 1 > emax {
        return Some(1.0 as f64 / 0.0 as f64);
    }
    let mut v = mant as f64;
    while e >= 60 {
        v = v * 1152921504606846976.0;
        e -= 60;
    }
    while e <= -60 {
        v = v / 1152921504606846976.0;
        e += 60;
    }
    if e < 0 {
        v = v / (1u64 << (0 - e) as u64) as f64;
    } else {
        v = v * (1u64 << e as u64) as f64;
    }
    return Some(v);
}

pub(package) const fn bc_decimal(src: str, raw: tok::Span) i64 {
    let mut end = raw.end;
    let sfx = ast_numeric_suffix(src, raw.start, raw.end, &mut end);
    if sfx == BuiltinType::BT_F32 || sfx == BuiltinType::BT_F64 || end <= raw.start {
        return -1;
    }
    let mut v: i64 = 0;
    for i in raw.start..end {
        let c = src[i as usize];
        if c == b'_' {
            continue;
        }
        if c < b'0' || c > b'9' || v > 0xFFFFFFFF {
            return -1;
        }
        v = v * 10 + (c - b'0') as i64;
    }
    return v;
}

/// Non-owning pointer to the package-wide shared `TypePool` (`null` before pool binding or after
/// deserialization; skipped by `Persist` so callers rebind it on load).
pub(package) struct PoolPtr {
    pub(package) p: *mut TypePool,
}

extend PoolPtr as Persist {
    fn save(self: &PoolPtr, w: &mut Writer) {}

    fn load(self: &mut PoolPtr, r: &mut Reader) {
        self.p = null;
    }
}

// Persisted image leaves zeroed semaphore bytes; `forget` avoids destroying uninitialized state.
extend psy::Semaphore as Persist {
    fn save(self: &psy::Semaphore, w: &mut Writer) {}

    fn load(self: &mut psy::Semaphore, r: &mut Reader) {
        forget(replace(self, psy::Semaphore::new(1)));
    }
}

extend<T: Copy + Persist> ChunkPool<T> as Persist {
    fn save(self: &ChunkPool<T>, w: &mut Writer) {
        w.u64(self.len() as u64);
        for i in 0..self.len() {
            self.at(i).save(w);
        }
    }

    fn load(self: &mut ChunkPool<T>, r: &mut Reader) {
        let n = r.u64() as usize;
        if n > r.left() {
            r.ok = false;
            return;
        }
        *self = ChunkPool::<T>::new();
        for _ in 0..n {
            self.push(load_new::<T>(r));
        }
    }
}

extend<T: Copy + Persist> SplitVec<T> as Persist {
    fn save(self: &SplitVec<T>, w: &mut Writer) {
        let n = self.len();
        w.u64(n as u64);
        if n == 0 {
            return;
        }
        if T::plain() && self.base_len() == n {
            w.align();
            w.bytes(self.base_ptr() as *const u8, n * sizeof(T));
            return;
        }
        for i in 0..n {
            self.at(i).save(w);
        }
    }

    fn load(self: &mut SplitVec<T>, r: &mut Reader) {
        let mut v = Vector::<T>::new();
        v.load(r);
        *self = SplitVec::<T> { base: v, split: SV_UNFROZEN, ovf: ChunkPool::<T>::new(), blen: 0 };
    }
}

extend NodeList as PlainPersist {}
extend NodeExt as PlainPersist {}
extend Node as PlainPersist {}
extend DefId as PlainPersist {}
extend MonoUse as PlainPersist {}
extend GuardEnt as PlainPersist {}
extend FrameUse as PlainPersist {}
extend ProjOb as PlainPersist {}
extend MethodRef as PlainPersist {}
extend WideLit as PlainPersist {}
extend CoerceUse as PlainPersist {}
extend BoundCall as PlainPersist {}
extend SeqPatUse as PlainPersist {}
extend MatchViewUse as PlainPersist {}
extend DynUse as PlainPersist {}
extend DerefUse as PlainPersist {}
extend Attr as PlainPersist {}
extend AttrVal as PlainPersist {}
extend MetaAttr as PlainPersist {}
extend CustomAttr as PlainPersist {}
extend LifetimeDecl as PlainPersist {}
extend Contract as PlainPersist {}
extend WhereBound as PlainPersist {}
extend FeatureCall as PlainPersist {}
extend FeatureRow as PlainPersist {}
extend UnsafeLint as PlainPersist {}
extend Seed as PlainPersist {}
extend ClosureFact as PlainPersist {}
extend CapFact as PlainPersist {}
extend BcCut as PlainPersist {}
extend ConstStep as PlainPersist {}
extend Ty as PlainPersist {}
extend TyInstance as PlainPersist {}
extend ConstLin as PlainPersist {}

// Persist `TypePool` without its rebuildable open-addressing hash tables (`tix`/`iix`).
extend TypePool as Persist {
    fn save(self: &TypePool, w: &mut Writer) {
        self.tys.save(w);
        self.insts.save(w);
        self.clins.save(w);
        self.open.save(w);
        self.simd.save(w);
        self.mask.save(w);
        self.simd_op.save(w);
        self.cpu_feature.save(w);
    }

    fn load(self: &mut TypePool, r: &mut Reader) {
        self.tys.load(r);
        self.tix = Vector::<u32>::new();
        self.tix_used = 0;
        self.insts.load(r);
        self.iix = Vector::<u32>::new();
        self.iix_used = 0;
        self.clins.load(r);
        self.open.load(r);
        self.simd.load(r);
        self.mask.load(r);
        self.simd_op.load(r);
        self.cpu_feature.load(r);
        if r.ok {
            if self.tys.len() != 0 {
                let _ = ix_ready(&mut self.tix, &mut self.tix_used, &self.tys);
            }
            if self.insts.len() != 0 {
                let _ = ix_ready(&mut self.iix, &mut self.iix_used, &self.insts);
            }
        }
    }
}
