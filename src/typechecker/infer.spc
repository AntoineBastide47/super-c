// Body-local type inference state and rollback solver for one function body at a time.
// Owns per-body walk flags (`InferenceContext`) and dense type/const variables (`Solver`)
// with snapshot rollback and nested call sessions; nothing here is published outside the walk.
import ast::ast as *;
import module::loader as loader;

/// Tagged 30-bit inference term: `00` published `TypeId`, `01` type var, `11` const var.
pub(package) type InferTy = u32;
pub(package) const IT_TAG_PUB: u32 = 0;
pub(package) const IT_TAG_VAR: u32 = 1;
pub(package) const IT_TAG_CVAR: u32 = 3;
pub(package) const IT_UNBOUND: u32 = 0xFFFFFFFF; /// sentinel for an unbound slot, never a valid `InferTy`

pub(package) const fn it_pub(t: TypeId) InferTy {
    return t;
}
pub(package) const fn it_var(v: u32) InferTy {
    return IT_TAG_VAR << 30 | v;
}
pub(package) const fn it_cvar(c: u32) InferTy {
    return IT_TAG_CVAR << 30 | c;
}
pub(package) const fn it_tag(t: InferTy) u32 {
    return t >> 30;
}
pub(package) const fn it_payload(t: InferTy) u32 {
    return t & 0x3FFFFFFF;
}
pub(package) const fn it_is_cvar(t: InferTy) bool {
    return it_tag(t) == IT_TAG_CVAR;
}

const LK_BINDING: u8 = 0;
const LK_CBIND: u8 = 1;

// Undo-log entry for `Solver::rollback`, recording the prior value of either a type-variable
// binding (`LK_BINDING`) or a const-variable binding (`LK_CBIND`) at slot `idx`.
struct LogEnt {
    pub(package) kind: u8,
    pub(package) idx: u32,
    pub(package) old: u64,
}

/// Watermark for a nested overload probe that rolls back without disturbing the enclosing session.
pub(package) struct ProbeMark {
    pub(package) snap: Snapshot,
    pub(package) base: u32, /// relative to `sess.pd`
}

/// Undo watermark capturing solver vector lengths for O(delta) rollback of speculative probes.
pub(package) struct Snapshot {
    pub(package) log: u32,
    pub(package) nvars: u32,
    pub(package) ncvars: u32,
    pub(package) nbounds: u32,
    pub(package) nconflicts: u32,
    pub(package) ntype_conflicts: u32,
}

/// Active call-session start offsets; nested calls (postponed closure bodies) stack above `sess`.
pub(package) struct SessionMark {
    pub(package) pd: u32,
    pub(package) bounds: u32,
    pub(package) cconflicts: u32,
    pub(package) type_conflicts: u32,
}

// Deferred subtype or equality (`eq == true`) constraint on inference type variable `var`.
struct BoundRec {
    pub(package) var: u32,
    pub(package) ty: TypeId,
    pub(package) eq: bool,
}

/// Recorded unification mismatch between two incompatible concrete types bound to the same var.
pub(package) struct TypeConflict {
    pub(package) first: TypeId,
    pub(package) later: TypeId,
}

/// Per-body mutable walk state reset per function by `check_item`; no pointer into it escapes.
pub(package) struct InferenceContext {
    pub(package) current_returns: NodeList,
    pub(package) current_fn: NodeId,
    pub(package) clos_stack: [NodeId; 8],
    pub(package) nclos: u32,
    pub(package) closure_depth: u32,
    pub(package) unsafe_depth: u32,
    pub(package) unsafe_used: u32, /// ops in the innermost active `unsafe` that needed it (lint)
    pub(package) unsafe_at: u32, /// innermost `unsafe` marker `start + 1`, or `0`
    pub(package) unsafe_feat: u32, /// feature-gated calls inside the innermost active `unsafe`
    pub(package) mret_call: NodeId,
    pub(package) mret_ok: NodeId, /// only call node whose context accepts multiple return values
    pub(package) stmt_match: NodeId, /// statement-position `switch`/`if let` whose arms join no type
    pub(package) mret_types: [TypeId; 8],
    pub(package) mret_n: u8,
    pub(package) mret_total: u32,
    pub(package) call_args: NodeList, /// arguments of the call whose callee is being resolved
    pub(package) call_targs: NodeList, /// callee turbofish arguments visible during overload selection
    pub(package) args_pre: u8, /// bit `i` marks argument `i` already checked during overload selection
    pub(package) callee_node: NodeId, /// active call's callee node (distinguishes call from fn-ptr value)
    pub(package) addr_ctx: bool,
    pub(package) write_node: NodeId, /// place written by assignment or `&mut` (past `unsafe`/`move`)
    pub(package) store_node: NodeId, /// place overwritten by plain `=` without reading its old value
    pub(package) member_obj: NodeId, /// non-method field-access object checked for union crossings
    pub(package) union_cross: bool, /// set when `member_obj` crosses a union with invalid bit patterns
    pub(package) proj_obj_ok: bool, /// one-shot: identifier under check is a member-access object
    pub(package) coerce_depth: i32, /// re-entrancy guard for `tc_coerce_from`
    pub(package) sv: Solver,
}

extend InferenceContext {
    pub(package) fn new() InferenceContext {
        return InferenceContext {
            current_returns: NodeList { start: 0, len: 0 },
            current_fn: NODE_NONE,
            nclos: 0,
            closure_depth: 0,
            unsafe_depth: 0,
            unsafe_used: 0,
            mret_call: NODE_NONE,
            mret_ok: NODE_NONE,
            stmt_match: NODE_NONE,
            mret_n: 0,
            mret_total: 0,
            call_args: NodeList { start: 0, len: 0 },
            call_targs: NodeList { start: 0, len: 0 },
            args_pre: 0,
            callee_node: NODE_NONE,
            addr_ctx: false,
            write_node: NODE_NONE,
            store_node: NODE_NONE,
            member_obj: NODE_NONE,
            union_cross: false,
            proj_obj_ok: false,
            coerce_depth: 0,
            sv: Solver::new(),
        };
    }
}

/// Dense variable solver with undo-log rollback and nested per-call generic sessions.
/// Every binding holds a published `TypeId`, so resolution completes in one step.
pub(package) struct Solver {
    pub(package) ast: *mut Ast, /// borrowed live module `Ast` for read-only pool lookups
    v_binding: Vector<u32>,
    c_ty: Vector<u32>,
    c_bound: Vector<bool>,
    log: Vector<LogEnt>,
    bounds: Vector<BoundRec>,
    pub(package) cconflicts: Vector<TypeConflict>,
    pub(package) type_conflicts: Vector<TypeConflict>,
    s_pd: Vector<DefId>,
    s_slot: Vector<u32>,
    pub(package) sess: SessionMark,
}

extend Solver {
    pub(package) fn new() Solver {
        return Solver {
            ast: null,
            v_binding: Vector::<u32>::new(),
            c_ty: Vector::<u32>::new(),
            c_bound: Vector::<bool>::new(),
            log: Vector::<LogEnt>::new(),
            bounds: Vector::<BoundRec>::new(),
            cconflicts: Vector::<TypeConflict>::new(),
            type_conflicts: Vector::<TypeConflict>::new(),
            s_pd: Vector::<DefId>::new(),
            s_slot: Vector::<u32>::new(),
            sess: SessionMark { pd: 0, bounds: 0, cconflicts: 0, type_conflicts: 0 },
        };
    }

    pub(package) fn var_new(self: &mut Self) u32 {
        let v = self.v_binding.len() as u32;
        self.v_binding.push(IT_UNBOUND);
        return v;
    }

    pub(package) fn cvar_new(self: &mut Self) u32 {
        let c = self.c_ty.len() as u32;
        self.c_ty.push(0);
        self.c_bound.push(false);
        return c;
    }

    pub(package) const fn resolve(self: &Self, t: InferTy) InferTy {
        if it_tag(t) != IT_TAG_VAR {
            return t;
        }
        let b = self.v_binding[it_payload(t) as usize];
        if b == IT_UNBOUND {
            return t;
        }
        return b;
    }

    pub(package) const fn snapshot(self: &Self) Snapshot {
        return Snapshot {
            log: self.log.len() as u32,
            nvars: self.v_binding.len() as u32,
            ncvars: self.c_ty.len() as u32,
            nbounds: self.bounds.len() as u32,
            nconflicts: self.cconflicts.len() as u32,
            ntype_conflicts: self.type_conflicts.len() as u32,
        };
    }

    /// Restore bindings and table lengths to `s`.
    pub(package) fn rollback(self: &mut Self, s: &Snapshot) {
        // Replay backwards before truncating: log entries may overwrite pre-snapshot slots.
        let mut i = self.log.len();
        while i > s.log as usize {
            i -= 1;
            let e = self.log[i];
            if e.kind == LK_BINDING {
                self.v_binding.set(e.idx as usize, e.old as u32);
            } else {
                // `LK_CBIND` packs the old `TypeId` in low 32 bits and `c_bound` in bit 63.
                self.c_bound.set(e.idx as usize, (e.old >> 63 & 1) == 1);
                self.c_ty.set(e.idx as usize, e.old as u32);
            }
        }
        self.log.truncate(s.log as usize);
        self.v_binding.truncate(s.nvars as usize);
        self.c_ty.truncate(s.ncvars as usize);
        self.c_bound.truncate(s.ncvars as usize);
        self.bounds.truncate(s.nbounds as usize);
        self.cconflicts.truncate(s.nconflicts as usize);
        self.type_conflicts.truncate(s.ntype_conflicts as usize);
    }

    fn log_binding(self: &mut Self, v: u32) {
        self.log.push(LogEnt { kind: LK_BINDING, idx: v, old: self.v_binding[v as usize] });
    }
    fn log_cbind(self: &mut Self, c: u32) {
        let mut packed = self.c_ty[c as usize] as u64;
        if self.c_bound[c as usize] {
            packed = packed | 1u64 << 63;
        }
        self.log.push(LogEnt { kind: LK_CBIND, idx: c, old: packed });
    }

    pub(package) fn bind(self: &mut Self, v: u32, t: TypeId) {
        assert(self.v_binding[v as usize] == IT_UNBOUND, "bind on a bound variable");
        self.log_binding(v);
        self.v_binding.set(v as usize, it_pub(t));
    }

    /// Bind const variable `c` to canonical const id `ty`.
    /// Keeps the first binding and records a `cconflicts` entry on disagreement.
    pub(package) fn cbind(self: &mut Self, c: u32, ty: TypeId) bool {
        if self.c_bound[c as usize] {
            if self.c_ty[c as usize] == ty || self.c_ty[c as usize] == TYPE_ERROR {
                return true;
            }
            self.cconflicts.push(TypeConflict { first: self.c_ty[c as usize], later: ty });
            return false;
        }
        self.log_cbind(c);
        self.c_bound.set(c as usize, true);
        self.c_ty.set(c as usize, ty);
        return true;
    }

    pub(package) const fn probe_begin(self: &mut Self) ProbeMark {
        return ProbeMark { snap: self.snapshot(), base: self.s_pd.len() as u32 - self.sess.pd };
    }

    pub(package) fn probe_end(self: &mut Self, m: &ProbeMark) {
        self.rollback(&m.snap);
        self.s_pd.truncate((self.sess.pd + m.base) as usize);
        self.s_slot.truncate((self.sess.pd + m.base) as usize);
    }

    pub(package) fn session_begin(self: &mut Self) {
        self.s_pd.truncate(self.sess.pd as usize);
        self.s_slot.truncate(self.sess.pd as usize);
        self.bounds.truncate(self.sess.bounds as usize);
        self.cconflicts.truncate(self.sess.cconflicts as usize);
    }

    pub(package) const fn session_open(self: &mut Self) SessionMark {
        let outer = self.sess;
        self.sess = SessionMark {
            pd: self.s_pd.len() as u32,
            bounds: self.bounds.len() as u32,
            cconflicts: self.cconflicts.len() as u32,
            type_conflicts: self.type_conflicts.len() as u32,
        };
        return outer;
    }

    pub(package) fn session_close(self: &mut Self, outer: &SessionMark) {
        self.session_begin();
        self.type_conflicts.truncate(self.sess.type_conflicts as usize);
        self.sess = *outer;
    }

    pub(package) fn map_param(self: &mut Self, d: DefId, is_const: bool) u32 {
        let slot = self.s_pd.len() as u32 - self.sess.pd;
        self.s_pd.push(d);
        if is_const {
            self.s_slot.push(it_cvar(self.cvar_new()));
        } else {
            self.s_slot.push(it_var(self.var_new()));
        }
        return slot;
    }

    /// Return the newest active-session slot for `d`, or `-1` if unmapped.
    /// Reverse scan lets probe mappings shadow enclosing call-session mappings.
    pub(package) const fn slot_of(self: &Self, d: DefId) i32 {
        let mut i = self.s_pd.len();
        while i > self.sess.pd as usize {
            i -= 1;
            if self.s_pd[i].module == d.module && self.s_pd[i].node == d.node {
                return (i - self.sess.pd as usize) as i32;
            }
        }
        return -1;
    }

    pub(package) const fn slot_count(self: &Self) u32 {
        return (self.s_pd.len() - self.sess.pd as usize) as u32;
    }

    pub(package) const fn slot_def(self: &Self, slot: u32) DefId {
        return self.s_pd[(self.sess.pd + slot) as usize];
    }

    const fn slot_ty(self: &Self, slot: u32) InferTy {
        return self.s_slot[(self.sess.pd + slot) as usize];
    }

    // Poisoned slots absorb further evidence so one error never cascades into conflicts.
    fn poison(self: &mut Self, t: InferTy) {
        let v = it_payload(t);
        if it_is_cvar(t) {
            if !self.c_bound[v as usize] || self.c_ty[v as usize] != TYPE_ERROR {
                self.log_cbind(v);
                self.c_bound.set(v as usize, true);
                self.c_ty.set(v as usize, TYPE_ERROR);
            }
        } else if self.v_binding[v as usize] != it_pub(TYPE_ERROR) {
            self.log_binding(v);
            self.v_binding.set(v as usize, it_pub(TYPE_ERROR));
        }
    }

    fn s_const_ev(self: &mut Self, t: InferTy, ty: TypeId) {
        // Safety: `self.ast` points to the live module `Ast` installed by `TypeChecker::new`.
        let k = unsafe (&*self.ast).type_at(ty).kind;
        if k == TypeKind::TYPE_CONST || k == TypeKind::TYPE_CONST_EXPR || k == TypeKind::TYPE_GENERIC {
            let _ = self.cbind(it_payload(t), ty);
        }
    }

    fn s_record(self: &mut Self, slot: u32, ty: TypeId, push_bound: bool, eq: bool, bind_unbound: bool) {
        let t = self.slot_ty(slot);
        if ty == TYPE_ERROR {
            self.poison(t);
            return;
        }
        if it_is_cvar(t) {
            self.s_const_ev(t, ty);
            return;
        }
        let v = it_payload(t);
        if push_bound {
            self.bounds.push(BoundRec { var: v, ty: ty, eq: eq });
        }
        if bind_unbound && self.v_binding[v as usize] == IT_UNBOUND {
            self.bind(v, ty);
        }
    }

    /// Bind `slot` from an explicit turbofish argument; first binding wins.
    pub(package) fn s_explicit(self: &mut Self, slot: u32, ty: TypeId) {
        self.s_record(slot, ty, false, false, true);
    }

    /// Record invariant (nested-position) evidence for `slot`; binds if unbound.
    pub(package) fn s_eq(self: &mut Self, slot: u32, ty: TypeId) {
        self.s_record(slot, ty, true, true, true);
    }

    /// Record directional lower-bound evidence for `slot`, joined at `s_resolve`.
    pub(package) fn s_lb(self: &mut Self, slot: u32, ty: TypeId) {
        self.s_record(slot, ty, true, false, false);
    }

    /// Resolve `slot` to a published `TypeId`, or `TYPE_NONE` if undetermined.
    /// Exact bindings win; directional bounds resolve only to a unique upper bound under `conv`
    /// so source order never picks a type.
    pub(package) fn s_resolve(self: &mut Self, slot: u32, conv: fn(*mut Ast, TypeId, TypeId) bool) TypeId {
        let t = self.slot_ty(slot);
        if it_is_cvar(t) {
            let c = it_payload(t);
            if !self.c_bound[c as usize] {
                return TYPE_NONE;
            }
            return self.c_ty[c as usize];
        }
        let head = self.resolve(t);
        if it_tag(head) == IT_TAG_PUB {
            return it_payload(head);
        }
        let v = it_payload(head);
        let mut best = TYPE_NONE;
        for i in self.sess.bounds as usize..self.bounds.len() {
            let bnd = self.bounds[i];
            if bnd.eq || bnd.var != v || bnd.ty == TYPE_NONE {
                continue;
            }
            if best == TYPE_NONE {
                best = bnd.ty;
            } else if best != bnd.ty {
                if conv(self.ast, best, bnd.ty) && !conv(self.ast, bnd.ty, best) {
                    best = bnd.ty;
                } else if !conv(self.ast, bnd.ty, best) {
                    self.type_conflicts.push(TypeConflict { first: best, later: bnd.ty });
                    best = TYPE_NONE;
                    break;
                }
            }
        }
        if best != TYPE_NONE {
            // Re-verify all bounds against `best`: a late maximal bound can miss earlier incomparable ones.
            for i in self.sess.bounds as usize..self.bounds.len() {
                let bnd = self.bounds[i];
                if bnd.eq || bnd.var != v || bnd.ty == TYPE_NONE {
                    continue;
                }
                if bnd.ty != best && !conv(self.ast, bnd.ty, best) {
                    best = TYPE_NONE;
                    break;
                }
            }
        }
        if best != TYPE_NONE {
            self.bind(v, best);
        }
        return best;
    }
}
