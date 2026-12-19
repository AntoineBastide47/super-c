// The typed-facts boundary: every semantic decision the type checker records for a body -- node
// types, resolutions, call targets, bound-call conformances, generic arguments, operator methods,
// coercion/dereference sequences, dynamic conversions, wide literals and captures -- behind ONE
// read-only interface. Core IR lowering and every later new
// consumer reads these accessors, never the Ast side tables directly, so the tables can move off
// `Ast` without touching consumers. Nothing here mutates.
//
// The freeze contract (enforced by the driver's SC_FACTS_CHECK mode after borrow checking AND after
// codegen): at type-check completion every semantic DECISION table is final -- nodes, children,
// resolutions, per-node types, coercions, bound calls, mono/method-instance demands, method_refs,
// dyn/deref selections, wide literals, attributes, lifetime declarations, call_info, op_method,
// pattern values. Every later stage (borrow checking, Core IR lowering, instance planning, const-eval
// fold discharge, emission) reads this data frozen. The ONE sanctioned mutation is interning: the type
// pools (the module's `pool` and the package table `gt`, with their instances, const-expression
// forms and index tables) grow append-only whenever a later stage interns a substituted or replayed
// type, and an interned entry is never removed or renumbered -- growth changes no existing answer.
// A batch build frees a table, or its body-arena part, at its last reader (`Ast::Released`: the
// body-node `call_info` and `mono` entries with the body arena, `method_refs` and `seeds` after the
// checks); the check holds the table to its snapshot up to that point and to its released length after.
import ast::ast as *;

/// Read-only view of one module's typed AST. Holds a raw pointer because consumers thread it through
/// stages that also hold the package; the Ast must outlive the view (it always does: views are built
/// per pass over a loaded package).
pub(package) struct TypedFacts {
    pub(package) ast: *const Ast,
    /// The reader cannot see this item's checked state (`graph::items::visible`): every TYPED
    /// accessor answers as an unchecked item would (syntax accessors stay live), whatever a
    /// worker has done with it, so every schedule reads the same facts.
    pub(package) unchecked_view: bool,
}

extend TypedFacts {
    pub(package) const fn of(a: *const Ast) TypedFacts {
        return TypedFacts { ast: a, unchecked_view: false };
    }

    pub(package) const fn a(self: &Self) &Ast {
        return unsafe &*self.ast;
    }

    /// The node itself (syntax structure stays readable through the boundary).
    pub(package) const fn node(self: &Self, n: NodeId) &Node {
        return self.a().at_const(n);
    }

    /// The payload node `n` keeps outside itself (`Ast::ext`).
    pub(package) const fn ext(self: &Self, n: NodeId) &NodeExt {
        return self.a().ext(n);
    }

    pub(package) const fn ext_for(self: &Self, n: NodeId) ast::ForData {
        return self.a().ext_for(n);
    }

    pub(package) const fn ext_closure(self: &Self, n: NodeId) ast::ClosureData {
        return self.a().ext_closure(n);
    }

    pub(package) const fn list(self: &Self, l: NodeList) []NodeId {
        return self.a().list(l);
    }

    /// The checked type of expression/decl node `n`.
    pub(package) const fn node_type(self: &Self, n: NodeId) TypeId {
        if self.unchecked_view {
            return TYPE_NONE;
        }
        return self.a().type_of(n);
    }

    pub(package) const fn ty(self: &Self, t: TypeId) &Ty {
        return self.a().type_at(t);
    }

    pub(package) const fn instance(self: &Self, i: u32) &TyInstance {
        return self.a().instance(i);
    }

    /// `Ast::targs_of`: instance `t`, or a vector or mask as the instance it stands for.
    pub(package) const fn targs_of(self: &Self, t: TypeId, out: &mut TyInstance) bool {
        return self.a().targs_of(t, out);
    }

    pub(package) const fn lanes(self: &Self, y: &Ty) u64 {
        return self.a().lanes(y);
    }

    /// The resolved declaration a reference names (module-qualified).
    pub(package) const fn res(self: &Self, n: NodeId) DefId {
        return self.a().resolution_def(n); // resolution is resolve-final: live in every view
    }

    /// The type args recorded for `n` (turbofish/inference), or null.
    pub(package) const fn type_args(self: &Self, n: NodeId) *const MonoUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().type_args(n);
    }

    /// The type args recorded for `n` (turbofish/inference), if any.
    pub(package) const fn type_args_opt(self: &Self, n: NodeId) Option<MonoUse> {
        let p = self.type_args(n);
        if p == null {
            return None;
        }
        return Some(*unsafe &*p);
    }

    /// The call target + ABI data the type checker selected at call node `n`
    /// ((fmod << 40 | fdecl << 8 | skip) -- the record borrowck replays), or None.
    pub(package) const fn call_info(self: &Self, n: NodeId) Option<u64> {
        if self.unchecked_view {
            return None;
        }
        return self.a().call_info_of(n);
    }

    /// The operator method selected at operator node `n` ((module << 32 | node)), or None.
    /// Whether array index node `n` checks its index at run time (`Ast::checked_index`).
    pub(package) const fn index_checked(self: &Self, n: NodeId) bool {
        return self.a().checked_index.contains(&n);
    }

    pub(package) const fn op_method(self: &Self, n: NodeId) Option<u64> {
        if self.unchecked_view {
            return None;
        }
        return switch self.a().op_method.get(&n) {
            Some(v) => Some(*v),
            None => Option::<u64>::None,
        };
    }

    /// The value of integer constant pattern `n` (a literal-pattern value or a range bound) in the
    /// matched type, as two's complement bits, or None.
    pub(package) const fn pat_value(self: &Self, n: NodeId) Option<u64> {
        if self.unchecked_view {
            return None;
        }
        return switch self.a().pat_vals.get(&n) {
            Some(v) => Some(*v),
            None => Option::<u64>::None,
        };
    }

    /// The conversion recorded at `n` (`target::from(expr)` or a builtin widening), or null.
    pub(package) const fn coercion(self: &Self, n: NodeId) *const CoerceUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().coerce_of(n);
    }

    /// The conversion recorded at `n`, if any.
    pub(package) const fn coercion_opt(self: &Self, n: NodeId) Option<CoerceUse> {
        let p = self.coercion(n);
        if p == null {
            return None;
        }
        return Some(*unsafe &*p);
    }

    /// The `dyn I<args>` naming the conformance bound call `n` dispatches to, or TYPE_NONE.
    pub(package) const fn bound_call(self: &Self, n: NodeId) TypeId {
        if self.unchecked_view {
            return TYPE_NONE;
        }
        return self.a().bound_call_of(n);
    }

    /// The `SeqIndex<T, S>` dispatch recorded at `NODE_PATTERN_SLICE` `n`, or null.
    pub(package) const fn seq_pat(self: &Self, n: NodeId) *const SeqPatUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().seq_pat_of(n);
    }

    /// The `MatchView` dispatch recorded at `NODE_MATCH` or nested pattern `n`, or null.
    pub(package) const fn match_view(self: &Self, n: NodeId) *const MatchViewUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().match_view_of(n);
    }

    /// The auto-dereference chain recorded at `n` (receiver adjustments, in order), or null.
    pub(package) const fn derefs(self: &Self, n: NodeId) *const DerefUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().deref_use_at(n);
    }

    /// The auto-dereference chain recorded at `n`, if any.
    pub(package) const fn derefs_opt(self: &Self, n: NodeId) Option<DerefUse> {
        let p = self.derefs(n);
        if p == null {
            return None;
        }
        return Some(*unsafe &*p);
    }

    /// The dynamic-interface erasure recorded at `n`, or null.
    pub(package) const fn dyn_conv(self: &Self, n: NodeId) *const DynUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().dyn_use_at(n);
    }

    /// The wide-literal record for `n` (limbs already two's-complemented/masked), or null.
    pub(package) const fn wide_lit(self: &Self, n: NodeId) *const WideLit {
        if self.unchecked_view {
            return null;
        }
        let i = self.a().wide_lit_of(n);
        if i < 0 {
            return null;
        }
        return self.a().wide_lits.at(i as usize);
    }

    /// A closure's captures: the binding list the type checker recorded on the closure node (its
    /// `mut_caps` mask names the captures taken as implicit `&mut`).
    pub(package) const fn captures(self: &Self, closure: NodeId) NodeList {
        return self.ext(closure).closure.captures;
    }
}

/// Type-check completion watermarks for one module: the length of every semantic table when the
/// checker finished. SC_FACTS_CHECK compares these after later stages -- borrow checking must change
/// nothing; codegen/propagation changes must stay inside the documented allowlist above.
pub(package) struct FactsWatermark {
    pub(package) n: [usize; WM_N],
}

const WM_N: usize = 25;
// The first WM_BODY entries are module tables; the next four are body-arena tables, checked only
// while the arena is live (the driver releases it after the instance graph; see
// `Package::release_bodies`).
const WM_BODY: usize = 4;
// The entries of the tables the batch driver frees at their last reader (`Ast::Released`).
const WM_MONO: usize = 11;
const WM_METHOD_REFS: usize = 12;
const WM_CALL_INFO: usize = 20;
const WM_NAMES: [str<'static>; WM_N] = [
    "nodes",
    "children",
    "resolutions",
    "types",
    "body nodes",
    "body children",
    "body resolutions",
    "body types",
    "coerces",
    "coerce_at",
    "bound_calls",
    "mono",
    "method_refs",
    "dyn_uses",
    "deref_uses",
    "wide_lits",
    "attrs",
    "metas",
    "custom_attrs",
    "lifetime_decls",
    "call_info",
    "op_method",
    "pat_vals",
    "seq_pats",
    "match_views",
];
static_assert(WM_NAMES[WM_MONO] == "mono", "WM_MONO names the mono entry");
static_assert(WM_NAMES[WM_METHOD_REFS] == "method_refs", "WM_METHOD_REFS names the method_refs entry");
static_assert(WM_NAMES[WM_CALL_INFO] == "call_info", "WM_CALL_INFO names the call_info entry");

/// Snapshot module `a`'s semantic-table lengths, in WM_NAMES order.
pub(package) const fn watermark(a: &Ast) FactsWatermark {
    return FactsWatermark {
        n: [
            a.nodes.len(),
            a.children.len(),
            a.resolutions.len(),
            a.types.len(),
            a.b.nodes.len(),
            a.b.children.len(),
            a.b.resolutions.len(),
            a.b.types.len(),
            a.coerces.len(),
            a.coerce_at.len(),
            a.bound_calls.len(),
            a.mono.len(),
            a.method_refs.len(),
            a.dyn_uses.len(),
            a.deref_uses.len(),
            a.wide_lits.len(),
            a.attrs.len(),
            a.metas.len(),
            a.custom_attrs.len(),
            a.lifetime_decls.len(),
            a.call_info.len(),
            a.op_method.len(),
            a.pat_vals.len(),
            a.seq_pats.len(),
            a.match_views.len(),
        ],
    };
}

/// Compare a stored watermark against module `a`'s current tables; report every difference through
/// stderr prefixed with `facts-check:`. Returns the number of differences. One strict set applies
/// after EVERY later stage -- borrow checking, lowering, planning, and codegen all read frozen
/// semantic data; only the intern pools (see the module header) may grow. A table the batch driver
/// freed at its last reader must match the snapshot up to its release and its released length
/// since, and must be released at its point: the body facts with the body arena, `method_refs` and
/// `seeds` once `after_checks`.
@cold
pub(package) fn watermark_check(a: &Ast, w: &FactsWatermark, mid: u32, after_checks: bool) u32 {
    let now = watermark(a);
    let live_body = a.b.nodes.len() != 0;
    let mut d: u32 = 0;
    for k in 0..WM_N {
        if !live_body && k >= WM_BODY && k < 2 * WM_BODY {
            continue;
        }
        let was = w.n[k];
        let cur = now.n[k];
        let r = if k == WM_MONO {
            a.mono_rel
        } else if k == WM_METHOD_REFS {
            a.method_refs_rel
        } else if k == WM_CALL_INFO {
            a.call_info_rel
        } else {
            Released { on: false, pre: 0, post: 0 }
        };
        if r.on {
            d += wm_diff(mid, k, was, r.pre as usize, " up to its release");
            d += wm_diff(mid, k, r.post as usize, cur, " after its release");
        } else {
            d += wm_diff(mid, k, was, cur, "");
        }
    }
    if a.call_info_rel.on != a.b.released || a.mono_rel.on != a.b.released {
        wm_report(mid, "the body facts are not released with the body arena");
        d += 1;
    }
    if after_checks && (!a.method_refs_rel.on || !a.seeds_rel.on) {
        wm_report(mid, "method_refs and seeds are not released after the checks");
        d += 1;
    }
    return d;
}

// Report table `k` of module `mid` going from length `was` to `cur` (`when` qualifies it), as 1.
@cold
fn wm_diff(mid: u32, k: usize, was: usize, cur: usize, when: str) u32 {
    if was == cur {
        return 0;
    }
    let mut s = String::from_str(WM_NAMES[k]);
    s.push_str(" ");
    s.push_u64(was as u64);
    s.push_str(" -> ");
    s.push_u64(cur as u64);
    s.push_str(when);
    wm_report(mid, &s);
    return 1;
}

@cold
fn wm_report(mid: u32, what: str) {
    let mut s = String::from_str("facts-check: module ");
    s.push_u64(mid);
    s.push_str(": ");
    s.push_str(what);
    s.eprintln();
}
