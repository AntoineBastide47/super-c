// Read-only typed-facts boundary and freeze-contract verifier (`SC_FACTS_CHECK`) over one module's
// `Ast`. Every post-typecheck pass reads semantic decisions through `TypedFacts`, never mutating
// decision tables; only append-only type-pool interning (`pool`, `gt`) and documented batch-build
// table releases (`Ast::Released`) may alter lengths after typecheck completes.
import ast::ast as *;

/// Read-only view over a module's typed `Ast`.
/// Safety: the backing `Ast` must outlive this view; raw pointer avoids borrowing the whole `Package`.
pub(package) struct TypedFacts {
    pub(package) ast: *const Ast,
    /// When true, typed accessors answer as an unchecked item while syntax/resolution stay live
    /// (`graph::items::visible`), keeping worker schedules deterministic.
    pub(package) unchecked_view: bool,
}

extend TypedFacts {
    pub(package) const fn of(a: *const Ast) TypedFacts {
        return TypedFacts { ast: a, unchecked_view: false };
    }

    pub(package) const fn a(self: &Self) &Ast {
        return unsafe &*self.ast;
    }

    pub(package) const fn node(self: &Self, n: NodeId) &Node {
        return self.a().at_const(n);
    }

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

    pub(package) const fn targs_of(self: &Self, t: TypeId, out: &mut TyInstance) bool {
        return self.a().targs_of(t, out);
    }

    pub(package) const fn lanes(self: &Self, y: &Ty) u64 {
        return self.a().lanes(y);
    }

    pub(package) const fn res(self: &Self, n: NodeId) DefId {
        // Resolution is finalized before typecheck and stays live in unchecked views.
        return self.a().resolution_def(n);
    }

    pub(package) const fn type_args(self: &Self, n: NodeId) *const MonoUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().type_args(n);
    }

    pub(package) const fn type_args_opt(self: &Self, n: NodeId) Option<MonoUse> {
        let p = self.type_args(n);
        if p == null {
            return None;
        }
        return Some(*unsafe &*p);
    }

    /// Return packed call target and ABI skip `(fmod << 40 | fdecl << 8 | skip)`, or `None`.
    pub(package) const fn call_info(self: &Self, n: NodeId) Option<u64> {
        if self.unchecked_view {
            return None;
        }
        return self.a().call_info_of(n);
    }

    pub(package) const fn index_checked(self: &Self, n: NodeId) bool {
        return self.a().checked_index.contains(&n);
    }

    /// Return operator method `(module << 32 | node)` chosen by typecheck, or `None`.
    pub(package) const fn op_method(self: &Self, n: NodeId) Option<u64> {
        if self.unchecked_view {
            return None;
        }
        return switch self.a().op_method.get(&n) {
            Some(v) => Some(*v),
            None => Option::<u64>::None,
        };
    }

    /// Return the integer pattern value at `n` as two's-complement bits in the matched type, or `None`.
    pub(package) const fn pat_value(self: &Self, n: NodeId) Option<u64> {
        if self.unchecked_view {
            return None;
        }
        return switch self.a().pat_vals.get(&n) {
            Some(v) => Some(*v),
            None => Option::<u64>::None,
        };
    }

    pub(package) const fn coercion(self: &Self, n: NodeId) *const CoerceUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().coerce_of(n);
    }

    pub(package) const fn coercion_opt(self: &Self, n: NodeId) Option<CoerceUse> {
        let p = self.coercion(n);
        if p == null {
            return None;
        }
        return Some(*unsafe &*p);
    }

    pub(package) const fn bound_call(self: &Self, n: NodeId) TypeId {
        if self.unchecked_view {
            return TYPE_NONE;
        }
        return self.a().bound_call_of(n);
    }

    pub(package) const fn seq_pat(self: &Self, n: NodeId) *const SeqPatUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().seq_pat_of(n);
    }

    pub(package) const fn match_view(self: &Self, n: NodeId) *const MatchViewUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().match_view_of(n);
    }

    pub(package) const fn derefs(self: &Self, n: NodeId) *const DerefUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().deref_use_at(n);
    }

    pub(package) const fn derefs_opt(self: &Self, n: NodeId) Option<DerefUse> {
        let p = self.derefs(n);
        if p == null {
            return None;
        }
        return Some(*unsafe &*p);
    }

    pub(package) const fn dyn_conv(self: &Self, n: NodeId) *const DynUse {
        if self.unchecked_view {
            return null;
        }
        return self.a().dyn_use_at(n);
    }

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

    pub(package) const fn captures(self: &Self, closure: NodeId) NodeList {
        return self.ext(closure).closure.captures;
    }
}

/// Snapshot of per-module semantic table lengths at typecheck completion (`WM_NAMES` order).
pub(package) struct FactsWatermark {
    pub(package) n: [usize; WM_N],
}

const WM_N: usize = 25;
// Indices [WM_BODY, 2*WM_BODY) track body-arena tables, checked only while the body arena is live.
const WM_BODY: usize = 4;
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

/// Compare snapshot `w` against `a`'s current tables and report mismatches to stderr under
/// `facts-check:`. Enforces batch-build release points: body facts must release with the body
/// arena, and `method_refs`/`seeds` must release once `after_checks` is true.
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
