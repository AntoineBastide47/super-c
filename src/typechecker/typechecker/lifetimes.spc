// Lifetime solver (`LtWalk`, `LtSys`, `FnShape`), closure capture mutability/ownership,
// generic-fn and `dyn fn` coercions, `SlotVariance`, and mismatch diagnostics.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import module::loader as loader;
import typechecker::render as *;
import utils::diag_codes as dc;

// Normalized view of a callable's parameter list (`ps`/`np`), return type, and signature `TypeId`.
pub(module) struct FnShape {
    pub(package) m: ModuleId,
    pub(package) ps: NodeList,
    pub(package) ret: TypeId,
    pub(package) sig: TypeId,
    pub(package) np: u32,
}

// Walker state collecting lifetime slots, elision groups, and alias expansions across one
// function signature so `TyInstance.lts` can be packed deterministically.
struct LtWalk {
    pub(package) cls: Vector<u8>,
    pub(package) elided: Vector<bool>,
    pub(package) keys: Vector<u64>,
    pub(package) kouter: Vector<bool>,
    pub(package) names: Vector<u64>,
    pub(package) m: ModuleId,
    pub(package) item: NodeId,
    pub(package) binder: NodeId,
    pub(package) bm: ModuleId,
    pub(package) statics: Vector<u64>,
    pub(package) alias: Vector<u64>,
    pub(package) hidden: Vector<u64>,
    pub(package) bad: NodeId,
    pub(package) frames: Vector<LtAlias>,
    pub(package) recs: Vector<LtRec>,
}

const fn lt_walk_new(m: ModuleId, item: NodeId, binder: NodeId) LtWalk {
    return LtWalk { m: m, item: item, bad: NODE_NONE, binder: binder, bm: m };
}

const LT_VAR: u64 = 1u64 << 62;

const fn lt_is_var(t: u64) bool {
    return t >> 63 == 0 && (t & LT_VAR) != 0;
}

// Recorded lifetime occurrence (`key`, source span, `'static` flag) collected by `LtWalk`.
struct LtRec {
    pub(package) m: ModuleId,
    pub(package) sp: tok::Span,
    pub(package) key: u64,
    pub(package) st: bool,
}

// Active type-alias expansion frame on `LtWalk.frames` mapping alias lifetime parameters to arguments.
struct LtAlias {
    pub(package) m: ModuleId,
    pub(package) path: NodeId,
    pub(package) am: ModuleId,
    pub(package) alias: NodeId,
}

const LT_KEY_GEN: u64 = 1u64 << 63;

fn lt_group(w: &mut LtWalk, k: u64, outer: bool) u8 {
    for i in 0..w.keys.len() {
        if w.keys[i] == k {
            return LC_GROUP + (i as u32).min(200) as u8;
        }
    }
    w.keys.push(k);
    w.kouter.push(outer);
    return LC_GROUP + ((w.keys.len() - 1) as u32).min(200) as u8;
}

fn lt_finish(w: &mut LtWalk, nres: u32, src: i32) {
    if src >= 0 {
        let mut c = w.cls[src as usize];
        if c == LC_FREE {
            c = lt_group(w, LT_KEY_GEN | 1u64 << 62, false);
            w.cls.set(src as usize, c);
        }
        for k in 0..nres {
            if w.elided[k as usize] {
                w.cls.set(k as usize, c);
            }
        }
    }
    let mut count = Vector::<u32>::new();
    count.resize_default(256);
    for k in 0..w.cls.len() {
        count.set(w.cls[k] as usize, count[w.cls[k] as usize] + 1);
    }
    let mut map = Vector::<u8>::new();
    map.resize_default(256);
    let mut next: u32 = LC_GROUP;
    let mut next_outer: u32 = LC_OUTER;
    for k in 0..w.cls.len() {
        let c = w.cls[k];
        if c < LC_GROUP {
            continue;
        }
        let outer = (c - LC_GROUP) as usize < w.kouter.len() && w.kouter[(c - LC_GROUP) as usize];
        if count[c as usize] == 1 && !outer {
            w.cls.set(k, LC_FREE);
            continue;
        }
        if map[c as usize] == 0 {
            if outer {
                map.set(c as usize, next_outer.min(LC_TOO_MANY) as u8);
                next_outer += 1;
            } else {
                map.set(
                    c as usize,
                    if next < LC_OUTER {
                        next as u8
                    } else {
                        LC_TOO_MANY
                    },
                );
                next += 1;
            }
        }
        w.cls.set(k, map[c as usize]);
    }
}

fn lt_keep(w: &mut LtWalk, c_old: &Vector<u8>, cur: &mut u32) {
    lt_keep_at(w, c_old, *cur);
    *cur = *cur + 1;
}

fn lt_keep_at(w: &mut LtWalk, c_old: &Vector<u8>, i: u32) {
    let c = if i as usize < c_old.len() {
        c_old[i as usize]
    } else {
        LC_FREE
    };
    w.cls.push(
        if c >= LC_GROUP {
            lt_group(w, LT_KEY_GEN | 1u64 << 61 | c as u64, c >= LC_OUTER)
        } else {
            c
        },
    );
}

const fn ls_fixed(k: u8) bool {
    return k == LS_OUTER || k == LS_FIXED || k == LS_VNAMED;
}

const fn ls_held(k: u8) bool {
    return k == LS_OUTER || k == LS_VNAMED;
}

pub(package) const fn lt_tok_of(name: str) u64 {
    return 1u64 << 63 | fnv(name) & 0x7FFFFFFFFFFFFFFF;
}

pub(package) const fn lt_class_tok(c: u8, p: u32) u64 {
    return 1u64 << 62 | c as u64 << 32 | p as u64;
}

const LS_VAR: u8 = 0;
const LS_ATOM: u8 = 1;
const LS_OUTER: u8 = 2;
const LS_CALLEE: u8 = 3;
const LS_FIXED: u8 = 4;
const LS_VNAMED: u8 = 5;

// Directed lifetime-outlives constraint graph (`edges` packs `(from << 32 | to)`) solved by
// `tc_lt_value_fits` to check whether an actual function signature satisfies an expected signature.
struct LtSys {
    pub(package) kind: Vector<u8>, // `LS_*` node kind
    pub(package) tok: Vector<u64>,
    pub(package) edges: Vector<u64>,
    pub(package) ok: bool,
}

// Per-side (expected vs actual) lifetime-class mapping into `LtSys` node indices.
struct LtSide {
    pub(package) cls: Vector<u8>,
    pub(package) cur: u32,
    pub(package) outer: Vector<u32>,
    pub(package) groups: Vector<u32>,
    pub(package) own: u8,
}

fn ls_sys() LtSys {
    let mut s = LtSys { kind: Vector::<u8>::new(), tok: Vector::<u64>::new(), edges: Vector::<u64>::new(), ok: true };
    let _ = ls_new(&mut s, LS_ATOM, lt_tok_of("'static"));
    return s;
}

fn ls_new(s: &mut LtSys, k: u8, tok: u64) u32 {
    s.kind.push(k);
    s.tok.push(tok);
    return (s.kind.len() - 1) as u32;
}

const fn ls_nouter(cls: &Vector<u8>) u32 {
    let mut n: u32 = 0;
    for k in 0..cls.len() {
        if cls[k] >= LC_OUTER && cls[k] != LC_TOO_MANY {
            n = n.max((cls[k] - LC_OUTER) as u32 + 1);
        }
    }
    return n;
}

fn ls_side(cls: Vector<u8>, outer: Vector<u32>, own: u8) LtSide {
    return LtSide { cls: cls, cur: 0, outer: outer, groups: Vector::<u32>::new(), own: own };
}

fn ls_take(s: &mut LtSys, d: &mut LtSide) u32 {
    let c = if d.cur as usize < d.cls.len() {
        d.cls[d.cur as usize]
    } else {
        LC_FREE
    };
    d.cur += 1;
    if c == LC_STATIC {
        return 0;
    }
    if c == LC_FREE || c == LC_TOO_MANY {
        return ls_new(s, d.own, 0);
    }
    if c >= LC_OUTER {
        let g = (c - LC_OUTER) as usize;
        if g < d.outer.len() {
            return d.outer[g];
        }
        return ls_new(s, LS_OUTER, 0);
    }
    let g = (c - LC_GROUP) as usize;
    while d.groups.len() <= g {
        d.groups.push(0);
    }
    if d.groups[g] == 0 {
        let y = ls_new(s, d.own, 0);
        d.groups.set(g, y + 1);
    }
    return d.groups[g] - 1;
}

fn ls_relate(s: &mut LtSys, a: u32, b: u32, v: u32) {
    if v != V_CONTRAVARIANT {
        s.edges.push(a as u64 << 32 | b as u64);
    }
    if v != V_COVARIANT {
        s.edges.push(b as u64 << 32 | a as u64);
    }
}

const fn lt_vary(v: u32, sv: u32) u32 {
    if v == V_INVARIANT || sv != V_COVARIANT && sv != V_CONTRAVARIANT {
        return V_INVARIANT;
    }
    if sv == V_CONTRAVARIANT {
        return v ^ V_INVARIANT;
    }
    return v;
}

const fn lt_flip(v: u32) u32 {
    if v == V_INVARIANT {
        return v;
    }
    return v ^ V_INVARIANT;
}

fn ls_solve(s: &mut LtSys, out: &mut Vector<u64>, need: &mut Vector<u64>) bool {
    if !s.ok {
        return false;
    }
    let n = s.kind.len();
    let mut r = Vector::<bool>::new();
    for round in 0..2 {
        r.truncate(0);
        r.resize_default(n * n);
        for i in 0..n {
            r.set(i * n + i, true);
        }
        for e in 0..s.edges.len() {
            r.set((s.edges[e] >> 32) as usize * n + (s.edges[e] & 0xFFFFFFFF) as usize, true);
        }
        for k in 0..n {
            for i in 0..n {
                if !r[i * n + k] {
                    continue;
                }
                for j in 0..n {
                    if r[k * n + j] {
                        r.set(i * n + j, true);
                    }
                }
            }
        }
        if round == 1 {
            break;
        }
        for i in 0..n {
            for j in 1..n {
                if s.kind[i] == LS_CALLEE && r[i * n + j] && (s.kind[j] == LS_ATOM || ls_fixed(s.kind[j])) {
                    s.edges.push(i as u64 << 32);
                }
            }
        }
    }
    for i in 1..n {
        let ki = s.kind[i];
        for j in 0..n {
            if i == j || !r[i * n + j] {
                continue;
            }
            let kj = if j == 0 {
                LS_ATOM
            } else {
                s.kind[j]
            };
            if ki == LS_CALLEE && (j == 0 || kj == LS_CALLEE) {
                out.push(s.tok[i]);
                out.push(s.tok[j]);
            }
            if (ki == LS_FIXED || ki == LS_VNAMED) && (kj == LS_FIXED || kj == LS_VNAMED) && s.tok[i] != 0 && s.tok[j] != 0 {
                if s.tok[i] != s.tok[j] {
                    need.push(i as u64 << 32 | j as u64);
                }
                continue;
            }
            if (ki == LS_ATOM || ls_fixed(ki)) && (kj == LS_ATOM || ls_fixed(kj)) && !(ls_fixed(ki) && ls_fixed(kj) && j != 0 && (ls_held(
                ki,
            ) || ls_held(kj))) {
                return false;
            }
        }
    }
    return true;
}

extend<'a> TypeChecker<'a> {
    @cold
    pub(module) fn err_mismatch(self: &mut Self, node: NodeId, expected: TypeId) {
        self.err_mismatch_ann(node, expected, 0, NODE_NONE);
    }

    @cold
    pub(module) fn err_mismatch_ann(self: &mut Self, node: NodeId, expected: TypeId, am: ModuleId, ann: NodeId) {
        if expected == TYPE_ERROR || self.ast_ref().type_of(node) == TYPE_ERROR {
            return;
        }
        if expected != TYPE_NONE && !self.is_void_type(expected) && self.tc_semi_void(node) {
            return;
        }
        let e = self.tc_type_text(expected, am, ann);
        let found = self.ast_ref().type_of(node);
        let mut f = self.tc_value_text(node, found, 0);
        if f.len() == 0 {
            f = self.tc_type_text(found, 0, NODE_NONE);
        }
        let sp = self.ast_ref().at_const(node).span;
        let mut exs = expected;
        let mut fv = found;
        let ey0 = *self.type_at(expected);
        if ey0.kind == TypeKind::TYPE_DYN && self.tc_dyn_fn_sig(&ey0) != TYPE_NONE {
            exs = self.tc_dyn_fn_sig(&ey0);
            let fy0 = *self.type_at(found);
            if fy0.kind == TypeKind::TYPE_REFERENCE {
                fv = fy0.as_data.elem;
            }
        }
        if exs != expected && self.type_at(fv).kind == TypeKind::TYPE_FUNCTION && self.dynfn_types_ok(exs, fv) {
            let fy1 = *self.type_at(fv);
            let mut what = format("'{}'", self.tc_type_text(fv, 0, NODE_NONE));
            if !fy1.fn_sig() && self.mod_ast_ref(fy1.module).at_const(fy1.as_data.decl).kind == NodeKind::NODE_CLOSURE {
                what = String::from_str("this closure");
            }
            let x = self.tc_type_text(exs, 0, NODE_NONE);
            self.errors.emit_span(
                dc::MISMATCHED_TYPES_LIFETIMES_DO_NOT_FIT,
                sp,
                format("mismatched types: the lifetimes of {} do not fit 'dyn {}'", what, x),
            );
            self.note_outer_lts(&what, &x);
            return;
        }
        if self.type_at(expected).fn_sig() && self.type_at(found).kind == TypeKind::TYPE_FUNCTION && !self.fn_is_capturing(
            found,
        ) && self.dynfn_types_ok(expected, found) {
            let fy = *self.type_at(found);
            let mut what = format("'{}'", f);
            if !fy.fn_sig() && self.mod_ast_ref(fy.module).at_const(fy.as_data.decl).kind == NodeKind::NODE_FUNCTION {
                let nm = self.mod_ast_ref(fy.module).at_const(self.mod_ast_ref(fy.module).ext_name(fy.as_data.decl)).as_data.name.text;
                what = format("function '{}'", self.mod_src(fy.module).slice(nm.start as usize, nm.end as usize));
            }
            self.errors.emit_span(
                dc::MISMATCHED_TYPES_LIFETIMES_DO_NOT_FIT,
                sp,
                format("mismatched types: the lifetimes of {} do not fit '{}'", what, e),
            );
            self.errors.note(
                format(
                    "each lifetime a function value needs ('static, or one shared by several positions) must be one the function type gives those positions",
                ),
            );
            self.note_outer_lts(&what, &e);
            return;
        }
        if self.type_at(expected).fn_sig() && self.fn_is_capturing(found) {
            self.errors.emit_span(
                dc::MISMATCHED_TYPES_CAPTURING_CLOSURE_NOT_FUNCTION,
                sp,
                format(
                    "mismatched types: a capturing closure is not a function pointer '{}'; use '&dyn fn', 'Box<dyn fn>' or a generic 'F: fn(..)' parameter",
                    e,
                ),
            );
            self.note_capturing_fn_ptr(found, &e, false);
            return;
        }
        self.errors.emit_span(
            dc::MISMATCHED_TYPES_EXPECTED_FOUND,
            sp,
            format("mismatched types: expected '{}', found '{}'", e, f),
        );
        self.note_outer_lts(&e, &f);
    }

    pub(module) fn tc_type_text(self: &mut Self, t: TypeId, m: ModuleId, tn: NodeId) String {
        let w = self.tc_written(t, m, tn);
        if w.len() != 0 {
            return w;
        }
        return self.type_str(t);
    }

    fn tc_written(self: &Self, t: TypeId, m: ModuleId, tn: NodeId) String {
        let a = self.mod_ast_ref(m);
        if tn == NODE_NONE || a.type_of(tn) != t {
            return String::new();
        }
        let sp = a.at_const(tn).span;
        let w = self.mod_src(m).slice(sp.start as usize, sp.end as usize);
        let d = a.resolution_def(tn);
        let alias = d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_TYPE_ALIAS;
        if !alias && !w.contains("'") {
            return String::new();
        }
        return one_line(w);
    }

    fn tc_value_text(self: &Self, node: NodeId, t: TypeId, depth: u32) String {
        let a = self.ast_ref();
        let e = a.peel(node, true);
        let en = *a.at_const(e);
        if en.kind == NodeKind::NODE_MEMBER && !en.as_member().path {
            let fd = a.resolution_def(en.as_data.member.member);
            if fd.node == NODE_NONE || self.mod_ast_ref(fd.module).at_const(fd.node).kind != NodeKind::NODE_FIELD {
                return String::new();
            }
            let w = self.tc_written(t, fd.module, self.mod_ast_ref(fd.module).member_type_node(fd.node, false));
            if w.len() == 0 {
                return w;
            }
            let ot = self.strip(a.type_of(en.as_data.member.object));
            let mut om: ModuleId = 0;
            let mut od = NODE_NONE;
            if !self.aggregate_decl(ot, &mut om, &mut od) {
                return String::new();
            }
            let mut bt = self.tc_value_decl_node(en.as_data.member.object, 0);
            for _ in 0..8 {
                if bt == NODE_NONE || !a.at_const(bt).has_lt_slot() {
                    break;
                }
                bt = a.at_const(bt).as_data.indirect_type.ty;
            }
            let mut args = NodeList { start: 0, len: 0 };
            if bt != NODE_NONE && a.at_const(bt).kind == NodeKind::NODE_TYPE_PATH {
                args = a.at_const(bt).as_data.type_path.args;
            }
            return self.tc_lt_rename(&w, om, od, args);
        }
        let tn = self.tc_value_decl_node(e, depth);
        if tn == NODE_NONE {
            return String::new();
        }
        return self.tc_written(t, self.cur_module(), tn);
    }

    pub(module) fn tc_value_decl_node(self: &Self, node: NodeId, depth: u32) NodeId {
        let a = self.ast_ref();
        let e = a.peel(node, true);
        if a.at_const(e).kind != NodeKind::NODE_IDENTIFIER {
            return NODE_NONE;
        }
        let d = a.resolution_def(e);
        if d.module != self.cur_module() || d.node == NODE_NONE {
            return NODE_NONE;
        }
        let dn = a.at_const(d.node);
        if dn.kind == NodeKind::NODE_PARAMETER {
            return dn.as_data.parameter.ty;
        }
        if dn.kind == NodeKind::NODE_LET {
            if dn.as_data.let_stmt.ty != NODE_NONE || depth >= 4 {
                return dn.as_data.let_stmt.ty;
            }
            return self.tc_value_decl_node(dn.as_data.let_stmt.value, depth + 1);
        }
        return NODE_NONE;
    }

    fn tc_lt_rename(self: &Self, w: &String, m: ModuleId, d: NodeId, args: NodeList) String {
        let a = self.ast_ref();
        let lts = self.mod_ast_ref(m).lifetimes_of(d);
        let mut out = String::new();
        let s = w.as_str();
        let mut i: usize = 0;
        while i < s.len() {
            let c = s.byte_at(i);
            if c != b'\'' {
                out.push_byte(c);
                i += 1;
                continue;
            }
            let mut j = i + 1;
            while j < s.len() && (s.byte_at(j) == b'_' || s.byte_at(j) >= b'a' && s.byte_at(j) <= b'z' || s.byte_at(j) >= b'A' && s.byte_at(
                j,
            ) <= b'Z' || s.byte_at(j) >= b'0' && s.byte_at(j) <= b'9') {
                j += 1;
            }
            let name = s.slice(i, j);
            let mut hit = false;
            for g in 0..lts.len {
                let pn = self.tc_lt_name_in(m, self.mod_ast_ref(m).list(lts)[g as usize]);
                if pn.end <= pn.start || self.mod_src(m).slice(pn.start as usize, pn.end as usize) != name {
                    continue;
                }
                let mut k: u32 = 0;
                let mut arg = tok::Span { start: 0, end: 0 };
                for x in 0..args.len {
                    let aid = a.list(args)[x as usize];
                    if a.at_const(aid).kind != NodeKind::NODE_LIFETIME {
                        continue;
                    }
                    if k == g {
                        arg = self.tc_lt_name_in(self.cur_module(), aid);
                    }
                    k += 1;
                }
                if arg.end > arg.start {
                    out.push_str(self.source.slice(arg.start as usize, arg.end as usize));
                } else {
                    out.push_str("'_");
                }
                hit = true;
                break;
            }
            if !hit {
                out.push_str(name);
            }
            i = j;
        }
        return out;
    }

    fn note_outer_lts(self: &mut Self, x: &String, y: &String) {
        if x.contains("'1") || y.contains("'1") {
            self.errors.note(
                format(
                    "'1, '2, ..: lifetimes a function type takes from outside it that no declaration here names (a type argument's, an instance's), in order of first use",
                ),
            );
        }
    }

    pub(module) fn fn_sig(self: &mut Self, fid: TypeId) FnShape {
        if unsafe TS_ON {
            ts_add(TS_FNSIG, 1);
        }
        let fty = *self.type_at(fid);
        if fty.fn_sig() {
            let nr = self.ast_ref().sig_len(&fty, true);
            let mut ret = TYPE_NONE;
            if nr == 1 {
                ret = self.ast_ref().sig_at(&fty, true, 0);
            } else if nr == 0 {
                ret = Ast::builtin(BuiltinType::BT_VOID);
            }
            return FnShape {
                m: 0,
                ps: NodeList { start: 0, len: 0 },
                ret: ret,
                sig: fid,
                np: self.ast_ref().sig_len(&fty, false),
            };
        }
        let m = fty.module;
        let fn0 = self.mod_ast_ref(m).at_const(fty.as_data.decl);
        let mut ps = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        let _ = self.mod_ast_ref(m).sig_lists(fty.as_data.decl, &mut ps, &mut rs);
        let mut ret = TYPE_NONE;
        if fn0.kind == NodeKind::NODE_CLOSURE && closure_body_ret(self.mod_ast_ref(m), fty.as_data.decl) {
            ret = self.mod_ast_ref(m).type_of(self.mod_ast_ref(m).ext(fty.as_data.decl).closure.body);
        } else if rs.len == 1 {
            ret = self.node_type_in(m, self.mod_ast_ref(m).list(rs)[0]);
        } else if rs.len == 0 {
            ret = Ast::builtin(BuiltinType::BT_VOID);
        }
        return FnShape { m: m, ps: ps, ret: ret, sig: TYPE_NONE, np: ps.len };
    }

    pub(module) fn fn_param(self: &mut Self, sh: &FnShape, i: u32) TypeId {
        if sh.sig != TYPE_NONE {
            return self.ast_ref().sig_at(self.type_at(sh.sig), false, i);
        }
        let pid = self.mod_ast_ref(sh.m).list(sh.ps)[i as usize];
        let p = self.mod_ast_ref(sh.m).at_const(pid);
        if p.kind == NodeKind::NODE_PARAMETER && p.as_data.parameter.ty == NODE_NONE {
            return self.mod_ast_ref(sh.m).type_of(pid);
        }
        return self.node_type_in(sh.m, pid);
    }

    pub(module) const fn receiver_type_eq(self: &Self, a: TypeId, b: TypeId) bool {
        if a == b {
            return true;
        }
        let at = self.type_at(a);
        let bt = self.type_at(b);
        let ap = at.kind == TypeKind::TYPE_POINTER || at.kind == TypeKind::TYPE_REFERENCE;
        let bp = bt.kind == TypeKind::TYPE_POINTER || bt.kind == TypeKind::TYPE_REFERENCE;
        return ap && bp && at.qualifier == bt.qualifier && at.as_data.elem == bt.as_data.elem;
    }

    pub(package) fn generic_fn_bound(self: &Self, m: ModuleId, decl: NodeId) NodeId {
        return self.generic_fn_bound_in(m, decl, pick(m == self.cur_module(), self.icx.current_fn, NODE_NONE));
    }

    pub(module) fn generic_fn_bound_in(self: &Self, m: ModuleId, decl: NodeId, f: NodeId) NodeId {
        let a = self.mod_ast_ref(m);
        let gp = a.at_const(decl);
        if gp.kind != NodeKind::NODE_GENERIC_PARAM {
            return NODE_NONE;
        }
        let bounds = a.ext(decl).generic_param.bounds;
        for i in 0..bounds.len {
            let bid = a.list(bounds)[i as usize];
            if a.at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE {
                return bid;
            }
        }
        if f != NODE_NONE && a.at_const(f).kind == NodeKind::NODE_FUNCTION {
            let wc = a.ext(f).function.where_clause;
            for w in 0..wc.len {
                let wid = a.list(wc)[w as usize];
                let wp = a.at_const(wid).as_data.where_predicate;
                if a.resolution(wp.ty) == decl {
                    for b in 0..wp.bounds.len {
                        let wbid = a.list(wp.bounds)[b as usize];
                        if a.at_const(wbid).kind == NodeKind::NODE_FUNCTION_TYPE {
                            return wbid;
                        }
                    }
                }
            }
        }
        return NODE_NONE;
    }

    pub(module) const fn fn_is_capturing(self: &Self, fid: TypeId) bool {
        let fy = self.type_at(fid);
        if fy.kind != TypeKind::TYPE_FUNCTION {
            return false;
        }
        let a = self.mod_ast_ref(fy.module);
        let fnn = a.at_const(fy.as_data.decl);
        return fnn.kind == NodeKind::NODE_CLOSURE && a.ext(fy.as_data.decl).closure.captures.len != 0;
    }

    pub(module) fn tc_note_capture_mut(self: &mut Self, expr0: NodeId) {
        if self.icx.nclos == 0 {
            return;
        }
        let mut expr = expr0;
        for _ in 0..self.ast_ref().nnodes() {
            let n = self.ast_ref().at_const(expr);
            if n.kind == NodeKind::NODE_UNARY && (n.as_unary().op == TokenType::Move || n.as_unary().op == TokenType::Unsafe) {
                expr = n.as_data.unary.operand;
            } else if n.kind == NodeKind::NODE_MEMBER && !n.as_member().path {
                expr = n.as_data.member.object;
            } else if n.kind == NodeKind::NODE_INDEX {
                expr = n.as_data.index.object;
            } else {
                break;
            }
        }
        if self.ast_ref().at_const(expr).kind != NodeKind::NODE_IDENTIFIER {
            return;
        }
        let d = self.ast_ref().resolution(expr);
        if d == NODE_NONE {
            return;
        }
        for k in 0..self.icx.nclos {
            let c = self.icx.clos_stack[k as usize];
            let idx = self.tc_capture_index(c, d);
            if idx >= 0 {
                let cl = self.ast_ref().ext_closure(c);
                let bit = 1u32 << idx as u32;
                if self.tc_value_owns(self.ast_ref().type_of(self.ast_ref().list(cl.captures)[idx as usize])) {
                    self.ast_mut().ext_mut(c).closure.own_mut = cl.own_mut | bit;
                } else {
                    self.ast_mut().ext_mut(c).closure.mut_caps = cl.mut_caps | bit;
                }
            }
        }
    }

    pub(module) fn tc_closure_writes_env(self: &Self, ty: TypeId) bool {
        let y = *self.type_at(ty);
        if y.fn_sig() {
            return false;
        }
        let c = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
        if c.kind != NodeKind::NODE_CLOSURE {
            return false;
        }
        return (self.mod_ast_ref(y.module).ext(y.as_data.decl).closure.own_mut & ~(self.mod_ast_ref(y.module).ext(
            y.as_data.decl,
        ).closure.mut_caps | self.mod_ast_ref(y.module).ext(y.as_data.decl).closure.ref_caps)) != 0;
    }

    pub(module) fn tc_place_shared(self: &Self, e0: NodeId) bool {
        let a = self.ast_ref();
        let mut e = e0;
        for _ in 0..PLACE_MAX_STEPS {
            e = a.peel(e, false);
            let n = a.at_const(e);
            let mut obj = NODE_NONE;
            if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Star {
                obj = n.as_data.unary.operand;
            } else if n.kind == NodeKind::NODE_MEMBER && !n.as_member().path {
                obj = n.as_data.member.object;
            } else if n.kind == NodeKind::NODE_INDEX {
                obj = n.as_data.index.object;
            } else {
                return false;
            }
            let oy = self.type_at(a.type_of(obj));
            if oy.kind == TypeKind::TYPE_REFERENCE && oy.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                return true;
            }
            if oy.kind == TypeKind::TYPE_POINTER {
                return false;
            }
            e = obj;
        }
        return false;
    }

    pub(module) fn tc_plain_fn_borrows(self: &mut Self, fmod: ModuleId, bounds: NodeList, ty: TypeId) {
        for b in 0..bounds.len {
            let bn = self.mod_ast_ref(fmod).at_const(self.mod_ast_ref(fmod).list(bounds)[b as usize]);
            if bn.kind == NodeKind::NODE_FUNCTION_TYPE && !bn.as_fn_type().is_move {
                self.tc_borrow_owned_caps(ty);
                return;
            }
        }
    }

    fn tc_borrow_owned_caps(self: &mut Self, ty: TypeId) {
        let y = *self.type_at(ty);
        if y.kind != TypeKind::TYPE_FUNCTION || y.module != self.cur_module() {
            return;
        }
        let c = y.as_data.decl;
        if self.ast_ref().at_const(c).kind != NodeKind::NODE_CLOSURE {
            return;
        }
        let cl = self.ast_ref().ext_closure(c);
        let mut add: u32 = 0;
        for i in 0..cl.captures.len {
            let bit = 1u32 << i;
            if ((cl.mut_caps | cl.ref_caps) & bit) == 0 && self.tc_value_owns(
                self.ast_ref().type_of(self.ast_ref().list(cl.captures)[i as usize]),
            ) {
                add = add | bit;
            }
        }
        if add == 0 {
            return;
        }
        let muts = cl.mut_caps | add & cl.own_mut;
        let refs = cl.ref_caps | add & ~cl.own_mut;
        self.ast_mut().ext_mut(c).closure.mut_caps = muts;
        self.ast_mut().ext_mut(c).closure.ref_caps = refs;
        let _ = self.ast_mut().set_closure_caps(c, muts, refs);
    }

    pub(package) fn tc_capture_index(self: &Self, clos: NodeId, decl: NodeId) i32 {
        let a = self.ast_ref();
        let caps = a.ext(clos).closure.captures;
        for i in 0..caps.len {
            let cid = a.list(caps)[i as usize];
            if cid == decl {
                return i as i32;
            }
        }
        return -1;
    }

    pub(module) fn tc_foreign_type_of(self: &mut Self, fm: ModuleId, n: NodeId) TypeId {
        if fm == self.cur_module() {
            return self.ast_ref().type_of(n);
        }
        if !self.node_visible(fm, n) {
            return TYPE_NONE;
        }
        return self.mod_ast_ref(fm).type_of(n);
    }

    pub(package) fn tc_value_owns(self: &mut Self, cty: TypeId) bool {
        if cty == TYPE_NONE {
            return false;
        }
        let k = self.type_at(cty).kind;
        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE {
            return false;
        }
        return self.tc_type_is_free(cty);
    }

    pub(module) fn fn_owns(self: &mut Self, fid: TypeId) bool {
        let fy = *self.type_at(fid);
        if fy.kind != TypeKind::TYPE_FUNCTION {
            return false;
        }
        let fnn = self.mod_ast_ref(fy.module).at_const(fy.as_data.decl);
        if fnn.kind != NodeKind::NODE_CLOSURE {
            return false;
        }
        let caps = self.mod_ast_ref(fy.module).ext(fy.as_data.decl).closure.captures;
        let by_ptr = (self.mod_ast_ref(fy.module).ext(fy.as_data.decl).closure.mut_caps | self.mod_ast_ref(fy.module).ext(
            fy.as_data.decl,
        ).closure.ref_caps) as u64;
        for i in 0..caps.len {
            let cid = self.mod_ast_ref(fy.module).list(caps)[i as usize];
            if (by_ptr >> i as u64 & 1u64) == 0 {
                let ct0 = self.tc_foreign_type_of(fy.module, cid);
                let rt = self.reintern_from(fy.module, ct0);
                if self.tc_value_owns(rt) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) const fn ret_eq(self: &Self, a: TypeId, b: TypeId) bool {
        if a == b {
            return true;
        }
        let v = Ast::builtin(BuiltinType::BT_VOID);
        return (a == TYPE_NONE || a == v) && (b == TYPE_NONE || b == v);
    }

    pub(module) fn fn_compatible(self: &mut Self, exid: TypeId, acid: TypeId) bool {
        if exid != acid && self.fn_is_capturing(acid) {
            return false;
        }
        return self.dynfn_sig_ok(exid, acid);
    }

    pub(module) const fn tc_generic_fn_named(self: &Self, node: NodeId) DefId {
        let a = self.ast_ref();
        let mut n = node;
        if a.at_const(n).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            n = a.at_const(n).as_data.specialization.expression;
        }
        let k = a.at_const(n).kind;
        if k != NodeKind::NODE_IDENTIFIER && (k != NodeKind::NODE_MEMBER || !a.at_const(n).as_member().path) {
            return DefId { module: 0, node: NODE_NONE };
        }
        let d = a.resolution_def(n);
        if d.node == NODE_NONE || d.module != self.cur_module() && d.module as usize >= self.pkg_count() {
            return DefId { module: 0, node: NODE_NONE };
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(d.module).ext(d.node).function.generics.len == 0 {
            return DefId { module: 0, node: NODE_NONE };
        }
        return d;
    }

    pub(module) fn tc_wants_param_type(self: &mut Self, node: NodeId) bool {
        let k = self.ast_ref().at_const(node).kind;
        if k == NodeKind::NODE_ARRAY_LITERAL || k == NodeKind::NODE_TUPLE || k == NodeKind::NODE_IF || k == NodeKind::NODE_MATCH {
            return true;
        }
        if k == NodeKind::NODE_CALL {
            let c = self.ast_ref().at_const(self.ast_ref().at_const(node).as_data.call.callee);
            if c.kind == NodeKind::NODE_MEMBER && !c.as_member().path {
                let nsp = self.name_span(c.as_data.member.member);
                if span_is(self.source, nsp, "into") || span_is(self.source, nsp, "try_into") {
                    return true;
                }
            }
        }
        return self.tc_generic_fn_named(node).node != NODE_NONE || self.tc_bare_generic_variant(node) || self.tc_bare_generic_struct_lit(
            node,
        ) || self.tc_bare_generic_path_call(node);
    }

    fn tc_bare_generic_path_call(self: &mut Self, node: NodeId) bool {
        return self.tc_needs_want(node, false);
    }

    pub(module) fn tc_needs_want(self: &mut Self, node: NodeId, lits: bool) bool {
        if self.ast_ref().at_const(node).kind != NodeKind::NODE_CALL {
            return false;
        }
        let callee = self.ast_ref().at_const(node).as_data.call.callee;
        let c = self.ast_ref().at_const(callee);
        let mut d = DefId { module: 0, node: NODE_NONE };
        if c.kind == NodeKind::NODE_IDENTIFIER {
            d = self.ast_ref().resolution_def(callee);
        } else if c.kind == NodeKind::NODE_MEMBER && c.as_member().path && c.as_data.member.targs.len == 0 && self.ast_ref().at_const(
            c.as_data.member.object,
        ).kind == NodeKind::NODE_IDENTIFIER {
            let o = self.ast_ref().resolution_def(c.as_data.member.object);
            if o.node != NODE_NONE && (o.module == self.cur_module() || o.module as usize < self.pkg_count()) {
                let on = self.mod_ast_ref(o.module).at_const(o.node);
                if on.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(o.module).ext(o.node).aggregate.generics.len > 0 {
                    return true;
                }
            }
            d = self.ast_ref().resolution_def(c.as_data.member.member);
        }
        if d.node == NODE_NONE || d.module != self.cur_module() && d.module as usize >= self.pkg_count() {
            return false;
        }
        let fnn = self.mod_ast_ref(d.module).at_const(d.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(d.module).ext(d.node).function.generics.len == 0 || self.mod_ast_ref(
            d.module,
        ).ext(d.node).function.returns.len != 1 {
            return false;
        }
        let args = self.ast_ref().at_const(node).as_data.call.args;
        let params = self.mod_ast_ref(d.module).ext(d.node).function.params;
        if args.len != params.len {
            return false;
        }
        let rt = self.node_type_in(
            d.module,
            self.mod_ast_ref(d.module).list(self.mod_ast_ref(d.module).ext(d.node).function.returns)[0],
        );
        let base = self.want_memo.len();
        self.want_memo.resize_default(base + params.len as usize);
        let mut open = false;
        for k in 0..self.mod_ast_ref(d.module).ext(d.node).function.generics.len {
            let gid = self.mod_ast_ref(d.module).list(self.mod_ast_ref(d.module).ext(d.node).function.generics)[k as usize];
            if !self.tc_ty_names_param(rt, d.module, gid, 0) {
                continue;
            }
            open = true;
            for i in 0..params.len {
                let pt = self.decl_type_in(d.module, self.mod_ast_ref(d.module).list(params)[i as usize]);
                if !self.tc_ty_names_param(pt, d.module, gid, 0) {
                    continue;
                }
                let m = base + i as usize;
                if self.want_memo[m] == 0 {
                    let ai = self.ast_ref().list(args)[i as usize];
                    self.want_memo[m] = pick(
                        lits && self.tc_peek_lit_class(ai) != 0 || self.tc_needs_want(ai, lits),
                        1,
                        2,
                    );
                }
                if self.want_memo[m] == 2 {
                    open = false;
                    break;
                }
            }
            if open {
                break;
            }
        }
        self.want_memo.truncate(base);
        return open;
    }

    pub(module) fn tc_callee_param_open(self: &mut Self, callee_node: NodeId, argi: u32, nargs: u32) bool {
        let cn = *self.ast_ref().at_const(callee_node);
        let mut cd = self.ast_ref().resolution_def(callee_node);
        if cd.node == NODE_NONE && cn.kind == NodeKind::NODE_MEMBER {
            cd = self.ast_ref().resolution_def(cn.as_data.member.member);
        }
        if cd.node == NODE_NONE || cd.module as usize >= self.pkg_count() {
            return false;
        }
        let fnn = self.mod_ast_ref(cd.module).at_const(cd.node);
        let skip: u32 = if cn.kind == NodeKind::NODE_MEMBER && !cn.as_member().path {
            1
        } else {
            0
        };
        if fnn.kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(cd.module).ext(cd.node).function.generics.len == 0 || nargs + skip != self.mod_ast_ref(
            cd.module,
        ).ext(cd.node).function.params.len {
            return false;
        }
        let pt = self.tc_targs_subst(
            callee_node,
            cd,
            self.decl_type_in(
                cd.module,
                self.mod_ast_ref(cd.module).list(self.mod_ast_ref(cd.module).ext(cd.node).function.params)[(argi + skip) as usize],
            ),
        );
        for k in 0..self.mod_ast_ref(cd.module).ext(cd.node).function.generics.len {
            if self.tc_ty_names_param(
                pt,
                cd.module,
                self.mod_ast_ref(cd.module).list(self.mod_ast_ref(cd.module).ext(cd.node).function.generics)[k as usize],
                0,
            ) {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn tc_bare_generic_struct_lit(self: &Self, node: NodeId) bool {
        let a = self.ast_ref();
        let mut n = node;
        while a.at_const(n).kind == NodeKind::NODE_UNARY && a.at_const(n).as_unary().op == TokenType::Ampersand {
            n = a.at_const(n).as_data.unary.operand;
        }
        let ctor = a.at_const(n).kind == NodeKind::NODE_CALL;
        if !ctor && a.at_const(n).kind != NodeKind::NODE_STRUCT_INITIALIZER {
            return false;
        }
        let stn = if ctor {
            a.at_const(n).as_data.call.callee
        } else {
            a.at_const(n).as_data.struct_initializer.ty
        };
        if a.at_const(stn).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let d = a.resolution_def(stn);
        if d.node == NODE_NONE || d.module != self.cur_module() && d.module as usize >= self.pkg_count() {
            return false;
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        if ctor {
            return dn.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(d.module).ext_agg(d.node).is_tuple && self.mod_ast_ref(
                d.module,
            ).ext(d.node).aggregate.generics.len > 0;
        }
        return dn.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(d.module).ext(d.node).aggregate.generics.len > 0 || self.tc_lit_generic_alias(
            stn,
        ).node != NODE_NONE;
    }

    pub(module) const fn tc_bare_generic_variant(self: &Self, node: NodeId) bool {
        let a = self.ast_ref();
        let mut n = node;
        let nk = a.at_const(n).kind;
        if nk == NodeKind::NODE_CALL {
            n = a.at_const(n).as_data.call.callee;
        }
        if a.at_const(n).kind == NodeKind::NODE_IDENTIFIER && a.resolution_def(n).node == NODE_NONE {
            let sp = self.name_span(n);
            return !intrinsic_value_name(self.source.slice(sp.start as usize, sp.end as usize));
        }
        let mut en = NODE_NONE;
        if nk == NodeKind::NODE_STRUCT_INITIALIZER {
            let stn = a.at_const(n).as_data.struct_initializer.ty;
            let sn = a.at_const(stn);
            if sn.kind != NodeKind::NODE_TYPE_PATH || a.at_const(stn).as_data.type_path.parts.len < 2 || a.at_const(stn).as_data.type_path.args.len != 0 {
                return false;
            }
            en = stn;
        } else if a.at_const(n).kind != NodeKind::NODE_MEMBER || !a.at_const(n).as_member().path {
            return false;
        } else {
            en = a.at_const(n).as_data.member.object;
        }
        let d = a.resolution_def(en);
        if d.node == NODE_NONE || d.module != self.cur_module() && d.module as usize >= self.pkg_count() {
            return false;
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        return dn.kind == NodeKind::NODE_ENUM && self.mod_ast_ref(d.module).ext(d.node).aggregate.generics.len > 0;
    }

    pub(module) fn tc_coerce_generic_fn(self: &mut Self, expected: TypeId, node: NodeId) bool {
        let d = self.tc_generic_fn_named(node);
        if d.node == NODE_NONE || self.type_at(expected).kind != TypeKind::TYPE_FUNCTION {
            return false;
        }
        if self.tc_list_op_value(node, d) {
            return true;
        }
        let gens = self.mod_ast_ref(d.module).ext(d.node).function.generics;
        let g = gens.len as i32;
        if g > 8 {
            return false;
        }
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        for i in 0..g {
            gp[i as usize] = DefId { module: d.module, node: self.mod_ast_ref(d.module).list(gens)[i as usize] };
            ga[i as usize] = TYPE_NONE;
        }
        let sn = self.ast_ref().at_const(node);
        if sn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let tas = sn.as_data.specialization.types;
            let mut i: u32 = 0;
            while i < tas.len && i as i32 < g {
                ga[i as usize] = self.resolve_type(self.ast_ref().list(tas)[i as usize]);
                i = i + 1;
            }
        }
        let es = self.fn_sig(expected);
        let params = self.mod_ast_ref(d.module).ext(d.node).function.params;
        let rets = self.mod_ast_ref(d.module).ext(d.node).function.returns;
        let ne = self.fn_nret(expected);
        if params.len != es.np || (rets.len > 1 || ne > 1) && rets.len != ne {
            return false;
        }
        let mark = self.icx.sv.probe_begin();
        for i in 0..g {
            let pgid = self.mod_ast_ref(d.module).list(gens)[i as usize];
            let is_c9 = self.mod_ast_ref(d.module).ext_gparam(pgid).is_const;
            let _ = self.icx.sv.map_param(DefId { module: d.module, node: pgid }, is_c9);
            if ga[i as usize] != TYPE_NONE {
                let at = self.tc_slot_const(mark.base + i as u32, ga[i as usize]);
                if at != TYPE_NONE {
                    self.icx.sv.s_explicit(mark.base + i as u32, at);
                }
            }
        }
        for i in 0..params.len {
            let pid = self.mod_ast_ref(d.module).list(params)[i as usize];
            self.tc_infer_ev(self.decl_type_in(d.module, pid), self.fn_param(&es, i), false);
        }
        if rets.len == 1 {
            let r0 = self.mod_ast_ref(d.module).list(rets)[0];
            self.tc_infer_ev(self.node_type_in(d.module, r0), es.ret, false);
        }
        if rets.len > 1 {
            for i in 0..rets.len {
                let ri = self.mod_ast_ref(d.module).list(rets)[i as usize];
                self.tc_infer_ev(self.node_type_in(d.module, ri), self.fn_ret_i(expected, i), false);
            }
        }
        let mut all9 = true;
        for i in 0..g {
            if ga[i as usize] == TYPE_NONE {
                ga[i as usize] = self.icx.sv.s_resolve(mark.base + i as u32, it_conv_join);
            }
            if ga[i as usize] == TYPE_NONE {
                all9 = false;
            }
        }
        self.icx.sv.probe_end(&mark);
        if !all9 {
            return false;
        }
        for i in 0..params.len {
            let pid = self.mod_ast_ref(d.module).list(params)[i as usize];
            if !self.tc_same_shape(
                self.subst_type(self.decl_type_in(d.module, pid), &gp[0], &ga[0], g),
                self.fn_param(&es, i),
            ) {
                return false;
            }
        }
        if rets.len > 1 {
            for i in 0..rets.len {
                let ri = self.mod_ast_ref(d.module).list(rets)[i as usize];
                if !self.tc_same_shape(
                    self.subst_type(self.node_type_in(d.module, ri), &gp[0], &ga[0], g),
                    self.fn_ret_i(expected, i),
                ) {
                    return false;
                }
            }
        } else {
            let mut ar = Ast::builtin(BuiltinType::BT_VOID);
            if rets.len == 1 {
                let r0 = self.mod_ast_ref(d.module).list(rets)[0];
                ar = self.subst_type(self.node_type_in(d.module, r0), &gp[0], &ga[0], g);
            }
            if !self.ret_eq(es.ret, ar) && !self.tc_same_shape(es.ret, ar) {
                return false;
            }
        }
        let vsig = self.tc_sig_subst(node, d, &gp[0], &ga[0], g);
        if vsig != TYPE_ERROR && !self.tc_lt_value_fits(expected, vsig) {
            return false;
        }
        self.check_generic_bounds(node, d.module, d.node, gens, &gp[0], &ga[0], g, &gp[0], &ga[0], 0);
        self.ast_mut().set_type(node, expected);
        self.ast_mut().set_type_args(node, ga.as_slice()[0..g as usize]);
        return true;
    }

    pub(module) fn tc_fn_value_sig(self: &mut Self, node: NodeId, d: DefId, ga: *const TypeId, g: i32) TypeId {
        let f = self.mod_ast_ref(d.module).ext(d.node).function;
        if self.tc_list_op_value(node, d) {
            return TYPE_ERROR;
        }
        if g > 8 {
            return TYPE_NONE;
        }
        let mut gp = Defs8 {};
        for i in 0..g {
            gp[i as usize] = DefId { module: d.module, node: self.mod_ast_ref(d.module).list(f.generics)[i as usize] };
        }
        self.check_generic_bounds(node, d.module, d.node, f.generics, &gp[0], ga, g, &gp[0], ga, 0);
        return self.tc_sig_subst(node, d, &gp[0], ga, g);
    }

    pub(module) fn tc_sig_subst(self: &mut Self, node: NodeId, d: DefId, gp: *const DefId, ga: *const TypeId, g: i32) TypeId {
        let f = self.mod_ast_ref(d.module).ext(d.node).function;
        let mut slots = Vector::<TypeId>::with_capacity((f.returns.len + f.params.len) as usize);
        for i in 0..f.returns.len {
            let ri = self.mod_ast_ref(d.module).list(f.returns)[i as usize];
            slots.push(self.subst_type(self.node_type_in(d.module, ri), gp, ga, g));
        }
        for i in 0..f.params.len {
            let pid = self.mod_ast_ref(d.module).list(f.params)[i as usize];
            slots.push(self.subst_type(self.decl_type_in(d.module, pid), gp, ga, g));
        }
        let sig = self.ast_mut().intern_fn_sig(&slots, f.returns.len, f.params.len, false, 0);
        let sy = *self.type_at(sig);
        let mut cls = Vector::<u8>::new();
        let mut c0 = Vector::<u8>::new();
        let mut inv = Vector::<u8>::new();
        let mut nres: u32 = 0;
        self.tc_sig_classes(&sy, &mut c0, &mut inv, &mut nres);
        if !self.tc_item_classes(d, &sy, &mut cls) {
            self.err_fn_value_lts(node, d);
            return TYPE_ERROR;
        }
        let lts = self.ast_mut().lts_encode(&cls, nres, &mut slots);
        if lts == 0 {
            return sig;
        }
        return self.ast_mut().intern_fn_sig(&slots, f.returns.len, f.params.len, false, lts);
    }

    @cold
    fn err_fn_value_lts(self: &mut Self, node: NodeId, d: DefId) {
        let nm = self.mod_ast_ref(d.module).at_const(self.mod_ast_ref(d.module).ext_name(d.node)).as_data.name.text;
        self.errors.emit_span(
            dc::CANNOT_USED_VALUE_FUNCTION_TYPE_CANNOT,
            self.ast_ref().at_const(node).span,
            format(
                "'{}' cannot be used as a value: a function type cannot show how its signature relates lifetimes",
                self.mod_src(d.module).slice(nm.start as usize, nm.end as usize),
            ),
        );
        self.note_lt_limits();
    }

    @cold
    pub(package) fn note_lt_limits(self: &mut Self) {
        self.errors.note(
            format(
                "a function type shows a lifetime only at its own positions, with at most {} lifetimes it chooses at each call and {} it takes from outside",
                LC_OUTER - LC_GROUP,
                LC_TOO_MANY - LC_OUTER,
            ),
        );
    }

    pub(module) fn dynfn_sig_ok(self: &mut Self, exid: TypeId, acid: TypeId) bool {
        return self.dynfn_types_ok(exid, acid) && self.tc_lt_value_fits(exid, acid);
    }

    fn dynfn_types_ok(self: &mut Self, exid: TypeId, acid: TypeId) bool {
        let es = self.fn_sig(exid);
        let as2 = self.fn_sig(acid);
        if es.np != as2.np || !self.ret_eq(es.ret, as2.ret) && !self.tc_same_shape(es.ret, as2.ret) {
            return false;
        }
        let ne = self.fn_nret(exid);
        let na = self.fn_nret(acid);
        if (ne > 1 || na > 1) && ne != na {
            return false;
        }
        if ne > 1 {
            for i in 0..ne {
                if !self.tc_same_shape(self.fn_ret_i(exid, i), self.fn_ret_i(acid, i)) {
                    return false;
                }
            }
        }
        for i in 0..es.np {
            if !self.tc_same_shape(self.fn_param(&es, i), self.fn_param(&as2, i)) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn tc_same_shape(self: &mut Self, a: TypeId, b: TypeId) bool {
        return a == b || self.tc_erase_lts(a, 0) == self.tc_erase_lts(b, 0);
    }

    pub(module) fn tc_erase_lts(self: &mut Self, t: TypeId, depth: u32) TypeId {
        if t == TYPE_NONE || depth > 16 {
            return t;
        }
        let y = *self.type_at(t);
        if y.fn_sig() {
            let it = *self.ast_ref().instance(y.rec());
            let mut changed = it.lts != 0;
            let mut sl = Vector::<TypeId>::with_capacity((it.module as u32 + it.decl) as usize);
            for i in 0..it.module as u32 + it.decl {
                let o = self.ast_ref().rec_slot(&it, i);
                sl.push(self.tc_erase_lts(o, depth + 1));
                changed = changed || sl[i as usize] != o;
            }
            if !changed {
                return t;
            }
            return self.ast_mut().intern_fn_sig(&sl, it.module, it.decl, (y.qualifier & FN_MOVE) != 0, 0);
        }
        if y.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&y) != TYPE_NONE {
            let sig = self.ast_ref().dyn_fn_sig(&y);
            let e = self.tc_erase_lts(sig, depth + 1);
            if e == sig {
                return t;
            }
            return self.ast_mut().intern_dyn_fn(e, y.qualifier);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            let e = self.tc_erase_lts(y.as_data.elem, depth + 1);
            if e == y.as_data.elem {
                return t;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            return self.ast_mut().intern_type(nt);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let src = *self.ast_ref().instance(y.as_data.inst);
            let mut na = Tys8 {};
            let mut changed = false;
            for i in 0..src.n {
                na[i as usize] = self.tc_erase_lts(src.args[i as usize], depth + 1);
                changed = changed || na[i as usize] != src.args[i as usize];
            }
            if changed {
                return self.ast_mut().intern_instance(src.module, src.decl, na.as_slice()[0..src.n as usize]);
            }
        }
        return t;
    }

    pub(package) fn tc_lt_name_in(self: &Self, m: ModuleId, lt: NodeId) tok::Span {
        if lt == NODE_NONE {
            return tok::Span { start: 0, end: 0 };
        }
        let n = self.mod_ast_ref(m).at_const(lt);
        if n.kind == NodeKind::NODE_GENERIC_PARAM {
            return self.tc_lt_name_in(m, self.mod_ast_ref(m).ext_name(lt));
        }
        if span_is(self.mod_src(m), n.as_data.name.text, "'_") {
            return tok::Span { start: 0, end: 0 };
        }
        return n.as_data.name.text;
    }

    pub(package) const fn tc_span_empty(self: &Self, s: tok::Span) bool {
        return s.end <= s.start;
    }

    pub(package) fn tc_typenode_lifetimes(
        self: &Self,
        m: ModuleId,
        tyn: NodeId,
        out: &mut Vector<tok::Span>,
        depth: i32,
    ) {
        if tyn == NODE_NONE || depth > 6 {
            return;
        }
        let node = self.mod_ast_ref(m).at_const(tyn);
        if node.has_lt_slot() {
            let l = self.tc_lt_name_in(m, node.as_data.indirect_type.lifetime);
            if !self.tc_span_empty(l) {
                out.push(l);
            }
            self.tc_typenode_lifetimes(m, node.as_data.indirect_type.ty, out, depth + 1);
            return;
        }
        if node.kind == NodeKind::NODE_ARRAY_TYPE {
            self.tc_typenode_lifetimes(m, node.as_data.array_type.element, out, depth + 1);
            return;
        }
        if node.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = node.as_data.array_literal.elements;
            for i in 0..es.len {
                self.tc_typenode_lifetimes(m, self.mod_ast_ref(m).list(es)[i as usize], out, depth + 1);
            }
            return;
        }
        if node.kind == NodeKind::NODE_TYPE_PATH {
            let args = self.mod_ast_ref(m).at_const(tyn).as_data.type_path.args;
            for i in 0..args.len {
                let aid = self.mod_ast_ref(m).list(args)[i as usize];
                if self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    let l = self.tc_lt_name_in(m, aid);
                    if !self.tc_span_empty(l) {
                        out.push(l);
                    }
                } else {
                    self.tc_typenode_lifetimes(m, aid, out, depth + 1);
                }
            }
        }
    }

    pub(package) const fn tc_path_is_self(self: &Self, m: ModuleId, tyn: NodeId) bool {
        let sa = self.mod_ast_ref(m);
        let parts = sa.at_const(tyn).as_data.type_path.parts;
        return parts.len == 1 && span_is(self.mod_src(m), sa.at_const(sa.list(parts)[0]).as_data.name.text, "Self");
    }

    pub(package) fn tc_closure_sig(self: &mut Self, ct: TypeId, cls: &mut Vector<u8>) TypeId {
        let y = *self.type_at(ct);
        if y.kind != TypeKind::TYPE_FUNCTION || y.fn_sig() {
            return TYPE_NONE;
        }
        if self.mod_ast_ref(y.module).at_const(y.as_data.decl).kind != NodeKind::NODE_CLOSURE {
            return TYPE_NONE;
        }
        let ps = self.mod_ast_ref(y.module).ext(y.as_data.decl).closure.params;
        let mut named = Vector::<tok::Span>::new();
        for i in 0..ps.len {
            self.tc_typenode_lifetimes(
                y.module,
                self.mod_ast_ref(y.module).slot_type_node(self.mod_ast_ref(y.module).list(ps)[i as usize]),
                &mut named,
                0,
            );
        }
        if named.len() == 0 {
            return TYPE_NONE;
        }
        let sig = self.tc_own_sig(ct);
        let sy = *self.type_at(sig);
        if !self.tc_item_classes(DefId { module: y.module, node: y.as_data.decl }, &sy, cls) {
            return TYPE_ERROR;
        }
        return sig;
    }

    pub(module) fn tc_lts_wide(self: &Self, y: &Ty) bool {
        return self.ast_ref().instance(y.as_data.fnp.sig).lts == LTS_WIDE;
    }

    pub(module) fn tc_lt_count(self: &Self, t: TypeId) u32 {
        return self.pkg().lt_count(self.ast_ref(), t);
    }

    pub(package) const fn v_flip(self: &Self, v: u32) u32 {
        return (v >> 1 | v << 1) & 3;
    }

    pub(package) const fn v_join(self: &Self, a: u32, b: u32) u32 {
        return a | b;
    }

    pub(package) const fn v_transform(self: &Self, ctx: u32, v: u32) u32 {
        if ctx == V_COVARIANT {
            return v;
        }
        if ctx == V_CONTRAVARIANT {
            return self.v_flip(v);
        }
        if ctx == V_BIVARIANT || v == V_BIVARIANT {
            return V_BIVARIANT;
        }
        return V_INVARIANT;
    }

    pub(package) fn variance_nlt(self: &Self, dd: DefId) i32 {
        return self.mod_ast_ref(dd.module).lifetimes_of(dd.node).len as i32;
    }

    pub(package) fn variance_nparams(self: &Self, dd: DefId) i32 {
        let sa = self.mod_ast_ref(dd.module);
        let nk = sa.at_const(dd.node).kind;
        let mut nty: i32 = 0;
        if nk == NodeKind::NODE_STRUCT || nk == NodeKind::NODE_ENUM {
            nty = sa.ext(dd.node).aggregate.generics.len as i32;
        }
        return self.variance_nlt(dd) + nty;
    }

    pub(package) const fn variance_pack_set(self: &Self, packed: u64, idx: i32, v: u32) u64 {
        if idx < 0 || idx >= 32 {
            return packed;
        }
        let sh = (idx * 2) as u64;
        let cur = (packed >> sh & 0x3u64) as u32;
        let nv = self.v_join(cur, v);
        return packed & ~(0x3u64 << sh) | nv as u64 << sh;
    }

    pub(package) fn variance_all_invariant(self: &Self, dd: DefId) u64 {
        let n = self.variance_nparams(dd);
        let mut packed: u64 = 0;
        let mut i: i32 = 0;
        while i < n && i < 32 {
            packed = packed | V_INVARIANT as u64 << (i * 2) as u64;
            i = i + 1;
        }
        return packed;
    }

    pub(package) fn variance_param(self: &mut Self, dd: DefId, idx: i32) u32 {
        if idx < 0 || idx >= 32 {
            return V_INVARIANT;
        }
        return (self.variance_infer(dd) >> (idx * 2) as u64 & 0x3u64) as u32;
    }

    pub(package) fn variance_lt_index(self: &Self, dd: DefId, name: tok::Span) i32 {
        if self.tc_span_empty(name) {
            return -1;
        }
        let sa = self.mod_ast_ref(dd.module);
        let lts = sa.lifetimes_of(dd.node);
        for i in 0..lts.len {
            let lp = sa.list(lts)[i as usize];
            if spans_eq2(self.mod_src(dd.module), self.tc_lt_name_in(dd.module, lp), self.mod_src(dd.module), name) {
                return i as i32;
            }
        }
        return -1;
    }

    pub(package) fn variance_ty_index(self: &Self, dd: DefId, tyn: NodeId) i32 {
        let sa = self.mod_ast_ref(dd.module);
        let rd = sa.resolution_def(tyn);
        if rd.node == NODE_NONE || rd.module != dd.module {
            return -1;
        }
        let gens = sa.ext(dd.node).aggregate.generics;
        for j in 0..gens.len {
            if sa.list(gens)[j as usize] == rd.node {
                return self.variance_nlt(dd) + j as i32;
            }
        }
        return -1;
    }

    /// Infer and memoize the packed 2-bit per-slot variance vector of aggregate `dd`
    /// (lifetime parameters then type parameters); recursive cycles resolve conservatively to `V_INVARIANT`.
    pub(package) fn variance_infer(self: &mut Self, dd: DefId) u64 {
        if dd.node == NODE_NONE {
            return 0;
        }
        let key = dd.module as u64 << 32 | dd.node as u64;
        switch self.variance_of.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        switch self.variance_wip.get(&key) {
            Some(_) => {
                return self.variance_all_invariant(dd);
            },
            None => {},
        }
        let nk = self.mod_ast_ref(dd.module).at_const(dd.node).kind;
        if nk != NodeKind::NODE_STRUCT && nk != NodeKind::NODE_ENUM {
            self.variance_of.insert(key, 0);
            return 0;
        }
        self.variance_wip.insert(key, true);
        let mut packed: u64 = 0;
        let is_tuple = self.mod_ast_ref(dd.module).ext_agg(dd.node).is_tuple;
        let members = self.mod_ast_ref(dd.module).ext(dd.node).aggregate.members;
        for i in 0..members.len {
            let mid = self.mod_ast_ref(dd.module).list(members)[i as usize];
            let mk = self.mod_ast_ref(dd.module).at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD || is_tuple {
                let tn = self.mod_ast_ref(dd.module).member_type_node(mid, is_tuple);
                packed = self.variance_walk(dd, tn, V_COVARIANT, packed, 0);
            } else if mk == NodeKind::NODE_VARIANT {
                let pl = self.mod_ast_ref(dd.module).at_const(mid).as_data.variant.payload;
                for p in 0..pl.len {
                    packed = self.variance_walk(
                        dd,
                        self.mod_ast_ref(dd.module).list(pl)[p as usize],
                        V_COVARIANT,
                        packed,
                        0,
                    );
                }
            }
        }
        self.variance_wip.remove(&key);
        self.variance_of.insert(key, packed);
        return packed;
    }

    pub(package) fn variance_walk(self: &mut Self, dd: DefId, tyn: NodeId, ctx: u32, packed: u64, depth: i32) u64 {
        if tyn == NODE_NONE || depth > 8 || ctx == V_BIVARIANT {
            return packed;
        }
        let n = *self.mod_ast_ref(dd.module).at_const(tyn);
        let nk = n.kind;
        if nk == NodeKind::NODE_LIFETIME {
            return self.variance_pack_set(packed, self.variance_lt_index(dd, self.tc_lt_name_in(dd.module, tyn)), ctx);
        }
        if nk == NodeKind::NODE_REFERENCE_TYPE || nk == NodeKind::NODE_SLICE_TYPE {
            let mut p = packed;
            let lifen = n.as_data.indirect_type.lifetime;
            if nk == NodeKind::NODE_REFERENCE_TYPE && lifen != NODE_NONE {
                p = self.variance_pack_set(p, self.variance_lt_index(dd, self.tc_lt_name_in(dd.module, lifen)), ctx);
            }
            let mut inner = ctx;
            if n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT {
                inner = self.v_transform(ctx, V_INVARIANT);
            }
            return self.variance_walk(dd, n.as_data.indirect_type.ty, inner, p, depth + 1);
        }
        if nk == NodeKind::NODE_DYN_TYPE {
            let mut p = packed;
            let lifen = n.as_data.indirect_type.lifetime;
            if n.is_ref_type() && lifen != NODE_NONE {
                p = self.variance_pack_set(p, self.variance_lt_index(dd, self.tc_lt_name_in(dd.module, lifen)), ctx);
            }
            let tn = n.as_data.indirect_type.ty;
            if tn == NODE_NONE || self.mod_ast_ref(dd.module).at_const(tn).kind != NodeKind::NODE_TYPE_PATH {
                return self.variance_walk(dd, tn, ctx, p, depth + 1);
            }
            let args = self.mod_ast_ref(dd.module).at_const(tn).as_data.type_path.args;
            for i in 0..args.len {
                p = self.variance_walk(
                    dd,
                    self.mod_ast_ref(dd.module).list(args)[i as usize],
                    self.v_transform(ctx, V_INVARIANT),
                    p,
                    depth + 1,
                );
            }
            return p;
        }
        if nk == NodeKind::NODE_POINTER_TYPE {
            let mut inner = ctx;
            if n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT {
                inner = self.v_transform(ctx, V_INVARIANT);
            }
            return self.variance_walk(dd, n.as_data.indirect_type.ty, inner, packed, depth + 1);
        }
        if nk == NodeKind::NODE_ARRAY_TYPE {
            return self.variance_walk(dd, n.as_data.array_type.element, ctx, packed, depth + 1);
        }
        if nk == NodeKind::NODE_TUPLE_TYPE {
            let mut p = packed;
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                p = self.variance_walk(dd, self.mod_ast_ref(dd.module).list(es)[i as usize], ctx, p, depth + 1);
            }
            return p;
        }
        if nk == NodeKind::NODE_FUNCTION_TYPE {
            let mut p = packed;
            let ps = n.as_data.function_type.params;
            for i in 0..ps.len {
                p = self.variance_walk(
                    dd,
                    self.mod_ast_ref(dd.module).list(ps)[i as usize],
                    self.v_transform(ctx, V_CONTRAVARIANT),
                    p,
                    depth + 1,
                );
            }
            let rs = n.as_data.function_type.returns;
            for i in 0..rs.len {
                p = self.variance_walk(dd, self.mod_ast_ref(dd.module).list(rs)[i as usize], ctx, p, depth + 1);
            }
            return p;
        }
        if nk == NodeKind::NODE_TYPE_PATH {
            let tidx = self.variance_ty_index(dd, tyn);
            if tidx >= 0 {
                return self.variance_pack_set(packed, tidx, ctx);
            }
            let rd = self.mod_ast_ref(dd.module).resolution_def(tyn);
            let args = self.mod_ast_ref(dd.module).at_const(tyn).as_data.type_path.args;
            if rd.node == NODE_NONE || args.len == 0 {
                return packed;
            }
            let ncallee_lt = self.variance_nlt(rd);
            let mut p = packed;
            let mut lti: i32 = 0;
            let mut tyi: i32 = 0;
            for i in 0..args.len {
                let aid = self.mod_ast_ref(dd.module).list(args)[i as usize];
                let mut cvar: u32 = V_INVARIANT;
                if self.mod_ast_ref(dd.module).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    cvar = self.variance_param(rd, lti);
                    lti = lti + 1;
                } else {
                    cvar = self.variance_param(rd, ncallee_lt + tyi);
                    tyi = tyi + 1;
                }
                p = self.variance_walk(dd, aid, self.v_transform(ctx, cvar), p, depth + 1);
            }
            return p;
        }
        return packed;
    }

    fn tc_sig_classes(self: &mut Self, y: &Ty, cls: &mut Vector<u8>, fl: &mut Vector<u8>, nres: &mut u32) {
        let pkg = self.package;
        let a = self.ast;
        unsafe (*pkg).sig_classes(&*a, y, cls, fl, nres, self);
    }

    // Verify that actual function signature `acid` satisfies expected signature `exid0` on lifetimes.
    // Builds a directed outlives graph (`LtSys`) linking expected/actual lifetime classes across
    // covariant/contravariant positions and checks satisfiability without escaping local scopes.
    pub(module) fn tc_lt_value_fits(self: &mut Self, exid0: TypeId, acid: TypeId) bool {
        let ey0 = *self.type_at(exid0);
        if !ey0.fn_sig() && (exid0 == acid || ey0.kind != TypeKind::TYPE_FUNCTION || self.mod_ast_ref(ey0.module).at_const(
            ey0.as_data.decl,
        ).kind != NodeKind::NODE_FUNCTION) {
            return true;
        }
        if exid0 == acid && !self.tc_has_outer(&ey0) {
            return true;
        }
        let mut c2 = Vector::<u8>::new();
        let mut fl = Vector::<u8>::new();
        let mut nres: u32 = 0;
        let exid = if ey0.fn_sig() {
            exid0
        } else {
            self.tc_own_sig(exid0)
        };
        let ey = *self.type_at(exid);
        if ey0.fn_sig() {
            self.tc_sig_classes(&ey, &mut c2, &mut fl, &mut nres);
        } else if !self.tc_item_classes(DefId { module: ey0.module, node: ey0.as_data.decl }, &ey, &mut c2) {
            return false;
        }
        let ay = *self.type_at(acid);
        if self.tc_lts_wide(&ey) || ay.fn_sig() && self.tc_lts_wide(&ay) {
            return false;
        }
        let mut c1 = Vector::<u8>::new();
        let mut own = acid;
        if ay.fn_sig() {
            self.tc_sig_classes(&ay, &mut c1, &mut fl, &mut nres);
        } else {
            own = self.tc_own_sig(acid);
            let oy = *self.type_at(own);
            if !self.tc_item_classes(DefId { module: ay.module, node: ay.as_data.decl }, &oy, &mut c1) {
                return false;
            }
        }
        let vnames = if ay.fn_sig() {
            self.tc_value_names(acid, &c1)
        } else {
            Vector::<u64>::new()
        };
        let mut named = false;
        for g in 0..vnames.len() {
            named = named || vnames[g] != 0;
        }
        if exid0 == acid && !named {
            return true;
        }
        let mut s = ls_sys();
        let mut ov = Vector::<u32>::new();
        for g in 0..ls_nouter(&c1) {
            let nm = if g as usize < vnames.len() {
                vnames[g as usize]
            } else {
                0u64
            };
            ov.push(
                if nm != 0 {
                    ls_new(&mut s, LS_VNAMED, nm)
                } else {
                    ls_new(&mut s, LS_OUTER, 0)
                },
            );
        }
        let toks = self.tc_lt_call_toks(exid, &c2);
        let names = self.tc_ann_names(exid, &c2);
        let mut ot = Vector::<u32>::new();
        for g in 0..ls_nouter(&c2) {
            let tk = if g as usize < toks.len() {
                toks[g as usize]
            } else {
                0u64
            };
            let nm = if g as usize < names.len() {
                names[g as usize]
            } else {
                0u64
            };
            ot.push(
                if tk != 0 {
                    ls_new(&mut s, LS_CALLEE, tk)
                } else {
                    ls_new(&mut s, LS_FIXED, nm)
                },
            );
        }
        let mut sv = ls_side(c1, ov, LS_VAR);
        let mut st = ls_side(c2, ot, LS_ATOM);
        let oy = *self.type_at(own);
        for i in 0..self.ast_ref().sig_len(&ey, true) {
            self.tc_lt_pair(
                &mut s,
                &mut sv,
                &mut st,
                self.ast_ref().sig_at(&oy, true, i),
                self.ast_ref().sig_at(&ey, true, i),
                V_COVARIANT,
                0,
            );
        }
        for i in 0..self.ast_ref().sig_len(&ey, false) {
            self.tc_lt_pair(
                &mut s,
                &mut sv,
                &mut st,
                self.ast_ref().sig_at(&oy, false, i),
                self.ast_ref().sig_at(&ey, false, i),
                V_CONTRAVARIANT,
                0,
            );
        }
        if self.lt_pool.len() != 0 {
            let n = s.kind.len();
            for x in 1..n {
                if s.tok[x] == 0 || s.kind[x] != LS_FIXED && s.kind[x] != LS_VNAMED {
                    continue;
                }
                for y in 1..n {
                    if x != y && s.tok[y] != 0 && (s.kind[y] == LS_FIXED || s.kind[y] == LS_VNAMED) && s.tok[x] != s.tok[y] && self.tc_pool_reaches(
                        s.tok[x],
                        s.tok[y],
                    ) {
                        s.edges.push(x as u64 << 32 | y as u64);
                    }
                }
            }
        }
        let mut out = Vector::<u64>::new();
        let mut need = Vector::<u64>::new();
        if !ls_solve(&mut s, &mut out, &mut need) {
            return false;
        }
        let mut pooled = false;
        for k in 0..need.len() {
            let ti = s.tok[(need[k] >> 32) as usize];
            let tj = s.tok[(need[k] & 0xFFFFFFFFu64) as usize];
            if lt_is_var(ti) || lt_is_var(tj) {
                self.lt_pool.push(ti);
                self.lt_pool.push(tj);
                pooled = true;
            } else if !self.tc_tok_declared(ti, tj) {
                return false;
            }
        }
        if pooled && !self.tc_pool_ok() {
            return false;
        }
        if out.len() != 0 {
            self.tc_lt_call_export(&out);
        }
        return true;
    }

    fn tc_lt_declared(self: &Self, sup: tok::Span, sub: tok::Span) bool {
        let m = self.cur_module();
        let src = self.source;
        let f = self.icx.current_fn;
        let fa = self.mod_ast_ref(m);
        let mut pairs = Vector::<tok::Span>::new();
        for o in 0..2 {
            let owner = if o == 0 {
                f
            } else {
                fa.container_of(f)
            };
            if owner == NODE_NONE {
                continue;
            }
            let lts = fa.lifetimes_of(owner);
            for i in 0..lts.len {
                let lp = fa.list(lts)[i as usize];
                let bs = fa.ext(lp).generic_param.bounds;
                for b in 0..bs.len {
                    pairs.push(self.tc_lt_name_in(m, lp));
                    pairs.push(self.tc_lt_name_in(m, fa.list(bs)[b as usize]));
                }
            }
        }
        if fa.at_const(f).kind == NodeKind::NODE_FUNCTION {
            let wc = fa.ext(f).function.where_clause;
            for i in 0..wc.len {
                let wp = fa.at_const(fa.list(wc)[i as usize]).as_data.where_predicate;
                if fa.at_const(wp.ty).kind != NodeKind::NODE_LIFETIME {
                    continue;
                }
                for b in 0..wp.bounds.len {
                    let bid = fa.list(wp.bounds)[b as usize];
                    if fa.at_const(bid).kind == NodeKind::NODE_LIFETIME {
                        pairs.push(self.tc_lt_name_in(m, wp.ty));
                        pairs.push(self.tc_lt_name_in(m, bid));
                    }
                }
            }
        }
        let mut reach = Vector::<tok::Span>::new();
        reach.push(sup);
        let mut i: usize = 0;
        while i < reach.len() {
            let x = reach[i];
            i += 1;
            if spans_eq2(src, x, src, sub) || span_is(src, x, "'static") {
                return true;
            }
            for k in 0..pairs.len() / 2 {
                if !spans_eq2(src, pairs[2 * k], src, x) {
                    continue;
                }
                let y = pairs[2 * k + 1];
                let mut seen = false;
                for r in 0..reach.len() {
                    seen = seen || spans_eq2(src, reach[r], src, y);
                }
                if !seen {
                    reach.push(y);
                }
            }
        }
        return false;
    }

    fn tc_ann_names(self: &mut Self, exid: TypeId, c2: &Vector<u8>) Vector<u64> {
        return self.tc_names_at(self.tc_frame_of(self.lt_conv), exid, c2);
    }

    fn tc_value_names(self: &mut Self, acid: TypeId, c1: &Vector<u8>) Vector<u64> {
        let fm = self.lt_env.len();
        let names = if self.tc_frame_value(self.lt_conv, 0) {
            self.tc_names_at((self.lt_env.len() - 1) as i32, acid, c1)
        } else {
            Vector::<u64>::new()
        };
        self.lt_env.truncate(fm);
        return names;
    }

    pub(module) fn tc_has_outer(self: &Self, y: &Ty) bool {
        for k in 0..self.ast_ref().sig_lt_len(y) {
            if self.ast_ref().sig_lt_class(y, k) >= LC_OUTER {
                return true;
            }
        }
        return false;
    }

    fn tc_names_at(self: &mut Self, fi: i32, exid: TypeId, c2: &Vector<u8>) Vector<u64> {
        let mut names = Vector::<u64>::new();
        let n = ls_nouter(c2);
        if n == 0 || fi < 0 || self.icx.current_fn == NODE_NONE {
            return names;
        }
        let fr = *self.lt_env.at(fi as usize);
        let fnode = self.tc_fn_node_in(fr.m, fr.node);
        if fnode == NODE_NONE {
            return names;
        }
        let mut wt = self.mod_ast_ref(fr.m).type_of(fnode);
        if wt != TYPE_NONE && fr.m != self.cur_module() {
            wt = self.reintern_from(fr.m, wt);
        }
        if wt == TYPE_NONE || !self.tc_same_shape(wt, exid) {
            return names;
        }
        let ey = *self.type_at(exid);
        let mut w = lt_walk_new(fr.m, pick(fr.owner == NODE_NONE, self.icx.current_fn, NODE_NONE), NODE_NONE);
        self.tc_lt_walk_sig(fr.m, fnode, &ey, &mut w);
        for g in 0..n {
            let mut nm: u64 = 0;
            for j in 0..c2.len().min(w.recs.len()) {
                if c2[j] != LC_OUTER + g as u8 {
                    continue;
                }
                let r = *w.recs.at(j);
                if r.key == 0 && r.m == fr.m {
                    nm = self.tc_frame_tok(fi, r.sp);
                }
                break;
            }
            names.push(nm);
        }
        return names;
    }

    fn tc_lt_walk_sig(self: &mut Self, m: ModuleId, fnode: NodeId, ey: &Ty, w: &mut LtWalk) {
        let ft = self.mod_ast_ref(m).at_const(fnode).as_fn_type();
        for i in 0..self.ast_ref().sig_len(ey, true).min(ft.returns.len) {
            let sl = self.mod_ast_ref(m).list(ft.returns)[i as usize];
            self.tc_lt_walk(w, self.mod_ast_ref(m).slot_type_node(sl), self.ast_ref().sig_at(ey, true, i), 0);
        }
        for i in 0..self.ast_ref().sig_len(ey, false).min(ft.params.len) {
            let sl = self.mod_ast_ref(m).list(ft.params)[i as usize];
            self.tc_lt_walk(w, self.mod_ast_ref(m).slot_type_node(sl), self.ast_ref().sig_at(ey, false, i), 0);
        }
    }

    pub(module) fn tc_frame_of(self: &Self, e: NodeId) i32 {
        if e == NODE_NONE {
            return -1;
        }
        let pe = self.ast_ref().peel(e, false);
        let mut i = self.lt_env.len();
        while i > 0 {
            i -= 1;
            if self.lt_env.at(i).expr == pe {
                return i as i32;
            }
        }
        return -1;
    }

    pub(module) fn tc_frame_push(
        self: &mut Self,
        e: NodeId,
        m: ModuleId,
        node: NodeId,
        owner: NodeId,
        inst: NodeId,
        parent: i32,
    ) {
        if node == NODE_NONE {
            return;
        }
        let pe = if e == NODE_NONE {
            e
        } else {
            self.ast_ref().peel(e, false)
        };
        self.lt_env.push(LtFrame { expr: pe, m: m, node: node, owner: owner, inst: inst, parent: parent });
    }

    pub(module) fn tc_frame_parts(self: &mut Self, id: NodeId, elems: NodeList, k: NodeKind) {
        let pf = self.tc_frame_of(id);
        if pf < 0 {
            return;
        }
        let fr = *self.lt_env.at(pf as usize);
        let tn = *self.mod_ast_ref(fr.m).at_const(fr.node);
        if tn.kind != k {
            return;
        }
        for i in 0..elems.len {
            let en = if k == NodeKind::NODE_TUPLE_TYPE {
                if i >= tn.as_data.array_literal.elements.len {
                    break;
                }
                self.mod_ast_ref(fr.m).list(tn.as_data.array_literal.elements)[i as usize]
            } else {
                tn.as_data.array_type.element
            };
            self.tc_frame_push(self.ast_ref().list(elems)[i as usize], fr.m, en, fr.owner, fr.inst, fr.parent);
        }
    }

    pub(module) fn tc_frame_member(self: &mut Self, e: NodeId, pf: i32, m: ModuleId, tyn: NodeId, owner: NodeId) {
        if pf < 0 || tyn == NODE_NONE {
            return;
        }
        let fr = *self.lt_env.at(pf as usize);
        if fr.node == NODE_NONE {
            if fr.parent <= -2 && fr.owner == owner && fr.m == m && !self.tc_names_generic(m, tyn, owner) {
                self.tc_frame_push(e, m, tyn, owner, NODE_NONE, pf);
            }
            return;
        }
        let pn = *self.mod_ast_ref(fr.m).at_const(fr.node);
        let d = if pn.kind == NodeKind::NODE_TYPE_PATH {
            self.mod_ast_ref(fr.m).path_def(fr.node)
        } else {
            DefId { module: 0, node: NODE_NONE }
        };
        if d.node != owner || d.module != m {
            return;
        }
        let tn = *self.mod_ast_ref(m).at_const(tyn);
        if tn.kind == NodeKind::NODE_TYPE_PATH {
            let g = self.mod_ast_ref(m).path_def(tyn);
            let gens = self.tc_owner_generics(m, owner);
            for j in 0..gens.len {
                if g.module == m && g.node == self.mod_ast_ref(m).list(gens)[j as usize] {
                    let arg = self.tc_path_arg(fr.m, fr.node, false, j);
                    self.tc_frame_push(e, fr.m, arg, fr.owner, fr.inst, fr.parent);
                    return;
                }
            }
        }
        self.tc_frame_push(e, m, tyn, owner, fr.node, pf);
    }

    pub(module) fn tc_frame_call(self: &mut Self, id: NodeId, callee: TypeId, callee_id: NodeId, args: NodeList) {
        let cn = *self.ast_ref().at_const(callee_id);
        let mut cd = self.ast_ref().resolution_def(callee_id);
        if cd.node == NODE_NONE && cn.kind == NodeKind::NODE_MEMBER {
            cd = self.ast_ref().resolution_def(cn.as_data.member.member);
        }
        if callee != TYPE_NONE {
            let ct = *self.type_at(callee);
            if ct.kind == TypeKind::TYPE_FUNCTION && !ct.fn_sig() {
                cd = DefId { module: ct.module, node: ct.as_data.decl };
            }
        }
        if cd.node == NODE_NONE || cd.module as usize >= self.pkg_count() || self.mod_ast_ref(cd.module).at_const(
            cd.node,
        ).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        let np = self.mod_ast_ref(cd.module).ext(cd.node).function.params.len;
        let skip: u32 = if cn.kind == NodeKind::NODE_MEMBER && !cn.as_member().path && np != 0 {
            1u32
        } else {
            0u32
        };
        self.tc_frame_call_in(id, cd, skip, callee_id, args);
    }

    pub(module) fn tc_frame_call_in(
        self: &mut Self,
        id: NodeId,
        cd: DefId,
        skip: u32,
        callee_id: NodeId,
        args: NodeList,
    ) {
        let fd = self.mod_ast_ref(cd.module).ext(cd.node).function;
        let ctr = self.mod_ast_ref(cd.module).container_of(cd.node);
        let ctr_has_gen = ctr != NODE_NONE && (self.mod_ast_ref(cd.module).at_const(ctr).kind == NodeKind::NODE_EXTEND && self.mod_ast_ref(
            cd.module,
        ).ext(ctr).extend_def.generics.len != 0 || self.mod_ast_ref(cd.module).at_const(ctr).kind == NodeKind::NODE_INTERFACE && self.mod_ast_ref(
            cd.module,
        ).ext(ctr).interface_def.generics.len != 0);
        if fd.generics.len == 0 && !ctr_has_gen {
            return;
        }
        let ext = self.enclosing(cd.module, cd.node, NodeKind::NODE_EXTEND);
        self.frame_gk.clear();
        self.frame_gf.clear();
        let cn = *self.ast_ref().at_const(callee_id);
        if skip == 1 && cn.kind == NodeKind::NODE_MEMBER {
            let rn = self.tc_value_decl_node(cn.as_data.member.object, 0);
            if rn != NODE_NONE {
                self.tc_frame_push(NODE_NONE, self.cur_module(), rn, NODE_NONE, NODE_NONE, -1);
                let side = *self.lt_env.at(self.lt_env.len() - 1);
                let sn = self.mod_ast_ref(cd.module).slot_type_node(self.mod_ast_ref(cd.module).list(fd.params)[0]);
                self.tc_frame_match(cd.module, sn, ext, side, &mut self.frame_gk, &mut self.frame_gf, 0);
            }
        }
        let rf = self.tc_frame_of(id);
        if rf >= 0 && fd.returns.len == 1 {
            let side = *self.lt_env.at(rf as usize);
            self.tc_frame_match(
                cd.module,
                self.mod_ast_ref(cd.module).slot_type_node(self.mod_ast_ref(cd.module).list(fd.returns)[0]),
                ext,
                side,
                &mut self.frame_gk,
                &mut self.frame_gf,
                0,
            );
        }
        if self.frame_gk.len() == 0 {
            return;
        }
        for i in 0..args.len {
            if i + skip >= fd.params.len {
                break;
            }
            let pn = self.mod_ast_ref(cd.module).slot_type_node(
                self.mod_ast_ref(cd.module).list(fd.params)[(i + skip) as usize],
            );
            if pn == NODE_NONE || self.mod_ast_ref(cd.module).at_const(pn).kind != NodeKind::NODE_TYPE_PATH {
                continue;
            }
            let g = self.mod_ast_ref(cd.module).path_def(pn);
            for k in 0..self.frame_gk.len() {
                if g.module == cd.module && g.node == self.frame_gk[k] {
                    let f = *self.frame_gf.at(k);
                    self.tc_frame_push(self.ast_ref().list(args)[i as usize], f.m, f.node, f.owner, f.inst, f.parent);
                    break;
                }
            }
        }
    }

    fn tc_frame_match(
        self: &Self,
        cm: ModuleId,
        cn: NodeId,
        ext: NodeId,
        side: LtFrame,
        gk: &mut Vector<NodeId>,
        gf: &mut Vector<LtFrame>,
        depth: u32,
    ) {
        if cn == NODE_NONE || side.node == NODE_NONE || depth > 8 {
            return;
        }
        let ca = self.mod_ast_ref(cm);
        let c = *ca.at_const(cn);
        let sn = *self.mod_ast_ref(side.m).at_const(side.node);
        let mut inner = side;
        if c.kind == NodeKind::NODE_REFERENCE_TYPE || c.kind == NodeKind::NODE_POINTER_TYPE {
            if sn.kind == c.kind {
                inner.node = sn.as_data.indirect_type.ty;
            }
            self.tc_frame_match(cm, c.as_data.indirect_type.ty, ext, inner, gk, gf, depth + 1);
            return;
        }
        if sn.kind == NodeKind::NODE_REFERENCE_TYPE {
            inner.node = sn.as_data.indirect_type.ty;
            self.tc_frame_match(cm, cn, ext, inner, gk, gf, depth + 1);
            return;
        }
        if c.kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        if ext != NODE_NONE && self.tc_path_is_self(cm, cn) {
            self.tc_frame_match(cm, ca.ext(ext).extend_def.target_type, NODE_NONE, side, gk, gf, depth + 1);
            return;
        }
        let d = ca.path_def(cn);
        if d.node == NODE_NONE {
            return;
        }
        if d.module == cm && ca.at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM {
            gk.push(d.node);
            gf.push(side);
            return;
        }
        if sn.kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        let sd = self.mod_ast_ref(side.m).path_def(side.node);
        if sd.module != d.module || sd.node != d.node {
            return;
        }
        let mut k: u32 = 0;
        while k < 8 {
            let ca2 = self.tc_path_arg(cm, cn, false, k);
            let sa2 = self.tc_path_arg(side.m, side.node, false, k);
            if ca2 == NODE_NONE || sa2 == NODE_NONE {
                break;
            }
            inner.node = sa2;
            self.tc_frame_match(cm, ca2, ext, inner, gk, gf, depth + 1);
            k += 1;
        }
    }

    fn tc_names_generic(self: &Self, m: ModuleId, tyn: NodeId, owner: NodeId) bool {
        let ma = self.mod_ast_ref(m);
        if ma.at_const(tyn).kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let g = ma.path_def(tyn);
        let gens = self.tc_owner_generics(m, owner);
        for j in 0..gens.len {
            if g.module == m && g.node == ma.list(gens)[j as usize] {
                return true;
            }
        }
        return false;
    }

    fn tc_owner_generics(self: &Self, m: ModuleId, d: NodeId) NodeList {
        let dn = self.mod_ast_ref(m).at_const(d);
        if dn.kind == NodeKind::NODE_STRUCT || dn.kind == NodeKind::NODE_ENUM {
            return self.mod_ast_ref(m).ext(d).aggregate.generics;
        }
        return NodeList { start: 0, len: 0 };
    }

    fn tc_path_arg(self: &Self, m: ModuleId, tn: NodeId, lts: bool, k: u32) NodeId {
        let a = self.mod_ast_ref(m);
        let args = a.at_const(tn).as_data.type_path.args;
        let mut c: u32 = 0;
        for i in 0..args.len {
            let x = a.list(args)[i as usize];
            if a.at_const(x).kind == NodeKind::NODE_LIFETIME != lts {
                continue;
            }
            if c == k {
                return x;
            }
            c += 1;
        }
        return NODE_NONE;
    }

    fn tc_frame_tok(self: &mut Self, fi0: i32, sp0: tok::Span) u64 {
        let mut fi = fi0;
        let mut sp = sp0;
        for _ in 0..self.lt_env.len() {
            if fi < 0 {
                return 0;
            }
            let fr = *self.lt_env.at(fi as usize);
            if fr.owner == NODE_NONE {
                if fr.m == self.cur_module() && self.tc_lt_of_fn(fr.m, self.icx.current_fn, sp) {
                    return self.tc_name_tok(sp);
                }
                return 0;
            }
            let lts = self.mod_ast_ref(fr.m).lifetimes_of(fr.owner);
            let mut k: i32 = -1;
            for i in 0..lts.len {
                if spans_eq2(
                    self.mod_src(fr.m),
                    self.tc_lt_name_in(fr.m, self.mod_ast_ref(fr.m).list(lts)[i as usize]),
                    self.mod_src(fr.m),
                    sp,
                ) {
                    k = i as i32;
                }
            }
            if k < 0 || fr.parent < 0 {
                return 0;
            }
            let pf = *self.lt_env.at(fr.parent as usize);
            if pf.node == NODE_NONE && pf.parent <= -2 {
                return LT_VAR | (-2 - pf.parent) as u64 << 32 | k as u64;
            }
            let arg = self.tc_path_arg(pf.m, fr.inst, true, k as u32);
            if arg == NODE_NONE {
                return 0;
            }
            sp = self.tc_lt_name_in(pf.m, arg);
            fi = fr.parent;
        }
        return 0;
    }

    fn tc_name_tok(self: &mut Self, sp: tok::Span) u64 {
        let t = lt_tok_of(self.source.slice(sp.start as usize, sp.end as usize));
        for i in 0..self.lt_tnames.len() / 2 {
            if self.lt_tnames[2 * i] == t {
                return t;
            }
        }
        self.lt_tnames.push(t);
        self.lt_tnames.push(sp.start as u64 << 32 | sp.end as u64);
        return t;
    }

    fn tc_tok_declared(self: &Self, a: u64, b: u64) bool {
        if a == b {
            return true;
        }
        let mut sa = tok::Span { start: 0, end: 0 };
        let mut sb = sa;
        for i in 0..self.lt_tnames.len() / 2 {
            let w = self.lt_tnames[2 * i + 1];
            if self.lt_tnames[2 * i] == a {
                sa = tok::Span { start: (w >> 32) as u32, end: w as u32 };
            }
            if self.lt_tnames[2 * i] == b {
                sb = tok::Span { start: (w >> 32) as u32, end: w as u32 };
            }
        }
        return self.tc_lt_declared(sa, sb);
    }

    fn tc_pool_reach(self: &Self, a: u64, has_stop: bool, stop: u64, reach: &mut Vector<u64>, stack: &mut Vector<u64>) bool {
        let n = self.lt_pool.len() / 2;
        reach.truncate(0);
        stack.truncate(0);
        stack.push(a);
        while stack.len() != 0 {
            let x = stack[stack.len() - 1];
            stack.truncate(stack.len() - 1);
            for f in 0..n {
                let y = self.lt_pool[2 * f + 1];
                if self.lt_pool[2 * f] == x && !reach.contains(&y) {
                    if has_stop && y == stop {
                        return true;
                    }
                    reach.push(y);
                    stack.push(y);
                }
            }
        }
        return false;
    }

    fn tc_pool_ok(self: &Self) bool {
        let n = self.lt_pool.len() / 2;
        let mut seen = Vector::<u64>::new();
        let mut reach = Vector::<u64>::new();
        let mut stack = Vector::<u64>::new();
        for e in 0..n {
            let a = self.lt_pool[2 * e];
            if lt_is_var(a) || seen.contains(&a) {
                continue;
            }
            seen.push(a);
            let _ = self.tc_pool_reach(a, false, 0, &mut reach, &mut stack);
            for r in 0..reach.len() {
                if !lt_is_var(reach[r]) && !self.tc_tok_declared(a, reach[r]) {
                    return false;
                }
            }
        }
        return true;
    }

    fn tc_pool_reaches(self: &Self, a: u64, b: u64) bool {
        let mut reach = Vector::<u64>::new();
        let mut stack = Vector::<u64>::new();
        return self.tc_pool_reach(a, true, b, &mut reach, &mut stack);
    }

    pub(module) fn tc_pend_of(self: &Self, e0: NodeId) i32 {
        let a = self.ast_ref();
        let mut e = e0;
        for _ in 0..4 {
            e = a.peel(e, true);
            if e == NODE_NONE || a.at_const(e).kind != NodeKind::NODE_IDENTIFIER {
                return -1;
            }
            let d = a.resolution_def(e);
            if d.module != self.cur_module() || d.node == NODE_NONE || a.at_const(d.node).kind != NodeKind::NODE_LET {
                return -1;
            }
            for i in 0..self.lt_pend.len() {
                if self.lt_pend.at(i).decl == d.node {
                    return i as i32;
                }
            }
            if a.at_const(d.node).as_data.let_stmt.ty != NODE_NONE {
                return -1;
            }
            e = a.at_const(d.node).as_data.let_stmt.value;
        }
        return -1;
    }

    pub(module) fn tc_frame_value(self: &mut Self, e0: NodeId, depth: u32) bool {
        if depth > 4 {
            return false;
        }
        let e = self.ast_ref().peel(e0, true);
        if e == NODE_NONE {
            return false;
        }
        let en = *self.ast_ref().at_const(e);
        if en.kind == NodeKind::NODE_IDENTIFIER {
            let d = self.ast_ref().resolution_def(e);
            if d.module != self.cur_module() || d.node == NODE_NONE {
                return false;
            }
            let dn = *self.ast_ref().at_const(d.node);
            if dn.kind == NodeKind::NODE_PARAMETER && dn.as_data.parameter.ty != NODE_NONE {
                self.tc_frame_push(NODE_NONE, self.cur_module(), dn.as_data.parameter.ty, NODE_NONE, NODE_NONE, -1);
                return true;
            }
            if dn.kind != NodeKind::NODE_LET {
                return false;
            }
            if dn.as_data.let_stmt.ty != NODE_NONE {
                self.tc_frame_push(NODE_NONE, self.cur_module(), dn.as_data.let_stmt.ty, NODE_NONE, NODE_NONE, -1);
                return true;
            }
            let p = self.tc_pend_of(e);
            if p >= 0 && self.lt_pend.at(p as usize).decl == d.node {
                self.tc_frame_pend(NODE_NONE, p);
                return true;
            }
            return self.tc_frame_value(dn.as_data.let_stmt.value, depth + 1);
        }
        if en.kind == NodeKind::NODE_MEMBER && !en.as_member().path {
            let fd = self.ast_ref().resolution_def(en.as_data.member.member);
            if fd.node == NODE_NONE || self.mod_ast_ref(fd.module).at_const(fd.node).kind != NodeKind::NODE_FIELD {
                return false;
            }
            let mut om: ModuleId = 0;
            let mut od = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            if !self.aggregate_of(
                self.strip(self.ast_ref().type_of(en.as_data.member.object)),
                &mut om,
                &mut od,
                &mut gp,
                &mut ga,
                &mut gn,
            ) || fd.module != om || self.find_member(om, od, self.name_span(en.as_data.member.member)) != fd.node || !self.tc_frame_value(
                en.as_data.member.object,
                depth + 1,
            ) {
                return false;
            }
            self.tc_frame_peel_ref();
            let n0 = self.lt_env.len();
            self.tc_frame_member(
                NODE_NONE,
                (n0 - 1) as i32,
                om,
                self.mod_ast_ref(fd.module).member_type_node(fd.node, false),
                od,
            );
            return self.lt_env.len() > n0;
        }
        if en.kind == NodeKind::NODE_UNARY && en.as_unary().op == TokenType::Star {
            if !self.tc_frame_value(en.as_data.unary.operand, depth + 1) {
                return false;
            }
            return self.tc_frame_peel_ref();
        }
        return false;
    }

    fn tc_frame_peel_ref(self: &mut Self) bool {
        let i = self.lt_env.len() - 1;
        let mut f = *self.lt_env.at(i);
        if f.node == NODE_NONE {
            return true;
        }
        let n = *self.mod_ast_ref(f.m).at_const(f.node);
        if n.kind != NodeKind::NODE_REFERENCE_TYPE {
            return false;
        }
        f.node = n.as_data.indirect_type.ty;
        self.lt_env.set(i, f);
        return true;
    }

    pub(module) fn tc_frame_pend(self: &mut Self, e: NodeId, p: i32) {
        let pd = *self.lt_pend.at(p as usize);
        let pe = if e == NODE_NONE {
            e
        } else {
            self.ast_ref().peel(e, false)
        };
        self.lt_env.push(
            LtFrame { expr: pe, m: pd.m, node: NODE_NONE, owner: pd.owner, inst: NODE_NONE, parent: -2 - p },
        );
    }

    pub(module) fn tc_pend_bind(self: &mut Self, node: NodeId, p: i32) bool {
        let pd = *self.lt_pend.at(p as usize);
        let lts = self.mod_ast_ref(pd.m).lifetimes_of(pd.owner);
        let fi = self.tc_frame_of(node);
        let mut ok = fi >= 0;
        let fm = self.lt_env.len();
        if ok {
            let f = *self.lt_env.at(fi as usize);
            self.lt_env.push(f);
            for _ in 0..4 {
                if !self.tc_frame_peel_ref() {
                    break;
                }
            }
            let t = *self.lt_env.at(self.lt_env.len() - 1);
            ok = t.node != NODE_NONE && self.mod_ast_ref(t.m).at_const(t.node).kind == NodeKind::NODE_TYPE_PATH;
            if ok {
                let d = self.mod_ast_ref(t.m).path_def(t.node);
                ok = d.module == pd.m && d.node == pd.owner;
            }
            let ti = (self.lt_env.len() - 1) as i32;
            for k in 0..lts.len {
                if !ok {
                    break;
                }
                let arg = self.tc_path_arg(t.m, t.node, true, k);
                let tk = if arg == NODE_NONE {
                    0u64
                } else {
                    self.tc_frame_tok(ti, self.tc_lt_name_in(t.m, arg))
                };
                if tk == 0 {
                    ok = false;
                    break;
                }
                let vk = LT_VAR | p as u64 << 32 | k as u64;
                let v = self.variance_param(DefId { module: pd.m, node: pd.owner }, k as i32);
                if v != V_CONTRAVARIANT {
                    self.lt_pool.push(vk);
                    self.lt_pool.push(tk);
                }
                if v != V_COVARIANT {
                    self.lt_pool.push(tk);
                    self.lt_pool.push(vk);
                }
            }
        }
        self.lt_env.truncate(fm);
        if ok {
            return self.tc_pool_ok();
        }
        for e in 0..self.lt_pool.len() {
            let t = self.lt_pool[e];
            if lt_is_var(t) && (t >> 32 & 0x3FFFFFFF) == p as u64 {
                return false;
            }
        }
        return true;
    }

    fn tc_lt_pair(
        self: &mut Self,
        s: &mut LtSys,
        sv: &mut LtSide,
        st: &mut LtSide,
        tv: TypeId,
        tt: TypeId,
        v: u32,
        depth: u32,
    ) {
        if tv == TYPE_NONE || tt == TYPE_NONE || depth > 16 || !s.ok {
            return;
        }
        let yv = *self.type_at(tv);
        let yt = *self.type_at(tt);
        let k = yv.kind;
        if k != yt.kind {
            s.ok = false;
            return;
        }
        if k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            let a = ls_take(s, sv);
            let b = ls_take(s, st);
            ls_relate(s, a, b, v);
            let inner = pick(yv.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, V_INVARIANT, v);
            self.tc_lt_pair(s, sv, st, yv.as_data.elem, yt.as_data.elem, inner, depth + 1);
        } else if k == TypeKind::TYPE_POINTER {
            self.tc_lt_pair(s, sv, st, yv.as_data.elem, yt.as_data.elem, V_INVARIANT, depth + 1);
        } else if yv.arr_like() {
            self.tc_lt_pair(s, sv, st, yv.as_data.arr.elem, yt.as_data.arr.elem, v, depth + 1);
        } else if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM {
            for i in 0..self.pkg().decl_nlt(self.ast_ref(), yv.module, yv.as_data.decl) {
                let a = ls_take(s, sv);
                let b = ls_take(s, st);
                let sl = self.variance_param(DefId { module: yv.module, node: yv.as_data.decl }, i as i32);
                ls_relate(s, a, b, lt_vary(v, sl));
            }
        } else if yv.fn_sig() {
            self.tc_lt_pair_fn(s, sv, st, tv, tt, v, depth);
        } else if k == TypeKind::TYPE_DYN || k == TypeKind::TYPE_INSTANCE {
            let iv = *self.ast_ref().instance(yv.as_data.inst);
            let it = *self.ast_ref().instance(yt.as_data.inst);
            let mut base = v;
            if k == TypeKind::TYPE_DYN {
                if yv.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 {
                    let a = ls_take(s, sv);
                    let b = ls_take(s, st);
                    ls_relate(s, a, b, v);
                }
                if iv.decl == NODE_NONE {
                    let fv = self.ast_ref().dyn_fn_sig(&yv);
                    let ft = self.ast_ref().dyn_fn_sig(&yt);
                    if fv != TYPE_NONE && ft != TYPE_NONE {
                        self.tc_lt_pair_fn(s, sv, st, fv, ft, v, depth);
                    }
                    return;
                }
                base = V_INVARIANT;
            }
            let d = DefId { module: iv.module, node: iv.decl };
            let nlt = self.pkg().decl_nlt(self.ast_ref(), iv.module, iv.decl);
            for i in 0..nlt {
                let a = ls_take(s, sv);
                let b = ls_take(s, st);
                let sl = self.variance_param(d, i as i32);
                ls_relate(s, a, b, lt_vary(base, sl));
            }
            for i in 0..iv.n.min(it.n) {
                let sl = self.variance_param(d, (nlt + i as u32) as i32);
                self.tc_lt_pair(s, sv, st, iv.args[i as usize], it.args[i as usize], lt_vary(base, sl), depth + 1);
            }
        }
    }

    fn tc_lt_pair_fn(
        self: &mut Self,
        s: &mut LtSys,
        sv: &mut LtSide,
        st: &mut LtSide,
        nv: TypeId,
        nt: TypeId,
        v: u32,
        depth: u32,
    ) {
        let yv = *self.type_at(nv);
        let yt = *self.type_at(nt);
        if self.tc_lts_wide(&yv) || self.tc_lts_wide(&yt) {
            s.ok = false;
            return;
        }
        let mut cv = Vector::<u8>::new();
        let mut ct = Vector::<u8>::new();
        let mut fl = Vector::<u8>::new();
        let mut nres: u32 = 0;
        self.tc_sig_classes(&yv, &mut cv, &mut fl, &mut nres);
        self.tc_sig_classes(&yt, &mut ct, &mut fl, &mut nres);
        let mut ov = Vector::<u32>::new();
        for _ in 0..ls_nouter(&cv) {
            ov.push(ls_take(s, sv));
        }
        let mut ot = Vector::<u32>::new();
        for _ in 0..ls_nouter(&ct) {
            ot.push(ls_take(s, st));
        }
        if v == V_INVARIANT {
            if nv != nt {
                s.ok = false;
                return;
            }
            for g in 0..ov.len() {
                ls_relate(s, ov[g], ot[g], V_INVARIANT);
            }
            return;
        }
        let (own_v, own_t) = if v == V_COVARIANT {
            (LS_VAR, LS_ATOM)
        } else {
            (LS_ATOM, LS_VAR)
        };
        let mut nsv = ls_side(cv, ov, own_v);
        let mut nst = ls_side(ct, ot, own_t);
        for i in 0..self.ast_ref().sig_len(&yt, true) {
            self.tc_lt_pair(
                s,
                &mut nsv,
                &mut nst,
                self.ast_ref().sig_at(&yv, true, i),
                self.ast_ref().sig_at(&yt, true, i),
                v,
                depth + 1,
            );
        }
        for i in 0..self.ast_ref().sig_len(&yt, false) {
            self.tc_lt_pair(
                s,
                &mut nsv,
                &mut nst,
                self.ast_ref().sig_at(&yv, false, i),
                self.ast_ref().sig_at(&yt, false, i),
                lt_flip(v),
                depth + 1,
            );
        }
    }

    fn tc_own_sig(self: &mut Self, fid: TypeId) TypeId {
        let es = self.fn_sig(fid);
        let nr = self.fn_nret(fid);
        let mut slots = Vector::<TypeId>::new();
        for i in 0..nr {
            slots.push(
                if nr == 1 {
                    es.ret
                } else {
                    self.fn_ret_i(fid, i)
                },
            );
        }
        for i in 0..es.np {
            slots.push(self.fn_param(&es, i));
        }
        return self.ast_mut().intern_fn_sig(&slots, nr, es.np, false, 0);
    }

    fn tc_lt_call_toks(self: &mut Self, exid: TypeId, c2: &Vector<u8>) Vector<u64> {
        let mut toks = Vector::<u64>::new();
        let c = self.lt_call;
        let n = ls_nouter(c2);
        if c.span.end <= c.span.start || n == 0 {
            return toks;
        }
        let ey = *self.type_at(exid);
        if c.sig == TYPE_NONE {
            let fnode = self.tc_fn_node_in(c.m, c.ptn);
            if fnode == NODE_NONE {
                return toks;
            }
            let mut w = lt_walk_new(c.m, c.item, NODE_NONE);
            self.tc_lt_walk_sig(c.m, fnode, &ey, &mut w);
            for g in 0..n {
                let mut tk: u64 = 0;
                for j in 0..c2.len().min(w.recs.len()) {
                    if c2[j] != LC_OUTER + g as u8 {
                        continue;
                    }
                    let r = *w.recs.at(j);
                    if r.key != 0 && !r.st {
                        tk = c.m as u64 << 32 | r.key >> 8 & 0xFFFFFFFF;
                    } else if r.key == 0 && r.m == c.m && self.tc_lt_of_fn(c.m, c.item, r.sp) {
                        tk = lt_tok_of(self.mod_src(c.m).slice(r.sp.start as usize, r.sp.end as usize));
                    }
                    break;
                }
                toks.push(tk);
            }
            return toks;
        }
        let sy = *self.type_at(c.slot);
        let inner = if c.slot == exid {
            0u32
        } else if sy.kind == TypeKind::TYPE_DYN && self.tc_dyn_fn_sig(&sy) == exid {
            pick(sy.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8, 1u32, 0u32)
        } else {
            return toks;
        };
        let cy = *self.type_at(c.sig);
        let mut cc = Vector::<u8>::new();
        let mut fl = Vector::<u8>::new();
        let mut nres: u32 = 0;
        self.tc_sig_classes(&cy, &mut cc, &mut fl, &mut nres);
        for g in 0..n {
            let p = c.off + inner + g;
            let k = if p as usize < cc.len() {
                cc[p as usize]
            } else {
                LC_STATIC
            };
            toks.push(
                if k == LC_FREE {
                    lt_class_tok(LC_OUTER, p)
                } else if k >= LC_GROUP && k < LC_OUTER {
                    lt_class_tok(k, 0)
                } else {
                    0u64
                },
            );
        }
        return toks;
    }

    fn tc_fn_node_in(self: &Self, m: ModuleId, tyn: NodeId) NodeId {
        let a = self.mod_ast_ref(m);
        let mut n = tyn;
        for _ in 0..4 {
            if n == NODE_NONE {
                return NODE_NONE;
            }
            let nd = *a.at_const(n);
            if nd.kind == NodeKind::NODE_FUNCTION_TYPE {
                return n;
            }
            if nd.kind == NodeKind::NODE_DYN_TYPE || nd.kind == NodeKind::NODE_REFERENCE_TYPE {
                n = nd.as_data.indirect_type.ty;
            } else if nd.kind == NodeKind::NODE_TYPE_PATH && a.at_const(n).as_data.type_path.args.len == 1 {
                n = a.list(a.at_const(n).as_data.type_path.args)[0];
            } else {
                return NODE_NONE;
            }
        }
        return NODE_NONE;
    }

    fn tc_lt_of_fn(self: &Self, m: ModuleId, f: NodeId, sp: tok::Span) bool {
        let a = self.mod_ast_ref(m);
        let c = a.container_of(f);
        for o in 0..2 {
            let owner = pick(o == 0, f, c);
            if owner == NODE_NONE {
                continue;
            }
            let lts = a.lifetimes_of(owner);
            for i in 0..lts.len {
                if spans_eq2(self.mod_src(m), self.tc_lt_name_in(m, a.list(lts)[i as usize]), self.mod_src(m), sp) {
                    return true;
                }
            }
        }
        return false;
    }

    fn tc_lt_call_export(self: &mut Self, out: &Vector<u64>) {
        let sp = self.lt_call.span;
        if sp.end <= sp.start {
            return;
        }
        let key = sp.start as u64 << 32 | sp.end as u64;
        for i in 0..out.len() / 2 {
            let head = switch self.ast_ref().call_lt_at.get(&key) {
                Some(v) => *v,
                None => 0u32,
            };
            self.ast_mut().call_lts.push(key);
            self.ast_mut().call_lts.push(out[2 * i]);
            self.ast_mut().call_lts.push(out[2 * i + 1]);
            self.ast_mut().call_lts.push(head);
            let cl_len = (self.ast_ref().call_lts.len() / 4) as u32;
            self.ast_mut().call_lt_at.insert(key, cl_len);
        }
    }

    fn tc_item_classes(self: &mut Self, d: DefId, ey: &Ty, out: &mut Vector<u8>) bool {
        let mut ps = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        let _ = self.mod_ast_ref(d.module).sig_lists(d.node, &mut ps, &mut rs);
        let mut w = lt_walk_new(d.module, d.node, NODE_NONE);
        self.tc_lt_bounds(&mut w);
        let nr = self.ast_ref().sig_len(ey, true);
        for i in 0..nr {
            let rtn = if i < rs.len {
                self.mod_ast_ref(d.module).slot_type_node(self.mod_ast_ref(d.module).list(rs)[i as usize])
            } else {
                NODE_NONE
            };
            self.tc_lt_walk(&mut w, rtn, self.ast_ref().sig_at(ey, true, i), 0);
        }
        let nres = w.cls.len() as u32;
        let mut src: i32 = -1;
        let mut inputs: u32 = 0;
        let mut recv = false;
        let np = self.ast_ref().sig_len(ey, false);
        for i in 0..np.min(ps.len) {
            let pid = self.mod_ast_ref(d.module).list(ps)[i as usize];
            let start = w.cls.len() as i32;
            self.tc_lt_walk(
                &mut w,
                self.mod_ast_ref(d.module).slot_type_node(pid),
                self.ast_ref().sig_at(ey, false, i),
                0,
            );
            let c = w.cls.len() as u32 - start as u32;
            if i == 0 && c != 0 && self.mod_ast_ref(d.module).at_const(pid).kind == NodeKind::NODE_PARAMETER && span_is(
                self.mod_src(d.module),
                self.mod_ast_ref(d.module).at_const(self.mod_ast_ref(d.module).at_const(pid).as_data.parameter.name).as_data.name.text,
                "self",
            ) {
                recv = true;
                src = start;
            }
            if !recv && c != 0 && inputs == 0 {
                src = start;
            }
            inputs = inputs + c;
        }
        for i in 0..w.hidden.len() {
            let h = w.hidden[i];
            if w.statics.contains(&h) || w.keys.contains(&h) {
                return false;
            }
            for j in 0..i {
                if w.hidden[j] == h {
                    return false;
                }
            }
        }
        if !recv && inputs != 1 {
            src = -1;
        }
        if self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_CLOSURE {
            src = -1;
            if nres != 0 {
                for k in 0..w.cls.len() {
                    if k as u32 < nres || w.cls[k] == LC_FREE {
                        let g = lt_group(&mut w, LT_KEY_GEN | 1u64 << 60, false);
                        w.cls.set(k, g);
                    }
                }
            }
        }
        lt_finish(&mut w, nres, src);
        if w.cls.contains(&LC_TOO_MANY) {
            return false;
        }
        out.truncate(0);
        for i in 0..w.cls.len() {
            out.push(w.cls[i]);
        }
        return true;
    }

    fn tc_lt_bounds(self: &mut Self, w: &mut LtWalk) {
        let mut owners = Vector::<NodeId>::new();
        owners.push(w.item);
        let c = self.mod_ast_ref(w.m).container_of(w.item);
        if c != NODE_NONE {
            owners.push(c);
        }
        for o in 0..owners.len() {
            let lts = self.mod_ast_ref(w.m).lifetimes_of(owners[o]);
            for i in 0..lts.len {
                let lp = self.mod_ast_ref(w.m).list(lts)[i as usize];
                let bs = self.mod_ast_ref(w.m).ext(lp).generic_param.bounds;
                for b in 0..bs.len {
                    self.tc_lt_relate(w, lp, self.mod_ast_ref(w.m).list(bs)[b as usize]);
                }
            }
        }
        if self.mod_ast_ref(w.m).at_const(w.item).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        let wc = self.mod_ast_ref(w.m).ext(w.item).function.where_clause;
        for i in 0..wc.len {
            let wp = self.mod_ast_ref(w.m).at_const(self.mod_ast_ref(w.m).list(wc)[i as usize]).as_data.where_predicate;
            if self.mod_ast_ref(w.m).at_const(wp.ty).kind != NodeKind::NODE_LIFETIME {
                continue;
            }
            for b in 0..wp.bounds.len {
                let bid = self.mod_ast_ref(w.m).list(wp.bounds)[b as usize];
                if self.mod_ast_ref(w.m).at_const(bid).kind == NodeKind::NODE_LIFETIME {
                    self.tc_lt_relate(w, wp.ty, bid);
                }
            }
        }
    }

    fn tc_lt_relate(self: &mut Self, w: &mut LtWalk, a: NodeId, b: NodeId) {
        let sa = self.tc_lt_name_in(w.m, a);
        let sb = self.tc_lt_name_in(w.m, b);
        if sa.end <= sa.start || sb.end <= sb.start {
            return;
        }
        let ka = self.tc_lt_key(w, sa);
        if span_is(self.mod_src(w.m), sb, "'static") {
            w.statics.push(ka);
            return;
        }
        let kb = self.tc_lt_key(w, sb);
        let ra = self.tc_lt_rep(w, ka);
        let rb = self.tc_lt_rep(w, kb);
        if ra != rb {
            w.alias.push(ra);
            w.alias.push(rb);
        }
    }

    fn tc_lt_key(self: &Self, w: &mut LtWalk, sp: tok::Span) u64 {
        let src = self.mod_src(w.m);
        for i in 0..w.names.len() {
            let k = w.names[i];
            if spans_eq2(src, tok::Span { start: (k >> 32) as u32, end: k as u32 }, src, sp) {
                return k;
            }
        }
        let k = sp.start as u64 << 32 | sp.end as u64;
        w.names.push(k);
        return k;
    }

    const fn tc_lt_rep(self: &Self, w: &LtWalk, k0: u64) u64 {
        let mut k = k0;
        for _ in 0..w.alias.len() {
            let mut moved = false;
            for i in 0..w.alias.len() / 2 {
                if w.alias[2 * i] == k {
                    k = w.alias[2 * i + 1];
                    moved = true;
                }
            }
            if !moved {
                break;
            }
        }
        return k;
    }

    fn tc_lt_push(self: &mut Self, w: &mut LtWalk, lt: NodeId) {
        let sp = self.tc_lt_name_in(w.m, lt);
        if sp.end > sp.start && w.frames.len() != 0 {
            let f = *w.frames.at(w.frames.len() - 1);
            let lts = self.mod_ast_ref(f.am).lifetimes_of(f.alias);
            for g in 0..lts.len {
                let pn = self.tc_lt_name_in(f.am, self.mod_ast_ref(f.am).list(lts)[g as usize]);
                if w.m != f.am || !spans_eq2(self.mod_src(f.am), pn, self.mod_src(f.am), sp) {
                    continue;
                }
                let arg = self.tc_path_arg(f.m, f.path, true, g);
                let fr = w.frames.pop().unwrap();
                let m0 = w.m;
                w.m = f.m;
                self.tc_lt_push(w, arg);
                w.m = m0;
                w.frames.push(fr);
                return;
            }
        }
        self.tc_lt_class(w, sp);
    }

    fn tc_lt_class(self: &mut Self, w: &mut LtWalk, sp: tok::Span) {
        w.recs.push(LtRec { m: w.m, sp: sp, key: 0, st: false });
        if sp.end <= sp.start {
            w.cls.push(LC_FREE);
            w.elided.push(true);
            return;
        }
        w.elided.push(false);
        if span_is(self.mod_src(w.m), sp, "'static") {
            w.cls.push(LC_STATIC);
            return;
        }
        let k = self.tc_lt_rep(w, self.tc_lt_key(w, sp));
        let outer = !self.tc_lt_bound_here(w, sp);
        w.cls.push(
            if w.statics.contains(&k) {
                LC_STATIC
            } else {
                lt_group(w, k, outer)
            },
        );
    }

    fn tc_lt_nested(self: &mut Self, w: &mut LtWalk, fnode: NodeId, t: TypeId, depth: u32) {
        let y = *self.type_at(t);
        let npos = self.ast_ref().sig_lt_len(&y);
        let mut nout: u32 = 0;
        for j in 0..npos {
            let c = self.ast_ref().sig_lt_class(&y, j);
            if c >= LC_OUTER {
                nout = nout.max((c - LC_OUTER) as u32 + 1);
            }
        }
        if nout == 0 {
            return;
        }
        let c0 = w.cls.len();
        let k0 = w.keys.len();
        let h0 = w.hidden.len();
        let s0 = w.statics.len();
        let r0 = w.recs.len();
        let bad0 = w.bad;
        let ft = self.mod_ast_ref(w.m).at_const(fnode).as_fn_type();
        let nr = self.ast_ref().sig_len(&y, true);
        let np = self.ast_ref().sig_len(&y, false);
        for i in 0..nr.min(ft.returns.len) {
            let sl = self.mod_ast_ref(w.m).list(ft.returns)[i as usize];
            self.tc_lt_walk(w, self.mod_ast_ref(w.m).slot_type_node(sl), self.ast_ref().sig_at(&y, true, i), depth + 1);
        }
        for i in 0..np.min(ft.params.len) {
            let sl = self.mod_ast_ref(w.m).list(ft.params)[i as usize];
            self.tc_lt_walk(w, self.mod_ast_ref(w.m).slot_type_node(sl), self.ast_ref().sig_at(&y, false, i), depth + 1);
        }
        let mut rs = Vector::<LtRec>::new();
        for i in r0..w.recs.len() {
            rs.push(*w.recs.at(i));
        }
        w.cls.truncate(c0);
        w.elided.truncate(c0);
        w.recs.truncate(r0);
        w.keys.truncate(k0);
        w.kouter.truncate(k0);
        w.hidden.truncate(h0);
        w.statics.truncate(s0);
        w.bad = bad0;
        for g in 0..nout {
            let mut j: u32 = 0;
            while j < npos && self.ast_ref().sig_lt_class(&y, j) != LC_OUTER + g as u8 {
                j += 1;
            }
            if j as usize >= rs.len() {
                w.recs.push(LtRec { m: w.m, sp: tok::Span { start: 0, end: 0 }, key: 0, st: false });
                w.cls.push(LC_FREE);
                w.elided.push(true);
                continue;
            }
            let r = *rs.at(j as usize);
            if r.key != 0 {
                self.tc_lt_keyed(w, r.key, r.st);
            } else {
                let m0 = w.m;
                w.m = r.m;
                self.tc_lt_class(w, r.sp);
                w.m = m0;
            }
        }
    }

    fn tc_lt_keyed(self: &mut Self, w: &mut LtWalk, key: u64, st: bool) {
        w.recs.push(LtRec { m: w.m, sp: tok::Span { start: 0, end: 0 }, key: key, st: st });
        w.elided.push(false);
        w.cls.push(
            if st {
                LC_STATIC
            } else {
                lt_group(w, key, true)
            },
        );
    }

    fn tc_lt_bound_here(self: &Self, w: &LtWalk, sp: tok::Span) bool {
        let owner = pick(w.item != NODE_NONE, w.item, w.binder);
        if owner == NODE_NONE || w.m != w.bm {
            return false;
        }
        let lts = self.mod_ast_ref(w.bm).lifetimes_of(owner);
        for i in 0..lts.len {
            let pn = self.tc_lt_name_in(w.bm, self.mod_ast_ref(w.bm).list(lts)[i as usize]);
            if spans_eq2(self.mod_src(w.bm), pn, self.mod_src(w.m), sp) {
                return true;
            }
        }
        return false;
    }

    fn tc_lt_walk(self: &mut Self, w: &mut LtWalk, tyn0: NodeId, t: TypeId, depth: u32) {
        if t == TYPE_NONE || depth > 16 {
            return;
        }
        let mut tyn = tyn0;
        if tyn != NODE_NONE && self.mod_ast_ref(w.m).at_const(tyn).kind == NodeKind::NODE_TYPE_PATH && self.tc_lt_alias(
            w,
            tyn,
            t,
            depth,
        ) {
            return;
        }
        if tyn != NODE_NONE && w.item != NODE_NONE && self.mod_ast_ref(w.m).at_const(tyn).kind == NodeKind::NODE_TYPE_PATH {
            if self.tc_path_is_self(w.m, tyn) {
                let c = self.mod_ast_ref(w.m).container_of(w.item);
                tyn = if c != NODE_NONE && self.mod_ast_ref(w.m).at_const(c).kind == NodeKind::NODE_EXTEND {
                    self.mod_ast_ref(w.m).ext(c).extend_def.target_type
                } else {
                    NODE_NONE
                };
            } else {
                let d = self.mod_ast_ref(w.m).path_def(tyn);
                if d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM {
                    self.tc_lt_generic(w, d, t);
                    return;
                }
            }
        }
        let y = *self.type_at(t);
        let k = y.kind;
        if tyn == NODE_NONE {
            self.tc_lt_unspelled(w, tyn, t);
            return;
        }
        let mut n = *self.mod_ast_ref(w.m).at_const(tyn);
        let qual_none = TypeQualifier::TYPE_QUAL_NONE as u8;
        if k == TypeKind::TYPE_DYN && y.qualifier == qual_none && n.kind == NodeKind::NODE_TYPE_PATH && self.mod_ast_ref(
            w.m,
        ).at_const(tyn).as_data.type_path.args.len != 0 {
            let an = self.mod_ast_ref(w.m).list(self.mod_ast_ref(w.m).at_const(tyn).as_data.type_path.args)[0];
            if self.mod_ast_ref(w.m).at_const(an).kind == NodeKind::NODE_DYN_TYPE {
                n = *self.mod_ast_ref(w.m).at_const(an);
            }
        }
        if k == TypeKind::TYPE_REFERENCE && n.kind == NodeKind::NODE_REFERENCE_TYPE || k == TypeKind::TYPE_SLICE && n.kind == NodeKind::NODE_SLICE_TYPE {
            self.tc_lt_push(w, n.as_data.indirect_type.lifetime);
            self.tc_lt_walk(w, n.as_data.indirect_type.ty, y.as_data.elem, depth + 1);
        } else if k == TypeKind::TYPE_POINTER && n.kind == NodeKind::NODE_POINTER_TYPE {
            self.tc_lt_walk(w, n.as_data.indirect_type.ty, y.as_data.elem, depth + 1);
        } else if y.arr_like() && n.kind == NodeKind::NODE_ARRAY_TYPE {
            self.tc_lt_walk(w, n.as_data.array_type.element, y.as_data.arr.elem, depth + 1);
        } else if k == TypeKind::TYPE_DYN && n.kind == NodeKind::NODE_DYN_TYPE && y.qualifier == qual_none == (n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_NONE) {
            if y.qualifier != qual_none {
                self.tc_lt_push(w, n.as_data.indirect_type.lifetime);
            }
            let it = *self.ast_ref().instance(y.as_data.inst);
            let fnode = n.as_data.indirect_type.ty;
            if it.decl != NODE_NONE {
                self.tc_lt_args(w, fnode, &it, depth);
            } else if fnode != NODE_NONE && self.mod_ast_ref(w.m).at_const(fnode).kind == NodeKind::NODE_FUNCTION_TYPE {
                self.tc_lt_nested(w, fnode, self.ast_ref().dyn_fn_sig(&y), depth);
            } else {
                self.tc_lt_unspelled(w, fnode, self.ast_ref().dyn_fn_sig(&y));
            }
        } else if y.fn_sig() && n.kind == NodeKind::NODE_FUNCTION_TYPE {
            self.tc_lt_nested(w, tyn, t, depth);
        } else if (k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM) && n.kind == NodeKind::NODE_TYPE_PATH && self.mod_ast_ref(
            w.m,
        ).path_def(tyn).node == y.as_data.decl {
            self.tc_lt_decl(w, tyn, y.module, y.as_data.decl);
        } else if k == TypeKind::TYPE_INSTANCE && (n.kind == NodeKind::NODE_TUPLE_TYPE || n.kind == NodeKind::NODE_TYPE_PATH && self.mod_ast_ref(
            w.m,
        ).path_def(tyn).node == self.ast_ref().instance(y.as_data.inst).decl) {
            let it = *self.ast_ref().instance(y.as_data.inst);
            self.tc_lt_args(w, tyn, &it, depth);
        } else if self.tc_lt_count(t) != 0 {
            self.tc_lt_unspelled(w, tyn, t);
        } else if n.kind != NodeKind::NODE_FUNCTION_TYPE {
            self.tc_lt_names(w, tyn);
        }
    }

    fn tc_lt_decl(self: &mut Self, w: &mut LtWalk, tyn: NodeId, dm: ModuleId, d: NodeId) {
        let nlt = self.pkg().decl_nlt(self.ast_ref(), dm, d);
        let mut k: u32 = 0;
        if self.mod_ast_ref(w.m).at_const(tyn).kind == NodeKind::NODE_TYPE_PATH {
            let args = self.mod_ast_ref(w.m).at_const(tyn).as_data.type_path.args;
            for i in 0..args.len {
                let aid = self.mod_ast_ref(w.m).list(args)[i as usize];
                if k < nlt && self.mod_ast_ref(w.m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    self.tc_lt_push(w, aid);
                    k += 1;
                }
            }
        }
        while k < nlt {
            self.tc_lt_push(w, NODE_NONE);
            k += 1;
        }
    }

    fn tc_lt_alias(self: &mut Self, w: &mut LtWalk, tyn: NodeId, t: TypeId, depth: u32) bool {
        let d = self.mod_ast_ref(w.m).path_def(tyn);
        if d.node == NODE_NONE {
            return false;
        }
        let dn = *self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind == NodeKind::NODE_TYPE_ALIAS && dn.as_data.type_alias.ty != NODE_NONE && w.frames.len() < 8 {
            w.frames.push(LtAlias { m: w.m, path: tyn, am: d.module, alias: d.node });
            let m0 = w.m;
            w.m = d.module;
            self.tc_lt_walk(w, dn.as_data.type_alias.ty, t, depth + 1);
            w.m = m0;
            let _ = w.frames.pop();
            return true;
        }
        if dn.kind != NodeKind::NODE_GENERIC_PARAM || w.frames.len() == 0 {
            return false;
        }
        let f = *w.frames.at(w.frames.len() - 1);
        let gens = self.mod_ast_ref(f.am).at_const(f.alias).as_data.type_alias.generics;
        for g in 0..gens.len {
            if d.module != f.am || self.mod_ast_ref(f.am).list(gens)[g as usize] != d.node {
                continue;
            }
            let arg = self.tc_path_arg(f.m, f.path, false, g);
            let fr = w.frames.pop().unwrap();
            let m0 = w.m;
            w.m = f.m;
            self.tc_lt_walk(w, arg, t, depth + 1);
            w.m = m0;
            w.frames.push(fr);
            return true;
        }
        return false;
    }

    fn tc_lt_args(self: &mut Self, w: &mut LtWalk, tyn: NodeId, it: &TyInstance, depth: u32) {
        self.tc_lt_decl(w, tyn, it.module, it.decl);
        let n = *self.mod_ast_ref(w.m).at_const(tyn);
        let args = if n.kind == NodeKind::NODE_TUPLE_TYPE {
            n.as_data.array_literal.elements
        } else if n.kind == NodeKind::NODE_TYPE_PATH {
            self.mod_ast_ref(w.m).at_const(tyn).as_data.type_path.args
        } else {
            NodeList { start: 0, len: 0 }
        };
        let mut j: u32 = 0;
        for i in 0..args.len {
            let aid = self.mod_ast_ref(w.m).list(args)[i as usize];
            if self.mod_ast_ref(w.m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            if j < it.n as u32 {
                self.tc_lt_walk(w, aid, it.args[j as usize], depth + 1);
            }
            j += 1;
        }
        while j < it.n as u32 {
            self.tc_lt_unspelled(w, NODE_NONE, it.args[j as usize]);
            j += 1;
        }
    }

    fn tc_lt_generic(self: &mut Self, w: &mut LtWalk, d: DefId, t: TypeId) {
        let n = self.tc_lt_count(t);
        let bs = self.mod_ast_ref(d.module).ext(d.node).generic_param.bounds;
        let mut st = false;
        for b in 0..bs.len {
            let bid = self.mod_ast_ref(d.module).list(bs)[b as usize];
            st = st || self.mod_ast_ref(d.module).at_const(bid).kind == NodeKind::NODE_LIFETIME && span_is(
                self.mod_src(d.module),
                self.tc_lt_name_in(d.module, bid),
                "'static",
            );
        }
        for j in 0..n {
            self.tc_lt_keyed(w, LT_KEY_GEN | d.node as u64 << 8 | j as u64, st);
        }
    }

    fn tc_lt_unspelled(self: &mut Self, w: &mut LtWalk, tyn: NodeId, t: TypeId) {
        for _ in 0..self.tc_lt_count(t) {
            w.recs.push(LtRec { m: w.m, sp: tok::Span { start: 0, end: 0 }, key: 0, st: false });
            w.cls.push(LC_FREE);
            w.elided.push(true);
        }
        if tyn != NODE_NONE {
            self.tc_lt_names(w, tyn);
        }
    }

    fn tc_lt_names(self: &mut Self, w: &mut LtWalk, tyn: NodeId) {
        let mut out = Vector::<tok::Span>::new();
        if self.mod_ast_ref(w.m).at_const(tyn).kind == NodeKind::NODE_LIFETIME {
            let l = self.tc_lt_name_in(w.m, tyn);
            if l.end > l.start {
                out.push(l);
            }
        } else {
            self.tc_typenode_lifetimes(w.m, tyn, &mut out, 0);
        }
        for i in 0..out.len() {
            let sp = out[i];
            if span_is(self.mod_src(w.m), sp, "'_") {
                continue;
            }
            if w.item == NODE_NONE {
                if w.bad == NODE_NONE {
                    w.bad = tyn;
                }
            } else if span_is(self.mod_src(w.m), sp, "'static") {
                w.hidden.push(LT_KEY_GEN - 1);
                w.statics.push(LT_KEY_GEN - 1);
            } else {
                w.hidden.push(self.tc_lt_rep(w, self.tc_lt_key(w, sp)));
            }
        }
    }

    pub(module) fn tc_fn_type_lts(self: &mut Self, m: ModuleId, id: NodeId, slots: &mut Vector<TypeId>, nret: u32) u64 {
        let ft = self.mod_ast_ref(m).at_const(id).as_fn_type();
        let mut w = lt_walk_new(m, NODE_NONE, id);
        for i in 0..slots.len() {
            let sl = if i as u32 < nret {
                self.mod_ast_ref(m).list(ft.returns)[i]
            } else {
                self.mod_ast_ref(m).list(ft.params)[i - nret as usize]
            };
            self.tc_lt_walk(&mut w, self.mod_ast_ref(m).slot_type_node(sl), slots[i], 0);
        }
        let mut nres: u32 = 0;
        {
            for i in 0..nret {
                nres = nres + self.tc_lt_count(slots[i as usize]);
            }
        }
        if w.bad != NODE_NONE {
            self.errors.emit_span(
                dc::FUNCTION_TYPE_CANNOT_NAME_LIFETIME_HERE,
                self.mod_ast_ref(m).at_const(w.bad).span,
                format(
                    "a function type cannot name a lifetime here: only a reference, a slice or a borrowed 'dyn' has a lifetime it tracks",
                ),
            );
        }
        let total = w.cls.len() as u32;
        let mut elided_res = false;
        for k in 0..nres {
            elided_res = elided_res || w.elided[k as usize];
        }
        if elided_res && total != nres + 1 {
            self.errors.emit_span(
                dc::MISSING_LIFETIME_SPECIFIER_FUNCTION_TYPE_S,
                self.mod_ast_ref(m).at_const(id).span,
                format(
                    "missing lifetime specifier: this function type's result borrows, but which input it borrows from cannot be inferred",
                ),
            );
            self.errors.note(
                format("name it, e.g. `fn(&'a T, &U) &'a T`; elision only applies with exactly one input lifetime"),
            );
            return 0;
        }
        lt_finish(
            &mut w,
            nres,
            if elided_res {
                nres as i32
            } else {
                -1
            },
        );
        if w.cls.contains(&LC_TOO_MANY) {
            self.errors.emit_span(
                dc::FUNCTION_TYPE_HAS_MOST_LIFETIMES_CHOOSES,
                self.mod_ast_ref(m).at_const(id).span,
                format(
                    "a function type has at most {} lifetimes it chooses at each call and {} it takes from outside",
                    LC_OUTER - LC_GROUP,
                    LC_TOO_MANY - LC_OUTER,
                ),
            );
            return 0;
        }
        return self.ast_mut().lts_encode(&w.cls, nres, slots);
    }

    pub(module) fn tc_lts_subst(self: &mut Self, old: &Ty, it: &TyInstance, slots: &mut Vector<TypeId>) u64 {
        let oi0 = *self.ast_ref().instance(old.as_data.fnp.sig);
        if oi0.lts == LTS_WIDE {
            return LTS_WIDE;
        }
        if oi0.lts == 0 {
            let mut any = false;
            for s in 0..it.module as u32 + it.decl {
                any = any || self.tc_lt_count(self.ast_ref().rec_slot(it, s)) != 0;
            }
            if !any {
                return 0;
            }
        }
        let mut c_old = Vector::<u8>::new();
        let mut inv = Vector::<u8>::new();
        let mut nres_old: u32 = 0;
        self.tc_sig_classes(old, &mut c_old, &mut inv, &mut nres_old);
        let oi = *self.ast_ref().instance(old.as_data.fnp.sig);
        let mut w = lt_walk_new(0, NODE_NONE, NODE_NONE);
        let mut cur: u32 = 0;
        let mut nres: u32 = 0;
        for s in 0..it.module as u32 + it.decl {
            let ot = self.ast_ref().rec_slot(&oi, s);
            let nt = self.ast_ref().rec_slot(it, s);
            self.tc_lt_subst_walk(&mut w, &c_old, &mut cur, ot, nt, 0);
            if s + 1 == it.module as u32 {
                nres = w.cls.len() as u32;
            }
        }
        for _ in 0..w.cls.len() {
            w.elided.push(false);
        }
        lt_finish(&mut w, nres, -1);
        return self.ast_mut().lts_encode(&w.cls, nres, slots);
    }

    fn tc_lt_subst_walk(
        self: &mut Self,
        w: &mut LtWalk,
        c_old: &Vector<u8>,
        cur: &mut u32,
        ot: TypeId,
        nt: TypeId,
        depth: u32,
    ) {
        if nt == TYPE_NONE || depth > 16 {
            return;
        }
        let on = self.tc_lt_count(ot);
        if ot == nt {
            for _ in 0..on {
                lt_keep(w, c_old, cur);
            }
            return;
        }
        let oy = *self.type_at(ot);
        let ny = *self.type_at(nt);
        if oy.fn_sig() && ny.fn_sig() {
            self.tc_lt_subst_nested(w, c_old, cur, ot, nt, depth);
            return;
        }
        let os = self.tc_dyn_fn_sig(&oy);
        let ns = self.tc_dyn_fn_sig(&ny);
        if os != TYPE_NONE && ns != TYPE_NONE && oy.qualifier == ny.qualifier {
            if oy.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 {
                lt_keep(w, c_old, cur);
            }
            self.tc_lt_subst_nested(w, c_old, cur, os, ns, depth);
            return;
        }
        if on == 0 {
            for j in 0..self.tc_lt_count(nt) {
                w.cls.push(lt_group(w, LT_KEY_GEN | ot as u64 << 8 | j as u64, true));
            }
            return;
        }
        if oy.kind != ny.kind {
            *cur = *cur + on;
            for _ in 0..self.tc_lt_count(nt) {
                w.cls.push(LC_FREE);
            }
            return;
        }
        let k = oy.kind;
        if k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            lt_keep(w, c_old, cur);
            self.tc_lt_subst_walk(w, c_old, cur, oy.as_data.elem, ny.as_data.elem, depth + 1);
        } else if k == TypeKind::TYPE_POINTER {
            self.tc_lt_subst_walk(w, c_old, cur, oy.as_data.elem, ny.as_data.elem, depth + 1);
        } else if oy.arr_like() {
            self.tc_lt_subst_walk(w, c_old, cur, oy.as_data.arr.elem, ny.as_data.arr.elem, depth + 1);
        } else if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM {
            for _ in 0..on {
                lt_keep(w, c_old, cur);
            }
        } else if k == TypeKind::TYPE_DYN || k == TypeKind::TYPE_INSTANCE {
            if k == TypeKind::TYPE_DYN && oy.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 {
                lt_keep(w, c_old, cur);
            }
            let oit = *self.ast_ref().instance(oy.as_data.inst);
            let nit = *self.ast_ref().instance(ny.as_data.inst);
            if k == TypeKind::TYPE_DYN && oit.decl == NODE_NONE {
                return;
            }
            for _ in 0..self.pkg().decl_nlt(self.ast_ref(), oit.module, oit.decl) {
                lt_keep(w, c_old, cur);
            }
            for i in 0..oit.n.min(nit.n) {
                self.tc_lt_subst_walk(w, c_old, cur, oit.args[i as usize], nit.args[i as usize], depth + 1);
            }
        }
    }

    fn tc_lt_subst_nested(
        self: &mut Self,
        w: &mut LtWalk,
        c_old: &Vector<u8>,
        cur: &mut u32,
        ot: TypeId,
        nt: TypeId,
        depth: u32,
    ) {
        let base = *cur;
        *cur = *cur + self.tc_lt_count(ot);
        let oy = *self.type_at(ot);
        let ny = *self.type_at(nt);
        if self.tc_lt_count(nt) == 0 {
            return;
        }
        let mut c2 = Vector::<u8>::new();
        let mut fl2 = Vector::<u8>::new();
        let mut nr2: u32 = 0;
        self.tc_sig_classes(&oy, &mut c2, &mut fl2, &mut nr2);
        let oi = *self.ast_ref().instance(oy.as_data.fnp.sig);
        let ni = *self.ast_ref().instance(ny.as_data.fnp.sig);
        let mut w2 = lt_walk_new(0, NODE_NONE, NODE_NONE);
        let mut cur2: u32 = 0;
        for s in 0..ni.module as u32 + ni.decl {
            let os = self.ast_ref().rec_slot(&oi, s);
            let ns = self.ast_ref().rec_slot(&ni, s);
            self.tc_lt_subst_walk(&mut w2, &c2, &mut cur2, os, ns, depth + 1);
        }
        let npos = self.ast_ref().sig_lt_len(&ny);
        for g in 0..npos {
            let mut j: u32 = 0;
            while j < npos && self.ast_ref().sig_lt_class(&ny, j) != LC_OUTER + g as u8 {
                j += 1;
            }
            if j >= npos || j as usize >= w2.cls.len() {
                break;
            }
            let pre = w2.cls[j as usize];
            let key = if pre >= LC_GROUP {
                w2.keys[(pre - LC_GROUP) as usize]
            } else {
                0u64
            };
            let kept = (key & (LT_KEY_GEN | 1u64 << 61)) == (LT_KEY_GEN | 1u64 << 61) && (key & 255u64) as u8 >= LC_OUTER;
            if kept {
                lt_keep_at(w, c_old, base + (key & 255u64) as u32 - LC_OUTER as u32);
            } else if key != 0 {
                w.cls.push(lt_group(w, key, true));
            } else {
                w.cls.push(LC_FREE);
            }
        }
    }

    const fn fn_nret(self: &Self, fid: TypeId) u32 {
        let fty = *self.type_at(fid);
        if fty.fn_sig() {
            return self.ast_ref().sig_len(&fty, true);
        }
        let fa = self.mod_ast_ref(fty.module);
        let fn0 = fa.at_const(fty.as_data.decl);
        if fn0.kind == NodeKind::NODE_CLOSURE && closure_body_ret(fa, fty.as_data.decl) {
            return 1;
        }
        let mut ps = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        let _ = fa.sig_lists(fty.as_data.decl, &mut ps, &mut rs);
        return rs.len;
    }

    fn fn_ret_i(self: &mut Self, fid: TypeId, i: u32) TypeId {
        let fty = *self.type_at(fid);
        if fty.fn_sig() {
            return self.ast_ref().sig_at(&fty, true, i);
        }
        let m = fty.module;
        let mut ps = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        let _ = self.mod_ast_ref(m).sig_lists(fty.as_data.decl, &mut ps, &mut rs);
        return self.node_type_in(m, self.mod_ast_ref(m).list(rs)[i as usize]);
    }

    pub(module) const fn tc_ref_callable(self: &mut Self, t: TypeId) bool {
        let mut y = *self.type_at(t);
        for _ in 0..8 {
            if y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            y = *self.type_at(y.as_data.elem);
        }
        return y.fn_sig() || self.tc_dyn_fn_sig(&y) != TYPE_NONE;
    }

    pub(module) const fn tc_dyn_fn_sig(self: &mut Self, ty: &Ty) TypeId {
        if ty.kind != TypeKind::TYPE_DYN {
            return TYPE_NONE;
        }
        return self.ast_ref().dyn_fn_sig(ty);
    }

    pub(module) fn tc_dyn_same(self: &mut Self, a: &Ty, b: &Ty) bool {
        let as2 = self.tc_dyn_fn_sig(a);
        let bs = self.tc_dyn_fn_sig(b);
        if as2 != TYPE_NONE != (bs != TYPE_NONE) {
            return false;
        }
        if as2 != TYPE_NONE {
            return as2 == bs || self.fn_compatible(as2, bs);
        }
        return a.module == b.module && a.as_data.inst == b.as_data.inst;
    }
}

extend TypeChecker as loader::SlotVariance {
    fn slot_variance(self: &mut Self, m: ModuleId, d: NodeId, i: u32) u32 {
        return self.variance_param(DefId { module: m, node: d }, i as i32);
    }
}
