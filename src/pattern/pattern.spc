// Shared pattern compiler for usefulness, exhaustiveness, unreachable-arm detection, and match lowering.
// Normalizes typed source patterns via `TypedFacts` into flat constructor pools (bounded or-expansion),
// splits integer/range columns into disjoint domain intervals, and builds decision trees for Core IR.
// A work budget caps adversarial expansion; on overflow, queries answer conservatively (exhaustive/reachable)
// and `DecisionTree.ok` is false so lowering falls back to sequential checks.

import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import ir::layout as lay;

/// Normalized pattern constructor tags. `PC_RANGE` encodes empty (`arity=0`), valued (`arity=1`),
/// or opaque (`arity=2`); `PC_SLICE` stores `val=prefix_len` and `hi=suffix_len` (`-1` if exact).
pub(package) const PC_WILD: u8 = 0;
pub(package) const PC_VARIANT: u8 = 1;
pub(package) const PC_BOOL: u8 = 2;
pub(package) const PC_INT: u8 = 3;
pub(package) const PC_RANGE: u8 = 4;
pub(package) const PC_TUPLE: u8 = 5;
pub(package) const PC_STRUCT: u8 = 6;
pub(package) const PC_OPAQUE: u8 = 7;
pub(package) const PC_SLICE: u8 = 8;

/// Sentinel absent index for normalized patterns, decision-tree paths, and nodes.
pub(package) const P_NONE: u32 = 0xFFFFFFFF;

/// Normalized pattern constructor stored in `PatCx.pats`.
/// Interpretation of `val`/`hi`/`arity` depends on `kind` (see `PC_*` tag documentation);
/// `sub_start..sub_start+sub_len` slices child `NPat` indices in `PatCx.subs`.
pub(package) struct NPat {
    pub(package) kind: u8, // `PC_*` constructor tag
    pub(package) uns: bool, // Unsigned integer domain for `PC_INT`/`PC_RANGE`
    pub(package) bits: u8, // Integer bit width (8..64)
    pub(package) val: i64, // Integer/variant tag, range lower bound, or slice prefix length
    pub(package) hi: i64, // Range upper bound, or slice suffix length (`-1` if exact)
    pub(package) decl: DefId, // Variant or struct declaration for `PC_VARIANT`/`PC_STRUCT`
    pub(package) node: NodeId, // Source AST pattern node for diagnostics and binding lowering
    pub(package) sub_start: u32,
    pub(package) sub_len: u32,
    pub(package) arity: u32,
}

// Matrix row slice over `PatCx.cols` (or `trows`/`tpats`) referencing source match `arm`.
struct Row {
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) arm: u32,
}

/// Per-match pattern compiler context with watermark-disciplined flat arenas (`mcells`/`mrows`
/// and `trows`/`tpats`/`toccs`) that truncate on recursion exit without per-level allocation.
pub(package) struct PatCx<'a> {
    pub(package) pkg: &'a loader::Package,
    pub(package) f: facts::TypedFacts,
    pub(package) src: str<'a>,
    pub(package) pats: Vector<NPat>,
    pub(package) subs: Vector<u32>,
    cols: Vector<u32>,
    rows: Vector<Row>,
    mcells: Vector<u32>,
    mrows: Vector<u64>,
    seen: Vector<u32>,
    cuts: Vector<i64>,
    ptr32: bool,
    trows: Vector<Row>,
    tpats: Vector<u32>,
    toccs: Vector<u32>,
    pub(package) budget: u32,
    pub(package) overflow: bool,
    tree_refused: bool,
}

/// Decision-tree node tags: `DT_LEAF` (arm), `DT_TEST` (place + edges + default), `DT_FAIL` (no match).
pub(package) const DT_LEAF: u8 = 0;
pub(package) const DT_TEST: u8 = 1;
pub(package) const DT_FAIL: u8 = 2;

/// Access path from the match scrutinee to a tested sub-place (`parent == P_NONE` at root).
/// Encodes optional enum variant downcast (`downcast >= 0`, `vdecl`) and tuple/struct field step.
pub(package) struct DtPath {
    pub(package) parent: u32, // Parent `DtPath` index, or `P_NONE` for scrutinee root
    pub(package) downcast: i64, // Enum variant discriminant when downcasting, else `-1`
    pub(package) vdecl: DefId,
    pub(package) field: u32, // Positional field index
    pub(package) fdecl: NodeId, // Named struct field node, or `NODE_NONE`
    pub(package) pat: NodeId, // Source AST pattern node associated with this place
}

/// Outgoing branch from a `DT_TEST` node matching normalized constructor `pat` into `child`.
pub(package) struct DtEdge {
    pub(package) pat: u32, // Index into `PatCx.pats`
    pub(package) child: u32, // Target `DtNode` index
}

/// Flat decision-tree node indexed by `DecisionTree.nodes`.
/// `DT_LEAF` executes `arm`; `DT_TEST` switches on `place` across `edge_start..edge_start+edge_len`
/// with fallback `default_child` (`P_NONE` if exhaustive); `DT_FAIL` marks an unreachable fallthrough.
pub(package) struct DtNode {
    pub(package) kind: u8, // `DT_LEAF`, `DT_TEST`, or `DT_FAIL`
    pub(package) arm: u32,
    pub(package) place: u32, // Index into `DecisionTree.paths`
    pub(package) edge_start: u32,
    pub(package) edge_len: u32,
    pub(package) default_child: u32,
}

/// Flat decision-tree result for match lowering; `ok == false` signals budget overflow or
/// indistinguishable opaque literals, requiring sequential lowering.
pub(package) struct DecisionTree {
    pub(package) nodes: Vector<DtNode>,
    pub(package) edges: Vector<DtEdge>,
    pub(package) paths: Vector<DtPath>,
    pub(package) root: u32,
    pub(package) ok: bool,
}

pub(package) const fn dom_min(uns: bool, bits: u8) i64 {
    if uns {
        return 0;
    }
    return (1u64 << (bits - 1) as u64).wrapping_neg() as i64;
}

pub(package) const fn dom_max(uns: bool, bits: u8) i64 {
    if uns && bits == 64 {
        return 0xFFFFFFFFFFFFFFFFu64 as i64;
    }
    if uns {
        return ((1u64 << bits as u64) - 1) as i64;
    }
    return ((1u64 << (bits - 1) as u64) - 1) as i64;
}

const fn ile(uns: bool, a: i64, b: i64) bool {
    if uns {
        return a as u64 <= b as u64;
    }
    return a <= b;
}

const fn ilt(uns: bool, a: i64, b: i64) bool {
    return !ile(uns, b, a);
}

const fn inext(a: i64) i64 {
    return (a as u64).wrapping_add(1) as i64;
}

const fn iprev(a: i64) i64 {
    return (a as u64).wrapping_sub(1) as i64;
}

const fn sort_vals(v: &mut Vector<i64>, from: usize, uns: bool) {
    let n = v.len() - from;
    let mut k = n / 2;
    while k > 0 {
        k -= 1;
        sift_down(v, from, k, n, uns);
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        v.swap(from, from + end);
        sift_down(v, from, 0, end, uns);
    }
}

const fn sift_down(v: &mut Vector<i64>, from: usize, k: usize, n: usize, uns: bool) {
    let mut r = k;
    while 2 * r + 1 < n {
        let mut c = 2 * r + 1;
        if c + 1 < n && ilt(uns, v[from + c], v[from + c + 1]) {
            c += 1;
        }
        if !ilt(uns, v[from + r], v[from + c]) {
            return;
        }
        v.swap(from + r, from + c);
        r = c;
    }
}

const fn is_ival(p: &NPat) bool {
    return p.kind == PC_INT || p.kind == PC_RANGE && p.arity <= 1;
}

const fn ival_of(p: &NPat, lo: &mut i64, hi: &mut i64) bool {
    *lo = p.val;
    *hi = pick(p.kind == PC_INT, p.val, p.hi);
    return p.kind == PC_INT || p.arity == 1;
}

// Per-field alternative cursor used during Cartesian or-pattern expansion of sub-patterns.
struct ChildAlts {
    pub(package) slot: i64,
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) cursor: u32,
}

extend<'a> PatCx<'a> {
    pub(package) fn new(pkg: &'a loader::Package, ast: &Ast, src: str<'a>) Self {
        return PatCx {
            pkg: pkg,
            f: facts::TypedFacts::of(ast),
            src: src,
            pats: Vector::<NPat>::new(),
            subs: Vector::<u32>::new(),
            cols: Vector::<u32>::new(),
            rows: Vector::<Row>::new(),
            mcells: Vector::<u32>::new(),
            mrows: Vector::<u64>::new(),
            seen: Vector::<u32>::new(),
            cuts: Vector::<i64>::new(),
            ptr32: lay::target_for(pkg.arch).ptr == 4,
            trows: Vector::<Row>::new(),
            tpats: Vector::<u32>::new(),
            toccs: Vector::<u32>::new(),
            budget: 65536,
            overflow: false,
            tree_refused: false,
        };
    }

    const fn spend(self: &mut Self, n: u32) bool {
        if self.budget < n {
            self.budget = 0;
            self.overflow = true;
            return false;
        }
        self.budget -= n;
        return true;
    }

    fn wild(self: &mut Self, node: NodeId) u32 {
        return self.leaf(PC_WILD, 0, node);
    }

    fn leaf(self: &mut Self, kind: u8, val: i64, node: NodeId) u32 {
        self.pats.push(
            NPat {
                kind: kind,
                uns: false,
                bits: 0,
                val: val,
                hi: 0,
                decl: DefId { module: 0, node: NODE_NONE },
                node: node,
                sub_start: 0,
                sub_len: 0,
                arity: 0,
            },
        );
        return self.pats.len() as u32 - 1;
    }

    pub(package) fn variant_ordinal(self: &Self, vd: DefId, count: &mut u32) i64 {
        let mut ord: i64 = 0;
        let en = self.pkg.variant_enum(vd, &mut ord);
        *count = 0;
        if en != NODE_NONE {
            let a = self.pkg.module_ast_const(vd.module);
            *count = a.ext(en).aggregate.members.len;
        }
        return ord;
    }

    const fn variant_arity(self: &Self, vd: DefId) u32 {
        let a = self.pkg.module_ast_const(vd.module);
        return a.at_const(vd.node).as_data.variant.payload.len;
    }

    fn field_ordinal(self: &Self, m: ModuleId, ms: NodeList, fdecl: NodeId) i64 {
        let a = self.pkg.module_ast_const(m);
        for j in 0..ms.len {
            if a.list(ms)[j as usize] == fdecl {
                return j;
            }
        }
        return -1;
    }

    pub(package) fn normalize(self: &mut Self, pid: NodeId, out: &mut Vector<u32>) {
        if !self.spend(1) {
            return;
        }
        if pid == NODE_NONE {
            out.push(self.wild(pid));
            return;
        }
        let k = self.f.node(pid).kind;
        if k == NodeKind::NODE_PATTERN_OR {
            let ch = self.f.node(pid).as_data.pattern.children;
            for i in 0..ch.len {
                self.normalize(self.f.list(ch)[i as usize], out);
            }
            return;
        }
        if k == NodeKind::NODE_PATTERN_WILDCARD || k == NodeKind::NODE_IDENTIFIER {
            out.push(self.wild(pid));
            return;
        }
        if k == NodeKind::NODE_PATTERN_NAME {
            let pd = self.f.node(pid).as_data.pattern;
            let vd = self.f.res(pd.name);
            let isv = vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT;
            if isv {
                self.norm_variant(pid, vd, NodeList { start: 0, len: 0 }, false, out);
                return;
            }
            if pd.children.len != 0 {
                self.normalize(self.f.list(pd.children)[0], out);
                return;
            }
            out.push(self.wild(pid));
            return;
        }
        if k == NodeKind::NODE_PATTERN_LITERAL {
            self.norm_literal(pid, out);
            return;
        }
        if k == NodeKind::NODE_PATTERN_RANGE {
            out.push(self.norm_range(pid));
            return;
        }
        if k == NodeKind::NODE_PATTERN_TUPLE {
            let pd = self.f.node(pid).as_data.pattern;
            let vd = if pd.name != NODE_NONE {
                self.f.res(pd.name)
            } else {
                DefId { module: 0, node: NODE_NONE }
            };
            if vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT {
                self.norm_variant(pid, vd, pd.children, false, out);
                return;
            }
            if pd.children.len == 1 {
                self.normalize(self.f.list(pd.children)[0], out);
                return;
            }
            self.norm_children(
                pid,
                DefId { module: 0, node: NODE_NONE },
                pd.children,
                false,
                NodeList { start: 0, len: 0 },
                pd.children.len,
                PC_TUPLE,
                0,
                out,
            );
            return;
        }
        if k == NodeKind::NODE_PATTERN_STRUCT {
            let pd = self.f.node(pid).as_data.pattern;
            let vd = if pd.name != NODE_NONE {
                self.f.res(pd.name)
            } else {
                DefId { module: 0, node: NODE_NONE }
            };
            if vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT {
                self.norm_variant(pid, vd, pd.children, true, out);
                return;
            }
            self.norm_struct(pid, vd, out);
            return;
        }
        if k == NodeKind::NODE_PATTERN_SLICE {
            self.tree_refused = true;
            self.norm_slice(pid, out);
            return;
        }
        if k == NodeKind::NODE_PATTERN_REST {
            out.push(self.wild(pid));
            return;
        }
        out.push(self.leaf(PC_OPAQUE, pid, pid));
    }

    const fn decl_kind(self: &Self, d: DefId) NodeKind {
        if d.node == NODE_NONE {
            return NODE_NONE_KIND;
        }
        let a = self.pkg.module_ast_const(d.module);
        return a.at_const(d.node).kind;
    }

    fn int_val(self: &Self, b: NodeId, v: &mut i64, uns: &mut bool, bits: &mut u8) bool {
        let e = if self.f.node(b).kind == NodeKind::NODE_PATTERN_LITERAL {
            self.f.node(b).as_data.single.value
        } else {
            b
        };
        let t = self.f.node_type(b);
        if t == TYPE_NONE || self.f.ty(t).kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        let bt = self.f.ty(t).builtin();
        if bt == BuiltinType::BT_CHAR {
            *uns = true;
            *bits = 8;
        } else if bt_int_width(bt, self.ptr32) != 0 {
            *uns = bt_is_unsigned(bt);
            *bits = bt_int_width(bt, self.ptr32) as u8;
        } else {
            return false;
        }
        return switch self.f.pat_value(e) {
            Some(x) => {
                *v = x as i64;
                true
            },
            None => false,
        };
    }

    fn norm_range(self: &mut Self, pid: NodeId) u32 {
        let rd = self.f.node(pid).as_pattern_range();
        let mut uns = false;
        let mut bits: u8 = 0;
        let mut lo: i64 = 0;
        let mut hi: i64 = 0;
        let lo_ok = rd.start == NODE_NONE || self.int_val(rd.start, &mut lo, &mut uns, &mut bits);
        let hi_ok = rd.end == NODE_NONE || self.int_val(rd.end, &mut hi, &mut uns, &mut bits);
        let valued = lo_ok && hi_ok && bits != 0;
        let mut arity: u32 = 2;
        if valued {
            arity = 1;
            if rd.start == NODE_NONE {
                lo = dom_min(uns, bits);
            }
            if rd.end == NODE_NONE {
                hi = dom_max(uns, bits);
            } else if !rd.inclusive && hi == dom_min(uns, bits) {
                arity = 0;
            } else if !rd.inclusive {
                hi = iprev(hi);
            }
            if ilt(uns, hi, lo) {
                arity = 0;
            }
        }
        self.pats.push(
            NPat {
                kind: PC_RANGE,
                uns: uns,
                bits: bits,
                val: pick(valued, lo, pid),
                hi: pick(valued, hi, pid),
                decl: DefId { module: 0, node: NODE_NONE },
                node: pid,
                sub_start: 0,
                sub_len: 0,
                arity: arity,
            },
        );
        return self.pats.len() as u32 - 1;
    }

    fn norm_literal(self: &mut Self, pid: NodeId, out: &mut Vector<u32>) {
        let v = self.f.node(pid).as_data.single.value;
        if self.f.node(v).kind == NodeKind::NODE_LITERAL {
            let ld = self.f.node(v).as_literal();
            if ld.token_type == tt::TokenType::True || ld.token_type == tt::TokenType::False {
                let bv: i64 = if ld.token_type == tt::TokenType::True {
                    1
                } else {
                    0
                };
                out.push(self.leaf(PC_BOOL, bv, pid));
                return;
            }
        }
        let mut iv: i64 = 0;
        let mut uns = false;
        let mut bits: u8 = 0;
        if self.int_val(pid, &mut iv, &mut uns, &mut bits) {
            out.push(self.int_pat(iv, iv, uns, bits, pid));
            return;
        }
        out.push(self.leaf(PC_OPAQUE, pid, pid));
    }

    fn norm_variant(self: &mut Self, pid: NodeId, vd: DefId, ch: NodeList, by_name: bool, out: &mut Vector<u32>) {
        let mut count: u32 = 0;
        let ord = self.variant_ordinal(vd, &mut count);
        let arity = self.variant_arity(vd);
        let a = self.pkg.module_ast_const(vd.module);
        let payload = a.at_const(vd.node).as_data.variant.payload;
        self.norm_children(pid, vd, ch, by_name, payload, arity, PC_VARIANT, ord, out);
    }

    fn norm_struct(self: &mut Self, pid: NodeId, sd: DefId, out: &mut Vector<u32>) {
        if sd.node == NODE_NONE || self.decl_kind(sd) != NodeKind::NODE_STRUCT {
            out.push(self.leaf(PC_OPAQUE, pid, pid));
            return;
        }
        let a = self.pkg.module_ast_const(sd.module);
        let ms = a.ext(sd.node).aggregate.members;
        let ch = self.f.node(pid).as_data.pattern.children;
        self.norm_children(pid, sd, ch, true, ms, ms.len, PC_STRUCT, 0, out);
    }

    fn norm_children(
        self: &mut Self,
        pid: NodeId,
        decl: DefId,
        ch: NodeList,
        by_name: bool,
        dlist: NodeList,
        arity: u32,
        kind: u8,
        ord: i64,
        out: &mut Vector<u32>,
    ) {
        if !self.spend(arity + 1) {
            out.push(self.wild(pid));
            return;
        }
        let mut alts = Vector::<u32>::new();
        let mut kids = Vector::<ChildAlts>::new();
        for i in 0..ch.len {
            let cid = self.f.list(ch)[i as usize];
            let mut slot: i64 = i;
            let mut sub = cid;
            if by_name {
                let fpd = self.f.node(cid).as_data.pattern;
                let fd = self.f.res(fpd.name);
                slot = self.field_ordinal(decl.module, dlist, fd.node);
                if fpd.children.len != 0 {
                    sub = self.f.list(fpd.children)[0];
                } else {
                    sub = NODE_NONE;
                }
            }
            let start = alts.len();
            if sub == NODE_NONE {
                alts.push(self.wild(cid));
            } else {
                self.normalize(sub, &mut alts);
            }
            if alts.len() == start {
                alts.push(self.wild(cid));
            }
            kids.push(ChildAlts { slot: slot, start: start as u32, len: (alts.len() - start) as u32, cursor: 0 });
        }
        self.expand_cartesian(pid, kind, ord, 0, decl, arity, &alts, &mut kids, out);
    }

    fn expand_cartesian(
        self: &mut Self,
        pid: NodeId,
        kind: u8,
        val: i64,
        hi: i64,
        decl: DefId,
        arity: u32,
        alts: &Vector<u32>,
        kids: &mut Vector<ChildAlts>,
        out: &mut Vector<u32>,
    ) {
        loop {
            if !self.spend(arity + 1) {
                out.push(self.wild(pid));
                return;
            }
            let sub_start = self.subs.len() as u32;
            for _s in 0..arity {
                self.subs.push(P_NONE);
            }
            for i in 0..kids.len() {
                let k = kids[i];
                if k.slot >= 0 && k.slot as u32 < arity {
                    self.subs.set((sub_start + k.slot as u32) as usize, alts[(k.start + k.cursor) as usize]);
                }
            }
            for s in 0..arity {
                if self.subs[(sub_start + s) as usize] == P_NONE {
                    let w = self.wild(pid);
                    self.subs.set((sub_start + s) as usize, w);
                }
            }
            self.pats.push(
                NPat {
                    kind: kind,
                    uns: false,
                    bits: 0,
                    val: val,
                    hi: hi,
                    decl: decl,
                    node: pid,
                    sub_start: sub_start,
                    sub_len: arity,
                    arity: arity,
                },
            );
            out.push(self.pats.len() as u32 - 1);
            let mut carried = true;
            let mut i2: usize = 0;
            while carried && i2 < kids.len() {
                let c = kids[i2].cursor + 1;
                if c < kids[i2].len {
                    kids[i2].cursor = c;
                    carried = false;
                } else {
                    kids[i2].cursor = 0;
                    i2 += 1;
                }
            }
            if carried {
                break;
            }
        }
    }

    fn norm_slice(self: &mut Self, pid: NodeId, out: &mut Vector<u32>) {
        let pd = self.f.node(pid).as_data.pattern;
        let mut pre = Vector::<NodeId>::new();
        let mut suf = Vector::<NodeId>::new();
        let mut has_rest = false;
        for i in 0..pd.children.len {
            let cid = self.f.list(pd.children)[i as usize];
            if self.f.node(cid).kind == NodeKind::NODE_PATTERN_REST {
                has_rest = true;
            } else if !has_rest {
                pre.push(cid);
            } else {
                suf.push(cid);
            }
        }
        let mut arr_len: i64 = -1;
        let mut t = self.f.node_type(pid);
        while t != TYPE_NONE {
            let y = *self.f.ty(t);
            if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
                t = y.as_data.elem;
            } else {
                if y.kind == TypeKind::TYPE_ARRAY {
                    arr_len = y.as_data.arr.len;
                }
                break;
            }
        }
        let plen = pre.len() as u32;
        let slen = suf.len() as u32;
        let (kind, arity, suf_base, val, hi) = if arr_len >= 0 {
            let n = arr_len as u32;
            if !has_rest && plen != n || has_rest && plen + slen > n {
                out.push(self.leaf(PC_OPAQUE, pid, pid));
                return;
            }
            (PC_TUPLE, n, n - slen, 0i64, 0i64)
        } else {
            (PC_SLICE, plen + slen, plen, plen as i64, pick(has_rest, slen, -1i64))
        };
        let mut alts = Vector::<u32>::new();
        let mut kids = Vector::<ChildAlts>::new();
        for i in 0..plen {
            let start = alts.len();
            self.normalize(pre[i as usize], &mut alts);
            if alts.len() == start {
                alts.push(self.wild(pre[i as usize]));
            }
            kids.push(ChildAlts { slot: i as i32, start: start as u32, len: (alts.len() - start) as u32, cursor: 0 });
        }
        for i in 0..slen {
            let start = alts.len();
            self.normalize(suf[i as usize], &mut alts);
            if alts.len() == start {
                alts.push(self.wild(suf[i as usize]));
            }
            kids.push(
                ChildAlts {
                    slot: (suf_base + i) as i32,
                    start: start as u32,
                    len: (alts.len() - start) as u32,
                    cursor: 0,
                },
            );
        }
        self.expand_cartesian(pid, kind, val, hi, DefId { module: 0, node: NODE_NONE }, arity, &alts, &mut kids, out);
    }

    pub(package) fn add_arm(self: &mut Self, pid: NodeId, arm: u32) {
        let mut alts = Vector::<u32>::new();
        self.normalize(pid, &mut alts);
        for i in 0..alts.len() {
            let start = self.cols.len() as u32;
            self.cols.push(alts[i]);
            self.rows.push(Row { start: start, len: 1, arm: arm });
        }
    }

    const fn head_covers(self: &Self, r: u32, q: u32) bool {
        let rp = self.pats.at(r as usize);
        let qp = self.pats.at(q as usize);
        if rp.kind == PC_WILD {
            return true;
        }
        if is_ival(rp) && is_ival(qp) {
            let mut rl: i64 = 0;
            let mut rh: i64 = 0;
            let mut ql: i64 = 0;
            let mut qh: i64 = 0;
            return ival_of(rp, &mut rl, &mut rh) && ival_of(qp, &mut ql, &mut qh) && ile(rp.uns, rl, ql) && ile(
                rp.uns,
                qh,
                rh,
            );
        }
        if rp.kind != qp.kind {
            return false;
        }
        if rp.kind == PC_VARIANT {
            return rp.val == qp.val && rp.decl.node == qp.decl.node;
        }
        if rp.kind == PC_BOOL {
            return rp.val == qp.val;
        }
        if rp.kind == PC_RANGE {
            return rp.val == qp.val && rp.hi == qp.hi && rp.arity == qp.arity;
        }
        if rp.kind == PC_OPAQUE {
            return rp.val == qp.val || self.same_spelling(rp.node, qp.node);
        }
        if rp.kind == PC_SLICE {
            return rp.val == qp.val && rp.hi == qp.hi;
        }
        return true;
    }

    const fn lit_raw(self: &Self, pid: NodeId) tok::Span {
        let none = tok::Span { start: 0, end: 0 };
        if pid == NODE_NONE || self.f.node(pid).kind != NodeKind::NODE_PATTERN_LITERAL {
            return none;
        }
        let v = self.f.node(pid).as_data.single.value;
        if self.f.node(v).kind != NodeKind::NODE_LITERAL {
            return none;
        }
        return self.f.node(v).as_data.literal.raw;
    }

    const fn same_spelling(self: &Self, a: NodeId, b: NodeId) bool {
        let x = self.lit_raw(a);
        let y = self.lit_raw(b);
        return x.end > x.start && self.src.slice(x.start as usize, x.end as usize) == self.src.slice(
            y.start as usize,
            y.end as usize,
        );
    }

    const fn plain_string(self: &Self, pid: NodeId) bool {
        let r = self.lit_raw(pid);
        if r.end <= r.start {
            return false;
        }
        let tk = self.f.node(self.f.node(pid).as_data.single.value).as_literal().token_type;
        let text = self.src.slice(r.start as usize, r.end as usize);
        return tk == tt::TokenType::StringLiteral && text.byte_at(0) == b'"' && text.find_byte(b'\\') < 0;
    }

    fn split(self: &mut Self, from: usize, lo: i64, hi: i64, uns: bool) {
        let wm = self.cuts.len();
        self.cuts.push(lo);
        for s2 in from..self.seen.len() {
            let p = *self.pats.at(self.seen[s2] as usize);
            let mut a: i64 = 0;
            let mut b: i64 = 0;
            if !is_ival(&p) || !ival_of(&p, &mut a, &mut b) {
                continue;
            }
            if ilt(uns, lo, a) && ile(uns, a, hi) {
                self.cuts.push(a);
            }
            if ile(uns, lo, b) && ilt(uns, b, hi) {
                self.cuts.push(inext(b));
            }
        }
        sort_vals(&mut self.cuts, wm, uns);
        let mut w = wm + 1;
        for r in wm + 1..self.cuts.len() {
            if self.cuts[r] != self.cuts[w - 1] {
                self.cuts.set(w, self.cuts[r]);
                w += 1;
            }
        }
        self.cuts.truncate(w);
    }

    const fn piece_end(self: &Self, wm: usize, i: usize, n: usize, hi: i64) i64 {
        if i + 1 < n {
            return iprev(self.cuts[wm + i + 1]);
        }
        return hi;
    }

    const fn piece_heads(self: &Self, from: usize, to: usize, a: i64, b: i64, uns: bool, rep: &mut u32) bool {
        *rep = P_NONE;
        let mut covered = false;
        for s2 in from..to {
            let p = self.pats.at(self.seen[s2] as usize);
            let mut l: i64 = 0;
            let mut h: i64 = 0;
            if ival_of(p, &mut l, &mut h) && ile(uns, l, a) && ile(uns, a, h) {
                covered = true;
                if l == a && h == b {
                    *rep = self.seen[s2];
                }
            }
        }
        return covered;
    }

    fn int_pat(self: &mut Self, a: i64, b: i64, uns: bool, bits: u8, node: NodeId) u32 {
        self.pats.push(
            NPat {
                kind: pick(a == b, PC_INT, PC_RANGE),
                uns: uns,
                bits: bits,
                val: a,
                hi: b,
                decl: DefId { module: 0, node: NODE_NONE },
                node: node,
                sub_start: 0,
                sub_len: 0,
                arity: pick(a == b, 0u32, 1u32),
            },
        );
        return self.pats.len() as u32 - 1;
    }

    const fn int_column(self: &Self, from: usize) bool {
        for s2 in from..self.seen.len() {
            if !is_ival(self.pats.at(self.seen[s2] as usize)) {
                return false;
            }
        }
        return self.seen.len() > from;
    }

    fn useful_split(self: &mut Self, rs: usize, rn: usize, qrow: usize, from: usize, lo: i64, hi: i64, h0: NPat) bool {
        let one_col = (self.mrows[qrow] & 0xFFFFFFFFu64) == 1;
        let wm_k = self.cuts.len();
        self.split(from, lo, hi, h0.uns);
        let n = self.cuts.len() - wm_k;
        let to = self.seen.len();
        let mut found = false;
        let mut open_asked = false;
        if self.spend(n as u32) {
            for i in 0..n {
                let a = self.cuts[wm_k + i];
                let b = self.piece_end(wm_k, i, n, hi);
                let mut rep = P_NONE;
                if self.piece_heads(from, to, a, b, h0.uns, &mut rep) {
                    if one_col {
                        continue;
                    }
                } else if open_asked {
                    continue;
                } else {
                    open_asked = true;
                }
                let wm_c = self.mcells.len();
                let wm_r = self.mrows.len();
                let wm_p = self.pats.len();
                let pc = self.int_pat(a, b, h0.uns, h0.bits, NODE_NONE);
                found = self.useful_by(rs, rn, qrow, pc, true);
                self.cut(wm_c, wm_r, wm_p);
                if found {
                    break;
                }
            }
        }
        self.cuts.truncate(wm_k);
        return found;
    }

    const fn slice_column(self: &Self, from: usize) bool {
        for s2 in from..self.seen.len() {
            if self.pats.at(self.seen[s2] as usize).kind != PC_SLICE {
                return false;
            }
        }
        return self.seen.len() > from;
    }

    fn push_slice_elems(self: &mut Self, hp: NPat, len: u32, open_tail: bool, max_pre: u32, max_suf: u32) {
        let arity = pick(open_tail, max_pre + max_suf, len);
        if hp.kind == PC_WILD {
            for _k in 0..arity {
                let w = self.wild(hp.node);
                self.mcells.push(w);
            }
            return;
        }
        let p = hp.val as u32;
        let s: u32 = if hp.hi >= 0 {
            hp.hi as u32
        } else {
            0
        };
        for k in 0..p {
            self.mcells.push(self.subs[(hp.sub_start + k) as usize]);
        }
        let mid: u32 = if open_tail {
            max_pre - p + (max_suf - s)
        } else {
            len - p - s
        };
        for _k in 0..mid {
            let w = self.wild(hp.node);
            self.mcells.push(w);
        }
        for k in 0..s {
            self.mcells.push(self.subs[(hp.sub_start + p + k) as usize]);
        }
    }

    const fn slice_matches_len(hp: NPat, len: u32, open_tail: bool) bool {
        if hp.kind == PC_WILD {
            return true;
        }
        if hp.kind != PC_SLICE {
            return false;
        }
        if open_tail {
            return hp.hi >= 0;
        }
        if hp.hi < 0 {
            return hp.val as u32 == len;
        }
        return (hp.val + hp.hi) as u32 <= len;
    }

    fn useful_slice_one(
        self: &mut Self,
        rs: usize,
        rn: usize,
        qrow: usize,
        len: u32,
        open_tail: bool,
        max_pre: u32,
        max_suf: u32,
    ) bool {
        let q = self.mrows[qrow];
        let qs = (q >> 32) as usize;
        let ql = (q & 0xFFFFFFFFu64) as usize;
        let q0p = *self.pats.at(self.mcells[qs] as usize);
        if !PatCx::slice_matches_len(q0p, len, open_tail) {
            return false;
        }
        let arity = pick(open_tail, max_pre + max_suf, len) as usize;
        let wm_c = self.mcells.len();
        let wm_r = self.mrows.len();
        let wm_p = self.pats.len();
        let nrs = self.mrows.len();
        let mut nrn: usize = 0;
        for r in 0..rn {
            let row = self.mrows[rs + r];
            let rstart = (row >> 32) as usize;
            let rlen = (row & 0xFFFFFFFFu64) as usize;
            let hp = *self.pats.at(self.mcells[rstart] as usize);
            if !PatCx::slice_matches_len(hp, len, open_tail) {
                continue;
            }
            let ns = self.mcells.len();
            self.push_slice_elems(hp, len, open_tail, max_pre, max_suf);
            for c2 in 1..rlen {
                self.mcells.push(self.mcells[rstart + c2]);
            }
            self.mrows.push(ns as u64 << 32 | (arity + rlen - 1) as u64);
            nrn += 1;
        }
        let nqs = self.mcells.len();
        self.push_slice_elems(q0p, len, open_tail, max_pre, max_suf);
        for c2 in 1..ql {
            self.mcells.push(self.mcells[qs + c2]);
        }
        let nq = self.mrows.len();
        self.mrows.push(nqs as u64 << 32 | (arity + ql - 1) as u64);
        let res = self.useful_rec(nrs, nrn, nq);
        self.cut(wm_c, wm_r, wm_p);
        return res;
    }

    fn useful_slice_col(self: &mut Self, rs: usize, rn: usize, qrow: usize) bool {
        let q = self.mrows[qrow];
        let qs = (q >> 32) as usize;
        let q0p = *self.pats.at(self.mcells[qs] as usize);
        if q0p.kind == PC_SLICE && q0p.hi < 0 {
            return self.useful_slice_one(rs, rn, qrow, q0p.val as u32, false, 0, 0);
        }
        let mut max_len: u32 = 0;
        let mut max_pre: u32 = 0;
        let mut max_suf: u32 = 0;
        if q0p.kind == PC_SLICE {
            let p = q0p.val as u32;
            let s = q0p.hi as u32;
            if p + s > max_len {
                max_len = p + s;
            }
            if p > max_pre {
                max_pre = p;
            }
            if s > max_suf {
                max_suf = s;
            }
        }
        for r in 0..rn {
            let row = self.mrows[rs + r];
            let hp = *self.pats.at(self.mcells[(row >> 32) as usize] as usize);
            if hp.kind == PC_SLICE {
                let p = hp.val as u32;
                let s: u32 = if hp.hi >= 0 {
                    hp.hi as u32
                } else {
                    0
                };
                let l = p + s;
                if l > max_len {
                    max_len = l;
                }
                if hp.hi >= 0 {
                    if p > max_pre {
                        max_pre = p;
                    }
                    if s > max_suf {
                        max_suf = s;
                    }
                }
            }
        }
        let lo_len: u32 = if q0p.kind == PC_SLICE {
            (q0p.val + q0p.hi) as u32
        } else {
            0
        };
        let hi_len = if max_len > 64 {
            64u32
        } else {
            max_len
        };
        let mut l = lo_len;
        while l <= hi_len {
            if self.useful_slice_one(rs, rn, qrow, l, false, 0, 0) {
                return true;
            }
            l += 1;
        }
        return self.useful_slice_one(rs, rn, qrow, hi_len + 1, true, max_pre, max_suf);
    }

    // Specialization-matrix usefulness check over watermarked arenas; returns false on budget overflow
    // so callers conservatively treat the pattern as covered and never emit false unreachable errors.
    fn useful_rec(self: &mut Self, rs: usize, rn: usize, qrow: usize) bool {
        if !self.spend(rn as u32 + 1) {
            return false;
        }
        let q = self.mrows[qrow];
        let qs = (q >> 32) as usize;
        let ql = (q & 0xFFFFFFFFu64) as usize;
        if ql == 0 {
            return rn == 0;
        }
        let q0 = self.mcells[qs];
        let q0k = self.pats.at(q0 as usize).kind;
        let wm_c = self.mcells.len();
        let wm_r = self.mrows.len();
        let wm_p = self.pats.len();
        let q0p = *self.pats.at(q0 as usize);
        if q0k == PC_SLICE {
            let r = self.useful_slice_col(rs, rn, qrow);
            self.cut(wm_c, wm_r, wm_p);
            return r;
        }
        if q0k != PC_WILD && !is_ival(&q0p) {
            let r = self.useful_by(rs, rn, qrow, q0, true);
            self.cut(wm_c, wm_r, wm_p);
            return r;
        }
        let wm_s = self.seen.len();
        for r in 0..rn {
            let row = self.mrows[rs + r];
            let h = self.mcells[(row >> 32) as usize];
            if self.pats.at(h as usize).kind == PC_WILD {
                continue;
            }
            self.note_head(wm_s, h);
        }
        if q0k != PC_WILD || self.int_column(wm_s) {
            let h0 = if q0k != PC_WILD {
                q0p
            } else {
                *self.pats.at(self.seen[wm_s] as usize)
            };
            let mut lo = dom_min(h0.uns, h0.bits);
            let mut hi = dom_max(h0.uns, h0.bits);
            let empty = q0k != PC_WILD && !ival_of(&q0p, &mut lo, &mut hi);
            let r = !empty && self.useful_split(rs, rn, qrow, wm_s, lo, hi, h0);
            self.seen.truncate(wm_s);
            self.cut(wm_c, wm_r, wm_p);
            return r;
        }
        if self.slice_column(wm_s) {
            let r = self.useful_slice_col(rs, rn, qrow);
            self.seen.truncate(wm_s);
            self.cut(wm_c, wm_r, wm_p);
            return r;
        }
        let complete = self.ctors_complete(&self.seen, wm_s);
        if !complete {
            let drs = self.mrows.len();
            let mut drn: usize = 0;
            for r in 0..rn {
                let row = self.mrows[rs + r];
                let rstart = (row >> 32) as usize;
                let rlen = (row & 0xFFFFFFFFu64) as usize;
                if self.pats.at(self.mcells[rstart] as usize).kind != PC_WILD {
                    continue;
                }
                let ns = self.mcells.len();
                for c in 1..rlen {
                    self.mcells.push(self.mcells[rstart + c]);
                }
                self.mrows.push(ns as u64 << 32 | (rlen - 1) as u64);
                drn += 1;
            }
            let nqs = self.mcells.len();
            for c in 1..ql {
                self.mcells.push(self.mcells[qs + c]);
            }
            let nq = self.mrows.len();
            self.mrows.push(nqs as u64 << 32 | (ql - 1) as u64);
            let r = self.useful_rec(drs, drn, nq);
            self.cut(wm_c, wm_r, wm_p);
            self.seen.truncate(wm_s);
            return r;
        }
        let mut found = false;
        for s2 in wm_s..self.seen.len() {
            found = self.useful_by(rs, rn, qrow, self.seen[s2], false);
            self.cut(wm_c, wm_r, wm_p);
            if found {
                break;
            }
        }
        self.seen.truncate(wm_s);
        return found;
    }

    fn cut(self: &mut Self, wc: usize, wr: usize, wp: usize) {
        self.mcells.truncate(wc);
        self.mrows.truncate(wr);
        self.pats.truncate(wp);
    }

    fn note_head(self: &mut Self, from: usize, h: u32) {
        for s2 in from..self.seen.len() {
            if self.same_ctor(self.seen[s2], h) {
                return;
            }
        }
        self.seen.push(h);
    }

    const fn same_ctor(self: &Self, a: u32, b: u32) bool {
        return self.head_covers(a, b) && self.head_covers(b, a);
    }

    fn useful_by(self: &mut Self, rs: usize, rn: usize, qrow: usize, c: u32, from_query: bool) bool {
        let q = self.mrows[qrow];
        let qs = (q >> 32) as usize;
        let ql = (q & 0xFFFFFFFFu64) as usize;
        let cp = *self.pats.at(c as usize);
        let arity = cp.sub_len as usize;
        let nrs = self.mrows.len();
        let mut nrn: usize = 0;
        for r in 0..rn {
            let row = self.mrows[rs + r];
            let rstart = (row >> 32) as usize;
            let rlen = (row & 0xFFFFFFFFu64) as usize;
            let h = self.mcells[rstart];
            let hp = *self.pats.at(h as usize);
            let cov = if from_query {
                self.head_covers(h, c)
            } else {
                hp.kind == PC_WILD || self.same_ctor(h, c)
            };
            if !cov {
                continue;
            }
            let ns = self.mcells.len();
            if hp.kind == PC_WILD {
                for k in 0..arity {
                    let w = self.wild(hp.node);
                    self.mcells.push(w);
                }
            } else {
                for k in 0..hp.sub_len {
                    self.mcells.push(self.subs[(hp.sub_start + k) as usize]);
                }
            }
            for c2 in 1..rlen {
                self.mcells.push(self.mcells[rstart + c2]);
            }
            self.mrows.push(ns as u64 << 32 | (arity + rlen - 1) as u64);
            nrn += 1;
        }
        let qn = self.pats.at(self.mcells[qs] as usize).node;
        let nqs = self.mcells.len();
        for k in 0..arity {
            let cell = if from_query {
                self.subs[(cp.sub_start + k as u32) as usize]
            } else {
                self.wild(qn)
            };
            self.mcells.push(cell);
        }
        for c2 in 1..ql {
            self.mcells.push(self.mcells[qs + c2]);
        }
        let nq = self.mrows.len();
        self.mrows.push(nqs as u64 << 32 | (arity + ql - 1) as u64);
        return self.useful_rec(nrs, nrn, nq);
    }

    fn snapshot_arena(self: &mut Self, limit_arm: u32) usize {
        let mut n: usize = 0;
        for r in 0..self.rows.len() {
            let row = *self.rows.at(r);
            if row.arm >= limit_arm {
                continue;
            }
            let ns = self.mcells.len();
            for c in 0..row.len {
                self.mcells.push(self.cols[(row.start + c) as usize]);
            }
            self.mrows.push(ns as u64 << 32 | row.len as u64);
            n += 1;
        }
        return n;
    }

    fn query(self: &mut Self, probe: u32, limit_arm: u32) bool {
        let wm_c = self.mcells.len();
        let wm_r = self.mrows.len();
        let rs = self.mrows.len();
        let rn = self.snapshot_arena(limit_arm);
        let nqs = self.mcells.len();
        self.mcells.push(probe);
        let nq = self.mrows.len();
        self.mrows.push(nqs as u64 << 32 | 1);
        let r = self.useful_rec(rs, rn, nq);
        self.mcells.truncate(wm_c);
        self.mrows.truncate(wm_r);
        return r;
    }

    pub(package) fn wildcard_useful(self: &mut Self) bool {
        if self.overflow {
            return false;
        }
        let w = self.wild(NODE_NONE);
        return self.query(w, 0xFFFFFFFF) && !self.overflow;
    }

    pub(package) fn variant_missing(self: &mut Self, vd: DefId, ord: i64) bool {
        if self.overflow {
            return false;
        }
        let arity = self.variant_arity(vd);
        let sub_start = self.subs.len() as u32;
        for s in 0..arity {
            let w = self.wild(NODE_NONE);
            self.subs.push(w);
        }
        self.pats.push(
            NPat {
                kind: PC_VARIANT,
                uns: false,
                bits: 0,
                val: ord,
                hi: 0,
                decl: vd,
                node: NODE_NONE,
                sub_start: sub_start,
                sub_len: arity,
                arity: arity,
            },
        );
        let probe = self.pats.len() as u32 - 1;
        return self.query(probe, 0xFFFFFFFF) && !self.overflow;
    }

    /// Reports whether arm `arm`'s pattern `pid` is reachable after earlier recorded rows.
    /// Callers must omit earlier guarded arms because a failed guard falls through.
    pub(package) fn arm_reachable(self: &mut Self, pid: NodeId, arm: u32) bool {
        if self.overflow {
            return true;
        }
        let mut alts = Vector::<u32>::new();
        self.normalize(pid, &mut alts);
        for i in 0..alts.len() {
            if self.query(alts[i], arm) {
                return true;
            }
        }
        return self.overflow;
    }

    /// Builds the decision tree for all recorded arms (`add_arm` must be called for every arm first).
    /// Matches with guards must stay on sequential lowering; returns `ok == false` on overflow or refusal.
    pub(package) fn build_tree(self: &mut Self) DecisionTree {
        let mut t = DecisionTree {
            nodes: Vector::<DtNode>::new(),
            edges: Vector::<DtEdge>::new(),
            paths: Vector::<DtPath>::new(),
            root: 0,
            ok: true,
        };
        t.paths.push(
            DtPath {
                parent: P_NONE,
                downcast: -1,
                vdecl: DefId { module: 0, node: NODE_NONE },
                field: 0,
                fdecl: NODE_NONE,
                pat: NODE_NONE,
            },
        );
        for r in 0..self.rows.len() {
            let row = *self.rows.at(r);
            let start = self.tpats.len() as u32;
            for c in 0..row.len {
                self.tpats.push(self.cols[(row.start + c) as usize]);
                self.toccs.push(0);
            }
            self.trows.push(Row { start: start, len: row.len, arm: row.arm });
        }
        t.root = self.tree_rec(&mut t, 0, self.trows.len());
        self.trows.clear();
        self.tpats.clear();
        self.toccs.clear();
        if self.overflow || self.tree_refused {
            t.ok = false;
        }
        return t;
    }

    fn tree_leaf(self: &Self, t: &mut DecisionTree, kind: u8, arm: u32) u32 {
        t.nodes.push(DtNode { kind: kind, arm: arm, place: P_NONE, edge_start: 0, edge_len: 0, default_child: P_NONE });
        return t.nodes.len() as u32 - 1;
    }

    fn tree_rec(self: &mut Self, t: &mut DecisionTree, rs: usize, rn: usize) u32 {
        if !self.spend(rn as u32 + 1) || rn == 0 {
            return self.tree_leaf(t, DT_FAIL, 0);
        }
        let r0 = *self.trows.at(rs);
        let mut col: i64 = -1;
        for c in 0..r0.len {
            if self.pats.at(self.tpats[(r0.start + c) as usize] as usize).kind != PC_WILD {
                col = c;
                break;
            }
        }
        if col < 0 {
            return self.tree_leaf(t, DT_LEAF, r0.arm);
        }
        let c = col as u32;
        let occ = self.toccs[(r0.start + c) as usize];
        let wm_s = self.seen.len();
        for r in 0..rn {
            let row = *self.trows.at(rs + r);
            let h = self.tpats[(row.start + c) as usize];
            if self.pats.at(h as usize).kind == PC_WILD {
                continue;
            }
            self.note_head(wm_s, h);
        }
        let n = self.seen.len() - wm_s;
        if self.int_column(wm_s) {
            return self.tree_ints(t, rs, rn, c, occ, wm_s);
        }
        if n >= 2 && !self.tree_distinct(wm_s) {
            self.tree_refused = true;
            self.seen.truncate(wm_s);
            return self.tree_leaf(t, DT_FAIL, 0);
        }
        let complete = self.ctors_complete(&self.seen, wm_s);
        let wm_r = self.trows.len();
        let wm_c = self.tpats.len();
        for s2 in 0..n {
            let rep = self.seen[wm_s + s2];
            let repp = *self.pats.at(rep as usize);
            let arity = repp.sub_len;
            let sp0 = t.paths.len() as u32;
            for f in 0..arity {
                let dc: i64 = if repp.kind == PC_VARIANT {
                    repp.val
                } else {
                    -1
                };
                t.paths.push(
                    DtPath {
                        parent: occ,
                        downcast: dc,
                        vdecl: repp.decl,
                        field: f,
                        fdecl: self.slot_field_decl(&repp, f),
                        pat: self.slot_pat_node(&repp, f),
                    },
                );
            }
            for r in 0..rn {
                let row = *self.trows.at(rs + r);
                let h = self.tpats[(row.start + c) as usize];
                let hp = *self.pats.at(h as usize);
                if hp.kind != PC_WILD && !self.same_ctor(h, rep) {
                    continue;
                }
                let ns = self.tpats.len();
                if hp.kind == PC_WILD {
                    for f in 0..arity {
                        let w = self.wild(hp.node);
                        self.tpats.push(w);
                        self.toccs.push(sp0 + f);
                    }
                } else {
                    for f in 0..hp.sub_len {
                        self.tpats.push(self.subs[(hp.sub_start + f) as usize]);
                        self.toccs.push(sp0 + f);
                    }
                }
                self.push_other_columns(row, c);
                self.trows.push(Row { start: ns as u32, len: (self.tpats.len() - ns) as u32, arm: row.arm });
            }
            let child = self.tree_rec(t, wm_r, self.trows.len() - wm_r);
            self.trows.truncate(wm_r);
            self.tpats.truncate(wm_c);
            self.toccs.truncate(wm_c);
            self.seen.push(child);
        }
        let dchild = if !complete {
            self.tree_default(t, rs, rn, c, wm_r, wm_c)
        } else {
            P_NONE
        };
        let estart = t.edges.len() as u32;
        for s2 in 0..n {
            t.edges.push(DtEdge { pat: self.seen[wm_s + s2], child: self.seen[wm_s + n + s2] });
        }
        self.seen.truncate(wm_s);
        t.nodes.push(
            DtNode { kind: DT_TEST, arm: 0, place: occ, edge_start: estart, edge_len: n as u32, default_child: dchild },
        );
        return t.nodes.len() as u32 - 1;
    }

    fn tree_default(self: &mut Self, t: &mut DecisionTree, rs: usize, rn: usize, c: u32, wm_r: usize, wm_c: usize) u32 {
        for r in 0..rn {
            let row = *self.trows.at(rs + r);
            if self.pats.at(self.tpats[(row.start + c) as usize] as usize).kind != PC_WILD {
                continue;
            }
            let ns = self.tpats.len();
            self.push_other_columns(row, c);
            self.trows.push(Row { start: ns as u32, len: (self.tpats.len() - ns) as u32, arm: row.arm });
        }
        let dchild = self.tree_rec(t, wm_r, self.trows.len() - wm_r);
        self.trows.truncate(wm_r);
        self.tpats.truncate(wm_c);
        self.toccs.truncate(wm_c);
        return dchild;
    }

    // Refuses tree dispatch when heads cannot be pairwise distinguished (mixed integer/non-integer,
    // opaque ranges, or escaped/non-string literals whose distinct spellings may denote equal values).
    fn tree_distinct(self: &Self, from: usize) bool {
        for s2 in from..self.seen.len() {
            let p = self.pats.at(self.seen[s2] as usize);
            if is_ival(p) || p.kind == PC_RANGE || p.kind == PC_OPAQUE && !self.plain_string(p.node) {
                return false;
            }
        }
        return true;
    }

    // Splits an integer column into disjoint covered domain pieces (reusing a head directly when its
    // interval equals the piece) plus a default child for uncovered values.
    fn tree_ints(self: &mut Self, t: &mut DecisionTree, rs: usize, rn: usize, c: u32, occ: u32, wm_s: usize) u32 {
        let h0 = *self.pats.at(self.seen[wm_s] as usize);
        let lo = dom_min(h0.uns, h0.bits);
        let hi = dom_max(h0.uns, h0.bits);
        let nh = self.seen.len();
        let wm_k = self.cuts.len();
        self.split(wm_s, lo, hi, h0.uns);
        let np = self.cuts.len() - wm_k;
        let wm_r = self.trows.len();
        let wm_c = self.tpats.len();
        let mut open = false;
        if self.spend(np as u32) {
            for i in 0..np {
                let a = self.cuts[wm_k + i];
                let b = self.piece_end(wm_k, i, np, hi);
                let mut rep = P_NONE;
                if !self.piece_heads(wm_s, nh, a, b, h0.uns, &mut rep) {
                    open = true;
                    continue;
                }
                if rep == P_NONE {
                    rep = self.int_pat(a, b, h0.uns, h0.bits, NODE_NONE);
                }
                for r in 0..rn {
                    let row = *self.trows.at(rs + r);
                    let hp = *self.pats.at(self.tpats[(row.start + c) as usize] as usize);
                    let mut l: i64 = 0;
                    let mut u: i64 = 0;
                    if hp.kind != PC_WILD && !(ival_of(&hp, &mut l, &mut u) && ile(h0.uns, l, a) && ile(h0.uns, a, u)) {
                        continue;
                    }
                    let ns = self.tpats.len();
                    self.push_other_columns(row, c);
                    self.trows.push(Row { start: ns as u32, len: (self.tpats.len() - ns) as u32, arm: row.arm });
                }
                let child = self.tree_rec(t, wm_r, self.trows.len() - wm_r);
                self.trows.truncate(wm_r);
                self.tpats.truncate(wm_c);
                self.toccs.truncate(wm_c);
                self.seen.push(rep);
                self.seen.push(child);
            }
        }
        let dchild = if open {
            self.tree_default(t, rs, rn, c, wm_r, wm_c)
        } else {
            P_NONE
        };
        let estart = t.edges.len() as u32;
        let ne = (self.seen.len() - nh) / 2;
        for e in 0..ne {
            t.edges.push(DtEdge { pat: self.seen[nh + 2 * e], child: self.seen[nh + 2 * e + 1] });
        }
        self.seen.truncate(wm_s);
        self.cuts.truncate(wm_k);
        t.nodes.push(
            DtNode { kind: DT_TEST, arm: 0, place: occ, edge_start: estart, edge_len: ne as u32, default_child: dchild },
        );
        return t.nodes.len() as u32 - 1;
    }

    fn push_other_columns(self: &mut Self, row: Row, c: u32) {
        for c2 in 0..row.len {
            if c2 != c {
                self.tpats.push(self.tpats[(row.start + c2) as usize]);
                self.toccs.push(self.toccs[(row.start + c2) as usize]);
            }
        }
    }

    fn ctors_complete(self: &Self, seen: &Vector<u32>, from: usize) bool {
        let mut tcov = false;
        let mut fcov = false;
        let mut variant_count: u32 = 0;
        let mut nvar: u32 = 0;
        for s2 in from..seen.len() {
            let hp = self.pats.at(seen[s2] as usize);
            if hp.kind == PC_TUPLE || hp.kind == PC_STRUCT {
                return true;
            }
            if hp.kind == PC_BOOL {
                if hp.val != 0 {
                    tcov = true;
                } else {
                    fcov = true;
                }
            }
            if hp.kind == PC_VARIANT {
                if variant_count == 0 {
                    let mut c2: u32 = 0;
                    let _ = self.variant_ordinal(hp.decl, &mut c2);
                    variant_count = c2;
                }
                nvar += 1;
            }
        }
        if tcov && fcov {
            return true;
        }
        return variant_count != 0 && nvar >= variant_count;
    }

    const fn slot_field_decl(self: &Self, p: &NPat, f: u32) NodeId {
        if p.kind == PC_STRUCT && p.decl.node != NODE_NONE {
            let a = self.pkg.module_ast_const(p.decl.module);
            let ms = a.ext(p.decl.node).aggregate.members;
            if f < ms.len {
                return a.list(ms)[f as usize];
            }
        }
        if p.kind == PC_VARIANT && p.decl.node != NODE_NONE {
            let a = self.pkg.module_ast_const(p.decl.module);
            let ps = a.at_const(p.decl.node).as_data.variant.payload;
            if f < ps.len {
                return a.list(ps)[f as usize];
            }
        }
        return NODE_NONE;
    }

    const fn slot_pat_node(self: &Self, p: &NPat, f: u32) NodeId {
        if f < p.sub_len {
            let sub = self.subs[(p.sub_start + f) as usize];
            return self.pats.at(sub as usize).node;
        }
        return NODE_NONE;
    }
}
