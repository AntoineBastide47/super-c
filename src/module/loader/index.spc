// Package type publication, coroutine reachability, conformance, and symbol index.
import module::loader::core as *;
import module::loader::loading as *;
import stdlib;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import graph::items as gitems;
import ir::layout as lay;
import target::table as tgt;
import utils::persist as *;

fn sort_spans(key: &mut Vector<u64>, val: &mut Vector<u32>) {
    let n = key.len();
    let mut sorted = true;
    let mut diff: u64 = 0;
    for i in 1..n {
        if key[i - 1] > key[i] {
            sorted = false;
        }
        diff = diff | key[i] ^ key[0];
    }
    if sorted {
        return;
    }
    let mut k2 = Vector::<u64>::new();
    let mut v2 = Vector::<u32>::new();
    k2.resize_default(n);
    v2.resize_default(n);
    let mut at = Array::<u32, 257>::new();
    for d in 0..8u64 {
        let sh = d * 8;
        if (diff >> sh & 0xFFu64) == 0 {
            continue;
        }
        for c in 0..257usize {
            at[c] = 0;
        }
        for i in 0..n {
            let b = (key[i] >> sh & 0xFFu64) as usize;
            at[b + 1] += 1;
        }
        for c in 0..256usize {
            at[c + 1] += at[c];
        }
        for i in 0..n {
            let b = (key[i] >> sh & 0xFFu64) as usize;
            k2.set(at[b] as usize, key[i]);
            v2.set(at[b] as usize, val[i]);
            at[b] += 1;
        }
        let kt = replace(key, k2);
        k2 = kt;
        let vt = replace(val, v2);
        v2 = vt;
    }
}

fn pin_callee(a: &Ast, ni: NodeId, callee: NodeId) DefId {
    switch a.call_info_of(ni) {
        Some(v) => {
            let t = DefId { module: (v >> 40) as ModuleId, node: (v >> 8 & 0xFFFFFFFFu64) as NodeId };
            if t.node != NODE_NONE {
                return t;
            }
        },
        _ => {},
    }
    let t = a.resolution_def(callee);
    if t.node == NODE_NONE && a.at_const(callee).kind == NodeKind::NODE_MEMBER {
        return a.resolution_def(a.at_const(callee).as_data.member.member);
    }
    return t;
}

const CO_ENTRY_N: usize = 4;
const CO_ENTRY_MOD: [str<'static>; CO_ENTRY_N] = [
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::task",
];
const CO_ENTRY_TYPE: [str<'static>; CO_ENTRY_N] = ["", "", "", "TaskGroup"];
const CO_ENTRY_FN: [str<'static>; CO_ENTRY_N] = ["submit", "spawn_coroutine", "spawn_coroutine_env", "spawn"];
const CO_ENTRY_PARAM: [u32; CO_ENTRY_N] = [0, 0, 0, 1];

const CO_ESC: u32 = 0xFFFFFFFEu32;
const CO_NO_SITE: u64 = 0xFFFFFFFFFFFFFFFFu64;

const fn fn_name<'s>(a: &Ast, src: str<'s>, n: NodeId) str<'s> {
    let sp = a.at_const(a.ext_name(n)).as_data.name.text;
    return src.slice(sp.start as usize, sp.end as usize);
}

fn named_node(a: &Ast, n0: NodeId) NodeId {
    let mut n = n0;
    loop {
        let nd = a.at_const(n);
        if nd.kind == NodeKind::NODE_UNARY && (nd.as_unary().op == tt::TokenType::Ampersand || nd.as_unary().op == tt::TokenType::Move || nd.as_unary().op == tt::TokenType::Unsafe) {
            n = nd.as_data.unary.operand;
        } else if nd.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            n = nd.as_data.specialization.expression;
        } else {
            return n;
        }
    }
}

fn named_decl(a: &Ast, n: NodeId) DefId {
    let r = a.resolution_def(n);
    if r.node == NODE_NONE && a.at_const(n).kind == NodeKind::NODE_MEMBER {
        return a.resolution_def(a.at_const(n).as_data.member.member);
    }
    return r;
}

fn param_index(a: &Ast, d: NodeId, p: NodeId) i64 {
    let dn = a.at_const(d);
    let ps = if dn.kind == NodeKind::NODE_FUNCTION {
        a.ext(d).function.params
    } else {
        a.ext(d).closure.params
    };
    for i in 0..ps.len {
        if a.list(ps)[i as usize] == p {
            return i;
        }
    }
    return -1;
}

const fn site_arg(a: &Ast, ni: NodeId, p: u32) NodeId {
    let cd = a.at_const(ni).as_data.call;
    let c = a.at_const(cd.callee);
    let mut i = p;
    if c.kind == NodeKind::NODE_MEMBER && !c.as_member().path {
        if p == 0 {
            return NODE_NONE;
        }
        i = p - 1;
    }
    if i >= cd.args.len {
        return NODE_NONE;
    }
    return a.list(cd.args)[i as usize];
}

fn dyn_receiver(a: &Ast, ni: NodeId) bool {
    let c = a.at_const(a.at_const(ni).as_data.call.callee);
    if c.kind != NodeKind::NODE_MEMBER || c.as_member().path {
        return false;
    }
    let mut t = a.type_of(c.as_data.member.object);
    for _ in 0..8 {
        if t == TYPE_NONE {
            return false;
        }
        let y = a.type_at(t);
        if y.kind == TypeKind::TYPE_DYN {
            return true;
        }
        if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
            return false;
        }
        t = y.as_data.elem;
    }
    return false;
}

fn fn_valued(a: &Ast, arg: NodeId) bool {
    let mut t = a.type_of(arg);
    for _ in 0..8 {
        if t == TYPE_NONE {
            return false;
        }
        let y = a.type_at(t);
        if y.kind == TypeKind::TYPE_FUNCTION {
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            return fn_bounded(a, y.module, y.as_data.decl);
        }
        if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
            return false;
        }
        t = y.as_data.elem;
    }
    return true;
}

fn agg_op_name(a: &Ast, n: &Node) str<'static> {
    let mut t = a.type_of(n.as_data.binary.left);
    for _ in 0..4 {
        let y = a.type_at(t);
        if y.kind != TypeKind::TYPE_REFERENCE {
            break;
        }
        t = y.as_data.elem;
    }
    let k = a.type_at(t).kind;
    if k != TypeKind::TYPE_STRUCT && k != TypeKind::TYPE_INSTANCE && k != TypeKind::TYPE_ENUM && k != TypeKind::TYPE_GENERIC && k != TypeKind::TYPE_MASK {
        return "";
    }
    let op = n.as_binary().op;
    if op == tt::TokenType::EqualEqual || op == tt::TokenType::BangEqual {
        return "eq";
    }
    if op == tt::TokenType::LessThan || op == tt::TokenType::LessThanEqual || op == tt::TokenType::GreaterThan || op == tt::TokenType::GreaterThanEqual {
        return "cmp";
    }
    return op.op_method();
}

fn fn_bounded(a: &Ast, gm: ModuleId, gp: NodeId) bool {
    if gm != a.module || a.at_const(gp).kind != NodeKind::NODE_GENERIC_PARAM {
        return true;
    }
    let bs = a.ext(gp).generic_param.bounds;
    for i in 0..bs.len {
        if a.at_const(a.list(bs)[i as usize]).kind == NodeKind::NODE_FUNCTION_TYPE {
            return true;
        }
    }
    for w in 0..a.where_bounds.len() {
        let wp = a.at_const(a.where_bounds.at(w).pred).as_data.where_predicate;
        if a.resolution_def(wp.ty).node != gp {
            continue;
        }
        for i in 0..wp.bounds.len {
            if a.at_const(a.list(wp.bounds)[i as usize]).kind == NodeKind::NODE_FUNCTION_TYPE {
                return true;
            }
        }
    }
    return false;
}

// Whole-package coroutine and cancellation call graph assembled in `reach_solve`.
// Maps every `(module, node)` declaration to a dense id (`ix`) and propagates reachability from
// `launch`/runtime entry points, interface dispatch (CHA), and function-pointer escapes (`esc`).
struct CoGraph {
    pub(package) start: Vector<u32>,
    pub(package) span: Vector<u64>,
    pub(package) parent: Vector<u32>,
    pub(package) lim: Vector<u32>,
    pub(package) dmod: Vector<u32>,
    pub(package) node: Vector<u32>,
    pub(package) closure: Vector<u8>,
    pub(package) need: Vector<u64>,
    pub(package) ix: Vector<u32>,
    pub(package) ix_start: Vector<usize>,
    pub(package) nb: Vector<usize>,
    pub(package) on: Vector<u8>,
    pub(package) marked: Vector<u8>,
    pub(package) queue: Vector<u32>,
    pub(package) spans: Vector<Vector<u64>>,
    pub(package) esc: Vector<u32>,
    pub(package) in_esc: Vector<u8>,
    pub(package) escaped: bool,
    pub(package) stdm: Vector<u8>,
    pub(package) ureach: Vector<u8>,
    pub(package) inst: Vector<Vector<u64>>,
}

extend CoGraph {
    const fn decl_of(self: &Self, m: ModuleId, n: NodeId) u32 {
        let mut k = n as usize;
        if (n & NODE_BODY) != 0 {
            k = self.nb[m as usize] + (n & NODE_BODY_MASK) as usize;
        }
        if k >= self.ix_start[m as usize + 1] - self.ix_start[m as usize] {
            return CO_NONE;
        }
        let v = self.ix[self.ix_start[m as usize] + k];
        if v == 0 {
            return CO_NONE;
        }
        return v - 1;
    }

    const fn module_of(self: &Self, d: u32) usize {
        return self.dmod[d as usize] as usize;
    }

    pub(module) fn mark(self: &mut Self, d: u32) {
        if self.marked[d as usize] != 0 {
            return;
        }
        self.marked.set(d as usize, 1);
        let m = self.module_of(d);
        if self.stdm[m] == 0 || self.stdm[m] == 1 && self.ureach[d as usize] != 0 {
            self.spans.index_mut(m).push(self.span[d as usize]);
        }
        if self.stdm[m] == 1 && self.ureach[d as usize] == 1 {
            self.inst.index_mut(m).push(self.span[d as usize]);
        }
        if self.on[d as usize] == 0 {
            self.on.set(d as usize, 1);
            self.queue.push(d);
        }
    }

    fn escape(self: &mut Self) {
        if self.escaped {
            return;
        }
        self.escaped = true;
        for i in 0..self.esc.len() {
            self.mark(self.esc[i]);
        }
    }

    fn add_esc(self: &mut Self, d: u32) {
        if self.in_esc[d as usize] == 0 {
            self.in_esc.set(d as usize, 1);
            self.esc.push(d);
        }
    }
}

const CO_TGT_ESC: u64 = 0xFFFFFFFFFFFFFFFFu64;
const CO_TGT_OP: u64 = 1u64 << 63;

const CO_PAR_BAD: u8 = 1;
const CO_DYN: u8 = 2;

const fn def_key(d: DefId) u64 {
    return d.module as u64 << 32 | d.node as u64;
}

// Deterministic structural sort key for publishing provisional (`TYPE_PROV`) types into `Package.tt`.
// Sorting by `w[0..11]` before insertion guarantees identical `TypeId` assignment regardless of
// parallel worker completion order (preserving gen-1 == gen-2 fixpoint identity).
struct PubKey {
    pub(package) w: [u64; 11],
    pub(package) idx: u32,
    pub(package) rec: Ty,
}

const fn pub_key_cmp(a: &PubKey, b: &PubKey) i32 {
    for i in 0..11 {
        let x = a.w[i];
        let y = b.w[i];
        if x != y {
            return pick(x < y, -1, 1);
        }
    }
    return 0;
}

const fn pub_child_ids(batch: &TypePool, b: usize, out: &mut [u32; 10]) usize {
    let y = batch.at(b);
    let k = y.kind;
    let mut n: usize = 0;
    let mut raw: [TypeId; 10] = [[0] = 0];
    let mut nr: usize = 0;
    if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        raw[nr] = y.as_data.elem;
        nr += 1;
    } else if y.arr_like() {
        raw[nr] = y.as_data.arr.elem;
        nr += 1;
        if y.arr_sym() {
            raw[nr] = y.as_data.arr.len;
            nr += 1;
        }
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        raw[nr] = y.as_data.proj.owner;
        nr += 1;
    } else if k == TypeKind::TYPE_PATTERN {
        raw[nr] = y.as_data.arr.elem;
        raw[nr + 1] = y.as_data.arr.len;
        nr += 2;
    } else if y.rec() != NO_REC && (y.rec() & TYPE_PROV) != 0 {
        let it = batch.instance((y.rec() & TYPE_PROV_MASK) as usize);
        for q in 0..it.n {
            raw[nr] = it.args[q as usize];
            nr += 1;
        }
    }
    if y.has_pat() {
        raw[nr] = y.pat();
        nr += 1;
    }
    for i in 0..nr {
        let t = raw[i];
        if (t & TYPE_PROV) != 0 {
            out[n] = t & TYPE_PROV_MASK;
            n += 1;
        }
    }
    return n;
}

const fn pub_depth(batch: &TypePool, depth: &Vector<u32>, b: usize) u32 {
    let mut kids: [u32; 10] = [[0] = 0];
    let n = pub_child_ids(batch, b, &mut kids);
    let mut d: u32 = 0;
    for i in 0..n {
        d = d.max(depth[kids[i] as usize] + 1);
    }
    return d;
}

fn pub_children(batch: &TypePool, b: usize, out: &mut Vector<u32>) {
    let mut kids: [u32; 10] = [[0] = 0];
    let n = pub_child_ids(batch, b, &mut kids);
    for i in 0..n {
        out.push(kids[i]);
    }
}

const fn pub_fin(fin: &Vector<TypeId>, t: TypeId) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    return fin[(t & TYPE_PROV_MASK) as usize];
}

fn pub_final_rec(batch: &TypePool, fin: &Vector<TypeId>, ifin: &mut Vector<u32>, g: &mut TypePool, b: usize) Ty {
    let mut y = *batch.at(b);
    let k = y.kind;
    if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        y.as_data.elem = pub_fin(fin, y.as_data.elem);
    } else if y.arr_like() {
        y.as_data.arr.elem = pub_fin(fin, y.as_data.arr.elem);
        if y.arr_sym() {
            y.as_data.arr.len = pub_fin(fin, y.as_data.arr.len);
        }
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        y.as_data.proj.owner = pub_fin(fin, y.as_data.proj.owner);
    } else if k == TypeKind::TYPE_PATTERN {
        y.as_data.arr.elem = pub_fin(fin, y.as_data.arr.elem);
        y.as_data.arr.len = pub_fin(fin, y.as_data.arr.len);
    } else if y.rec() != NO_REC && (y.rec() & TYPE_PROV) != 0 {
        let bi = (y.rec() & TYPE_PROV_MASK) as usize;
        if ifin[bi] == 0xFFFFFFFFu32 {
            let mut it = *batch.instance(bi);
            for q in 0..it.n {
                it.args[q as usize] = pub_fin(fin, it.args[q as usize]);
            }
            ifin[bi] = g.insert_inst(&it);
        }
        y.set_rec(ifin[bi]);
    }
    if y.has_pat() {
        y.as_data.pat.slot = pub_fin(fin, y.pat());
    }
    return y;
}

fn pub_key(batch: &TypePool, fin: &Vector<TypeId>, ifin: &mut Vector<u32>, g: &mut TypePool, b: usize) PubKey {
    let y = pub_final_rec(batch, fin, ifin, g, b);
    let mut k = PubKey { w: [[0] = 0u64], idx: b as u32, rec: y };
    k.w[0] = y.kind as u64 << 56 | y.qualifier as u64 << 48 | y.module as u64 << 32 | y.pat() as u64;
    let kd = y.kind;
    if kd == TypeKind::TYPE_POINTER || kd == TypeKind::TYPE_REFERENCE || kd == TypeKind::TYPE_SLICE {
        k.w[1] = y.as_data.elem;
    } else if y.arr_like() || kd == TypeKind::TYPE_PATTERN {
        k.w[1] = y.as_data.arr.elem;
        k.w[2] = y.as_data.arr.len;
    } else if kd == TypeKind::TYPE_FIELD_PROJECTION {
        k.w[1] = y.as_data.proj.owner;
        k.w[2] = y.as_data.proj.binder;
    } else if y.rec() != NO_REC {
        let it = g.instance(y.rec() as usize);
        k.w[1] = it.module as u64 << 40 | it.decl as u64 << 8 | it.n as u64;
        for q in 0..it.n {
            k.w[2 + q as usize] = it.args[q as usize];
        }
        k.w[10] = if y.fn_inst() {
            y.as_data.fnp.decl
        } else {
            it.lts
        };
    } else if kd == TypeKind::TYPE_CONST {
        k.w[1] = y.as_data.value as u64;
    } else {
        k.w[1] = y.as_data.decl;
    }
    return k;
}

fn pub_child(map: &Vector<TypeId>, t: TypeId, i: usize) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    let pi = (t & TYPE_PROV_MASK) as usize;
    if pi >= i || pi >= map.len() {
        eprintln("fatal: provisional type {} references a later or foreign provisional type {}", i, pi);
        unsafe stdlib::exit(1);
    }
    return map[pi];
}

extend Package {
    const fn clin_less(self: &Self, x: u64, y: u64) bool {
        let a = self.modules[(x >> 32) as usize].ast.get_ref().pool.const_lin_at((x & 0xFFFFFFFFu64) as usize);
        let b = self.modules[(y >> 32) as usize].ast.get_ref().pool.const_lin_at((y & 0xFFFFFFFFu64) as usize);
        if a.k != b.k {
            return a.k < b.k;
        }
        if a.n != b.n {
            return a.n < b.n;
        }
        if a.div != b.div {
            return a.div < b.div;
        }
        if a.ty != b.ty {
            return a.ty as u8 < b.ty as u8;
        }
        if a.to != b.to {
            return a.to as u8 < b.to as u8;
        }
        for i in 0..a.n {
            let pa = a.p[i as usize];
            let pb = b.p[i as usize];
            if pa.module != pb.module {
                return pa.module < pb.module;
            }
            if pa.node != pb.node {
                return pa.node < pb.node;
            }
            if a.c[i as usize] != b.c[i as usize] {
                return a.c[i as usize] < b.c[i as usize];
            }
        }
        return false;
    }

    /// Merge every module's local type pool into `Package.tt` and populate `pub_map` remappings.
    pub(package) fn publish_types(self: &mut Self) {
        let n = self.modules.len();
        self.ensure_index();
        self.pub_map.clear();
        let mut batch = TypePool::new();
        let mut bmaps = Vector::<Vector<TypeId>>::new();
        let mut bimaps = Vector::<Vector<u32>>::new();
        let mut cpre = Vector::<Vector<u32>>::new();
        {
            let mut refs = Vector::<u64>::new();
            for m in 0..n {
                let mut cmap = Vector::<u32>::new();
                if self.modules[m].has_ast && self.modules[m].ast.get_ref().gt.p != null {
                    let a = self.modules[m].ast.get_ref();
                    for pi in 0..a.pool.nclin() {
                        cmap.push(0xFFFFFFFFu32);
                        refs.push(m as u64 << 32 | pi as u64);
                    }
                }
                cpre.push(cmap);
            }
            for i in 1..refs.len() {
                let v = refs[i];
                let mut j = i;
                while j > 0 && self.clin_less(v, refs[j - 1]) {
                    refs.set(j, refs[j - 1]);
                    j -= 1;
                }
                refs.set(j, v);
            }
            let g = self.tt.deref_mut().get_mut();
            for i in 0..refs.len() {
                let m = (refs[i] >> 32) as usize;
                let pi = (refs[i] & 0xFFFFFFFFu64) as usize;
                let ci = g.insert_clin(self.modules[m].ast.get_ref().pool.const_lin_at(pi));
                cpre.index_mut(m).set(pi, ci);
            }
        }
        {
            for m in 0..n {
                let mut map = Vector::<TypeId>::new();
                let mut imap = Vector::<u32>::new();
                let cmap = replace(cpre.index_mut(m), Vector::<u32>::new());
                if self.modules[m].has_ast && self.modules[m].ast.get_ref().gt.p != null {
                    let a = self.modules[m].ast.get_mut();
                    let np = a.pool.len();
                    map.reserve(np);
                    for _ in 0..a.pool.ninst() {
                        imap.push(0xFFFFFFFFu32);
                    }
                    for i in 0..np {
                        let mut y = *a.pool.at(i);
                        let k = y.kind;
                        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
                            y.as_data.elem = pub_child(&map, y.as_data.elem, i);
                        } else if y.arr_like() {
                            y.as_data.arr.elem = pub_child(&map, y.as_data.arr.elem, i);
                            if y.arr_sym() {
                                y.as_data.arr.len = pub_child(&map, y.as_data.arr.len, i);
                            }
                        } else if k == TypeKind::TYPE_FIELD_PROJECTION {
                            y.as_data.proj.owner = pub_child(&map, y.as_data.proj.owner, i);
                        } else if k == TypeKind::TYPE_PATTERN {
                            y.as_data.arr.elem = pub_child(&map, y.as_data.arr.elem, i);
                            y.as_data.arr.len = pub_child(&map, y.as_data.arr.len, i);
                        } else if y.rec() != NO_REC {
                            let ii = y.rec();
                            if (ii & TYPE_PROV) != 0 {
                                let pi = (ii & TYPE_PROV_MASK) as usize;
                                if imap[pi] == 0xFFFFFFFFu32 {
                                    let mut it = *a.pool.instance(pi);
                                    for q in 0..it.n {
                                        it.args[q as usize] = pub_child(&map, it.args[q as usize], i);
                                    }
                                    imap[pi] = batch.insert_inst(&it) | TYPE_PROV;
                                }
                                y.set_rec(imap[pi]);
                            }
                        } else if k == TypeKind::TYPE_CONST_EXPR {
                            let ci = y.as_data.inst;
                            if (ci & TYPE_PROV) != 0 {
                                let pi = (ci & TYPE_PROV_MASK) as usize;
                                y.as_data.inst = cmap[pi];
                            }
                        }
                        if y.has_pat() {
                            y.as_data.pat.slot = pub_child(&map, y.pat(), i);
                        }
                        map.push(batch.insert_ty(y) | TYPE_PROV);
                    }
                }
                bmaps.push(map);
                bimaps.push(imap);
            }
        }
        let nb = batch.len();
        let mut depth = Vector::<u32>::new();
        let mut sig = Vector::<bool>::new();
        for b in 0..nb {
            depth.push(pub_depth(&batch, &depth, b));
            sig.push(false);
        }
        {
            let mut stack = Vector::<u32>::new();
            for k in 0..self.idx().items.len() {
                let it = *self.idx().items.at(k);
                if it.kind != ItemKind::IK_FUNCTION as u8 && it.kind != ItemKind::IK_METHOD as u8 {
                    continue;
                }
                let a = self.module_ast_const(it.module);
                if !a.valid(it.node) || a.at_const(it.node).kind != NodeKind::NODE_FUNCTION || a.gt.p == null {
                    continue;
                }
                let fd = a.ext(it.node).function;
                for pi in 0..fd.params.len + fd.returns.len {
                    let nd = if pi < fd.params.len {
                        a.list(fd.params)[pi as usize]
                    } else {
                        a.list(fd.returns)[(pi - fd.params.len) as usize]
                    };
                    let t = a.type_of(nd);
                    if (t & TYPE_PROV) != 0 {
                        stack.push(bmaps.at(it.module as usize)[(t & TYPE_PROV_MASK) as usize] & TYPE_PROV_MASK);
                    }
                }
                while stack.len() > 0 {
                    let b = stack[stack.len() - 1] as usize;
                    let _ = stack.pop();
                    if sig[b] {
                        continue;
                    }
                    sig.set(b, true);
                    pub_children(&batch, b, &mut stack);
                }
            }
        }
        let mut fin = Vector::<TypeId>::new();
        for _ in 0..nb {
            fin.push(TYPE_NONE);
        }
        let mut ifin = Vector::<u32>::new();
        for _ in 0..batch.ninst() {
            ifin.push(0xFFFFFFFFu32);
        }
        let mut maxd: u32 = 0;
        for b in 0..nb {
            if depth[b] > maxd {
                maxd = depth[b];
            }
        }
        let ngroups = 2 * (maxd as usize + 1);
        let mut groups = Vector::<Vector<u32>>::new();
        groups.resize_default(ngroups);
        for b in 0..nb {
            let cls: usize = pick(sig[b], 0, 1);
            groups.index_mut(cls * (maxd as usize + 1) + depth[b] as usize).push(b as u32);
        }
        let mut keys = Vector::<PubKey>::new();
        {
            let g = self.tt.deref_mut().get_mut();
            for gi in 0..ngroups {
                let cls = gi / (maxd as usize + 1);
                let grp = groups.at(gi);
                keys.clear();
                for q in 0..grp.len() {
                    keys.push(pub_key(&batch, &fin, &mut ifin, g, grp[q] as usize));
                }
                keys.sort_by(pub_key_cmp);
                {
                    for q in 0..keys.len() {
                        let b = keys.at(q).idx as usize;
                        let y = keys.at(q).rec;
                        let id = g.insert_ty(y);
                        fin.set(b, id);
                        while self.tt_class.len() <= id as usize {
                            self.tt_class.push(3);
                        }
                        self.tt_class[id as usize] = if self.publications == 0 {
                            cls as u8
                        } else {
                            2
                        };
                    }
                }
            }
            if g.len() as u64 > TYPE_MAX as u64 {
                eprintln("fatal: the package holds more than {} types", TYPE_MAX);
                unsafe stdlib::exit(1);
            }
        }
        for m in 0..n {
            let mut map = Vector::<TypeId>::new();
            let mut imap = Vector::<u32>::new();
            let bm = bmaps.at(m);
            for i in 0..bm.len() {
                map.push(fin[(bm[i] & TYPE_PROV_MASK) as usize]);
            }
            let bim = bimaps.at(m);
            for i in 0..bim.len() {
                let bi = bim[i];
                if bi == 0xFFFFFFFFu32 {
                    imap.push(bi);
                } else {
                    imap.push(ifin[(bi & TYPE_PROV_MASK) as usize]);
                }
            }
            if map.len() != 0 {
                self.modules[m].ast.get_mut().publish_remap(&map, &imap);
            }
            self.pub_map.push(map);
        }
        self.publications += 1;
    }

    pub(package) fn type_table_dump(self: &Self, out: &mut String) {
        let g = self.tt.deref().get_ref();
        for t in 0..g.len() {
            let y = g.at(t);
            let cls: u8 = if t < self.tt_class.len() {
                self.tt_class[t]
            } else {
                3
            };
            out.push_u64(t as u64);
            out.push_byte(b' ');
            out.push_u64(cls);
            out.push_byte(b' ');
            out.push_u64(y.kind as u64);
            out.push_byte(b' ');
            out.push_u64(y.qualifier);
            out.push_byte(b' ');
            out.push_u64(y.module);
            out.push_byte(b' ');
            let k = y.kind;
            if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
                out.push_u64(y.as_data.elem);
            } else if y.arr_like() {
                out.push_u64(y.as_data.arr.elem);
                out.push_byte(b' ');
                out.push_u64(y.as_data.arr.len);
            } else if k == TypeKind::TYPE_FIELD_PROJECTION {
                out.push_u64(y.as_data.proj.owner);
                out.push_byte(b' ');
                out.push_u64(y.as_data.proj.binder);
            } else if y.rec() != NO_REC {
                let it = g.instance(y.rec() as usize);
                out.push_str("I ");
                out.push_u64(it.module);
                out.push_byte(b' ');
                out.push_u64(it.decl);
                out.push_byte(b' ');
                out.push_u64(it.n);
                for q in 0..it.n {
                    out.push_byte(b' ');
                    out.push_u64(it.args[q as usize]);
                }
                if it.lts != 0 {
                    out.push_str(" L");
                    out.push_u64(it.lts);
                }
            } else if k == TypeKind::TYPE_CONST {
                out.push_i64(y.as_data.value);
            } else if k == TypeKind::TYPE_PATTERN {
                out.push_u64(y.as_data.arr.elem);
                out.push_byte(b' ');
                out.push_u64(y.as_data.arr.len);
            } else {
                out.push_u64(y.as_data.decl);
            }
            if y.has_pat() {
                out.push_str(" P");
                out.push_u64(y.pat());
            }
            out.push_byte(b'\n');
        }
    }

    pub(package) fn check_published(self: &Self) bool {
        for m in 0..self.modules.len() {
            if self.modules.at(m).has_ast && self.modules.at(m).ast.get_ref().has_provisional() {
                eprintln("type-validate: module {} still holds a provisional type id after publication", m);
                return false;
            }
        }
        return true;
    }

    pub(package) const fn co_on(self: &Self, m: ModuleId, osp: tok::Span) bool {
        if self.co_state != 1 {
            return true;
        }
        if m as usize >= self.co_spans.len() {
            return false;
        }
        let row = self.co_spans.at(m as usize);
        for i in 0..row.len() {
            let e = row[i];
            if (e >> 32) as u32 <= osp.start && osp.end <= (e & 0xFFFFFFFFu64) as u32 {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn co_inst_on(self: &Self, m: ModuleId, sp: tok::Span) bool {
        if m as usize >= self.co_inst.len() {
            return false;
        }
        let row = self.co_inst.at(m as usize);
        let k = sp.start as u64 << 32 | sp.end as u64;
        for i in 0..row.len() {
            if row[i] == k {
                return true;
            }
        }
        return false;
    }

    pub(package) fn reach_compute(self: &mut Self) {
        let cx = self.reach_ctx();
        let mut scans = Vector::<ReachScan>::with_capacity(self.modules.len());
        for m in 0..self.modules.len() {
            scans.push(self.co_scan(m, &cx));
        }
        self.reach_solve(&scans);
    }

    pub(package) fn reach_ctx(self: &Self) ReachCtx {
        let mut cx = ReachCtx {
            rt: false,
            ent: Vector::<u64>::new(),
            ent_p: Vector::<u32>::new(),
            acc: DefId { module: 0, node: NODE_NONE },
            req: NODE_NONE,
            tsh: NODE_NONE,
            task_mid: -1,
            bind_cur: NODE_NONE,
            tg_spawn: NODE_NONE,
        };
        let rt = self.find("std::parallel::runtime");
        if rt < 0 {
            return cx;
        }
        cx.rt = true;
        self.co_entries(&mut cx.ent, &mut cx.ent_p);
        let acc = self.glob_lookup(rt as ModuleId, "cancel_accept", false);
        cx.acc = DefId { module: acc.mid, node: acc.node };
        cx.req = self.glob_lookup(rt as ModuleId, "request_cancel", false).node;
        cx.tsh = self.glob_lookup(rt as ModuleId, "try_shutdown", false).node;
        cx.task_mid = self.find("std::parallel::task");
        if cx.task_mid >= 0 {
            let tmid = cx.task_mid as ModuleId;
            cx.bind_cur = self.co_ext_method(tmid, "CancelToken", "bind_current");
            cx.tg_spawn = self.co_ext_method(tmid, "TaskGroup", "spawn");
        }
        return cx;
    }

    fn decl_kind(self: &Self, m: usize, d: DefId) NodeKind {
        assert(d.module as usize == m || (d.node & NODE_BODY) == 0, "another module's body node is never named");
        return self.module_ast_const(d.module).at_const(d.node).kind;
    }

    /// Scan module `m` into a standalone `ReachScan` for coroutine-reachability and cancellation
    /// propagation. Read-only on `self` so workers scan modules in parallel; collects nested
    /// function/closure spans, direct/operator/deref/seq-pattern/match-view call edges, runtime
    /// entry seeds, and escaped function values.
    pub(package) fn co_scan(self: &Self, m: usize, cx: &ReachCtx) ReachScan {
        let mut s = ReachScan::new();
        if !cx.rt || !self.modules.at(m).has_ast {
            return s;
        }
        // Collect function/closure spans and candidate call/operator/function-value sites.
        let a = self.module_ast_const(m as ModuleId);
        let src = self.modules.at(m).source.as_str();
        let pth = self.modules.at(m).path.as_str();
        let spar = runtime_path(pth);
        let in_std = pth.starts_with("std::") || pth.starts_with("__std::");
        let cancel = cx.acc.node != NODE_NONE;
        let nb9 = a.nodes.len();
        let nn9 = a.nnodes();
        s.nb = nb9 as u32;
        s.nn = nn9 as u32;
        let mut dm_span = Vector::<u64>::with_capacity(nn9 / 64 + 8);
        let mut dm_node = Vector::<u32>::with_capacity(nn9 / 64 + 8);
        let mut callee = Vector::<u64>::new();
        callee.resize_default(nn9 / 64 + 1);
        let mut sites = Vector::<u32>::with_capacity(nn9 / 12 + 8);
        let mut site_named = Vector::<u8>::with_capacity(nn9 / 12 + 8);
        for k in 0..nn9 {
            let ni = Ast::nth_id_n(nb9, k);
            let n = a.at_const(ni);
            let nk = n.kind;
            if nk == NodeKind::NODE_FUNCTION || nk == NodeKind::NODE_CLOSURE {
                dm_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                dm_node.push(ni);
            } else if nk == NodeKind::NODE_FOR {
                sites.push(ni);
                site_named.push(0);
            } else if !spar && nk == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Question {
                sites.push(ni);
                site_named.push(1);
            } else if nk == NodeKind::NODE_BINARY || nk == NodeKind::NODE_ASSIGNMENT {
                if agg_op_name(a, n).len() != 0 {
                    sites.push(ni);
                    site_named.push(2);
                }
            } else if nk != NodeKind::NODE_CALL {
                if !spar && (nk == NodeKind::NODE_IDENTIFIER || nk == NodeKind::NODE_MEMBER && n.as_member().path || nk == NodeKind::NODE_GENERIC_SPECIALIZATION) {
                    let nt = a.type_of(ni);
                    if nt != TYPE_NONE && a.type_at(nt).kind == TypeKind::TYPE_FUNCTION {
                        sites.push(ni);
                        site_named.push(1);
                    }
                }
            } else {
                sites.push(ni);
                site_named.push(0);
                let mut c = n.as_data.call.callee;
                loop {
                    let ck = a.dense(c);
                    callee.set(ck / 64, callee[ck / 64] | 1u64 << (ck % 64) as u64);
                    let cn = a.at_const(c);
                    if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                        c = cn.as_data.specialization.expression;
                    } else if cn.kind == NodeKind::NODE_MEMBER {
                        c = cn.as_data.member.member;
                    } else {
                        break;
                    }
                }
            }
        }
        if cancel {
            s.c_row = dm_span.clone();
        }
        // Sort declaration spans and link each nested function/closure to its enclosing parent.
        sort_spans(&mut dm_span, &mut dm_node);
        let mut open = CO_NONE;
        let nd = dm_span.len();
        s.d_span.reserve(nd);
        s.d_parent.reserve(nd);
        s.d_node.reserve(nd);
        s.d_clo.reserve(nd);
        s.d_need.reserve(nd);
        for x in 0..nd {
            let sp = dm_span[x];
            let st = (sp >> 32) as u32;
            while open != CO_NONE && (s.d_span[open as usize] & 0xFFFFFFFFu64) as u32 <= st {
                open = s.d_parent[open as usize];
            }
            s.d_span.push(sp);
            s.d_parent.push(open);
            s.d_node.push(dm_node[x]);
            let mut clo: u8 = 0;
            if a.at_const(dm_node[x]).kind == NodeKind::NODE_CLOSURE {
                clo = 1;
            }
            s.d_clo.push(clo);
            s.d_need.push(0);
            open = x as u32;
        }
        s.s_prop.push(0);
        let nsi = sites.len();
        s.r_decl.reserve(nsi);
        s.r_tgt.reserve(nsi);
        s.r_site.reserve(nsi);
        s.r_chk.reserve(nsi);
        if cancel {
            s.c_span.reserve(nsi);
            s.c_tgt.reserve(nsi);
        }
        // Classify call sites, parameter-callback propagation (`d_need`), runtime seeds, and escapes.
        let mut hint = CO_NONE;
        for si in 0..sites.len() {
            let ni = sites[si];
            if site_named[si] == 1 {
                let ck = a.dense(ni);
                if (callee[ck / 64] >> (ck % 64) as u64 & 1u64) != 0 {
                    continue;
                }
            }
            let n = a.at_const(ni);
            if site_named[si] == 2 {
                if a.op_method.get(&ni).is_some() {
                    continue;
                }
                let d = s.decl_near(n.span, hint);
                hint = d;
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(CO_TGT_OP | fnv(agg_op_name(a, n)) & 0xFFFFFFFFu64);
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                continue;
            }
            let nk = n.kind;
            if nk == NodeKind::NODE_CALL {
                let d = s.decl_near(n.span, hint);
                hint = d;
                let cd = n.as_data.call;
                let mut t = pin_callee(a, ni, cd.callee);
                if cancel && t.node != NODE_NONE {
                    let binds_task = cx.task_mid >= 0 && t.module == cx.task_mid as ModuleId && (t.node == cx.bind_cur || t.node == cx.tg_spawn);
                    let triggers_rt = t.module == cx.acc.module && (t.node == cx.req || t.node == cx.tsh);
                    if !s.c_used && !in_std && (binds_task || triggers_rt) {
                        s.c_used = true;
                    }
                    if t.module == cx.acc.module && t.node == cx.acc.node || self.decl_kind(m, t) == NodeKind::NODE_FUNCTION {
                        s.c_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                        s.c_tgt.push(def_key(t));
                    }
                }
                if t.node != NODE_NONE {
                    let tk = self.decl_kind(m, t);
                    if tk != NodeKind::NODE_FUNCTION && tk != NodeKind::NODE_CLOSURE {
                        if tk == NodeKind::NODE_STRUCT || tk == NodeKind::NODE_ENUM || tk == NodeKind::NODE_VARIANT || tk == NodeKind::NODE_TYPE_ALIAS {
                            continue;
                        }
                        t = DefId { module: 0, node: NODE_NONE };
                    }
                }
                if t.node == NODE_NONE {
                    if a.is_free_call(ni, src) {
                        continue;
                    }
                    if d == CO_NONE {
                        continue;
                    }
                    let cn = named_node(a, cd.callee);
                    if a.at_const(cn).kind == NodeKind::NODE_IDENTIFIER && a.resolution_def(cn).node == NODE_NONE {
                        continue;
                    }
                    let pr = a.resolution_def(cd.callee);
                    if s.d_clo[d as usize] == 0 && pr.node != NODE_NONE && pr.module == m as ModuleId && a.at_const(
                        pr.node,
                    ).kind == NodeKind::NODE_PARAMETER {
                        let pi = param_index(a, s.d_node[d as usize], pr.node);
                        if pi >= 0 && pi < 64 {
                            s.d_need.set(d as usize, s.d_need[d as usize] | 1u64 << pi as u64);
                            continue;
                        }
                    }
                    if spar {
                        continue;
                    }
                    s.r_decl.push(d);
                    s.r_tgt.push(CO_TGT_ESC);
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                    continue;
                }
                let tpar = self.modules.at(t.module as usize).path.as_str().starts_with("std::parallel");
                if !spar && tpar {
                    let tk = def_key(t);
                    for e in 0..cx.ent.len() {
                        if cx.ent[e] != tk {
                            continue;
                        }
                        let arg = site_arg(a, ni, cx.ent_p[e]);
                        let an = if arg != NODE_NONE {
                            named_node(a, arg)
                        } else {
                            NODE_NONE
                        };
                        if an != NODE_NONE && a.at_const(an).kind == NodeKind::NODE_CLOSURE {
                            s.seeds.push(def_key(DefId { module: m as ModuleId, node: an }));
                        } else if an != NODE_NONE && named_decl(a, an).node != NODE_NONE {
                            s.seeds.push(def_key(named_decl(a, an)));
                        } else {
                            s.seeds.push(CO_TGT_ESC);
                        }
                    }
                }
                if d != CO_NONE {
                    self.co_site(&mut s, a, m, ni, d, spar, in_std, tpar);
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(t));
                    s.r_site.push(s.s_bad.len() as u32 - 1);
                    s.r_chk.push(1);
                }
                continue;
            }
            let mut t = DefId { module: 0, node: NODE_NONE };
            if nk == NodeKind::NODE_FOR {
                switch a.call_info_of(ni) {
                    Some(v) => {
                        t = DefId { module: (v >> 40) as ModuleId, node: (v >> 8 & 0xFFFFFFFFu64) as NodeId };
                        if cancel {
                            s.c_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                            s.c_tgt.push(def_key(t));
                        }
                    },
                    _ => {},
                }
            } else {
                let r = a.resolution_def(ni);
                if r.node != NODE_NONE && self.decl_kind(m, r) == NodeKind::NODE_FUNCTION && !(r.module == m as ModuleId && a.ext_name(
                    r.node,
                ) == ni) {
                    if cancel && !s.c_used && !in_std {
                        let binds_task = cx.task_mid >= 0 && r.module == cx.task_mid as ModuleId && (r.node == cx.bind_cur || r.node == cx.tg_spawn);
                        let triggers_rt = r.module == cx.acc.module && (r.node == cx.req || r.node == cx.tsh);
                        if binds_task || triggers_rt {
                            s.c_used = true;
                        }
                    }
                    t = r;
                    s.esc.push(def_key(r));
                }
            }
            if t.node == NODE_NONE {
                continue;
            }
            let d = s.decl_near(n.span, hint);
            hint = d;
            if d != CO_NONE {
                s.r_decl.push(d);
                s.r_tgt.push(def_key(t));
                s.r_site.push(CO_NONE);
                s.r_chk.push(0);
            }
        }
        // Append implicit operator, `Deref`, `SeqPattern`, and `MatchView` method call edges.
        if a.op_method.len() != 0 {
            let mut opn = Vector::<u32>::new();
            let mut ki = a.op_method.keys();
            loop {
                switch ki.next() {
                    Some(k) => {
                        opn.push(*k);
                    },
                    _ => {
                        break;
                    },
                }
            }
            opn.sort();
            for i in 0..opn.len() {
                let v = *a.op_method.get(&opn[i]).unwrap();
                let osp = a.at_const(opn[i]).span;
                let d = s.decl_at(osp);
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(v);
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(osp.start as u64 << 32 | osp.end as u64);
                    s.c_tgt.push(v);
                }
            }
        }
        for i in 0..a.deref_uses.len() {
            let du = a.deref_uses.at(i);
            let dsp = a.at_const(du.node).span;
            let d = s.decl_at(dsp);
            for k in 0..du.n {
                let dm = du.method[k as usize];
                if dm.node == NODE_NONE {
                    continue;
                }
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(dm));
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(dsp.start as u64 << 32 | dsp.end as u64);
                    s.c_tgt.push(def_key(dm));
                }
            }
        }
        for i in 0..a.seq_pats.len() {
            let spu = a.seq_pats.at(i);
            let ssp = a.at_const(spu.node).span;
            let d = s.decl_at(ssp);
            let mds: [DefId; 3] = [spu.len_md, spu.index_md, spu.range_md];
            for k in 0..3 {
                let dm = mds[k];
                if dm.node == NODE_NONE {
                    continue;
                }
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(dm));
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(ssp.start as u64 << 32 | ssp.end as u64);
                    s.c_tgt.push(def_key(dm));
                }
            }
        }
        for i in 0..a.match_views.len() {
            let mvu = a.match_views.at(i);
            let msp = a.at_const(mvu.node).span;
            let d = s.decl_at(msp);
            if mvu.view_md.node != NODE_NONE {
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(mvu.view_md));
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(msp.start as u64 << 32 | msp.end as u64);
                    s.c_tgt.push(def_key(mvu.view_md));
                }
            }
        }
        return s;
    }

    fn co_site(
        self: &Self,
        s: &mut ReachScan,
        a: &Ast,
        m: usize,
        ni: NodeId,
        d: u32,
        spar: bool,
        in_std: bool,
        tpar: bool,
    ) {
        let clo = s.d_clo[d as usize] != 0;
        let dn = s.d_node[d as usize];
        let mut bad: u64 = 0;
        let mut par: u8 = 0;
        let nargs = a.at_const(ni).as_data.call.args.len;
        for p in 0..64u32 {
            if p > nargs {
                break;
            }
            let arg = site_arg(a, ni, p);
            if arg == NODE_NONE {
                continue;
            }
            let an = named_node(a, arg);
            if !clo {
                let pr = a.resolution_def(an);
                if pr.node != NODE_NONE && pr.module == m as ModuleId && a.at_const(pr.node).kind == NodeKind::NODE_PARAMETER {
                    let q = param_index(a, dn, pr.node);
                    if q >= 0 && q < 64 {
                        s.prop.push((p << 8 | q as u32) as u16);
                    }
                }
            }
            if !spar && !self.co_arg_ok(a, m, an, clo, dn) {
                bad = bad | 1u64 << p as u64;
            }
        }
        if !spar && tpar {
            let args = a.at_const(ni).as_data.call.args;
            for j in 0..args.len {
                let arg = a.list(args)[j as usize];
                if !fn_valued(a, arg) {
                    continue;
                }
                let an = named_node(a, arg);
                if !self.co_arg_ok(a, m, an, clo, dn) {
                    par = par | CO_PAR_BAD;
                }
                let pr = a.resolution_def(an);
                if !clo && pr.node != NODE_NONE && pr.module == m as ModuleId && a.at_const(pr.node).kind == NodeKind::NODE_PARAMETER {
                    let q = param_index(a, dn, pr.node);
                    if q >= 0 && q < 64 {
                        s.d_need.set(d as usize, s.d_need[d as usize] | 1u64 << q as u64);
                    }
                }
            }
        }
        if in_std && dyn_receiver(a, ni) {
            par = par | CO_DYN;
        }
        s.s_bad.push(bad);
        s.s_par.push(par);
        s.s_prop.push(s.prop.len() as u32);
    }

    fn co_arg_ok(self: &Self, a: &Ast, m: usize, an: NodeId, clo: bool, dn: NodeId) bool {
        if a.at_const(an).kind == NodeKind::NODE_CLOSURE {
            return true;
        }
        let r = named_decl(a, an);
        if r.node == NODE_NONE {
            return false;
        }
        let rk = self.decl_kind(m, r);
        if rk == NodeKind::NODE_FUNCTION {
            return true;
        }
        return rk == NodeKind::NODE_PARAMETER && r.module == m as ModuleId && !clo && param_index(a, dn, r.node) >= 0;
    }

    /// Solve whole-package coroutine reachability (`co_spans`/`co_inst`/`co_fnv`) and cooperative
    /// cancellation propagation (`cancel_marks`/`cancel_fnv_mask`) from per-module `scans`.
    /// Runs deterministically in five stages: dense declaration indexing, CHA interface expansion,
    /// fixed-point callback-need and user-reachability propagation, BFS from coroutine spawn seeds,
    /// and reverse cancellation reachability from `cancel_accept`.
    pub(package) fn reach_solve(self: &mut Self, scans: &Vector<ReachScan>) {
        let nm = self.modules.len();
        assert(scans.len() == nm, "one reachability scan per module");
        // Reset package reachability outputs and classify user vs std vs runtime modules.
        self.co_state = 1;
        self.co_spans.truncate(0);
        self.co_spans.resize_default(nm);
        self.co_fnv.truncate(0);
        self.co_inst.truncate(0);
        self.cancel_state = 1;
        self.cancel_fnv = false;
        self.cancel_fnv_mask = 0;
        self.cancel_used = false;
        self.cancel_marks.truncate(0);
        self.cancel_marks.resize_default(nm);
        let rt = self.find("std::parallel::runtime");
        if rt < 0 {
            return;
        }
        let mut g = CoGraph {};
        for m in 0..nm {
            let pth = self.modules.at(m).path.as_str();
            let mut sm: u8 = 0;
            if runtime_path(pth) {
                sm = 2;
            } else if pth.starts_with("std::") || pth.starts_with("__std::") {
                sm = 1;
            }
            g.stdm.push(sm);
        }
        // Index all per-module declarations into flat `CoGraph` tables and build CHA dispatch edges.
        let mut total: usize = 0;
        let mut total_decls: usize = 0;
        let mut total_recs: usize = 0;
        g.ix_start.reserve(nm + 1);
        g.nb.reserve(nm);
        for m in 0..nm {
            g.ix_start.push(total);
            g.nb.push(scans.at(m).nb as usize);
            total += scans.at(m).nn as usize;
            total_decls += scans.at(m).d_span.len();
            total_recs += scans.at(m).r_decl.len();
        }
        g.ix_start.push(total);
        g.ix.resize_default(total);
        g.start.reserve(nm + 1);
        g.span.reserve(total_decls);
        g.parent.reserve(total_decls);
        g.lim.reserve(total_decls);
        g.dmod.reserve(total_decls);
        g.node.reserve(total_decls);
        g.closure.reserve(total_decls);
        g.need.reserve(total_decls);
        for m in 0..nm {
            let sc = scans.at(m);
            let base = g.span.len() as u32;
            g.start.push(base);
            let ix0 = g.ix_start[m];
            for x in 0..sc.d_span.len() {
                g.span.push(sc.d_span[x]);
                let pa = sc.d_parent[x];
                g.parent.push(
                    if pa == CO_NONE {
                        CO_NONE
                    } else {
                        base + pa
                    },
                );
                g.lim.push(base + sc.d_span.len() as u32);
                g.dmod.push(m as u32);
                let dn = sc.d_node[x];
                g.node.push(dn);
                g.closure.push(sc.d_clo[x]);
                g.need.push(sc.d_need[x]);
                let k = if (dn & NODE_BODY) != 0 {
                    sc.nb as usize + (dn & NODE_BODY_MASK) as usize
                } else {
                    dn as usize
                };
                g.ix.set(ix0 + k, base + x as u32 + 1);
            }
        }
        g.start.push(g.span.len() as u32);
        let nd = g.span.len();
        g.on.resize_default(nd);
        g.marked.resize_default(nd);
        g.in_esc.resize_default(nd);
        g.ureach.resize_default(nd);
        g.spans.resize_default(nm);
        g.inst.resize_default(nm);
        for d in 0..nd {
            if g.closure[d] != 0 {
                g.add_esc(d as u32);
            }
        }
        let mut ifm = Vector::<u64>::new();
        let mut imp = Vector::<u64>::new();
        let mut defs = Vector::<u64>::new();
        self.co_dispatch(&mut ifm, &mut imp, &mut defs);
        let mut ifs = ifm.clone();
        ifs.sort();
        let mut cha_n: usize = 0;
        for i in 0..ifm.len() {
            let h = ifm[i] >> 32;
            let mut l: usize = 0;
            let mut hi = imp.len();
            while l < hi {
                let mid = (l + hi) / 2;
                if imp[mid] >> 32 < h {
                    l = mid + 1;
                } else {
                    hi = mid;
                }
            }
            while l < imp.len() && imp[l] >> 32 == h {
                cha_n += 1;
                l += 1;
            }
        }
        let rec_cap = total_recs + cha_n;
        let mut r_decl = Vector::<u32>::with_capacity(rec_cap);
        let mut r_tgt = Vector::<u32>::with_capacity(rec_cap);
        let mut r_site = Vector::<u64>::with_capacity(rec_cap);
        let mut r_chk = Vector::<u8>::with_capacity(rec_cap);
        let mut seeds = Vector::<u32>::new();
        let mut seed_esc = false;
        for m in 0..nm {
            let sc = scans.at(m);
            let base = g.start[m];
            for i in 0..sc.r_decl.len() {
                let d = base + sc.r_decl[i];
                let tk = sc.r_tgt[i];
                if tk == CO_TGT_ESC {
                    r_decl.push(d);
                    r_tgt.push(CO_ESC);
                    r_site.push(CO_NO_SITE);
                    r_chk.push(0);
                    continue;
                }
                if (tk & CO_TGT_OP) != 0 {
                    let h = tk & 0xFFFFFFFFu64;
                    let mut lo: usize = 0;
                    let mut hi = ifs.len();
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        if ifs[mid] >> 32 < h {
                            lo = mid + 1;
                        } else {
                            hi = mid;
                        }
                    }
                    for j in lo..ifs.len() {
                        if ifs[j] >> 32 != h {
                            break;
                        }
                        let dm = defs[(ifs[j] & 0xFFFFFFFFu64) as usize];
                        let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
                        if md != CO_NONE {
                            r_decl.push(d);
                            r_tgt.push(md);
                            r_site.push(CO_NO_SITE);
                            r_chk.push(0);
                        }
                    }
                    continue;
                }
                let td = g.decl_of((tk >> 32) as ModuleId, (tk & 0xFFFFFFFFu64) as NodeId);
                if td == CO_NONE {
                    continue;
                }
                r_decl.push(d);
                r_tgt.push(td);
                r_site.push(
                    if sc.r_site[i] == CO_NONE {
                        CO_NO_SITE
                    } else {
                        m as u64 << 32 | sc.r_site[i] as u64
                    },
                );
                r_chk.push(sc.r_chk[i]);
            }
            for i in 0..sc.seeds.len() {
                let k = sc.seeds[i];
                let sd = if k == CO_TGT_ESC {
                    CO_NONE
                } else {
                    g.decl_of((k >> 32) as ModuleId, (k & 0xFFFFFFFFu64) as NodeId)
                };
                if sd != CO_NONE {
                    seeds.push(sd);
                } else {
                    seed_esc = true;
                }
            }
            for i in 0..sc.esc.len() {
                let k = sc.esc[i];
                let rd = g.decl_of((k >> 32) as ModuleId, (k & 0xFFFFFFFFu64) as NodeId);
                if rd != CO_NONE {
                    g.add_esc(rd);
                }
            }
        }
        let free_h = fnv("free") & 0xFFFFFFFFu64;
        let mut frees = Vector::<u32>::new();
        for i in 0..imp.len() {
            if imp[i] >> 32 == free_h {
                let df = defs[(imp[i] & 0xFFFFFFFFu64) as usize];
                let fd = g.decl_of((df >> 32) as ModuleId, (df & 0xFFFFFFFFu64) as NodeId);
                if fd != CO_NONE {
                    frees.push(fd);
                }
            }
        }
        let cha0 = r_decl.len();
        for i in 0..ifm.len() {
            let h = ifm[i] >> 32;
            let mut l: usize = 0;
            let mut hi = imp.len();
            while l < hi {
                let mid = (l + hi) / 2;
                if imp[mid] >> 32 < h {
                    l = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
            while l < imp.len() && imp[l] >> 32 == h {
                let di = defs[(imp[l] & 0xFFFFFFFFu64) as usize];
                let id = g.decl_of((di >> 32) as ModuleId, (di & 0xFFFFFFFFu64) as NodeId);
                if md != CO_NONE && id != CO_NONE {
                    r_decl.push(md);
                    r_tgt.push(id);
                    r_site.push(CO_NO_SITE);
                    r_chk.push(1);
                }
                l += 1;
            }
        }
        // Build reverse CSR (`t_start`/`t_ix`) and propagate callback-parameter needs (`g.need`)
        // and std-to-user reachability tiers (`g.ureach`) to fixed point.
        let nr = r_decl.len();
        let mut t_start = Vector::<u32>::new();
        t_start.resize_default(nd + 1);
        for i in 0..nr {
            let t = r_tgt[i];
            if t != CO_ESC {
                t_start.set(t as usize + 1, t_start[t as usize + 1] + 1);
            }
        }
        for d in 0..nd {
            t_start.set(d + 1, t_start[d + 1] + t_start[d]);
        }
        let mut t_ix = Vector::<u32>::new();
        t_ix.resize_default(t_start[nd] as usize);
        let mut cur = Vector::<u32>::with_capacity(nd);
        for d in 0..nd {
            cur.push(t_start[d]);
        }
        for i in 0..nr {
            let t = r_tgt[i];
            if t != CO_ESC {
                t_ix.set(cur[t as usize] as usize, i as u32);
                cur.set(t as usize, cur[t as usize] + 1);
            }
        }
        let mut wq = Vector::<u32>::new();
        let mut inq = Vector::<u8>::new();
        inq.resize_default(nd);
        for d in 0..nd {
            if g.need[d] != 0 {
                wq.push(d as u32);
                inq.set(d, 1);
            }
        }
        let mut wi: usize = 0;
        while wi < wq.len() {
            assert(wq.len() <= nd * 65, "a decl re-enters the need list only when it gains a bit");
            let t = wq[wi] as usize;
            wi += 1;
            inq.set(t, 0);
            for k in t_start[t]..t_start[t + 1] {
                let i = t_ix[k as usize] as usize;
                let d = r_decl[i] as usize;
                let old = g.need[d];
                if i >= cha0 {
                    g.need.set(d, old | g.need[t]);
                } else if r_site[i] != CO_NO_SITE && g.closure[d] == 0 {
                    let sc = scans.at((r_site[i] >> 32) as usize);
                    let si = (r_site[i] & 0xFFFFFFFFu64) as usize;
                    for j in sc.s_prop[si]..sc.s_prop[si + 1] {
                        let pq = sc.prop[j as usize];
                        if (g.need[t] >> (pq >> 8) as u64 & 1u64) != 0 {
                            g.need.set(d, g.need[d] | 1u64 << (pq & 0xFFu16) as u64);
                        }
                    }
                }
                if g.need[d] != old && inq[d] == 0 {
                    wq.push(d as u32);
                    inq.set(d, 1);
                }
            }
        }
        let mut iface = Vector::<u8>::new();
        iface.resize_default(nd);
        for i in 0..ifm.len() {
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
            if md != CO_NONE {
                iface.set(md as usize, 1);
            }
        }
        let mut r_std = Vector::<u8>::new();
        r_std.resize_default(cha0);
        for i in 0..cha0 {
            let d = r_decl[i];
            if g.stdm[g.module_of(d)] == 0 {
                continue;
            }
            r_std.set(i, 1);
            let t = r_tgt[i];
            let mut u: u8 = 0;
            if t == CO_ESC {
                u = 2;
            } else if iface[t as usize] != 0 {
                u = 1;
                if r_site[i] != CO_NO_SITE && (scans.at((r_site[i] >> 32) as usize).s_par[(r_site[i] & 0xFFFFFFFFu64) as usize] & CO_DYN) != 0 {
                    u = 2;
                }
            }
            if u > g.ureach[d as usize] {
                g.ureach.set(d as usize, u);
            }
        }
        for d in 0..nd {
            if g.need[d] != 0 {
                g.ureach.set(d, 2);
            }
        }
        wq.truncate(0);
        wi = 0;
        for d in 0..nd {
            if g.ureach[d] != 0 {
                wq.push(d as u32);
                inq.set(d, 1);
            }
        }
        while wi < wq.len() {
            assert(wq.len() <= nd * 3, "a decl re-enters the user-reach list only when its level rises");
            let t = wq[wi] as usize;
            wi += 1;
            inq.set(t, 0);
            for k in t_start[t]..t_start[t + 1] {
                let i = t_ix[k as usize] as usize;
                let d = r_decl[i] as usize;
                if i < cha0 && r_std[i] != 0 && g.ureach[t] > g.ureach[d] {
                    g.ureach.set(d, g.ureach[t]);
                    if inq[d] == 0 {
                        wq.push(d as u32);
                        inq.set(d, 1);
                    }
                }
            }
        }
        // Build forward CSR (`r_start`/`r_ix`) and BFS from coroutine seeds, marking escapes when
        // indirect or unanalyzed callbacks can invoke user closures.
        let mut r_start = Vector::<u32>::new();
        r_start.resize_default(nd + 1);
        for i in 0..nr {
            let d = r_decl[i] as usize;
            r_start.set(d + 1, r_start[d + 1] + 1);
        }
        for d in 0..nd {
            r_start.set(d + 1, r_start[d + 1] + r_start[d]);
        }
        let mut r_ix = t_ix;
        r_ix.truncate(0);
        r_ix.resize_default(nr);
        cur.truncate(0);
        for d in 0..nd {
            cur.push(r_start[d]);
        }
        for i in 0..nr {
            let d = r_decl[i] as usize;
            r_ix.set(cur[d] as usize, i as u32);
            cur.set(d, cur[d] + 1);
        }
        if seeds.len() != 0 || seed_esc {
            for i in 0..frees.len() {
                g.mark(frees[i]);
            }
        }
        for si in 0..seeds.len() {
            if g.need[seeds[si] as usize] != 0 {
                g.escape();
            }
            g.mark(seeds[si]);
        }
        if seed_esc {
            g.escape();
        }
        let mut qi: usize = 0;
        while qi < g.queue.len() {
            let d = g.queue[qi] as usize;
            qi += 1;
            let dend = (g.span[d] & 0xFFFFFFFFu64) as u32;
            let mut k = d + 1;
            while k < g.lim[d] as usize && (g.span[k] >> 32) as u32 < dend {
                if g.on[k] == 0 {
                    g.on.set(k, 1);
                    g.queue.push(k as u32);
                }
                k += 1;
            }
            for ri in r_start[d]..r_start[d + 1] {
                let i = r_ix[ri as usize] as usize;
                let t = r_tgt[i];
                if t == CO_ESC {
                    g.escape();
                    continue;
                }
                let site = r_site[i];
                let sp = if site != CO_NO_SITE {
                    scans.at((site >> 32) as usize).s_par[(site & 0xFFFFFFFFu64) as usize]
                } else {
                    0u8
                };
                if g.need[t as usize] != 0 && !g.escaped {
                    if r_chk[i] == 0 {
                        g.escape();
                    } else if site != CO_NO_SITE && (scans.at((site >> 32) as usize).s_bad[(site & 0xFFFFFFFFu64) as usize] & g.need[t as usize]) != 0 {
                        g.escape();
                    }
                }
                if !g.escaped && site != CO_NO_SITE && g.stdm[g.module_of(t)] == 2 && (sp & CO_PAR_BAD) != 0 {
                    g.escape();
                }
                g.mark(t);
            }
        }
        let mut seeded = Vector::<u8>::new();
        seeded.resize_default(nd);
        for si in 0..seeds.len() {
            seeded.set(seeds[si] as usize, 1);
        }
        let mut fnv = Vector::<u32>::new();
        for i in 0..g.esc.len() {
            let e = g.esc[i];
            if g.closure[e as usize] == 0 || seeded[e as usize] == 0 {
                self.co_fnv.push(g.module_of(e) as u64 << 32 | g.node[e as usize] as u64);
                fnv.push(e);
            }
        }
        self.co_spans = replace(&mut g.spans, Vector::<Vector<u64>>::new());
        self.co_inst = replace(&mut g.inst, Vector::<Vector<u64>>::new());
        // Reverse-propagate `cancel_accept` reachability into `cancel_marks` and compute the
        // arity/return-shape bitmask (`cancel_fnv_mask`) for escaped cancellable function values.
        let acc = self.glob_lookup(rt as ModuleId, "cancel_accept", false);
        if acc.node == NODE_NONE {
            return;
        }
        let mut c_cap: usize = cha_n;
        for m in 0..nm {
            c_cap += scans.at(m).c_span.len();
        }
        let mut rec_m = Vector::<u32>::with_capacity(c_cap);
        let mut rec_span = Vector::<u64>::with_capacity(c_cap);
        let mut rec_t = Vector::<u64>::with_capacity(c_cap);
        for m in 0..nm {
            let sc = scans.at(m);
            self.cancel_used = self.cancel_used || sc.c_used;
            for i in 0..sc.c_span.len() {
                rec_m.push(m as u32);
                rec_span.push(sc.c_span[i]);
                rec_t.push(sc.c_tgt[i]);
            }
        }
        for i in 0..ifm.len() {
            let h = ifm[i] >> 32;
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let msp = self.module_ast_const((dm >> 32) as ModuleId).at_const((dm & 0xFFFFFFFFu64) as NodeId).span;
            let mut l: usize = 0;
            let mut hi = imp.len();
            while l < hi {
                let mid = (l + hi) / 2;
                if imp[mid] >> 32 < h {
                    l = mid + 1;
                } else {
                    hi = mid;
                }
            }
            while l < imp.len() && imp[l] >> 32 == h {
                rec_m.push((dm >> 32) as u32);
                rec_span.push(msp.start as u64 << 32 | msp.end as u64);
                rec_t.push(defs[(imp[l] & 0xFFFFFFFFu64) as usize]);
                l += 1;
            }
        }
        let mut fired = Vector::<u8>::new();
        fired.resize_default(rec_m.len());
        let acck = acc.mid as u64 << 32 | acc.node as u64;
        let mut changed = true;
        while changed {
            changed = false;
            for i in 0..rec_m.len() {
                if fired[i] != 0 {
                    continue;
                }
                let tk = rec_t[i];
                if tk != acck {
                    let tm = (tk >> 32) as ModuleId;
                    let td = g.decl_of(tm, (tk & 0xFFFFFFFFu64) as NodeId);
                    if td == CO_NONE || !self.cancel_marks.at(tm as usize).contains(&g.span[td as usize]) {
                        continue;
                    }
                }
                fired.set(i, 1);
                let m = rec_m[i] as usize;
                let cs = (rec_span[i] >> 32) as u32;
                let ce = (rec_span[i] & 0xFFFFFFFFu64) as u32;
                let row = &scans.at(m).c_row;
                for di in 0..row.len() {
                    let e = *row.at(di);
                    if (e >> 32) as u32 <= cs && ce <= (e & 0xFFFFFFFFu64) as u32 {
                        if !self.cancel_marks.at(m).contains(&e) {
                            self.cancel_marks.index_mut(m).insert(e);
                            changed = true;
                        }
                    }
                }
            }
        }
        for i in 0..fnv.len() {
            let e = fnv[i] as usize;
            let em = g.module_of(e as u32);
            if self.cancel_marks.at(em).contains(&g.span[e]) {
                self.cancel_fnv = true;
                let ea = self.module_ast_const(em as ModuleId);
                let en = g.node[e];
                let nk = ea.at_const(en).kind;
                if nk == NodeKind::NODE_FUNCTION {
                    let fd = ea.ext(en).function;
                    if fd.is_variadic() || fd.params.len >= 31 {
                        self.cancel_fnv_mask = ~0u64;
                    } else {
                        let ar = fd.params.len as u64;
                        if fd.returns.len == 0 {
                            self.cancel_fnv_mask |= 1u64 << ar;
                        } else if fd.returns.len > 1 {
                            self.cancel_fnv_mask |= 1u64 << 32 + ar;
                        } else {
                            let rty = ea.type_of(ea.list(fd.returns)[0]);
                            if rty == Ast::builtin(BuiltinType::BT_VOID) {
                                self.cancel_fnv_mask |= 1u64 << ar;
                            } else if rty != TYPE_NONE && rty != TYPE_ERROR {
                                let rk = ea.type_at(rty).kind;
                                if rk != TypeKind::TYPE_GENERIC && rk != TypeKind::TYPE_ASSOC && rk != TypeKind::TYPE_FIELD_PROJECTION {
                                    self.cancel_fnv_mask |= 1u64 << 32 + ar;
                                } else {
                                    self.cancel_fnv_mask |= 1u64 << ar | 1u64 << 32 + ar;
                                }
                            } else {
                                self.cancel_fnv_mask |= 1u64 << ar | 1u64 << 32 + ar;
                            }
                        }
                    }
                } else if nk == NodeKind::NODE_CLOSURE {
                    let ar = ea.ext(en).closure.params.len as u64;
                    if ar >= 31 {
                        self.cancel_fnv_mask = ~0u64;
                    } else {
                        self.cancel_fnv_mask |= 1u64 << ar | 1u64 << 32 + ar;
                    }
                } else {
                    self.cancel_fnv_mask = ~0u64;
                }
            }
        }
    }

    fn co_ext_method(self: &Self, mid: ModuleId, ty_name: str, method_name: str) NodeId {
        let ty = self.glob_lookup(mid, ty_name, true);
        if ty.node == NODE_NONE || ty.mid != mid {
            return NODE_NONE;
        }
        let a = self.module_ast_const(mid);
        let src = self.source_of(mid as usize);
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let it = a.list(items)[i as usize];
            let n = a.at_const(it);
            if n.kind != NodeKind::NODE_EXTEND || a.ext(it).extend_def.interface_type != NODE_NONE {
                continue;
            }
            let tr = a.resolution_def(a.ext(it).extend_def.target_type);
            if tr.node != ty.node || tr.module != mid {
                continue;
            }
            let ms = a.ext(it).extend_def.items;
            for j in 0..ms.len {
                let f = a.list(ms)[j as usize];
                if a.at_const(f).kind == NodeKind::NODE_FUNCTION && fn_name(a, src, f) == method_name {
                    return f;
                }
            }
        }
        return NODE_NONE;
    }

    fn co_entries(self: &Self, out: &mut Vector<u64>, par: &mut Vector<u32>) {
        for e in 0..CO_ENTRY_N {
            let mi = self.find(CO_ENTRY_MOD[e]);
            if mi < 0 {
                continue;
            }
            let mid = mi as ModuleId;
            if CO_ENTRY_TYPE[e].len() == 0 {
                let h = self.glob_lookup(mid, CO_ENTRY_FN[e], false);
                if h.node != NODE_NONE && h.mid == mid {
                    out.push(mid as u64 << 32 | h.node as u64);
                    par.push(CO_ENTRY_PARAM[e]);
                }
                continue;
            }
            let ty = self.glob_lookup(mid, CO_ENTRY_TYPE[e], true);
            if ty.node == NODE_NONE || ty.mid != mid {
                continue;
            }
            let a = self.module_ast_const(mid);
            let src = self.source_of(mid as usize);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let it = a.list(items)[i as usize];
                let n = a.at_const(it);
                if n.kind != NodeKind::NODE_EXTEND || a.ext(it).extend_def.interface_type != NODE_NONE {
                    continue;
                }
                let tr = a.resolution_def(a.ext(it).extend_def.target_type);
                if tr.node != ty.node || tr.module != mid {
                    continue;
                }
                let ms = a.ext(it).extend_def.items;
                for j in 0..ms.len {
                    let f = a.list(ms)[j as usize];
                    if a.at_const(f).kind == NodeKind::NODE_FUNCTION && fn_name(a, src, f) == CO_ENTRY_FN[e] {
                        out.push(mid as u64 << 32 | f as u64);
                        par.push(CO_ENTRY_PARAM[e]);
                    }
                }
            }
        }
    }

    fn co_dispatch(self: &Self, ifm: &mut Vector<u64>, imp: &mut Vector<u64>, defs: &mut Vector<u64>) {
        for m in 0..self.modules.len() {
            let a = self.module_ast_const(m as ModuleId);
            let src = self.source_of(m);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let n = a.at_const(a.list(items)[i as usize]);
                let mut ms = NodeList {};
                let mut conf = false;
                if n.kind == NodeKind::NODE_INTERFACE {
                    ms = a.ext(a.list(items)[i as usize]).interface_def.items;
                } else if n.kind == NodeKind::NODE_EXTEND && a.ext(a.list(items)[i as usize]).extend_def.interface_type != NODE_NONE {
                    ms = a.ext(a.list(items)[i as usize]).extend_def.items;
                    conf = true;
                } else {
                    continue;
                }
                for j in 0..ms.len {
                    let f = a.list(ms)[j as usize];
                    if a.at_const(f).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let e = (fnv(fn_name(a, src, f)) & 0xFFFFFFFFu64) << 32 | defs.len() as u64;
                    defs.push(m as u64 << 32 | f as u64);
                    if conf {
                        imp.push(e);
                    } else {
                        ifm.push(e);
                    }
                }
            }
        }
        imp.sort();
    }

    pub(package) fn cancel_on(self: &Self, m: ModuleId, sp: tok::Span) bool {
        if self.cancel_state != 1 {
            return false;
        }
        if m as usize >= self.cancel_marks.len() {
            return false;
        }
        return self.cancel_marks.at(m as usize).contains(&(sp.start as u64 << 32 | sp.end as u64));
    }

    pub(package) fn hydrate_closure_sources(self: &mut Self, m: usize) bool {
        if self.src_released.len() == 0 {
            return true;
        }
        if !self.hydrate_source(m) {
            return false;
        }
        for i in 0..self.modules.len() {
            if self.modules[i].prelude && i < self.src_released.len() && self.src_released[i] {
                if !self.hydrate_source(i) {
                    return false;
                }
            }
        }
        let clo = unsafe &*self.module_closure(m as ModuleId);
        let nclo = clo.len();
        let mut mods = Vector::<ModuleId>::with_capacity(nclo);
        for j in 0..nclo {
            mods.push(clo[j]);
        }
        for j in 0..mods.len() {
            let q = mods[j] as usize;
            if q < self.src_released.len() && self.src_released[q] {
                if !self.hydrate_source(q) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) fn conf_holds(self: &Self, dm: ModuleId, t: TypeId, iface: DefId, wa: []TypeId, depth: u32) bool {
        if depth > 8 || t == TYPE_NONE || iface.node == NODE_NONE {
            return true;
        }
        let ia = self.module_ast_const(iface.module);
        let inn = ia.at_const(iface.node);
        if inn.kind != NodeKind::NODE_INTERFACE {
            return true;
        }
        for marker in ["Copy", "Send", "Sync", "Free", "FnPtr"] {
            if self.is_prelude_item(iface, marker) {
                return true;
            }
        }
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let y = *da.type_at(t);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if da.targs_of(t, &mut it) {} else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.core_module;
            it.decl = self.builtin_decl(y.builtin());
        }
        if it.decl == NODE_NONE {
            return true;
        }
        let want = da.intern_dyn(iface.module, iface.node, wa, TypeQualifier::TYPE_QUAL_NONE as u8);
        let mut scan = Vector::<u64>::new();
        let mut lo: usize = 0;
        let mut hi: usize = 0;
        if self.idx().sigs_built {
            switch self.idx().conf_of.get(&skey_mix(0, iface.module as u64 << 32 | iface.node as u64)) {
                Some(v) => {
                    lo = (*v >> 32) as usize;
                    hi = (*v & 0xFFFFFFFFu64) as usize;
                },
                None => {},
            }
        } else {
            for m in 0..self.modules.len() {
                for k in self.idx().mod_exts[m] as usize..self.idx().mod_exts[m + 1] as usize {
                    let row = m as u64 << 32 | self.idx().exts[k] as u64;
                    let d = self.ext_iface(row);
                    if d.module == iface.module && d.node == iface.node {
                        scan.push(row);
                    }
                }
            }
            hi = scan.len();
        }
        let rows = if self.idx().sigs_built {
            &self.idx().confs
        } else {
            &scan
        };
        for pass in 0..2 {
            for x in lo..hi {
                let em = (rows[x] >> 32) as ModuleId;
                let ext = rows[x] as NodeId;
                let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
                let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
                let mut ln: u32 = 0;
                if self.ext_match_concrete(em, ext, pass, dm, t, &it, want, depth, &mut lp, &mut la, &mut ln) {
                    return true;
                }
            }
        }
        return false;
    }

    fn ext_match_concrete(
        self: &Self,
        em: ModuleId,
        ext: NodeId,
        pass: i32,
        dm: ModuleId,
        t: TypeId,
        it: &TyInstance,
        want: TypeId,
        depth: u32,
        lp: &mut [DefId; 8],
        la: &mut [TypeId; 8],
        ln: &mut u32,
    ) bool {
        let ea = self.module_ast_const(em);
        let ed = ea.ext_extend(ext);
        if ed.generics.len > 8 {
            return false;
        }
        let bp = ext_blanket(ea, ea.type_of(ed.target_type), ea, em, ext);
        if bp >= 0 != (pass == 1) {
            return false;
        }
        let tg = ea.resolution_def(ed.target_type);
        let dt = ea.type_of(ed.interface_type);
        if bp < 0 && (tg.module != it.module || tg.node != it.decl) || dt == TYPE_NONE {
            return false;
        }
        if bp >= 0 {
            *ln = ed.generics.len;
            for g in 0..*ln {
                lp[g as usize] = DefId { module: em, node: ea.list(ed.generics)[g as usize] };
                la[g as usize] = TYPE_NONE;
            }
            la[bp as usize] = t;
        } else if !self.ext_solve(em, ext, dm, it, lp, la, ln) {
            return false;
        }
        let mut open = false;
        for g in 0..*ln {
            open = open || la[g as usize] == TYPE_NONE;
        }
        if open && !self.lunify(em, dt, dm, want, ed.generics, la, 0) {
            return false;
        }
        let mut g = TYPE_NONE;
        if !self.ground_local(em, dt, dm, lp, la, *ln, &mut g, depth + 1) || g != want {
            return false;
        }
        return self.ext_bounds_concrete(em, ext, lp, la, *ln, dm, depth + 1);
    }

    pub(package) fn ext_bounds_concrete(
        self: &Self,
        em: ModuleId,
        ext: NodeId,
        lp: &[DefId; 8],
        la: &[TypeId; 8],
        ln: u32,
        dm: ModuleId,
        depth: u32,
    ) bool {
        let ea = self.module_ast_const(em);
        let gens = ea.ext(ext).extend_def.generics;
        let da = self.module_ast_const(dm);
        let mut g: u32 = 0;
        while g < gens.len && g < ln {
            let v = la[g as usize];
            let gp = ea.list(gens)[g as usize];
            g += 1;
            if v == TYPE_NONE || ea.ext_gparam(gp).is_const {
                continue;
            }
            let bs = ea.ext(gp).generic_param.bounds;
            for b in 0..bs.len {
                let bid = ea.list(bs)[b as usize];
                let bi = ea.resolution_def(bid);
                if bi.node == NODE_NONE {
                    continue;
                }
                let mut wa = TyInstance {};
                let bt = ea.type_of(bid);
                if bt != TYPE_NONE && ea.type_at(bt).kind == TypeKind::TYPE_DYN {
                    let mut gb = TYPE_NONE;
                    if !self.ground_local(em, bt, dm, lp, la, ln, &mut gb, depth + 1) || da.type_at(gb).kind != TypeKind::TYPE_DYN {
                        continue;
                    }
                    wa = *da.instance(da.type_at(gb).rec());
                } else if ea.at_const(bid).kind != NodeKind::NODE_TYPE_PATH || ea.at_const(bid).as_data.type_path.args.len != 0 {
                    continue;
                }
                if !self.conf_holds(dm, v, bi, wa.args[0..wa.n as usize], depth + 1) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) fn assoc_norm(self: &Self, dm: ModuleId, ai: &TyInstance, out: &mut TypeId, depth: u32) bool {
        if depth > 16 {
            return false;
        }
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let y = *da.type_at(ai.args[0]);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if da.targs_of(ai.args[0], &mut it) {} else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.core_module;
            it.decl = self.builtin_decl(y.builtin());
        }
        let ia = self.module_ast_const(ai.module);
        let iface = iface_of_member(ia, ai.decl);
        if it.decl == NODE_NONE || iface == NODE_NONE {
            return false;
        }
        let want = da.intern_dyn(ai.module, iface, ai.args[1..ai.n as usize], TypeQualifier::TYPE_QUAL_NONE as u8);
        let an = ia.at_const(ia.at_const(ai.decl).as_data.type_alias.name).as_data.name.text;
        let aname = self.source_of(ai.module as usize).slice(an.start as usize, an.end as usize);
        for pass in 0..2 {
            for xm in 0..self.modules.len() {
                if !self.modules.at(xm).has_ast {
                    continue;
                }
                let em = xm as ModuleId;
                let ea = self.module_ast_const(em);
                let items = ea.at_const(ea.root).as_data.program.items;
                for i in 0..items.len {
                    let ext = ea.list(items)[i as usize];
                    if ea.at_const(ext).kind != NodeKind::NODE_EXTEND {
                        continue;
                    }
                    let ed = ea.ext_extend(ext);
                    if ed.interface_type == NODE_NONE {
                        continue;
                    }
                    let ir = ea.resolution_def(ed.interface_type);
                    if ir.module != ai.module || ir.node != iface {
                        continue;
                    }
                    let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
                    let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
                    let mut ln: u32 = 0;
                    if !self.ext_match_concrete(
                        em,
                        ext,
                        pass,
                        dm,
                        ai.args[0],
                        &it,
                        want,
                        depth,
                        &mut lp,
                        &mut la,
                        &mut ln,
                    ) {
                        continue;
                    }
                    for j in 0..ed.items.len {
                        let hid = ea.list(ed.items)[j as usize];
                        let hn = ea.at_const(hid);
                        if hn.kind != NodeKind::NODE_TYPE_ALIAS || hn.as_data.type_alias.ty == NODE_NONE {
                            continue;
                        }
                        let hs = ea.at_const(hn.as_data.type_alias.name).as_data.name.text;
                        if self.source_of(xm).slice(hs.start as usize, hs.end as usize) != aname {
                            continue;
                        }
                        let at = ea.type_of(hn.as_data.type_alias.ty);
                        return at != TYPE_NONE && self.ground_local(em, at, dm, &lp, &la, ln, out, depth + 1);
                    }
                    return false;
                }
            }
        }
        return false;
    }

    pub(package) fn ext_solve(
        self: &Self,
        em: ModuleId,
        ext: NodeId,
        dm: ModuleId,
        it: &TyInstance,
        lp: &mut [DefId; 8],
        la: &mut [TypeId; 8],
        ln: &mut u32,
    ) bool {
        let ea = self.module_ast_const(em);
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let gens = ea.ext(ext).extend_def.generics;
        if gens.len > 8 {
            return false;
        }
        *ln = gens.len;
        for i in 0..gens.len {
            lp[i as usize] = DefId { module: em, node: ea.list(gens)[i as usize] };
            la[i as usize] = TYPE_NONE;
        }
        let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
        let free = ext_free_params(ea, pat, ea, em, ext);
        if ext_is_identity(ea, pat, ea, em, ext) {
            for i in 0..gens.len {
                if (free >> i as u64 & 1u64) != 0 {
                    continue;
                }
                if i >= it.n as u32 {
                    return false;
                }
                la[i as usize] = it.args[i as usize];
            }
            return true;
        }
        let mut pi = TyInstance {};
        let _ = ea.targs_of(pat, &mut pi);
        let np = ext_arity(ea, ext, pi.n);
        if np > it.n {
            return false;
        }
        for j in 0..np {
            let pj = pi.args[j as usize];
            let aj = it.args[j as usize];
            let x = xarg_of(ea, pj, ea, em, gens);
            if x.kind == XA_FIXED {
                if da.reintern(ea, pj) != aj {
                    return false;
                }
                continue;
            }
            let mut v = TYPE_NONE;
            if x.kind == XA_PARAM {
                v = aj;
            } else if x.kind == XA_FORM {
                let ay = *da.type_at(aj);
                let bt = self.const_param_bt(em, ea.list(gens)[x.par as usize]);
                let mut q = i128::zero();
                if ay.kind != TypeKind::TYPE_CONST || !xarg_solve(
                    &x,
                    ay.cval(),
                    bt,
                    lay::target_for(self.arch).ptr == 4,
                    &mut q,
                ) {
                    return false;
                }
                v = da.const_value(cval_bits(q), bt);
            } else {
                return false;
            }
            let prev = la[x.par as usize];
            if prev != TYPE_NONE && prev != v {
                return false;
            }
            la[x.par as usize] = v;
        }
        for i in 0..gens.len {
            if la[i as usize] == TYPE_NONE && (free >> i as u64 & 1u64) == 0 {
                return false;
            }
        }
        return true;
    }

    fn lunify(
        self: &Self,
        em: ModuleId,
        pt: TypeId,
        dm: ModuleId,
        at: TypeId,
        gens: NodeList,
        la: &mut [TypeId; 8],
        depth: u32,
    ) bool {
        if depth > 8 || pt == TYPE_NONE || at == TYPE_NONE {
            return false;
        }
        let ea = self.module_ast_const(em);
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let py = *ea.type_at(pt);
        if py.kind == TypeKind::TYPE_GENERIC && py.module == em {
            for i in 0..gens.len {
                if ea.list(gens)[i as usize] == py.as_data.decl {
                    if la[i as usize] == TYPE_NONE {
                        la[i as usize] = at;
                    }
                    return la[i as usize] == at;
                }
            }
        }
        if ea.type_concrete(pt) {
            return da.reintern(ea, pt) == at;
        }
        let ay = *da.type_at(at);
        if py.kind != ay.kind {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE || py.kind == TypeKind::TYPE_DYN {
            let pi = *ea.instance(py.as_data.inst);
            let ai = *da.instance(ay.as_data.inst);
            if pi.module != ai.module || pi.decl != ai.decl || pi.n != ai.n {
                return false;
            }
            for k in 0..pi.n {
                if !self.lunify(em, pi.args[k as usize], dm, ai.args[k as usize], gens, la, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if py.arr_like() {
            if py.kind != TypeKind::TYPE_MASK && !self.lunify(
                em,
                py.as_data.arr.elem,
                dm,
                ay.as_data.arr.elem,
                gens,
                la,
                depth + 1,
            ) {
                return false;
            }
            if py.is_vec() || py.arr_sym() && ay.arr_sym() {
                return self.lunify(em, py.as_data.arr.len, dm, ay.as_data.arr.len, gens, la, depth + 1);
            }
            if py.arr_sym() && !ay.arr_sym() {
                let ly = *ea.type_at(py.as_data.arr.len);
                if ly.kind == TypeKind::TYPE_GENERIC && ly.module == em {
                    let ct = da.const_value(ay.as_data.arr.len, self.const_param_bt(em, ly.as_data.decl));
                    return self.lunify(em, py.as_data.arr.len, dm, ct, gens, la, depth + 1);
                }
                return true;
            }
            return py.arr_sym() || py.as_data.arr.len == ay.as_data.arr.len;
        }
        if py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER || py.kind == TypeKind::TYPE_SLICE {
            return self.lunify(em, py.as_data.elem, dm, ay.as_data.elem, gens, la, depth + 1);
        }
        return false;
    }

    pub(package) fn ground_local(
        self: &Self,
        pm: ModuleId,
        t: TypeId,
        dm: ModuleId,
        lp: &[DefId; 8],
        la: &[TypeId; 8],
        ln: u32,
        out: &mut TypeId,
        depth: u32,
    ) bool {
        if depth > 16 || t == TYPE_NONE {
            return false;
        }
        let pa = self.module_ast_const(pm);
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let y = *pa.type_at(t);
        if pa.type_concrete(t) {
            *out = da.reintern(pa, t);
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..ln {
                if lp[i as usize].module == y.module && lp[i as usize].node == y.as_data.decl {
                    *out = la[i as usize];
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = *pa.const_lin_at(y.as_data.inst);
            let mut dl = ConstLin::new(l.ty);
            dl.to = l.to;
            let ptr32 = lay::target_for(self.arch).ptr == 4;
            let mut v = i128::zero();
            if !lin_subst_form(da, &l, &lp[0], &la[0], ln as i32, &mut dl, ptr32, 0) || !dl.is_concrete() || !dl.finish(
                dl.k,
                ptr32,
                &mut v,
            ) {
                return false;
            }
            *out = da.const_value(cval_bits(v), dl.to);
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.arr_like() {
            let mut e = TYPE_NONE;
            if !self.ground_local(pm, y.as_data.elem, dm, lp, la, ln, &mut e, depth + 1) {
                return false;
            }
            if y.arr_sym() {
                let mut lt = TYPE_NONE;
                if !self.ground_local(pm, y.as_data.arr.len, dm, lp, la, ln, &mut lt, depth + 1) {
                    return false;
                }
                *out = da.intern_array(y.kind, e, lt);
                return true;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            *out = da.intern_type(nt);
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_DYN || y.fn_sig() || y.fn_inst() {
            let mut it = *pa.instance(y.rec());
            if y.kind == TypeKind::TYPE_DYN && it.decl == NODE_NONE {
                return false;
            }
            for i in 0..it.n {
                let mut g = TYPE_NONE;
                if !self.ground_local(pm, it.args[i as usize], dm, lp, la, ln, &mut g, depth + 1) {
                    return false;
                }
                it.args[i as usize] = g;
            }
            if y.kind == TypeKind::TYPE_ASSOC {
                return self.assoc_norm(dm, &it, out, depth + 1);
            }
            *out = if y.fn_sig() {
                da.intern_sig_rec(&it, y.qualifier)
            } else if y.fn_inst() {
                da.intern_closure_inst(y.module, y.as_data.fnp.decl, it.decl, it.args[0..it.n as usize])
            } else if y.kind == TypeKind::TYPE_DYN {
                da.intern_dyn(it.module, it.decl, it.args[0..it.n as usize], y.qualifier)
            } else {
                da.intern_instance(it.module, it.decl, it.args[0..it.n as usize])
            };
            return true;
        }
        return false;
    }

    pub(package) fn const_param_bt(self: &Self, m: ModuleId, gp: NodeId) BuiltinType {
        let mut tm = m;
        let mut a = self.module_ast_const(m);
        let mut tn = a.ext(gp).generic_param.const_type;
        let mut hops: u32 = 0;
        while tn != NODE_NONE && hops < 8 {
            let d = a.resolution_def(tn);
            if d.node == NODE_NONE {
                let n = a.at_const(tn);
                let sp = if n.kind == NodeKind::NODE_TYPE_PATH && a.at_const(tn).as_data.type_path.parts.len == 1 {
                    a.at_const(a.list(a.at_const(tn).as_data.type_path.parts)[0]).as_data.name.text
                } else if n.kind == NodeKind::NODE_IDENTIFIER {
                    n.as_data.name.text
                } else {
                    break;
                };
                let b = bt_of_name(&self.modules[tm as usize].source, sp);
                if b >= 0 {
                    return b as BuiltinType;
                }
                break;
            }
            let b = self.builtin_of_decl(d.module, d.node);
            if b >= 0 {
                return b as BuiltinType;
            }
            tm = d.module;
            a = self.module_ast_const(d.module);
            let dn = a.at_const(d.node);
            if dn.kind == NodeKind::NODE_ENUM {
                return BT_I32;
            }
            if dn.kind != NodeKind::NODE_TYPE_ALIAS {
                break;
            }
            tn = dn.as_data.type_alias.ty;
            hops += 1;
        }
        return BT_COUNT;
    }

    pub(package) fn type_enum(self: &Self, m: ModuleId, tn: NodeId) DefId {
        let mut a = self.module_ast_const(m);
        let mut t = tn;
        let mut hops: u32 = 0;
        while t != NODE_NONE && hops < 8 {
            let d = a.resolution_def(t);
            if d.node == NODE_NONE {
                break;
            }
            a = self.module_ast_const(d.module);
            let dn = a.at_const(d.node);
            if dn.kind == NodeKind::NODE_ENUM {
                return d;
            }
            if dn.kind != NodeKind::NODE_TYPE_ALIAS {
                break;
            }
            t = dn.as_data.type_alias.ty;
            hops += 1;
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn index_modules_and_sccs(self: &Self, idx: &mut PkgIndex, from: usize, n: usize) {
        for m in from..n {
            idx.mod_items.push(idx.items.len() as u32);
            idx.name_maps.push(Map::<u64, u32>::new());
            idx.mod_imports.push(idx.imports.len() as u32);
            idx.mod_globs.push(idx.globs.len() as u32);
            idx.mod_exts.push(idx.exts.len() as u32);
            if self.modules[m].has_ast {
                self.index_module(idx, m as ModuleId);
            }
        }
        idx.mod_items.push(idx.items.len() as u32);
        idx.mod_imports.push(idx.imports.len() as u32);
        idx.mod_globs.push(idx.globs.len() as u32);
        idx.mod_exts.push(idx.exts.len() as u32);
        idx.built_mods = n as u32;
        let mut tgt = Vector::<u32>::with_capacity(idx.imports.len());
        for e in 0..idx.imports.len() {
            tgt.push(idx.imports[e]);
        }
        idx.scc_of.clear();
        let _ = gitems::condense(n, &idx.mod_imports, &tgt, &mut idx.scc_of);
    }

    fn fill_sugar_items(self: &Self) {
        let mods: []str = SI_MODULES;
        let names: []str = SI_NAMES;
        for si in 0..SI_COUNT_N {
            let mut hit = LookupHit { node: NODE_NONE, mid: 0 };
            let m = self.find(mods[si]);
            if m >= 0 {
                hit = self.glob_lookup(m as ModuleId, names[si], false);
            }
            unsafe (*self.index.get()).sugar_items.push(hit);
        }
    }

    pub(package) fn build_index(self: &Self) {
        let n = self.modules.len();
        let mut idx = PkgIndex {};
        self.index_modules_and_sccs(&mut idx, 0, n);
        self.index_pl_deps(&mut idx);
        for m in 0..n {
            if !self.modules[m].prelude {
                continue;
            }
            for it in idx.mod_items[m] as usize..idx.mod_items[m + 1] as usize {
                let im = idx.items.at(it);
                if im.owner != ITEM_NONE || im.name == SYM_NONE {
                    continue;
                }
                idx.pl_names.insert(im.name);
                if im.is_type || im.kind == ItemKind::IK_FUNCTION as u8 && self.module_ast_const(m as ModuleId).ext(
                    im.node,
                ).function.generics.len != 0 {
                    idx.pl_stems.insert(im.name);
                }
                if !vis_exported(im.vis) {
                    continue;
                }
                let key = im.name as u64 * 2u64 + if im.is_type {
                    1u64
                } else {
                    0u64
                };
                if idx.pl_map.get(&key).is_none() {
                    idx.pl_map.insert(key, im.node as u64 << 32 | m as u64);
                }
            }
        }
        self.index_shadows(&mut idx);
        let slot = unsafe &mut *self.index.get();
        *slot = idx;
        self.fill_sugar_items();
    }

    pub(package) fn index_append(self: &mut Self) {
        let n = self.modules.len();
        let from = self.idx().built_mods as usize;
        if from == n {
            return;
        }
        let _ = self.idx_mut().mod_items.pop();
        let _ = self.idx_mut().mod_imports.pop();
        let _ = self.idx_mut().mod_globs.pop();
        let _ = self.idx_mut().mod_exts.pop();
        let mut idx = replace(self.idx_mut(), PkgIndex {});
        self.index_modules_and_sccs(&mut idx, from, n);
        idx.sugar_items.clear();
        idx.sigs.clear();
        idx.sig_types.clear();
        idx.sig_of = Map::<u64, u32>::new();
        idx.confs.clear();
        idx.conf_of = Map::<u64, u64>::new();
        idx.sigs_built = false;
        idx.shadow = Set::<SymbolId>::new();
        self.index_pl_deps(&mut idx);
        self.index_shadows(&mut idx);
        *self.idx_mut() = idx;
        self.fill_sugar_items();
    }

    pub(package) const fn sugar_item(self: &Self, k: SugarItem) DefId {
        let h = self.idx().sugar_items.at(k as usize);
        return DefId { module: h.mid, node: h.node };
    }

    pub(package) fn ensure_sigs(self: &mut Self) {
        self.ensure_index();
        if self.idx().sigs_built {
            return;
        }
        self.idx_mut().sigs_built = true;
        for k in 0..self.idx().items.len() {
            let it = *self.idx().items.at(k);
            if it.kind != ItemKind::IK_FUNCTION as u8 && it.kind != ItemKind::IK_METHOD as u8 {
                continue;
            }
            let a = self.module_ast_const(it.module);
            if !a.valid(it.node) || a.at_const(it.node).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let fd = a.ext(it.node).function;
            let start = self.idx().sig_types.len() as u32;
            for pi in 0..fd.params.len {
                let pt = self.module_ast_const(it.module).type_of(
                    self.module_ast_const(it.module).list(fd.params)[pi as usize],
                );
                self.idx_mut().sig_types.push(pt);
            }
            for ri in 0..fd.returns.len {
                let rt = self.module_ast_const(it.module).type_of(
                    self.module_ast_const(it.module).list(fd.returns)[ri as usize],
                );
                self.idx_mut().sig_types.push(rt);
            }
            let at = self.idx().sigs.len() as u32;
            self.idx_mut().sig_of.insert(skey_mix(0, it.module as u64 << 32 | it.node as u64), at);
            self.idx_mut().sigs.push(
                ItemSig {
                    start: start,
                    np: fd.params.len as u16,
                    nr: fd.returns.len as u16,
                    generic: fd.generics.len != 0,
                },
            );
        }
        let mut rows = Vector::<u64>::with_capacity(self.idx().exts.len());
        let mut keys = Vector::<u64>::with_capacity(self.idx().exts.len());
        for m in 0..self.modules.len() {
            for k in self.idx().mod_exts[m] as usize..self.idx().mod_exts[m + 1] as usize {
                let row = m as u64 << 32 | self.idx().exts[k] as u64;
                let d = self.ext_iface(row);
                if d.node != NODE_NONE {
                    rows.push(row);
                    keys.push(skey_mix(0, d.module as u64 << 32 | d.node as u64));
                }
            }
        }
        let mut head = Map::<u64, u32>::new();
        let mut next = Vector::<u32>::new();
        next.resize_default(rows.len());
        let mut x = rows.len();
        while x > 0 {
            x -= 1;
            next[x] = (switch head.get(&keys[x]) {
                Some(v) => *v,
                None => CO_NONE,
            });
            head.insert(keys[x], x as u32);
        }
        self.idx_mut().confs.reserve(rows.len());
        for x in 0..rows.len() {
            if *head.get(&keys[x]).unwrap() != x as u32 {
                continue;
            }
            let lo = self.idx().confs.len() as u64;
            let mut r = x as u32;
            while r != CO_NONE {
                self.idx_mut().confs.push(rows[r as usize]);
                r = next[r as usize];
            }
            let hi = self.idx().confs.len() as u64;
            self.idx_mut().conf_of.insert(keys[x], lo << 32 | hi);
        }
    }

    pub(package) fn ext_iface(self: &Self, row: u64) DefId {
        let a = self.module_ast_const((row >> 32) as ModuleId);
        let ip = a.ext(row as NodeId).extend_def.interface_type;
        if ip == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.resolution_def(ip);
    }

    pub(package) fn sole_conformance(self: &Self, iface: DefId) u64 {
        if !self.idx().sigs_built {
            return u64::MAX;
        }
        return switch self.idx().conf_of.get(&skey_mix(0, iface.module as u64 << 32 | iface.node as u64)) {
            Some(v) => if (*v & 0xFFFFFFFFu64) - (*v >> 32) == 1 {
                self.idx().confs[(*v >> 32) as usize]
            } else {
                u64::MAX
            },
            None => u64::MAX,
        };
    }

    pub(package) const fn item_sig(self: &Self, m: ModuleId, node: NodeId) *const ItemSig {
        if let Some(i) = self.idx().sig_of.get(&skey_mix(0, m as u64 << 32 | node as u64)) {
            return self.idx().sigs.at((*i) as usize);
        }
        return null;
    }

    pub(package) const fn sig_type(self: &Self, i: u32) TypeId {
        return self.idx().sig_types[i as usize];
    }

    pub(package) fn ensure_index(self: &Self) {
        if self.idx().built_mods as usize != self.modules.len() {
            self.build_index();
        }
    }

    fn index_decl(self: &Self, idx: &mut PkgIndex, mid: ModuleId, src: str, node: NodeId, owner: ItemId) {
        let ast = self.module_ast_const(mid);
        let n = ast.at_const(node);
        let mut is_type = true;
        let mut vis = VIS_PRIVATE;
        let mut name_node = NODE_NONE;
        let mut kind = ItemKind::IK_STRUCT;
        switch n.kind {
            NODE_STRUCT | NODE_ENUM => {
                name_node = ast.ext_name(node);
                vis = ast.ext(node).aggregate.vis;
                if n.kind == NodeKind::NODE_ENUM {
                    kind = IK_ENUM;
                    let ms = ast.ext(node).aggregate.members;
                    for i in 0..ms.len {
                        let vsp = ast.at_const(ast.at_const(ast.list(ms)[i as usize]).as_data.variant.name).as_data.name.text;
                        idx.variant_names.insert(idx.syms.intern(src.slice(vsp.start as usize, vsp.end as usize)));
                    }
                }
            },
            NODE_TYPE_ALIAS => {
                name_node = n.as_data.type_alias.name;
                vis = n.as_data.type_alias.vis;
                kind = IK_TYPE_ALIAS;
            },
            NODE_INTERFACE => {
                name_node = ast.ext_name(node);
                vis = ast.ext(node).interface_def.vis;
                kind = IK_INTERFACE;
            },
            NODE_FUNCTION => {
                name_node = ast.ext_name(node);
                vis = ast.ext(node).function.vis;
                is_type = false;
                kind = pick(owner == ITEM_NONE, ItemKind::IK_FUNCTION, ItemKind::IK_METHOD);
            },
            NODE_CONST => {
                name_node = n.as_data.const_def.name;
                vis = n.as_data.const_def.vis;
                is_type = false;
                kind = pick(owner == ITEM_NONE, ItemKind::IK_CONST, ItemKind::IK_ASSOC_CONST);
            },
            _ => {},
        }
        if name_node == NODE_NONE {
            return;
        }
        let sp = ast.at_const(name_node).as_data.name.text;
        let len = sp.end - sp.start;
        let sym = idx.syms.intern(src.slice(sp.start as usize, sp.end as usize));
        let it = idx.items.len() as ItemId;
        idx.items.push(
            ItemMeta {
                module: mid,
                node: node,
                owner: owner,
                kind: kind as u8,
                name: sym,
                vis: vis,
                is_type: is_type,
                start: sp.start,
                len: len,
            },
        );
        if owner == ITEM_NONE {
            let key = sym as u64 * 4u64 + if is_type {
                2u64
            } else {
                0u64
            } + if vis_exported(vis) {
                1u64
            } else {
                0u64
            };
            let nm = &mut idx.name_maps[mid as usize];
            if nm.get(&key).is_none() {
                nm.insert(key, it);
            }
        }
    }

    fn index_pl_deps(self: &Self, idx: &mut PkgIndex) {
        let n = self.modules.len();
        let mut dep = Vector::<bool>::with_capacity(n);
        for m in 0..n {
            dep.push(
                self.modules[m].has_ast && !self.modules[m].prelude && self.modules[m].pkg == PKG_STD && !self.is_rt(
                    m as i32,
                ),
            );
        }
        let mut by = Vector::<u8>::new();
        by.resize_default(n);
        for _pass in 0..n + 1 {
            for m in 0..n {
                by.set(m, 0);
            }
            for x in 0..n {
                let from = pick(self.modules[x].prelude || dep[x], 1u8, 2u8);
                for e in idx.mod_imports[x]..idx.mod_imports[x + 1] {
                    let d = idx.imports[e as usize] as usize;
                    by.set(d, by[d] | from);
                }
            }
            let mut changed = false;
            for m in 0..n {
                if dep[m] && by[m] != 1 {
                    dep.set(m, false);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        idx.pl_dep = dep;
    }

    fn index_shadows(self: &Self, idx: &mut PkgIndex) {
        let n = self.modules.len();
        let mut user = n;
        for m in 0..n {
            if !self.modules[m].prelude && !self.is_rt(m as i32) && !idx.pl_dep[m] {
                if user != n {
                    return;
                }
                user = m;
            }
        }
        if user == n {
            return;
        }
        let ast = self.module_ast_const(user as ModuleId);
        for it in idx.mod_items[user] as usize..idx.mod_items[user + 1] as usize {
            let im = idx.items.at(it);
            if im.owner != ITEM_NONE || im.name == SYM_NONE || !idx.pl_names.contains(&im.name) {
                continue;
            }
            let d = ast.at_const(im.node);
            let ext = switch d.kind {
                NODE_FUNCTION => ast.ext(im.node).function.is_extern(),
                NODE_STRUCT | NODE_ENUM => ast.ext_agg(im.node).is_extern,
                NODE_CONST => d.as_const_def().is_extern,
                _ => false,
            };
            if !ext {
                idx.shadow.insert(im.name);
            }
        }
    }

    fn index_module(self: &Self, idx: &mut PkgIndex, mid: ModuleId) {
        let m = mid as usize;
        let src = self.modules[m].source.as_str();
        let ast = self.module_ast_const(mid);
        let items = ast.at_const(ast.root).as_data.program.items;
        let ids = ast.list(items);
        for i in 0..items.len {
            let nid = ids[i as usize];
            let n = ast.at_const(nid);
            if n.kind == NodeKind::NODE_IMPORT {
                let path = join_parts(ast, src, n.as_data.import_decl.path, "::");
                let c = self.find_in(mid, &path);
                if c >= 0 {
                    let mut dup = false;
                    let from = idx.mod_imports[m];
                    for e in from as usize..idx.imports.len() {
                        if idx.imports[e] == c as ModuleId {
                            dup = true;
                        }
                    }
                    if !dup {
                        idx.imports.push(c as ModuleId);
                    }
                    let mut gdup = !n.as_import().glob;
                    for e in idx.mod_globs[m] as usize..idx.globs.len() {
                        gdup = gdup || idx.globs[e] == c as ModuleId;
                    }
                    if !gdup {
                        idx.globs.push(c as ModuleId);
                    }
                }
            } else if n.kind == NodeKind::NODE_EXTERN_BLOCK {
                let inner = n.as_data.extern_block.items;
                for j in 0..inner.len {
                    self.index_decl(idx, mid, src, ast.list(inner)[j as usize], ITEM_NONE);
                }
            } else if n.kind == NodeKind::NODE_EXTEND {
                idx.exts.push(nid);
                let eid = idx.items.len() as ItemId;
                let esp = n.span;
                idx.items.push(
                    ItemMeta {
                        module: mid,
                        node: nid,
                        owner: ITEM_NONE,
                        kind: ItemKind::IK_EXTEND as u8,
                        name: SYM_NONE,
                        vis: VIS_PRIVATE,
                        is_type: false,
                        start: esp.start,
                        len: esp.end - esp.start,
                    },
                );
                let inner = ast.ext(nid).extend_def.items;
                for j in 0..inner.len {
                    let iid = ast.list(inner)[j as usize];
                    let ik = ast.at_const(iid).kind;
                    if ik == NodeKind::NODE_FUNCTION || ik == NodeKind::NODE_CONST {
                        self.index_decl(idx, mid, src, iid, eid);
                    }
                }
            } else {
                self.index_decl(idx, mid, src, nid, ITEM_NONE);
                if n.kind == NodeKind::NODE_ENUM {
                    let ms = ast.ext(nid).aggregate.members;
                    for k in 0..ms.len {
                        let vk = mid as u64 << 32 | ast.list(ms)[k as usize] as u64;
                        idx.variants.insert(skey_mix(0, vk), nid as u64 << 32 | k as u64);
                    }
                }
            }
        }
    }

    @always_inline
    pub(package) fn lookup(self: &Self, from: u32, mid: ModuleId, name: str, want_type: bool) NodeId {
        if !self.modules[mid as usize].has_ast {
            return NODE_NONE;
        }
        self.ensure_index();
        let s = self.idx().syms.find(name);
        if s == SYM_NONE {
            return NODE_NONE;
        }
        return self.lookup_sym(from, mid, s, want_type);
    }

    pub(package) fn lookup_own(self: &Self, mid: ModuleId, name: str, want_type: bool) NodeId {
        if !self.modules[mid as usize].has_ast {
            return NODE_NONE;
        }
        self.ensure_index();
        let s = self.idx().syms.find(name);
        if s == SYM_NONE {
            return NODE_NONE;
        }
        let key = s as u64 * 4u64 + if want_type {
            2u64
        } else {
            0u64
        };
        for e in 0..2u64 {
            if let Some(it) = self.idx().name_maps[mid as usize].get(&(key + e)) {
                return self.idx().items.at((*it) as usize).node;
            }
        }
        return NODE_NONE;
    }

    @always_inline
    pub(package) fn lookup_sym(self: &Self, from: u32, mid: ModuleId, s: SymbolId, want_type: bool) NodeId {
        let key = s as u64 * 4u64 + if want_type {
            2u64
        } else {
            0u64
        } + 1u64;
        let it = self.idx().name_maps[mid as usize].get(&key);
        if it.is_none() {
            return NODE_NONE;
        }
        let im = self.idx().items.at((*it.unwrap()) as usize);
        if !self.vis_ok(from, mid, im.vis) {
            return NODE_NONE;
        }
        return im.node;
    }

    pub(package) fn qual_lookup(self: &Self, from: u32, mid: ModuleId, s: SymbolId, want_type: bool, amb: &mut bool) LookupHit {
        let d = self.lookup_sym(from, mid, s, want_type);
        if d != NODE_NONE {
            return LookupHit { node: d, mid: mid };
        }
        let ii = self.modules[mid as usize].implicit_index;
        let mut hit = LookupHit { node: NODE_NONE, mid: 0 };
        for g in self.idx().mod_globs[mid as usize] as usize..self.idx().mod_globs[mid as usize + 1] as usize {
            let gm = self.idx().globs[g];
            let mut h = LookupHit { node: self.lookup_sym(from, gm, s, want_type), mid: gm };
            if !ii {
                self.ensure_closure(gm);
                let lst = self.clo_lists.get_ref().at(gm as usize);
                let mut i: usize = 1;
                while h.node == NODE_NONE && i < lst.len() {
                    h = LookupHit { node: self.lookup_sym(from, lst[i], s, want_type), mid: lst[i] };
                    i += 1;
                }
            }
            if h.node != NODE_NONE {
                if hit.node != NODE_NONE {
                    *amb = true;
                    break;
                }
                hit = h;
                if !ii {
                    break;
                }
            }
        }
        return hit;
    }

    pub(package) fn is_prelude_item(self: &Self, d: DefId, name: str) bool {
        let h = self.prelude_lookup(name, true);
        return h.node != NODE_NONE && d.node == h.node && d.module == h.mid;
    }

    pub(package) fn prelude_lookup(self: &Self, name: str, want_type: bool) LookupHit {
        self.ensure_index();
        let s = self.idx().syms.find(name);
        if s == SYM_NONE {
            return LookupHit { node: NODE_NONE, mid: 0 };
        }
        let lk = s as u64 * 2u64 + if want_type {
            1u64
        } else {
            0u64
        };
        return switch self.idx().pl_map.get(&lk) {
            Some(v) => LookupHit { node: (*v >> 32) as NodeId, mid: (*v & 0xFFFFFFFFu64) as ModuleId },
            None => LookupHit { node: NODE_NONE, mid: 0 },
        };
    }

    fn ensure_closure(self: &Self, mid: ModuleId) {
        let n = self.modules.len();
        let lists = unsafe &mut *self.clo_lists.get();
        let built = unsafe &mut *self.clo_built.get();
        while lists.len() < n {
            lists.push(Vector::<ModuleId>::new());
            built.push(false);
        }
        if built[mid as usize] {
            return;
        }
        let clo = self.import_closure(mid);
        let lst = &mut lists[mid as usize];
        lst.push(mid);
        for i in 0..clo.len() {
            lst.push(clo[i]);
        }
        built.set(mid as usize, true);
    }

    pub(package) fn module_closure(self: &Self, mid: ModuleId) *const Vector<ModuleId> {
        self.ensure_closure(mid);
        return self.clo_lists.get_ref().at(mid as usize);
    }

    pub(package) fn glob_lookup(self: &Self, mid: ModuleId, name: str, want_type: bool) LookupHit {
        if mid as usize >= self.modules.len() {
            return LookupHit { node: NODE_NONE, mid: 0 };
        }
        self.ensure_closure(mid);
        let lst = self.clo_lists.get_ref().at(mid as usize);
        for i in 0..lst.len() {
            let mo = lst[i];
            let d = self.lookup(FROM_ANY, mo, name, want_type);
            if d != NODE_NONE {
                return LookupHit { node: d, mid: mo };
            }
        }
        return LookupHit { node: NODE_NONE, mid: 0 };
    }

    pub(package) fn import_closure(self: &Self, mid: ModuleId) Vector<ModuleId> {
        let n = self.modules.len();
        let mut out = Vector::<ModuleId>::new();
        if mid as usize > n {
            return out;
        }
        self.ensure_index();
        let mut seen = Vector::<bool>::new();
        for s in 0..n + 1 {
            seen.push(false);
        }
        seen.set(mid as usize, true);
        let mut head: usize = 0;
        let mut cur = mid;
        let mut go = true;
        while go {
            if cur as usize < n {
                let from = self.idx().mod_imports[cur as usize] as usize;
                let to = self.idx().mod_imports[cur as usize + 1] as usize;
                for e in from..to {
                    let c = self.idx().imports[e];
                    if !seen[c as usize] {
                        seen.set(c as usize, true);
                        out.push(c);
                    }
                }
            }
            if head >= out.len() {
                go = false;
            } else {
                cur = out[head];
                head = head + 1;
            }
        }
        return out;
    }

    const fn module_is_user(self: &Self, m: ModuleId) bool {
        return m as usize >= self.modules.len() || !self.modules[m as usize].prelude;
    }

    pub(package) fn mod_refs_row(self: &Self, from: usize, row: []mut u64) {
        let n = self.modules.len();
        if !self.modules[from].has_ast {
            return;
        }
        let ra = self.modules[from].ast.get_ref();
        if !ra.resolutions.frozen() && !ra.b.resolutions.frozen() {
            let p0 = ra.resolutions.base_slice();
            for i in 0..p0.len() {
                let d = p0[i];
                let to = d.module as usize;
                if d.node != NODE_NONE && to < n {
                    row[to >> 6] = row[to >> 6] | 1u64 << (to & 63) as u64;
                }
            }
            let p1 = ra.b.resolutions.base_slice();
            for i in 0..p1.len() {
                let d = p1[i];
                let to = d.module as usize;
                if d.node != NODE_NONE && to < n {
                    row[to >> 6] = row[to >> 6] | 1u64 << (to & 63) as u64;
                }
            }
            return;
        }
        let nb = ra.nodes.len();
        for i in 0..ra.nnodes() {
            let d = ra.resolution_def(Ast::nth_id_n(nb, i));
            let to = d.module as usize;
            if d.node != NODE_NONE && to < n {
                row[to / 64] = row[to / 64] | 1u64 << (to % 64) as u64;
            }
        }
    }

    fn module_imports(self: &Self, from: ModuleId, to: ModuleId) bool {
        let n = self.modules.len();
        if from as usize >= n || !self.modules[from as usize].has_ast {
            return false;
        }
        if self.mod_refs_ready && to as usize < n {
            let word = self.mod_refs[from as usize * self.mod_refs_w + to as usize / 64];
            return (word & 1u64 << (to as usize % 64) as u64) != 0;
        }
        let ra = self.modules[from as usize].ast.get_ref();
        let nb9 = ra.nodes.len();
        let nn9 = ra.nnodes();
        for i in 0..nn9 {
            let d = ra.resolution_def(Ast::nth_id_n(nb9, i));
            if d.node != NODE_NONE && d.module == to {
                return true;
            }
        }
        return false;
    }

    fn type_user_home(self: &Self, am: ModuleId, t: TypeId) ModuleId {
        let y = *self.modules[am as usize].ast.get_ref().type_at(t);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_ARRAY {
            return self.type_user_home(am, y.as_data.elem);
        }
        if y.kind == TypeKind::TYPE_SLICE {
            return 0xFFFF;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig() {
            if self.module_is_user(y.module) {
                return y.module;
            }
            return 0xFFFF;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.modules[am as usize].ast.get_ref().instance(y.as_data.inst);
            return self.instance_home_in(am, &it);
        }
        return 0xFFFF;
    }

    pub(package) fn instance_home_in(self: &Self, am: ModuleId, it: &TyInstance) ModuleId {
        for i in 0..it.n {
            let h = self.type_user_home(am, it.args[i as usize]);
            if h != 0xFFFF as ModuleId && (self.module_is_user(h) || self.module_imports(h, it.module)) {
                return h;
            }
        }
        return it.module;
    }

    pub(package) fn emit_dep_row(self: &Self, a: usize, out: &mut Vector<ModuleId>) {
        let n = self.modules.len();
        out.truncate(0);
        if !self.modules[a].has_ast {
            return;
        }
        let mut dep = Set::<ModuleId>::new();
        let aa = self.module_ast_const(a as ModuleId);
        let mut i: usize = 0;
        while i < aa.ninstances() {
            let it = *aa.used_instance(i);
            let bi = it.module as usize;
            if bi >= n || bi == a || dep.contains(&it.module) {
                i = i + 1;
                continue;
            }
            let mut concrete = true;
            for k in 0..it.n {
                if !aa.type_concrete(it.args[k as usize]) {
                    concrete = false;
                }
            }
            if concrete && self.instance_home_in(a as ModuleId, &it) == a as ModuleId {
                dep.insert(it.module);
                out.push(bi as ModuleId);
            }
            i = i + 1;
        }
        i = 0;
        while i < aa.mono.len() {
            let mnode = aa.mono[i].node;
            if aa.at_const(mnode).kind != NodeKind::NODE_CALL {
                i = i + 1;
                continue;
            }
            let callee_id = aa.at_const(mnode).as_data.call.callee;
            let ck = aa.at_const(callee_id).kind;
            let fd = if ck == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let e = aa.at_const(callee_id).as_data.specialization.expression;
                aa.resolution_def(e)
            } else {
                aa.resolution_def(callee_id)
            };
            let bi = fd.module as usize;
            if fd.node == NODE_NONE || bi >= n || bi == a || dep.contains(&fd.module) {
                i = i + 1;
                continue;
            }
            if !self.modules[bi].has_ast {
                i = i + 1;
                continue;
            }
            let bast = self.module_ast_const(fd.module);
            if bast.at_const(fd.node).kind != NodeKind::NODE_FUNCTION {
                i = i + 1;
                continue;
            }
            dep.insert(fd.module);
            out.push(bi as ModuleId);
            i = i + 1;
        }
    }

    pub(package) fn emit_order(self: &Self, order: &mut Vector<ModuleId>) {
        let n = self.modules.len();
        if n == 0 {
            return;
        }
        let mut deps = Vector::<Vector<ModuleId>>::new();
        deps.resize_default(n);
        for a in 0..n {
            self.emit_dep_row(a, deps.index_mut(a));
        }
        let mut indeg = Vector::<u32>::new();
        indeg.resize_default(n);
        let mut user_off = Vector::<u32>::new();
        user_off.resize_default(n + 1);
        for a in 0..n {
            let r = deps.at(a);
            indeg.set(a, r.len() as u32);
            for k in 0..r.len() {
                let bi = r[k] as usize + 1;
                user_off.set(bi, user_off[bi] + 1);
            }
        }
        for b in 0..n {
            user_off.set(b + 1, user_off[b + 1] + user_off[b]);
        }
        let mut fill = Vector::<u32>::new();
        fill.resize_default(n);
        let mut users = Vector::<u32>::new();
        users.resize_default(user_off[n] as usize);
        for a in 0..n {
            let r = deps.at(a);
            for k in 0..r.len() {
                let bi = r[k] as usize;
                users.set((user_off[bi] + fill[bi]) as usize, a as u32);
                fill.set(bi, fill[bi] + 1);
            }
        }
        let mut done = Vector::<bool>::new();
        done.resize_default(n);
        let mut ready = Vector::<u64>::new();
        for a in 0..n {
            if indeg[a] == 0 {
                gitems::heap_push(&mut ready, a as u64);
            }
        }
        let mut low: usize = 0;
        for _ in 0..n {
            if ready.len() == 0 {
                while done[low] {
                    low = low + 1;
                }
                gitems::heap_push(&mut ready, low as u64);
            }
            let pick = gitems::heap_pop(&mut ready) as usize;
            order.push(pick as ModuleId);
            done.set(pick, true);
            for k in user_off[pick] as usize..user_off[pick + 1] as usize {
                let x = users[k] as usize;
                if !done[x] {
                    indeg.set(x, indeg[x] - 1);
                    if indeg[x] == 0 {
                        gitems::heap_push(&mut ready, x as u64);
                    }
                }
            }
        }
    }
}
