// Interprocedural parameter-escape and returned-view-length analysis over kept `CoreBody`s.
// Consumes `irl::Keep` and builds `CaptureStore` summaries queried by `ir::facts` and `ir::h2s`.
// Runs a bounded flow-insensitive local fixpoint plus call-graph worklist; bodies exceeding
// `SCAN_ROUNDS` or `RET_SCANS` degrade conservatively to all parameters escaping/aliasing.
import ast::ast as *;
import ir::core as ir;
import ir::lower as irl;
import module::loader as loader;
import utils::persist as *;

const SCAN_ROUNDS: u32 = 8;

const RET_SCANS: usize = 8;

// High-bit tag distinguishing interface-member group keys (`gix`) from concrete body keys (`ix`).
const GROUP: u64 = 1u64 << 63;

const fn key_of(d: DefId) u64 {
    return d.module as u64 << 32 | d.node as u64;
}

// Interprocedural escape propagation edge: caller `from`'s parameter `bit` flows into callee `to`'s
// parameter `arg`, so if `to.esc[arg]` becomes set then `from.esc[bit]` must be set.
@derive(Copy)
struct Edge {
    to: u32, // callee entry index in `CaptureStore`
    from: u32, // caller entry index
    bit: u32, // caller parameter bit (0..63)
    arg: u32, // callee parameter bit (0..63)
}

/// Per-body and per-interface-group escape, return-alias, and returned-view-length summaries.
pub(package) struct CaptureStore {
    ix: Map<u64, u64>, // body key -> entry index
    gix: Map<u64, u64>, // interface-member name hash -> group entry index
    esc: Vector<u64>, // bitmask of parameters (0..63) that may outlive the call
    ret: Vector<u64>, // bitmask of parameters the return value may point into
    rlen: Vector<u32>, // parameter index equal to returned view length, or IR_NONE
    grp: Vector<u32>, // enclosing interface group entry, or IR_NONE
    src: Vector<u32>, // index into `Keep`, or IR_NONE for a group entry
    blk: Vector<u32>, // start offset into `tgt` per body
    tgt: Vector<u32>, // per-block callee entry index, or IR_NONE
}

// Per-body local fixpoint result returned by `scan`: escaping and return-aliasing parameter bitmasks.
struct Scan {
    esc: u64,
    ret: u64,
}

extend CaptureStore {
    pub(package) const fn new() CaptureStore {
        return CaptureStore {};
    }

    fn entry(self: &Self, to: u64) u32 {
        if to == 0 {
            return ir::IR_NONE;
        }
        let m = if (to & GROUP) != 0 {
            self.gix.get(&(to & ~GROUP))
        } else {
            self.ix.get(&to)
        };
        return switch m {
            Some(x) => (*x) as u32,
            None => ir::IR_NONE,
        };
    }

    /// Return true when every kept body reachable from call `t` lets argument `i` escape nowhere.
    pub(package) fn keeps_none(self: &Self, pkg: &loader::Package, t: &ir::Terminator, i: u32) bool {
        let x = self.entry(target(pkg, t));
        return x != ir::IR_NONE && i < 64 && (self.esc[x as usize] >> i as u64 & 1) == 0;
    }

    /// Return true when `b`'s re-scanned escape, return-alias, and view-length summary matches the
    /// stored entry for `b.owner` under existing callee summaries in `self`.
    pub(package) fn body_matches(self: &mut Self, pkg: &loader::Package, b: &ir::CoreBody) bool {
        let x = self.entry(key_of(b.owner));
        if x == ir::IR_NONE {
            return false;
        }
        let saved_blk = replace(&mut self.blk, Vector::<u32>::new());
        self.blk.resize_default(self.esc.len());
        let old_len = self.tgt.len();
        self.blk.set(x as usize, old_len as u32);
        for k in 0..b.blocks_len() {
            let t = b.block(k as u32).term;
            let e = if t.kind == ir::TM_CALL {
                self.entry(target(pkg, &t))
            } else {
                ir::IR_NONE
            };
            self.tgt.push(e);
        }
        let mut edges = Vector::<Edge>::new();
        let mut held = Vector::<u64>::new();
        let sc = scan(pkg, self, b, x, &mut edges, &mut held, true);
        let scalar = scalar_result(pkg, b);
        let new_ret = if scalar {
            0u64
        } else {
            sc.ret
        };
        let mut new_esc = sc.esc;
        for i in 0..edges.len() {
            let e = edges[i];
            if (self.esc[e.to as usize] >> e.arg as u64 & 1) != 0 {
                new_esc |= 1u64 << e.bit as u64;
            }
        }
        let mut lv = Vector::<u32>::new();
        let new_rlen = if !scalar && view_result(pkg, b) {
            view_len_param(pkg, self, b, &mut lv)
        } else {
            ir::IR_NONE
        };
        self.blk = saved_blk;
        self.tgt.truncate(old_len);
        return new_esc == self.esc[x as usize] && new_ret == self.ret[x as usize] && new_rlen == self.rlen[x as usize];
    }

    /// Return true when some kept body reachable from call `t` may let argument `i` outlive the call;
    /// returns false when no kept body answers for `t`.
    pub(package) fn may_keep(self: &Self, pkg: &loader::Package, t: &ir::Terminator, i: u32) bool {
        let x = self.entry(target(pkg, t));
        return x != ir::IR_NONE && (i >= 64 || (self.esc[x as usize] >> i as u64 & 1) != 0);
    }

    /// Return true when no kept body reachable from call `t` can return a pointer derived from argument `i`.
    pub(package) fn returns_none(self: &Self, pkg: &loader::Package, t: &ir::Terminator, i: u32) bool {
        let x = self.entry(target(pkg, t));
        return x != ir::IR_NONE && i < 64 && (self.ret[x as usize] >> i as u64 & 1) == 0;
    }

    /// Return the argument index equal to the returned view's length across all callees of `t`, or `IR_NONE`.
    pub(package) fn returns_len(self: &Self, pkg: &loader::Package, t: &ir::Terminator) u32 {
        let x = self.entry(target(pkg, t));
        return if x == ir::IR_NONE {
            ir::IR_NONE
        } else {
            self.rlen[x as usize]
        };
    }

    /// Return a combined hash of `keeps_none`, `returns_none`, and `returns_len` for `d`, or `0` if unknown.
    pub(package) fn summary(self: &Self, p: &loader::Package, d: DefId) u64 {
        let a = p.module_ast_const(d.module);
        let c = a.container_of(d.node);
        let x = self.entry(
            if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE {
                GROUP | name_key(p, d)
            } else {
                key_of(d)
            },
        );
        if x == ir::IR_NONE {
            return 0;
        }
        let h = (self.esc[x as usize] ^ 0x9E3779B97F4A7C15u64).wrapping_mul(0x100000001B3u64) ^ self.ret[x as usize];
        return h.wrapping_mul(0x100000001B3u64) ^ self.rlen[x as usize] as u64 | 1;
    }

    /// Compute escape, return-alias, and view-length summaries for all kept bodies in `keep`.
    /// Runs three bounded fixpoints: return-alias propagation, view-length parameter inference, and
    /// backward escape propagation along call edges, degrading to all-escaping on budget exhaustion.
    pub(package) fn build(self: &mut Self, pkg: &loader::Package, keep: &irl::Keep) {
        // Phase 1: register concrete kept bodies and interface-member groups, then index call sites.
        let nk = keep.kept.len();
        self.ix.reserve(nk);
        self.esc.reserve(nk);
        self.ret.reserve(nk);
        self.rlen.reserve(nk);
        self.grp.reserve(nk);
        self.src.reserve(nk);
        for i in 0..nk {
            let own = keep.kept.at(i).owner;
            if own.node == NODE_NONE || Ast::in_body(own.node) {
                continue;
            }
            let k = key_of(own);
            if self.ix.contains_key(&k) {
                continue;
            }
            let at = self.esc.len() as u32;
            self.ix.insert(k, at);
            self.push_entry(i as u32);
            let g = group_of(pkg, own);
            if g != 0 {
                if !self.gix.contains_key(&g) {
                    self.gix.insert(g, self.esc.len() as u64);
                    self.push_entry(ir::IR_NONE);
                }
                self.grp.set(at as usize, (*self.gix.get(&g).unwrap()) as u32);
            }
        }
        let n = self.esc.len();
        let mut total_blks: usize = 0;
        for x in 0..n {
            if self.src[x] != ir::IR_NONE {
                total_blks += keep.kept.at(self.src[x] as usize).nblocks as usize;
            }
        }
        self.blk.reserve(n);
        self.tgt.reserve(total_blks);
        let mut pairs = Vector::<u64>::with_capacity(n * 2 + 16);
        let mut queued = Vector::<bool>::new();
        queued.resize_default(n);
        let mut rescan = Vector::<u32>::with_capacity(n);
        let mut views = Vector::<u32>::new();
        let mut scratch_raw = Vector::<u8>::new();
        let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for x in 0..n {
            self.blk.push(self.tgt.len() as u32);
            if self.src[x] == ir::IR_NONE {
                continue;
            }
            let b = keep.body_or_unpack(self.src[x] as usize, &mut scratch_raw, &mut scratch_body);
            let no_track = no_tracked_escape(pkg, b);
            if no_track {
                self.esc.set(x, ~0u64);
            }
            let scalar = scalar_result(pkg, b);
            if !scalar {
                rescan.push(x as u32);
                queued.set(x, true);
                if view_result(pkg, b) {
                    views.push(x as u32);
                }
            }
            if !(scalar && no_track) {
                for k in 0..b.blocks_len() {
                    let t = b.block(k as u32).term;
                    let e = if t.kind == ir::TM_CALL {
                        self.entry(target(pkg, &t))
                    } else {
                        ir::IR_NONE
                    };
                    self.tgt.push(e);
                    if e != ir::IR_NONE && t.dests_len != 0 && t.args_len != 0 && !scalar {
                        pairs.push(e as u64 << 32 | x as u64);
                    }
                }
            }
        }
        // Phase 2: solve return-alias fixpoint (`ret`) and returned-view-length fixpoint (`rlen`).
        pairs.sort();
        let mut first = Vector::<u32>::new();
        first.resize_default(n + 1);
        for q in 0..pairs.len() {
            let e = (pairs[q] >> 32) as usize;
            first.set(e + 1, first[e + 1] + 1);
        }
        for e in 0..n {
            first.set(e + 1, first[e + 1] + first[e]);
        }
        let mut edges = Vector::<Edge>::with_capacity(n * 4 + 16);
        let mut held = Vector::<u64>::new();
        let mut budget = RET_SCANS * n;
        while rescan.len() != 0 {
            if budget == 0 {
                for x in 0..n {
                    self.ret.set(x, ~0u64);
                }
                break;
            }
            budget -= 1;
            let x = rescan.pop().unwrap() as usize;
            queued.set(x, false);
            let r = scan(
                pkg,
                self,
                keep.body_or_unpack(self.src[x] as usize, &mut scratch_raw, &mut scratch_body),
                x as u32,
                &mut edges,
                &mut held,
                false,
            ).ret;
            if r == self.ret[x] {
                continue;
            }
            self.ret.set(x, r);
            let g = self.grp[x];
            let mut grew = x as u32;
            if g != ir::IR_NONE && (self.ret[g as usize] | r) != self.ret[g as usize] {
                self.ret.set(g as usize, self.ret[g as usize] | r);
                grew = g;
            }
            let mut e = x as u32;
            for _ in 0..2 {
                for q in first[e as usize]..first[e as usize + 1] {
                    let c = (pairs[q as usize] & 0xFFFFFFFFu64) as usize;
                    if !queued[c] {
                        queued.set(c, true);
                        rescan.push(c as u32);
                    }
                }
                if grew == e {
                    break;
                }
                e = grew;
            }
        }
        let mut lv = Vector::<u32>::new();
        for _ in 0..RET_SCANS {
            let mut changed = false;
            for v in 0..views.len() {
                let x = views[v] as usize;
                let r = view_len_param(
                    pkg,
                    self,
                    keep.body_or_unpack(self.src[x] as usize, &mut scratch_raw, &mut scratch_body),
                    &mut lv,
                );
                if r != self.rlen[x] {
                    self.rlen.set(x, r);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Phase 3: collect local escape bits and call-graph `Edge`s, then close `esc` via worklist.
        for x in 0..self.esc.len() {
            if self.src[x] != ir::IR_NONE && self.esc[x] == 0 {
                let e = scan(
                    pkg,
                    self,
                    keep.body_or_unpack(self.src[x] as usize, &mut scratch_raw, &mut scratch_body),
                    x as u32,
                    &mut edges,
                    &mut held,
                    true,
                ).esc;
                self.esc.set(x, e);
            }
        }
        for x in 0..self.esc.len() {
            let g = self.grp[x];
            if g != ir::IR_NONE {
                let m = self.esc[g as usize] | self.esc[x];
                self.esc.set(g as usize, m);
            }
        }
        let mut into = Vector::<u64>::with_capacity(edges.len());
        for e in 0..edges.len() {
            into.push(edges[e].to as u64 << 32 | e as u64);
        }
        into.sort();
        let mut efirst = Vector::<u32>::new();
        efirst.resize_default(n + 1);
        for q in 0..into.len() {
            let e = (into[q] >> 32) as usize;
            efirst.set(e + 1, efirst[e + 1] + 1);
        }
        for e in 0..n {
            efirst.set(e + 1, efirst[e + 1] + efirst[e]);
        }
        let mut work = Vector::<u64>::new();
        for x in 0..n {
            let m = self.esc[x];
            for bit in 0..64u64 {
                if (m >> bit & 1) != 0 {
                    work.push(x as u64 << 6 | bit);
                }
            }
        }
        while work.len() != 0 {
            let w = work.pop().unwrap();
            let x = (w >> 6) as usize;
            let bit = (w & 63) as u32;
            let g = self.grp[x];
            if g != ir::IR_NONE {
                self.set(g, bit, &mut work);
            }
            for q in efirst[x]..efirst[x + 1] {
                let ed = edges[(into[q as usize] & 0xFFFFFFFFu64) as usize];
                if ed.arg == bit {
                    self.set(ed.from, ed.bit, &mut work);
                }
            }
        }
        self.grp = Vector::<u32>::new();
        self.src = Vector::<u32>::new();
        self.blk = Vector::<u32>::new();
        self.tgt = Vector::<u32>::new();
    }

    fn push_entry(self: &mut Self, src: u32) {
        self.esc.push(0);
        self.ret.push(0);
        self.rlen.push(ir::IR_NONE);
        self.grp.push(ir::IR_NONE);
        self.src.push(src);
    }

    fn set(self: &mut Self, x: u32, bit: u32, work: &mut Vector<u64>) {
        let m = 1u64 << bit as u64;
        let old = self.esc[x as usize];
        if (old & m) == 0 {
            self.esc.set(x as usize, old | m);
            work.push(x as u64 << 6 | bit as u64);
        }
    }
}

fn group_of(pkg: &loader::Package, d: DefId) u64 {
    let p = pkg;
    let a = p.module_ast_const(d.module);
    let c = a.container_of(d.node);
    if c == NODE_NONE {
        return 0;
    }
    let k = a.at_const(c).kind;
    if k != NodeKind::NODE_INTERFACE && (k != NodeKind::NODE_EXTEND || a.ext(c).extend_def.interface_type == NODE_NONE) {
        return 0;
    }
    return name_key(p, d);
}

fn scalar_result(pkg: &loader::Package, b: &ir::CoreBody) bool {
    let da = pkg.module_ast_const(b.module);
    for i in 0..b.returns {
        if i as usize < b.locals_len() && da.type_at(b.local(i).ty).kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
    }
    return true;
}

fn view_result(pkg: &loader::Package, b: &ir::CoreBody) bool {
    if b.returns != 1 || b.locals_len() == 0 {
        return false;
    }
    let p = pkg;
    let da = p.module_ast_const(b.module);
    let y = *da.type_at(b.local(0).ty);
    let m = if y.kind == TypeKind::TYPE_STRUCT {
        y.module
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        da.instance(y.as_data.inst).module
    } else {
        return false;
    };
    return m as usize < p.modules.len() && p.modules.at(m as usize).prelude;
}

pub(package) const fn prelude_field(pkg: &loader::Package, b: &ir::CoreBody, view_ty: TypeId, sub: NodeId, name: str) bool {
    if view_ty == TYPE_NONE || sub == NODE_NONE {
        return false;
    }
    let pk = pkg;
    let da = pk.module_ast_const(b.module);
    let y = *da.type_at(view_ty);
    let mut m: ModuleId = 0;
    if y.kind == TypeKind::TYPE_STRUCT {
        m = y.module;
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        m = da.instance(y.as_data.inst).module;
    } else {
        return false;
    }
    if m as usize >= pk.modules.len() || !pk.modules.at(m as usize).prelude {
        return false;
    }
    let fa = pk.module_ast_const(m);
    let fnode = fa.at_const(sub);
    if fnode.kind != NodeKind::NODE_FIELD {
        return false;
    }
    let ns = fa.at_const(fnode.as_data.field.name).as_data.name.text;
    let src = pk.modules.at(m as usize).source.as_str();
    return src.slice(ns.start as usize, ns.end as usize) == name;
}

/// Return the operand supplying the `len` field of prelude view struct literal `rv`, or `IR_NONE`.
pub(package) fn view_len_operand(pkg: &loader::Package, b: &ir::CoreBody, rv: &ir::Rvalue) u32 {
    let pk = pkg;
    if rv.kind != ir::RV_AGGREGATE || rv.c != ir::AGG_STRUCT || rv.item.node == NODE_NONE || !pk.modules.at(
        rv.item.module as usize,
    ).prelude {
        return ir::IR_NONE;
    }
    let da = pk.module_ast_const(rv.item.module);
    let members = da.ext(rv.item.node).aggregate.members;
    for j in 0..members.len {
        let opid = b.oper_arg((rv.a + j) as usize);
        if opid != ir::IR_NONE && prelude_field(pkg, b, rv.target, da.list(members)[j as usize], "len") {
            return opid;
        }
    }
    return ir::IR_NONE;
}

// Abstract lattice for `view_len_param`: unset, untracked/conflicting, or `LV_PARAM + param_idx`.
const LV_UNSET: u32 = 0;
const LV_NONE: u32 = 1;
const LV_PARAM: u32 = 2;

const fn lv_merge(s: u32, v: u32) u32 {
    return if v == LV_UNSET || s == v {
        s
    } else if s == LV_UNSET {
        v
    } else {
        LV_NONE
    };
}

const fn whole_op_local(b: &ir::CoreBody, opid: u32) u32 {
    if opid == ir::IR_NONE {
        return ir::IR_NONE;
    }
    let op = b.operand(opid);
    if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || b.place(op.data).proj_len != 0 {
        return ir::IR_NONE;
    }
    return b.place(op.data).base;
}

fn view_len_param(pkg: &loader::Package, st: &CaptureStore, b: &ir::CoreBody, lv: &mut Vector<u32>) u32 {
    let n = b.locals_len();
    if b.has_reflect || b.has_lists {
        return ir::IR_NONE;
    }
    lv.truncate(0);
    lv.resize_default(2 * n);
    for i in 0..b.args {
        let l = (b.returns + i) as usize;
        if l < n {
            lv.set(l, LV_PARAM + i);
            lv.set(n + l, LV_NONE);
        }
    }
    let mut settled = false;
    for _ in 0..SCAN_ROUNDS {
        let mut changed = false;
        for k in 0..b.blocks_len() {
            let bb = b.block(k as u32);
            for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let s = b.stmt(si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                    changed = lv_kill(lv, n, b.place(rv.a).base as usize) || changed;
                }
                let pl = b.place(s.place);
                let l = pl.base as usize;
                let mut val = LV_NONE;
                let mut vl = LV_NONE;
                if pl.proj_len == 0 {
                    if rv.kind == ir::RV_USE {
                        let q = whole_op_local(b, rv.a);
                        if q != ir::IR_NONE {
                            val = lv[q as usize];
                            vl = lv[n + q as usize];
                        }
                    } else if rv.kind == ir::RV_AGGREGATE {
                        let q = whole_op_local(b, view_len_operand(pkg, b, &rv));
                        if q != ir::IR_NONE {
                            vl = lv[q as usize];
                        }
                    }
                }
                changed = lv_def(lv, n, l, val, vl) || changed;
            }
            let t = b.block(k as u32).term;
            if t.kind != ir::TM_CALL {
                continue;
            }
            let j = if t.dests_len == 1 {
                st.returns_len(pkg, &t)
            } else {
                ir::IR_NONE
            };
            for i in 0..t.dests_len {
                let pl = b.place(b.dest_arg((t.dests_start + i) as usize));
                let mut vl = LV_NONE;
                if j < t.args_len && pl.proj_len == 0 {
                    let q = whole_op_local(b, b.oper_arg((t.args_start + j) as usize));
                    if q != ir::IR_NONE {
                        vl = lv[q as usize];
                    }
                }
                changed = lv_def(lv, n, pl.base as usize, LV_NONE, vl) || changed;
            }
        }
        if !changed {
            settled = true;
            break;
        }
    }
    let r = if n == 0 {
        LV_NONE
    } else {
        lv[n]
    };
    return if settled && r >= LV_PARAM {
        r - LV_PARAM
    } else {
        ir::IR_NONE
    };
}

const fn lv_def(lv: &mut Vector<u32>, n: usize, l: usize, val: u32, vl: u32) bool {
    let a = lv_merge(lv[l], val);
    let c = lv_merge(lv[n + l], vl);
    let changed = a != lv[l] || c != lv[n + l];
    lv.set(l, a);
    lv.set(n + l, c);
    return changed;
}

const fn lv_kill(lv: &mut Vector<u32>, n: usize, l: usize) bool {
    let changed = lv[l] != LV_NONE || lv[n + l] != LV_NONE;
    lv.set(l, LV_NONE);
    lv.set(n + l, LV_NONE);
    return changed;
}

fn name_key(p: &loader::Package, d: DefId) u64 {
    let a = p.module_ast_const(d.module);
    let s = a.at_const(a.ext_name(d.node)).as_data.name.text;
    let src = p.modules.at(d.module as usize).source.as_str();
    let mut h: u64 = 0xcbf29ce484222325u64;
    for i in s.start as usize..s.end as usize {
        h = (h ^ src.byte_at(i) as u64).wrapping_mul(0x100000001b3u64);
    }
    return h & ~GROUP | 1;
}

fn target(pkg: &loader::Package, t: &ir::Terminator) u64 {
    if t.callee.node == NODE_NONE || t.is_variadic || t.intr != ir::CI_NONE {
        return 0;
    }
    let p = pkg;
    if t.callee.module as usize >= p.modules.len() || !p.modules.at(t.callee.module as usize).has_ast {
        return 0;
    }
    let a = p.module_ast_const(t.callee.module);
    let c = a.container_of(t.callee.node);
    if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_INTERFACE {
        return GROUP | name_key(p, t.callee);
    }
    if t.iface != TYPE_NONE {
        return 0;
    }
    return key_of(t.callee);
}

fn is_view_ty(pkg: &loader::Package, da: &Ast, ty: TypeId) bool {
    if ty == TYPE_NONE {
        return false;
    }
    let y = *da.type_at(ty);
    if y.kind == TypeKind::TYPE_SLICE {
        return true;
    }
    let mut m: ModuleId = 0;
    let mut decl: NodeId = NODE_NONE;
    if y.kind == TypeKind::TYPE_STRUCT {
        m = y.module;
        decl = y.as_data.decl;
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        let it = *da.instance(y.as_data.inst);
        m = it.module;
        decl = it.decl;
    } else {
        return false;
    }
    if decl == NODE_NONE || m as usize >= pkg.modules.len() || !pkg.modules.at(m as usize).prelude {
        return false;
    }
    let ma = pkg.module_ast_const(m);
    if ma.at_const(decl).kind != NodeKind::NODE_STRUCT {
        return false;
    }
    let ns = ma.at_const(ma.ext(decl).aggregate.name).as_data.name.text;
    let src = pkg.modules.at(m as usize).source.as_str();
    let nm = src.slice(ns.start as usize, ns.end as usize);
    return nm == "Slice" || nm == "SliceMut" || nm == "str";
}

fn op_bits(pkg: &loader::Package, b: &ir::CoreBody, da: &Ast, src: &Vector<u64>, opid: u32) u64 {
    if opid == ir::IR_NONE {
        return 0;
    }
    let op = b.operand(opid);
    if op.kind == ir::OP_CONST || derefs(pkg, b, da, op.data) != 0 {
        return 0;
    }
    let p = b.place(op.data);
    if p.proj_len != 0 {
        let last = b.proj(p.proj_start + p.proj_len - 1);
        if last.kind == ir::PJ_FIELD && last.data != ir::PJ_UNION_FIELD {
            let vt = if p.proj_len == 1 {
                b.local(p.base).ty
            } else {
                b.proj(p.proj_start + p.proj_len - 2).ty
            };
            if is_view_ty(pkg, da, vt) && prelude_field(pkg, b, vt, last.sub, "len") {
                return 0;
            }
        }
    }
    return src[p.base as usize];
}

// Count deref-equivalent projections; dereferencing `&Slice`/`&SliceMut`/`&str` to read header
// fields does not step into an unrelated referent.
fn derefs(pkg: &loader::Package, b: &ir::CoreBody, da: &Ast, pl: u32) u32 {
    let p = b.place(pl);
    let mut n: u32 = 0;
    let mut ty = b.local(p.base).ty;
    for i in 0..p.proj_len {
        let pj = b.proj(p.proj_start + i);
        if pj.kind == ir::PJ_DEREF {
            if !(i + 1 < p.proj_len && b.proj(p.proj_start + i + 1).kind == ir::PJ_FIELD && is_view_ty(pkg, da, pj.ty)) {
                n += 1;
            }
        } else if pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST {
            let k = da.type_at(ty).kind;
            if k != TypeKind::TYPE_ARRAY && k != TypeKind::TYPE_SIMD {
                n += 1;
            }
        }
        ty = pj.ty;
    }
    return n;
}

fn place_bits(pkg: &loader::Package, b: &ir::CoreBody, da: &Ast, src: &Vector<u64>, pl: u32) u64 {
    if derefs(pkg, b, da, pl) != 1 {
        return 0;
    }
    return src[b.place(pl).base as usize];
}

fn flow(pkg: &loader::Package, b: &ir::CoreBody, da: &Ast, held: &mut Vector<u64>, o: &mut Scan, pl: u32, v: u64) bool {
    if v == 0 {
        return false;
    }
    let l = b.place(pl).base as usize;
    let ds = b.local(l as u32).storage;
    if derefs(pkg, b, da, pl) != 0 || ds == ir::LS_STATIC_REF {
        o.esc |= v;
        return false;
    }
    if ds == ir::LS_RET {
        o.ret |= v;
        return false;
    }
    if (held[l] | v) == held[l] {
        return false;
    }
    held.set(l, held[l] | v);
    return true;
}

fn no_tracked_escape(pkg: &loader::Package, b: &ir::CoreBody) bool {
    if b.has_reflect || b.has_lists {
        return true;
    }
    let da = pkg.module_ast_const(b.module);
    let nl = b.locals_len();
    let np = b.args.min(64);
    for i in 0..np {
        let l = (b.returns + i) as usize;
        if l >= nl {
            break;
        }
        let lty = b.local(l as u32).ty;
        let y = da.type_at(lty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER || is_view_ty(pkg, da, lty) {
            return false;
        }
    }
    return true;
}

fn scan(
    pkg: &loader::Package,
    st: &CaptureStore,
    b: &ir::CoreBody,
    at: u32,
    edges: &mut Vector<Edge>,
    held: &mut Vector<u64>,
    collect: bool,
) Scan {
    let da = pkg.module_ast_const(b.module);
    let nl = b.locals_len();
    held.truncate(0);
    held.resize_default(nl);
    let np = b.args.min(64);
    let mut all: u64 = 0;
    for i in 0..np {
        let l = (b.returns + i) as usize;
        if l >= nl {
            break;
        }
        let lty = b.local(l as u32).ty;
        let y = da.type_at(lty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER || is_view_ty(pkg, da, lty) {
            held[l] = 1u64 << i as u64;
            all |= held[l];
        }
    }
    if all == 0 || b.has_reflect || b.has_lists {
        return Scan { esc: ~0u64, ret: ~0u64 };
    }
    let mut o = Scan { esc: 0, ret: 0 };
    let mut settled = false;
    for _ in 0..SCAN_ROUNDS {
        let mut changed = false;
        for k in 0..b.blocks_len() {
            let bb = b.block(k as u32);
            for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let s = b.stmt(si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                let mut v: u64 = 0;
                if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY {
                    v = op_bits(pkg, b, da, held, rv.a);
                } else if rv.kind == ir::RV_BINARY {
                    v = op_bits(pkg, b, da, held, rv.a) | op_bits(pkg, b, da, held, rv.b);
                } else if rv.kind == ir::RV_CAST {
                    v = op_bits(pkg, b, da, held, rv.a);
                    let ty = da.type_at(rv.target);
                    if ty.kind != TypeKind::TYPE_POINTER && ty.kind != TypeKind::TYPE_REFERENCE {
                        o.esc |= v;
                    }
                } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
                    v = place_bits(pkg, b, da, held, rv.a);
                    if derefs(pkg, b, da, rv.a) == 0 {
                        o.esc |= held[b.place(rv.a).base as usize];
                    }
                } else if rv.kind == ir::RV_AGGREGATE {
                    for q in 0..rv.b {
                        v |= op_bits(pkg, b, da, held, b.oper_arg((rv.a + q) as usize));
                    }
                } else if rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_DYN {
                    o.esc |= op_bits(pkg, b, da, held, rv.a);
                } else if ir::has_op_range(&rv) {
                    for q in 0..rv.b {
                        o.esc |= op_bits(pkg, b, da, held, b.oper_arg((rv.a + q) as usize));
                    }
                }
                changed = flow(pkg, b, da, held, &mut o, s.place, v) || changed;
            }
            let t = bb.term;
            if t.kind == ir::TM_CALL && t.dests_len != 0 {
                let te = st.tgt[(st.blk[at as usize] + k as u32) as usize];
                let rm = if te == ir::IR_NONE {
                    ~0u64
                } else {
                    st.ret[te as usize]
                };
                let mut v: u64 = 0;
                for i in 0..t.args_len {
                    if i >= 64 || (rm >> i as u64 & 1) != 0 {
                        v |= op_bits(pkg, b, da, held, b.oper_arg((t.args_start + i) as usize));
                    }
                }
                for i in 0..t.dests_len {
                    changed = flow(pkg, b, da, held, &mut o, b.dest_arg((t.dests_start + i) as usize), v) || changed;
                }
            }
        }
        if !changed {
            settled = true;
            break;
        }
    }
    if !settled {
        return Scan { esc: ~0u64, ret: ~0u64 };
    }
    if !collect {
        return Scan { esc: o.esc | ~all, ret: o.ret | ~all };
    }
    for k in 0..b.blocks_len() {
        let t = b.block(k as u32).term;
        if t.kind == ir::TM_DROP {
            let dty = b.place(t.a).ty;
            let dk = da.type_at(dty).kind;
            if dk != TypeKind::TYPE_BUILTIN && dk != TypeKind::TYPE_POINTER && dk != TypeKind::TYPE_REFERENCE && !is_view_ty(
                pkg,
                da,
                dty,
            ) {
                o.esc |= place_bits(pkg, b, da, held, t.a);
                if derefs(pkg, b, da, t.a) == 0 {
                    o.esc |= held[b.place(t.a).base as usize];
                }
            }
            continue;
        }
        if t.kind != ir::TM_CALL {
            continue;
        }
        let to = st.tgt[(st.blk[at as usize] + k as u32) as usize];
        for i in 0..t.args_len {
            let v = op_bits(pkg, b, da, held, b.oper_arg((t.args_start + i) as usize)) & ~o.esc;
            if v == 0 {
                continue;
            }
            if t.intr != ir::CI_NONE && (i == 0 || t.intr <= ir::CI_ATOMIC_LOAD) {
                continue;
            }
            if to == ir::IR_NONE || i >= 64 {
                o.esc |= v;
                continue;
            }
            for bit in 0..64u32 {
                if (v >> bit as u64 & 1) != 0 {
                    edges.push(Edge { to: to, from: at, bit: bit, arg: i });
                }
            }
        }
    }
    return Scan { esc: o.esc | ~all, ret: o.ret | ~all };
}

extend CaptureStore as Persist {}
