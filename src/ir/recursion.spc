// Unbounded-recursion checker over direct-call SCCs of kept `CoreBody`s.
// Summarizes each body to end/call/branch points (`Summarizer`) and runs a parked-call worklist
// per cyclic SCC to report functions with no terminating path; `CoreBody.tail_jumps` preserves
// converted self-tail calls as edges so tail-call elimination does not mask infinite recursion.
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import ir::lower as irl;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;
import std::parallel::data as dpar;
import std::mem::ptr;

pub(package) const NONE: u32 = 0xFFFFFFFF;

pub(package) const PK_END: u8 = 0; /// path terminates (return, assert, unreachable, `@noreturn`, extern C)
pub(package) const PK_CALL: u8 = 1; /// direct call of a reported module's function
pub(package) const PK_BRANCH: u8 = 2; /// multi-successor branch

// Block classification during summarization beyond `PK_*`.
const R_PASS: u8 = 3; // single-successor pass-through (goto, drop)
const R_DEAD: u8 = 4; // cancellation ladder (not a terminating path)
const R_SELF: u8 = 5; // jump converted from a self tail call (`CoreBody.tail_jumps`)

// Block-to-point resolution state in `Summarizer.rep`: `REP_BLOCK + blk` once resolved.
const REP_UNSET: u32 = 0;
const REP_CHAIN: u32 = 1;
const REP_NONE: u32 = 2;
const REP_BLOCK: u32 = 3;

/// One node of a summarized body.
/// For `PK_CALL`, `succ_start` holds the single successor point directly (`NONE` if none);
/// `kind_len` packs `(kind << 30) | succ_len`.
pub(package) struct Point {
    pub(package) callee: DefId,
    pub(package) span: tok::Span,
    pub(package) succ_start: u32,
    pub(package) kind_len: u32,
}

extend Point {
    @always_inline
    pub(package) const fn kind(self: &Self) u8 {
        return (self.kind_len >> 30) as u8;
    }

    @always_inline
    pub(package) const fn succ_len(self: &Self) u32 {
        return self.kind_len & 0x3FFFFFFF;
    }
}

/// Per-function summary slice inside `Sums`; `entry == NONE` when no path reaches a point.
pub(package) struct FnSum {
    pub(package) node: NodeId,
    pub(package) first: u32,
    pub(package) count: u32,
    pub(package) entry: u32,
    pub(package) extra_start: u32, /// static callees pruned behind a `PK_END`-collapsed branch (SCC edges)
    pub(package) extra_count: u32,
}

/// Per-module flat storage of reduced recursion-check CFGs (`FnSum`, `Point`, successor indices, and pruned SCC edges).
pub(package) struct Sums {
    pub(package) fns: Vector<FnSum>,
    pub(package) points: Vector<Point>,
    pub(package) succ: Vector<u32>,
    pub(package) extra: Vector<DefId>,
}

extend Sums {
    pub(package) fn new() Sums {
        return Sums {
            fns: Vector::<FnSum>::new(),
            points: Vector::<Point>::new(),
            succ: Vector::<u32>::new(),
            extra: Vector::<DefId>::new(),
        };
    }

    pub(package) const fn retained_bytes(self: &Self) usize {
        return self.fns.capacity() * sizeof(FnSum) + self.points.capacity() * sizeof(Point) + self.succ.capacity() * 4 + self.extra.capacity() * sizeof(DefId);
    }

    pub(package) fn repack_small(self: &mut Self) {
        repack_small_vec(&mut self.fns);
        repack_small_vec(&mut self.points);
        repack_small_vec(&mut self.succ);
        repack_small_vec(&mut self.extra);
    }
}

/// Package-wide recursion summary table indexed by `ModuleId`, tracking which modules emit diagnostics.
pub(package) struct Summaries {
    pub(package) reported: Vector<bool>,
    pub(package) mods: Vector<Sums>,
    pub(package) stale: bool,
}

extend Summaries {
    pub(package) const fn retained_bytes(self: &Self) usize {
        let mut b = self.reported.capacity() + self.mods.capacity() * sizeof(Sums);
        for m in 0..self.mods.len() {
            b += self.mods.at(m).retained_bytes();
        }
        return b;
    }
}

/// Reusable body summarizer retaining per-body scratch buffers across calls.
/// Safety: `reported` must outlive this `Summarizer`.
pub(package) struct Summarizer {
    reported: *const Vector<bool>,
    out: Sums,
    role: Vector<u8>,
    rep: Vector<u32>,
    at: Vector<u32>,
    next: Vector<u32>,
    queue: Vector<u32>,
}

extend Summarizer {
    pub(package) fn new(reported: *const Vector<bool>) Summarizer {
        return Summarizer {
            reported: reported,
            out: Sums::new(),
            role: Vector::<u8>::new(),
            rep: Vector::<u32>::new(),
            at: Vector::<u32>::new(),
            next: Vector::<u32>::new(),
            queue: Vector::<u32>::new(),
        };
    }

    pub(package) fn take(self: &mut Self) Sums {
        self.out.fns.shrink_to_fit();
        self.out.points.shrink_to_fit();
        self.out.succ.shrink_to_fit();
        self.out.extra.shrink_to_fit();
        return replace(&mut self.out, Sums::new());
    }

    const fn resolve_rep_chains(self: &mut Self, nb: usize) {
        for k in 0..nb {
            if self.rep[k] != REP_UNSET {
                continue;
            }
            let mut cur = k as u32;
            let mut r = REP_NONE;
            loop {
                let s = self.rep[cur as usize];
                if s != REP_UNSET {
                    if s != REP_CHAIN {
                        r = s;
                    }
                    break;
                }
                let role = self.role[cur as usize];
                if role != R_PASS {
                    if role != R_DEAD {
                        r = REP_BLOCK + cur;
                    }
                    self.rep.set(cur as usize, r);
                    break;
                }
                self.rep.set(cur as usize, REP_CHAIN);
                cur = self.next[cur as usize];
            }
            cur = k as u32;
            while self.rep[cur as usize] == REP_CHAIN {
                self.rep.set(cur as usize, r);
                cur = self.next[cur as usize];
            }
        }
    }

    /// Summarize function or method body `b` into the current `Sums` batch (no-op if `b` has no
    /// calls to reported modules or unconditionally terminates without crossing one).
    ///
    /// Reduces the CFG to calls, branches, and terminating exits via path compression (`resolve_rep_chains`),
    /// uniform-branch collapsing, and `PK_END` propagation, then BFS-packs reachable `Point` nodes while
    /// preserving pruned static callees in `extra` so Tarjan SCC discovery stays complete.
    pub(package) fn add(self: &mut Self, p: &loader::Package, b: &ir::CoreBody) {
        // Phase 1: skip bodies outside the item table or with no static calls into reported modules.
        // Safety: caller guarantees `self.reported` outlives `self`.
        if p.item_of(b.owner.module, b.owner.node) == loader::ITEM_NONE {
            return;
        }
        let nb = b.blocks_len();
        let rmods = unsafe &*self.reported;
        let mut calls = b.tail_jumps.len() != 0;
        for k in 0..nb {
            if calls {
                break;
            }
            let t = &b.block(k as u32).term;
            calls = t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 && rmods[t.callee.module as usize];
        }
        if !calls {
            return;
        }
        // Phase 2: classify each block (`PK_END`, `PK_BRANCH`, `PK_CALL`, `R_SELF`, `R_PASS`, `R_DEAD`) and compress pass-through chains.
        let lbegin = p.sugar_item(loader::SugarItem::SI_CANCEL_LBEGIN);
        self.role.truncate(0);
        self.role.resize_default(nb);
        self.rep.truncate(0);
        self.rep.resize_default(nb);
        self.at.truncate(0);
        self.at.resize_default(nb);
        self.next.truncate(0);
        self.next.resize_default(nb);
        for k in 0..nb {
            let t = &b.block(k as u32).term;
            self.next.set(k, t.t0);
            let r = if t.kind == ir::TM_RETURN || t.kind == ir::TM_ASSERT || t.kind == ir::TM_UNREACHABLE {
                PK_END
            } else if t.kind == ir::TM_SWITCH {
                PK_BRANCH
            } else if t.kind != ir::TM_CALL {
                R_PASS
            } else if lbegin.node != NODE_NONE && t.callee.node == lbegin.node && t.callee.module == lbegin.module {
                R_DEAD
            } else if call_ends(p, t) {
                PK_END
            } else if t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 && rmods[t.callee.module as usize] {
                PK_CALL
            } else {
                R_PASS
            };
            self.role.set(k, r);
        }
        for i in 0..b.tail_jumps.len() {
            self.role.set(b.tail_jumps[i] as usize, R_SELF);
        }
        self.resolve_rep_chains(nb);
        // Phase 3: collapse branches whose arms all reach the same target, then propagate `PK_END` backward across branches.
        for _ in 0..8 {
            let mut collapsed = false;
            for k in 0..nb {
                if self.role[k] != PK_BRANCH {
                    continue;
                }
                let t = &b.block(k as u32).term;
                let self_r = REP_BLOCK + k as u32;
                let mut uniq = REP_UNSET;
                let mut diff = false;
                for i in 0..t.sw_len {
                    let v = self.rep[(b.switch_pair((t.sw_start + i) as usize) & 0xFFFFFFFFu64) as usize];
                    if v == self_r {
                        continue;
                    }
                    if uniq == REP_UNSET {
                        uniq = v;
                    } else if uniq != v {
                        diff = true;
                        break;
                    }
                }
                if !diff {
                    let v = self.rep[t.t0 as usize];
                    if v != self_r {
                        if uniq == REP_UNSET {
                            uniq = v;
                        } else if uniq != v {
                            diff = true;
                        }
                    }
                }
                if !diff {
                    collapsed = true;
                    if uniq == REP_UNSET || uniq == REP_NONE {
                        self.role.set(k, R_DEAD);
                    } else {
                        self.role.set(k, R_PASS);
                        self.next.set(k, uniq - REP_BLOCK);
                    }
                }
            }
            if !collapsed {
                break;
            }
            for k in 0..nb {
                self.rep.set(k, REP_UNSET);
            }
            self.resolve_rep_chains(nb);
        }
        let mut collapsed_end = false;
        for _ in 0..nb + 1 {
            let mut changed = false;
            for k in 0..nb {
                if self.role[k] != PK_BRANCH {
                    continue;
                }
                let t = &b.block(k as u32).term;
                let mut hits_end = false;
                for i in 0..t.sw_len {
                    let v = self.rep[(b.switch_pair((t.sw_start + i) as usize) & 0xFFFFFFFFu64) as usize];
                    if v != REP_NONE && self.role[(v - REP_BLOCK) as usize] == PK_END {
                        hits_end = true;
                        break;
                    }
                }
                if !hits_end {
                    let v = self.rep[t.t0 as usize];
                    if v != REP_NONE && self.role[(v - REP_BLOCK) as usize] == PK_END {
                        hits_end = true;
                    }
                }
                if hits_end {
                    self.role.set(k, PK_END);
                    changed = true;
                    collapsed_end = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Phase 4: BFS-compact reachable summary points from entry, and record pruned callees in `extra` for SCC discovery.
        let e = self.rep[b.entry as usize];
        if e != REP_NONE && self.role[(e - REP_BLOCK) as usize] == PK_END {
            return;
        }
        let first = self.out.points.len() as u32;
        self.queue.truncate(0);
        let mut entry = NONE;
        if e != REP_NONE {
            entry = 0;
            self.at.set((e - REP_BLOCK) as usize, 1);
            self.queue.push(e - REP_BLOCK);
        }
        let mut qi: usize = 0;
        while qi < self.queue.len() {
            let k = self.queue[qi] as usize;
            qi += 1;
            let t = &b.block(k as u32).term;
            let role = self.role[k];
            let mut pt = Point {
                callee: DefId { module: 0, node: NODE_NONE },
                span: tok::Span::empty(),
                succ_start: NONE,
                kind_len: role as u32 << 30,
            };
            if role == R_SELF {
                pt.kind_len = PK_CALL as u32 << 30;
                pt.callee = b.owner;
                pt.span = t.span;
            } else if role == PK_CALL {
                pt.callee = t.callee;
                pt.span = t.span;
                pt.succ_start = self.succ_one(t.t0);
            } else if role == PK_BRANCH {
                let s0 = self.out.succ.len() as u32;
                pt.succ_start = s0;
                for i in 0..t.sw_len {
                    self.succ_to_dedup((b.switch_pair((t.sw_start + i) as usize) & 0xFFFFFFFFu64) as u32, s0);
                }
                self.succ_to_dedup(t.t0, s0);
                let slen = self.out.succ.len() as u32 - s0;
                pt.kind_len = PK_BRANCH as u32 << 30 | slen;
            }
            self.out.points.push(pt);
        }
        let ex0 = self.out.extra.len() as u32;
        if collapsed_end {
            let p_end = self.out.points.len();
            for k in 0..nb {
                if self.at[k] != 0 {
                    continue;
                }
                let role = self.role[k];
                let cal = if role == R_SELF {
                    b.owner
                } else if role == PK_CALL {
                    b.block(k as u32).term.callee
                } else {
                    continue;
                };
                let mut dup = false;
                for pi in first as usize..p_end {
                    let pp = self.out.points.at(pi);
                    if pp.kind() == PK_CALL && pp.callee.module == cal.module && pp.callee.node == cal.node {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    for ei in ex0 as usize..self.out.extra.len() {
                        let ex = *self.out.extra.at(ei);
                        if ex.module == cal.module && ex.node == cal.node {
                            dup = true;
                            break;
                        }
                    }
                }
                if !dup {
                    self.out.extra.push(cal);
                }
            }
        }
        let ex_cnt = self.out.extra.len() as u32 - ex0;
        self.out.fns.push(
            FnSum {
                node: b.owner.node,
                first: first,
                count: self.queue.len() as u32,
                entry: entry,
                extra_start: ex0,
                extra_count: ex_cnt,
            },
        );
    }

    fn succ_one(self: &mut Self, blk: u32) u32 {
        let v = self.rep[blk as usize];
        if v == REP_NONE {
            return NONE;
        }
        let r = (v - REP_BLOCK) as usize;
        if self.at[r] == 0 {
            self.queue.push(r as u32);
            self.at.set(r, self.queue.len() as u32);
        }
        return self.at[r] - 1;
    }

    fn succ_to_dedup(self: &mut Self, blk: u32, s0: u32) {
        let id = self.succ_one(blk);
        if id == NONE {
            return;
        }
        for i in s0 as usize..self.out.succ.len() {
            if self.out.succ[i] == id {
                return;
            }
        }
        self.out.succ.push(id);
    }
}

// Call-graph node for one summarized function during Tarjan SCC discovery and mutual-termination propagation.
struct Member {
    pub(package) item: u32,
    pub(package) module: u32,
    pub(package) fi: u32, // index into `sums[module].fns`
    pub(package) edge_start: u32,
    pub(package) edge_end: u32,
    pub(package) index: u32, // Tarjan discovery index
    pub(package) low: u32, // Tarjan lowlink
    pub(package) comp: u32, // SCC id
    pub(package) seen_start: u32, // offset into `Recur.seen`
    pub(package) wait_head: u32, // intrusive linked list of callers waiting on `ends`
    pub(package) park: u32,
    pub(package) on_stack: bool,
    pub(package) cyclic: bool,
    pub(package) ends: bool, // true once a base-case terminating path is proven
}

// Intrusive waitlist entry waking a caller's `(caller, point)` when a callee in the same SCC is proven to terminate.
struct Wait {
    pub(package) caller: u32,
    pub(package) point: u32,
    pub(package) next: u32,
}

// Transient Tarjan SCC and base-case reachability workspace for `check`.
struct Recur {
    pub(package) members: Vector<Member>,
    pub(package) ix: Map<u64, u32>, // `(module << 32 | node) -> Member` index
    pub(package) edges: Vector<u32>,
    pub(package) comp_members: Vector<u32>,
    pub(package) comp_start: Vector<u32>,
    pub(package) seen: Vector<bool>,
    pub(package) work: Vector<u64>,
    pub(package) waits: Vector<Wait>,
}

/// Finalized unbounded-recursion diagnostics for one module.
pub(package) struct Report {
    pub(package) module: u32,
    pub(package) errs: diag::Errors,
}

/// Check pre-built per-module summaries `sums` for unbounded recursion in reported modules,
/// returning one finalized `Report` per module with diagnostics, in module order.
pub(package) fn check(p: &loader::Package, sums: &Vector<Sums>, reported: &Vector<bool>) Vector<Report> {
    assert(sums.len() == p.modules.len() && reported.len() == p.modules.len(), "one summary set per module");
    let mut r = Recur::new();
    r.collect(p, sums, reported);
    if r.members.len() == 0 {
        return Vector::<Report>::new();
    }
    r.link(sums);
    r.components();
    for c in 0..r.comp_start.len() - 1 {
        if r.members[r.comp_members[r.comp_start[c] as usize] as usize].cyclic {
            r.walk(sums, c as u32);
        }
    }
    return r.report(p, sums);
}

/// Summarize cyclic-SCC kept bodies of reported modules, emit unbounded-recursion errors, and
/// populate `comp` with each kept body's SCC index (`NONE` outside `graph`) for prover `decreases`.
/// Returns true when no unbounded recursion is reported.
pub(package) fn check_kept(
    p: &loader::Package,
    keep: &irl::Keep,
    reported: &Vector<bool>,
    graph: &Vector<bool>,
    comp: &mut Vector<u32>,
) bool {
    let g = kept_graph(p, keep, graph, comp);
    let nmods = p.modules.len();
    let mut sums = Vector::<Sums>::with_capacity(nmods);
    if p.jobs > 1 && g.members.len() >= 256 {
        let mut m_lo = Vector::<usize>::with_capacity(nmods);
        let mut m_hi = Vector::<usize>::with_capacity(nmods);
        let mut f: usize = 0;
        for m in 0..nmods {
            let lo = f;
            while f < g.members.len() && g.members[f].module == m as u32 {
                f += 1;
            }
            m_lo.push(lo);
            m_hi.push(f);
            sums.push(Sums::new());
        }
        let pa = (p as *const loader::Package) as usize;
        let ka = (keep as *const irl::Keep) as usize;
        let ga = ((&g) as *const Recur) as usize;
        let ra = (reported as *const Vector<bool>) as usize;
        let loa = m_lo.as_ptr() as usize;
        let hia = m_hi.as_ptr() as usize;
        let sa = sums.as_mut_ptr() as usize;
        dpar::range_with(
            0..nmods,
            dpar::Options { schedule: dpar::Schedule::Dynamic, grain_size: 1 },
            |m: usize| {
                // Safety: each worker writes only its unique `sums[m]` slot and reads immutable shared slices.
                let rep = unsafe &*ptr::from_addr_mut::<Vector<bool>>(ra);
                if !rep[m] {
                    return;
                }
                let lo = unsafe *(ptr::from_addr_mut::<usize>(loa) + m);
                let hi = unsafe *(ptr::from_addr_mut::<usize>(hia) + m);
                if lo >= hi {
                    return;
                }
                let pk = unsafe &*ptr::from_addr_mut::<loader::Package>(pa);
                let kp = unsafe &*ptr::from_addr_mut::<irl::Keep>(ka);
                let gr = unsafe &*ptr::from_addr_mut::<Recur>(ga);
                let mut any = false;
                for i in lo..hi {
                    if gr.members[i].cyclic {
                        any = true;
                        break;
                    }
                }
                if !any {
                    return;
                }
                let mut s = Summarizer::new(rep);
                let mut scratch_raw = Vector::<u8>::new();
                let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
                for i in lo..hi {
                    if gr.members[i].cyclic {
                        let b = kp.body_or_unpack(gr.members[i].fi as usize, &mut scratch_raw, &mut scratch_body);
                        s.add(pk, b);
                    }
                }
                unsafe *(ptr::from_addr_mut::<Sums>(sa) + m) = s.take();
            },
        );
    } else {
        let mut s = Summarizer::new(reported);
        let mut scratch_raw = Vector::<u8>::new();
        let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        let mut f: usize = 0;
        for m in 0..nmods {
            while f < g.members.len() && g.members[f].module == m as u32 {
                if g.members[f].cyclic && reported[m] {
                    let b = keep.body_or_unpack(g.members[f].fi as usize, &mut scratch_raw, &mut scratch_body);
                    s.add(p, b);
                }
                f += 1;
            }
            sums.push(s.take());
        }
    }
    let reps = check(p, &sums, reported);
    for i in 0..reps.len() {
        reps.at(i).errs.log();
    }
    return reps.len() == 0;
}

/// Compute each kept body's direct-call SCC index over modules marked in `graph` (`NONE` outside).
pub(package) fn kept_components(p: &loader::Package, keep: &irl::Keep, graph: &Vector<bool>) Vector<u32> {
    let mut comp = Vector::<u32>::new();
    let _ = kept_graph(p, keep, graph, &mut comp);
    return comp;
}

fn kept_graph(p: &loader::Package, keep: &irl::Keep, graph: &Vector<bool>, comp: &mut Vector<u32>) Recur {
    let mut g = Recur::new();
    let nk = keep.kept.len();
    g.members.reserve(nk);
    g.ix.reserve(nk);
    for m in 0..p.modules.len() {
        if !graph[m] || !p.modules.at(m).has_ast {
            continue;
        }
        for k in p.idx().mod_items[m]..p.idx().mod_items[m + 1] {
            let it = *p.idx().items.at(k as usize);
            if it.kind != loader::ItemKind::IK_FUNCTION as u8 && it.kind != loader::ItemKind::IK_METHOD as u8 {
                continue;
            }
            switch keep.ix.get(&def_key(it.module, it.node)) {
                Some(v) => {
                    g.add_member(k, m as u32, (*v) as u32, it.node);
                },
                None => {},
            }
        }
    }
    g.link_kept(p, keep, graph);
    g.components();
    comp.clear();
    for _k in 0..keep.kept.len() {
        comp.push(NONE);
    }
    for f in 0..g.members.len() {
        comp.set(g.members[f].fi as usize, g.members[f].comp);
    }
    return g;
}

const fn def_key(module: ModuleId, node: NodeId) u64 {
    return skey_mix(0, module as u64 << 32 | node as u64);
}

fn call_ends(p: &loader::Package, t: &ir::Terminator) bool {
    let d = t.callee;
    if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= p.modules.len() || !p.modules.at(
        d.module as usize,
    ).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    if !a.valid(d.node) {
        return false;
    }
    if a.attr_of(d.node, AttrKind::ATTR_NORETURN) != null {
        return true;
    }
    let nd = a.at_const(d.node);
    return nd.kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_extern() && t.intr == ir::CI_NONE;
}

fn item_name(p: &loader::Package, item: u32) str {
    let it = *p.idx().items.at(item as usize);
    return p.source_of(it.module as usize).slice(it.start as usize, (it.start + it.len) as usize);
}

const fn earlier(a: Point, b: Point) bool {
    if a.span.start != b.span.start {
        return a.span.start < b.span.start;
    }
    if a.span.end != b.span.end {
        return a.span.end < b.span.end;
    }
    return def_key(a.callee.module, a.callee.node) < def_key(b.callee.module, b.callee.node);
}

extend Recur {
    const fn new() Recur {
        return Recur {};
    }

    fn collect(self: &mut Recur, p: &loader::Package, sums: &Vector<Sums>, reported: &Vector<bool>) {
        for m in 0..p.modules.len() {
            if !reported[m] {
                continue;
            }
            let s = sums.at(m);
            for fi in 0..s.fns.len() {
                let node = s.fns.at(fi).node;
                let k = p.item_of(m as ModuleId, node);
                assert(k != loader::ITEM_NONE, "a summarized function is an index item");
                self.add_member(k, m as u32, fi as u32, node);
            }
        }
    }

    fn add_member(self: &mut Recur, item: u32, module: u32, fi: u32, node: NodeId) {
        self.ix.insert(def_key(module as ModuleId, node), self.members.len() as u32);
        self.members.push(
            Member {
                item: item,
                module: module,
                fi: fi,
                edge_start: 0,
                edge_end: 0,
                index: NONE,
                low: 0,
                comp: NONE,
                seen_start: 0,
                wait_head: NONE,
                park: NONE,
                on_stack: false,
                cyclic: false,
                ends: false,
            },
        );
    }

    fn link_kept(self: &mut Recur, p: &loader::Package, keep: &irl::Keep, graph: &Vector<bool>) {
        let nm = self.members.len();
        if p.jobs > 1 && nm >= 512 {
            let nw = (p.jobs as usize).min(nm / 64).max(1);
            let mut w_edges = Vector::<Vector<u32>>::with_capacity(nw);
            for _w in 0..nw {
                w_edges.push(Vector::<u32>::new());
            }
            let mut m_ecnt = Vector::<u32>::new();
            m_ecnt.resize_default(nm);
            let mut m_cyc = Vector::<bool>::new();
            m_cyc.resize_default(nm);
            let sa = (self as *const Recur) as usize;
            let ka = (keep as *const irl::Keep) as usize;
            let ga = (graph as *const Vector<bool>) as usize;
            let wea = w_edges.as_mut_ptr() as usize;
            let eca = m_ecnt.as_mut_ptr() as usize;
            let cya = m_cyc.as_mut_ptr() as usize;
            dpar::range_with(
                0..nw,
                dpar::Options { schedule: dpar::Schedule::Static, grain_size: 1 },
                |w: usize| {
                    // Safety: workers partition `[0, nm)` disjointly into `[lo, hi)` and write only their own `w_edges[w]` and `ecnt_p[f]`/`cyc_p[f]`.
                    let lo = w * nm / nw;
                    let hi = (w + 1) * nm / nw;
                    let rc = unsafe &*ptr::from_addr_mut::<Recur>(sa);
                    let kp = unsafe &*ptr::from_addr_mut::<irl::Keep>(ka);
                    let gr = unsafe &*ptr::from_addr_mut::<Vector<bool>>(ga);
                    let edges_w = unsafe &mut *(ptr::from_addr_mut::<Vector<u32>>(wea) + w);
                    let ecnt_p = ptr::from_addr_mut::<u32>(eca);
                    let cyc_p = ptr::from_addr_mut::<bool>(cya);
                    edges_w.reserve((hi - lo) * 2);
                    let mut edge_seen = Vector::<u32>::new();
                    edge_seen.resize_default(nm);
                    let mut scratch_raw = Vector::<u8>::new();
                    let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
                    for f in lo..hi {
                        let e0 = edges_w.len();
                        let b = kp.body_or_unpack(rc.members[f].fi as usize, &mut scratch_raw, &mut scratch_body);
                        let cyc = Recur::collect_body_edges(rc, gr, b, f, (f - lo + 1) as u32, &mut edge_seen, edges_w);
                        unsafe ecnt_p[f] = (edges_w.len() - e0) as u32;
                        unsafe cyc_p[f] = cyc;
                    }
                },
            );
            let mut tot: usize = 0;
            for w in 0..nw {
                tot += w_edges[w].len();
            }
            self.edges.reserve(tot);
            for w in 0..nw {
                self.edges.extend_copy(&w_edges[w]);
            }
            let mut off: u32 = 0;
            for f in 0..nm {
                self.members[f].edge_start = off;
                off += m_ecnt[f];
                self.members[f].edge_end = off;
                if m_cyc[f] {
                    self.members[f].cyclic = true;
                }
            }
            return;
        }
        self.edges.reserve(nm * 2);
        let mut edge_seen = Vector::<u32>::new();
        edge_seen.resize_default(nm);
        let mut scratch_raw = Vector::<u8>::new();
        let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for f in 0..nm {
            self.members[f].edge_start = self.edges.len() as u32;
            let b = keep.body_or_unpack(self.members[f].fi as usize, &mut scratch_raw, &mut scratch_body);
            let mut edges_tmp = replace(&mut self.edges, Vector::<u32>::new());
            let cyc = Recur::collect_body_edges(self, graph, b, f, (f + 1) as u32, &mut edge_seen, &mut edges_tmp);
            self.edges = edges_tmp;
            if cyc {
                self.members[f].cyclic = true;
            }
            self.members[f].edge_end = self.edges.len() as u32;
        }
    }

    fn collect_body_edges(
        rc: &Recur,
        graph: &Vector<bool>,
        b: &ir::CoreBody,
        f: usize,
        mark: u32,
        edge_seen: &mut Vector<u32>,
        edges: &mut Vector<u32>,
    ) bool {
        let mut cyc = false;
        if b.tail_jumps.len() != 0 {
            edges.push(f as u32);
            edge_seen.set(f, mark);
            cyc = true;
        }
        let mut last_m: ModuleId = 0xFFFF;
        let mut last_n: NodeId = NODE_NONE;
        let mut last_g: u32 = NONE;
        for k in 0..b.blocks_len() {
            let t = &b.block(k as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || !graph[t.callee.module as usize] {
                continue;
            }
            let g = if t.callee.node == last_n && t.callee.module == last_m {
                last_g
            } else {
                last_m = t.callee.module;
                last_n = t.callee.node;
                last_g = rc.member_of(t.callee);
                last_g
            };
            if g == NONE || edge_seen[g as usize] == mark {
                continue;
            }
            edge_seen.set(g as usize, mark);
            edges.push(g);
            if g == f as u32 {
                cyc = true;
            }
        }
        return cyc;
    }

    const fn fsum(self: &Recur, sums: &Vector<Sums>, f: u32) FnSum {
        let me = self.members.at(f as usize);
        return *sums.at(me.module as usize).fns.at(me.fi as usize);
    }

    const fn point(self: &Recur, sums: &Vector<Sums>, f: u32, x: u32) Point {
        let me = self.members.at(f as usize);
        let s = sums.at(me.module as usize);
        return *s.points.at((s.fns.at(me.fi as usize).first + x) as usize);
    }

    const fn member_of(self: &Recur, d: DefId) u32 {
        if d.node == NODE_NONE {
            return NONE;
        }
        return switch self.ix.get(&def_key(d.module, d.node)) {
            Some(v) => *v,
            None => NONE,
        };
    }

    fn link(self: &mut Recur, sums: &Vector<Sums>) {
        for f in 0..self.members.len() {
            self.members[f].edge_start = self.edges.len() as u32;
            let m = self.members[f].module as usize;
            let fs = self.fsum(sums, f as u32);
            for x in 0..fs.count {
                let pt = self.point(sums, f as u32, x);
                if pt.kind() != PK_CALL {
                    continue;
                }
                let g = self.member_of(pt.callee);
                if g == NONE {
                    continue;
                }
                self.edges.push(g);
                if g == f as u32 {
                    self.members[f].cyclic = true;
                }
            }
            let ex = &sums.at(m).extra;
            for ei in fs.extra_start..fs.extra_start + fs.extra_count {
                let g = self.member_of(*ex.at(ei as usize));
                if g == NONE {
                    continue;
                }
                self.edges.push(g);
                if g == f as u32 {
                    self.members[f].cyclic = true;
                }
            }
            self.members[f].edge_end = self.edges.len() as u32;
        }
    }

    fn components(self: &mut Recur) {
        let mut next: u32 = 0;
        let mut stack = Vector::<u32>::new();
        let mut frames = Vector::<u64>::new();
        for root in 0..self.members.len() {
            if self.members[root].index != NONE {
                continue;
            }
            self.enter(root as u32, &mut next, &mut stack, &mut frames);
            while frames.len() != 0 {
                let top = frames[frames.len() - 1];
                let v = (top >> 32) as u32;
                let e = (top & 0xFFFFFFFFu64) as u32;
                if e < self.members[v as usize].edge_end {
                    frames.set(frames.len() - 1, top + 1);
                    let w = self.edges[e as usize];
                    if self.members[w as usize].index == NONE {
                        self.enter(w, &mut next, &mut stack, &mut frames);
                    } else if self.members[w as usize].on_stack && self.members[w as usize].index < self.members[v as usize].low {
                        self.members[v as usize].low = self.members[w as usize].index;
                    }
                    continue;
                }
                let _ = frames.pop();
                if self.members[v as usize].low == self.members[v as usize].index {
                    self.close(v, &mut stack);
                }
                if frames.len() != 0 {
                    let u = (frames[frames.len() - 1] >> 32) as usize;
                    if self.members[v as usize].low < self.members[u].low {
                        self.members[u].low = self.members[v as usize].low;
                    }
                }
            }
        }
        self.comp_start.push(self.comp_members.len() as u32);
    }

    fn enter(self: &mut Recur, v: u32, next: &mut u32, stack: &mut Vector<u32>, frames: &mut Vector<u64>) {
        self.members[v as usize].index = *next;
        self.members[v as usize].low = *next;
        *next = *next + 1;
        self.members[v as usize].on_stack = true;
        stack.push(v);
        frames.push(v as u64 << 32 | self.members[v as usize].edge_start as u64);
    }

    fn close(self: &mut Recur, v: u32, stack: &mut Vector<u32>) {
        let c = self.comp_start.len() as u32;
        self.comp_start.push(self.comp_members.len() as u32);
        let first = self.comp_members.len();
        loop {
            let w = switch stack.pop() {
                Some(x) => x,
                None => {
                    break;
                },
            };
            self.members[w as usize].on_stack = false;
            self.members[w as usize].comp = c;
            self.comp_members.push(w);
            if w == v {
                break;
            }
        }
        if self.comp_members.len() - first > 1 {
            for k in first..self.comp_members.len() {
                let w = self.comp_members[k] as usize;
                self.members[w].cyclic = true;
            }
        }
    }

    const fn member_in(self: &Recur, d: DefId, c: u32) u32 {
        let g = self.member_of(d);
        if g == NONE || self.members[g as usize].comp != c {
            return NONE;
        }
        return g;
    }

    fn visit(self: &mut Recur, f: u32, x: u32) {
        let at = (self.members[f as usize].seen_start + x) as usize;
        if self.seen[at] {
            return;
        }
        self.seen.set(at, true);
        self.work.push(f as u64 << 32 | x as u64);
    }

    fn visit_succ(self: &mut Recur, sums: &Vector<Sums>, f: u32, pt: &Point) {
        if pt.kind() == PK_CALL {
            if pt.succ_start != NONE {
                self.visit(f, pt.succ_start);
            }
            return;
        }
        let m = self.members[f as usize].module as usize;
        let n = pt.succ_len();
        for i in 0..n {
            let x = sums.at(m).succ[(pt.succ_start + i) as usize];
            self.visit(f, x);
        }
    }

    fn finish(self: &mut Recur, sums: &Vector<Sums>, f: u32) {
        self.members[f as usize].ends = true;
        let mut w = self.members[f as usize].wait_head;
        self.members[f as usize].wait_head = NONE;
        while w != NONE {
            let x = self.waits[w as usize];
            if !self.members[x.caller as usize].ends {
                let pt = self.point(sums, x.caller, x.point);
                self.visit_succ(sums, x.caller, &pt);
            }
            w = x.next;
        }
    }

    fn walk(self: &mut Recur, sums: &Vector<Sums>, c: u32) {
        self.seen.truncate(0);
        self.work.truncate(0);
        self.waits.truncate(0);
        let lo = self.comp_start[c as usize] as usize;
        let hi = self.comp_start[c as usize + 1] as usize;
        let mut np: u32 = 0;
        for k in lo..hi {
            let f = self.comp_members[k];
            self.members[f as usize].seen_start = np;
            np += self.fsum(sums, f).count;
        }
        self.seen.resize_default(np as usize);
        for k in lo..hi {
            let f = self.comp_members[k];
            let entry = self.fsum(sums, f).entry;
            if entry != NONE {
                self.visit(f, entry);
            }
        }
        loop {
            let w = switch self.work.pop() {
                Some(v) => v,
                None => {
                    break;
                },
            };
            let f = (w >> 32) as u32;
            let x = (w & 0xFFFFFFFFu64) as u32;
            if self.members[f as usize].ends {
                continue;
            }
            let pt = self.point(sums, f, x);
            if pt.kind() == PK_END {
                self.finish(sums, f);
            } else if pt.kind() == PK_CALL {
                let g = self.member_in(pt.callee, c);
                if g == NONE || self.members[g as usize].ends {
                    self.visit_succ(sums, f, &pt);
                    continue;
                }
                self.waits.push(Wait { caller: f, point: x, next: self.members[g as usize].wait_head });
                self.members[g as usize].wait_head = (self.waits.len() - 1) as u32;
            } else {
                self.visit_succ(sums, f, &pt);
            }
        }
        for k in lo..hi {
            let g = self.comp_members[k] as usize;
            let mut w = self.members[g].wait_head;
            while w != NONE {
                let x = self.waits[w as usize];
                w = x.next;
                let me = self.members[x.caller as usize];
                if me.ends {
                    continue;
                }
                if me.park == NONE || earlier(self.point(sums, x.caller, x.point), self.point(sums, x.caller, me.park)) {
                    self.members[x.caller as usize].park = x.point;
                }
            }
        }
    }

    fn report(self: &Recur, p: &loader::Package, sums: &Vector<Sums>) Vector<Report> {
        let mut out = Vector::<Report>::new();
        let mut f: usize = 0;
        while f < self.members.len() {
            let m = self.members[f].module;
            let mut errs = diag::Errors::new();
            while f < self.members.len() && self.members[f].module == m {
                let me = self.members[f];
                let fi = f as u32;
                f += 1;
                if !me.cyclic || me.ends || me.park == NONE {
                    continue;
                }
                let pt = self.point(sums, fi, me.park);
                let g = self.member_of(pt.callee);
                let name = item_name(p, me.item);
                if g == fi {
                    errs.emit_span(
                        dc::FUNCTION_CANNOT_RETURN_WITHOUT_CALLING_ITSELF,
                        pt.span,
                        format("function '{}' cannot return without calling itself", name),
                    );
                } else {
                    errs.emit_span(
                        dc::FUNCTION_CANNOT_RETURN_WITHOUT_CALLING_WHICH,
                        pt.span,
                        format(
                            "function '{}' cannot return without calling '{}', which cannot return either",
                            name,
                            item_name(p, self.members[g as usize].item),
                        ),
                    );
                }
                errs.note(
                    String::from_str(
                        "no path returns before such a call: the recursion never ends and overflows the stack",
                    ),
                );
            }
            if errs.errors.len() != 0 {
                errs.finalize(p.source_of(m as usize), &p.modules.at(m as usize).file);
                out.push(Report { module: m, errs: errs });
            }
        }
        return out;
    }
}
