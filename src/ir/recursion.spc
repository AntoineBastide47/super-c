// Unbounded recursion. A function that cannot end without calling itself again, directly or through a
// cycle of such functions, is an error: each call adds a frame until the stack overflows, and a call
// turned into a jump loops forever, so the rule holds for a call in tail position too. The check reads a
// summary of each function's Core IR (`Summarizer`): the batch driver summarizes the kept bodies of the
// reported modules after the borrow pass, before emission rewrites any body (`check_kept`); the language
// server keeps the summaries of each module's last borrow round and checks them when the round ends.
//
// A path of a body ENDS at a return, an `assert` (it may trap), an `unreachable` terminator, a call of a
// `@noreturn` function or a call of an extern C function (it may exit or abort; the verified memory
// and atomic intrinsics return). Every other call returns. The call graph has the direct calls between
// the reported modules' functions and methods only: a call through a function value, a `dyn` value or a
// bound reaches no member. A member of a strongly connected component of that graph ENDS when a path
// from its entry reaches an end without passing a call of a member that does not end. One worklist walk
// per component computes the least such set: a call of a member not yet known to end parks the walk
// until that member ends, so each point is visited at most once and each park resumed at most once. A
// member that does not end is reported at its first parked call, in source order, of a member that does
// not end either; one that calls no member loops without recursing, which is not this error. A trap
// inside a statement (checked arithmetic, a bounds check), a panic or an exit inside another function and
// a task cancellation (the ladder the lowering adds after a call or at a loop safepoint) are not ends:
// as rustc's `unconditional_recursion` does, the rule reads the paths the body itself spells.
//
// A summary keeps the blocks the walk tells apart, as points: an end, a call of a function of a
// reported module (a self call the tail-call pass made a jump, `CoreBody.tail_jumps`, is one), and a
// branch. Every other block passes control to its one successor and is left out, and so is a block no
// path from the entry reaches. Drop elaboration adds only such blocks, and a converted self call is
// still a call of the function, so a body summarizes to the same answer before and after both passes.
// A body with no call of a reported function is in no cycle and gets no summary.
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

/// What a summary point does (`Point.kind`).
pub(package) const PK_END: u8 = 0; // a path of the body ends
pub(package) const PK_CALL: u8 = 1; // a call of `callee`; control continues at the successors once it returns
pub(package) const PK_BRANCH: u8 = 2; // control continues at one of the successors

// The role of a block while a body is summarized (`Summarizer.role`): a point kind, or one of these.
const R_PASS: u8 = 3; // control passes to the block's `t0`
const R_DEAD: u8 = 4; // no path of the body continues: a cancellation ladder starts here
const R_SELF: u8 = 5; // a jump that replaced a call of the function to itself

// `Summarizer.rep` of a block: not resolved yet (the zero the scratch starts as), on the chain being
// resolved, resolved to no point; else REP_BLOCK + the block of its point.
const REP_UNSET: u32 = 0;
const REP_CHAIN: u32 = 1;
const REP_NONE: u32 = 2;
const REP_BLOCK: u32 = 3;

/// One point of a summarized body. For `PK_CALL`, `succ_start` holds its single successor point
/// directly (`NONE` when none) so calls consume no `Sums.succ` entries. `kind_len` packs `kind` in
/// the top 2 bits and `succ_len` in the low 30 bits.
pub(package) struct Point {
    pub(package) callee: DefId, // PK_CALL: the function called
    pub(package) span: tok::Span, // PK_CALL: the call
    pub(package) succ_start: u32, // PK_BRANCH: start in `Sums.succ`; PK_CALL: direct successor or NONE
    pub(package) kind_len: u32, // (kind << 30) | succ_len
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

/// The summary of one function's body.
pub(package) struct FnSum {
    pub(package) node: NodeId, // the function
    pub(package) first: u32, // its points in `Sums.points`
    pub(package) count: u32,
    pub(package) entry: u32, // the point its paths reach first, NONE when none reaches one
    pub(package) extra_start: u32, // distinct callees pruned behind a PK_END-collapsed branch (SCC edges)
    pub(package) extra_count: u32,
}

/// The summaries of one module's functions.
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

    /// Heap bytes held (capacity).
    pub(package) const fn retained_bytes(self: &Self) usize {
        return self.fns.capacity() * sizeof(FnSum) + self.points.capacity() * sizeof(Point) + self.succ.capacity() * 4 + self.extra.capacity() * sizeof(DefId);
    }

    /// Reallocate small (<= 32640 B) buffers onto packed slabs after borrowck finishes.
    pub(package) fn repack_small(self: &mut Self) {
        repack_vec_r(&mut self.fns);
        repack_vec_r(&mut self.points);
        repack_vec_r(&mut self.succ);
        repack_vec_r(&mut self.extra);
    }
}

fn repack_vec_r<T: Copy>(v: &mut Vector<T>) {
    let n = v.len();
    if n == 0 {
        if v.capacity() != 0 {
            *v = Vector::<T>::new();
        }
        return;
    }
    if n * sizeof(T) > 32640 {
        return;
    }
    let mut nv = Vector::<T>::with_capacity(n);
    for i in 0..n {
        nv.push(*v.at(i));
    }
    *v = nv;
}

/// The language server's recursion state of a package: per module, the summaries of its last borrow
/// round, and whether one changed since the check last ran.
pub(package) struct Summaries {
    pub(package) reported: Vector<bool>, // per module: the server borrow checks it, so the check reports it
    pub(package) mods: Vector<Sums>, // per module; empty before its first borrow round
    pub(package) stale: bool,
}

extend Summaries {
    /// Heap bytes held (capacity).
    pub(package) const fn retained_bytes(self: &Self) usize {
        let mut b = self.reported.capacity() + self.mods.capacity() * sizeof(Sums);
        for m in 0..self.mods.len() {
            b += self.mods.at(m).retained_bytes();
        }
        return b;
    }
}

/// Summarizes bodies into one `Sums`, with scratch kept across bodies.
pub(package) struct Summarizer {
    reported: *const Vector<bool>, // per module: a call of one of its functions is a point
    out: Sums,
    role: Vector<u8>, // per block
    rep: Vector<u32>, // per block: the point control reaches first from it (REP_*)
    at: Vector<u32>, // per block: its point + 1, 0 before it is numbered
    next: Vector<u32>, // per block: its `t0`, read once
    queue: Vector<u32>,
}

extend Summarizer {
    /// A summarizer whose call points name the functions of the modules `reported` marks.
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

    /// The summaries added since the last take.
    pub(package) fn take(self: &mut Self) Sums {
        self.out.fns.shrink_to_fit();
        self.out.points.shrink_to_fit();
        self.out.succ.shrink_to_fit();
        self.out.extra.shrink_to_fit();
        return replace(&mut self.out, Sums::new());
    }

    /// Add the summary of `b`, the body of a function or method (not of a closure).
    pub(package) fn add(self: &mut Self, p: &loader::Package, b: &ir::CoreBody) {
        // An interface's default body has no package index item of its own (`Recur::collect`).
        if p.item_of(b.owner.module, b.owner.node) == loader::ITEM_NONE {
            return;
        }
        let nb = b.blocks_len();
        let rmods = unsafe &*self.reported;
        // A body without a call of a reported function is in no cycle: it needs no summary, and a call
        // of it passes, as a call of a member of another component does.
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
        let lbegin = p.sugar_item(loader::SugarItem::SI_CANCEL_LBEGIN);
        // The scratch is zero-filled per body: one store per block below, no length check.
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
                R_PASS // goto, drop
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
        // Resolve each block to the point control reaches first from it: follow its chain of passing
        // blocks (each joins a chain once), then walk the chain again to store the answer.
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
                    break; // a resolved block, or a loop of passing blocks: no point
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
        // Collapse trivial branches whose arms all reach the same target (e.g. `if`/`for` blocks
        // containing no reported call or end) into passing blocks, then re-resolve chains.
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
        // Back-propagate PK_END through PK_BRANCH: any branch with an arm reaching PK_END without
        // passing a call unconditionally ends the function once reached, so it collapses to PK_END.
        // If the entry itself collapses to PK_END, the function always ends without crossing any
        // reported call and needs no summary at all.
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
        let e = self.rep[b.entry as usize];
        if e != REP_NONE && self.role[(e - REP_BLOCK) as usize] == PK_END {
            return;
        }
        // Number the points reachable from the entry, breadth first; each is queued once.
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
        // Preserve static SCC edges for calls pruned behind a PK_END-collapsed branch.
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

    // Number `blk` if reachable and return its local point id, or NONE.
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

    // Record block `blk` as a branch successor if not already present in `succ[s0..]`.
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

// A reported function or method with a summary.
struct Member {
    pub(package) item: u32, // its ItemMeta in the package index
    pub(package) module: u32,
    pub(package) fi: u32, // its summary in `sums[module].fns`
    pub(package) edge_start: u32, // its callees among the members, in `Recur.edges`
    pub(package) edge_end: u32,
    pub(package) index: u32, // Tarjan's visit index, NONE before the visit
    pub(package) low: u32,
    pub(package) comp: u32, // its strongly connected component
    pub(package) seen_start: u32, // its points in `Recur.seen`, during its component's walk
    pub(package) wait_head: u32, // the parked calls of it, in `Recur.waits`
    pub(package) park: u32, // the point of its first parked call of a member that does not end, NONE when none
    pub(package) on_stack: bool,
    pub(package) cyclic: bool, // its component has a cycle
    pub(package) ends: bool,
}

// A call of member `on` at point `point` of member `caller`, waiting until `on` ends.
struct Wait {
    pub(package) caller: u32,
    pub(package) point: u32,
    pub(package) next: u32,
}

struct Recur {
    pub(package) members: Vector<Member>,
    pub(package) ix: Map<u64, u32>, // def_key(module, node) -> member
    pub(package) edges: Vector<u32>,
    pub(package) comp_members: Vector<u32>, // the members of each component, component after component
    pub(package) comp_start: Vector<u32>, // components + 1 offsets into `comp_members`
    pub(package) seen: Vector<bool>,
    pub(package) work: Vector<u64>, // member << 32 | point
    pub(package) waits: Vector<Wait>,
}

/// One module's unbounded-recursion errors (`check`), finalized.
pub(package) struct Report {
    pub(package) module: u32,
    pub(package) errs: diag::Errors,
}

/// Report every function or method of a module `reported` marks whose summary in `sums` (indexed by
/// module) shows it cannot end without calling itself again, directly or through a cycle (see the top
/// of this file). One report per module with an error, in module order.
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

/// The batch driver's check: summarize the kept bodies of the modules `reported` marks (`keep` holds
/// the borrow pass's bodies), check them and print the errors. True when nothing was reported.
/// Only the members of a cyclic component of the direct-call graph get a summary: the graph comes from
/// the call terminators and the converted self calls of every kept body, a superset of the calls the
/// summaries keep, so every function `check` finds in a cycle is summarized, and a call of one that is
/// not passes there as a call of a member of another component does. The graph also holds the
/// functions of the modules `graph` marks besides; `comp` gets each kept body's component (NONE for a
/// body outside the graph), what the prover's `decreases` reads.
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
                for i in lo..hi {
                    if gr.members[i].cyclic {
                        s.add(pk, &kp.kept.at(gr.members[i].fi as usize).body);
                    }
                }
                unsafe *(ptr::from_addr_mut::<Sums>(sa) + m) = s.take();
            },
        );
    } else {
        let mut s = Summarizer::new(reported);
        let mut f: usize = 0;
        for m in 0..nmods {
            while f < g.members.len() && g.members[f].module == m as u32 {
                if g.members[f].cyclic && reported[m] {
                    s.add(p, &keep.kept.at(g.members[f].fi as usize).body);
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

/// Each kept body's component of the direct-call graph of the modules `graph` marks (`kept_graph`).
pub(package) fn kept_components(p: &loader::Package, keep: &irl::Keep, graph: &Vector<bool>) Vector<u32> {
    let mut comp = Vector::<u32>::new();
    let _ = kept_graph(p, keep, graph, &mut comp);
    return comp;
}

// The direct-call graph of the kept bodies of the modules `graph` marks, its components computed;
// `comp` gets each kept body's component, NONE for a body outside the graph, what the prover's
// `decreases` reads.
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

// The callee of `t` may end the caller's path: a `@noreturn` function, or an extern C function other
// than a verified intrinsic.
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

// The name of index item `item`.
fn item_name(p: &loader::Package, item: u32) str {
    let it = *p.idx().items.at(item as usize);
    return p.source_of(it.module as usize).slice(it.start as usize, (it.start + it.len) as usize);
}

// Does call point `a` come before call point `b` in source order (then by callee, so the choice never
// depends on the walk's order)?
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

    // Every function and method with a summary in a reported module, in module and summary order.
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

    // A member for index item `item` (declaration `node` of module `module`); `fi` is its summary
    // (`check`) or its kept body (`check_kept`).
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

    // The direct-call graph between members whose `fi` is a kept body: every call of a member and,
    // when the pass made one a jump, a call of the member itself; a self call makes the component
    // cyclic.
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
                    for f in lo..hi {
                        let e0 = edges_w.len();
                        let b = &kp.kept.at(rc.members[f].fi as usize).body;
                        let mark = (f - lo + 1) as u32;
                        let mut cyc = false;
                        if b.tail_jumps.len() != 0 {
                            edges_w.push(f as u32);
                            edge_seen.set(f, mark);
                            cyc = true;
                        }
                        let mut last_m: ModuleId = 0xFFFF;
                        let mut last_n: NodeId = NODE_NONE;
                        let mut last_g: u32 = NONE;
                        for k in 0..b.blocks_len() {
                            let t = &b.block(k as u32).term;
                            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || !gr[t.callee.module as usize] {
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
                            edges_w.push(g);
                            if g == f as u32 {
                                cyc = true;
                            }
                        }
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
        for f in 0..nm {
            self.members[f].edge_start = self.edges.len() as u32;
            let b = &keep.kept.at(self.members[f].fi as usize).body;
            let mark = (f + 1) as u32;
            if b.tail_jumps.len() != 0 {
                self.edges.push(f as u32);
                edge_seen.set(f, mark);
                self.members[f].cyclic = true;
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
                    last_g = self.member_of(t.callee);
                    last_g
                };
                if g == NONE || edge_seen[g as usize] == mark {
                    continue;
                }
                edge_seen.set(g as usize, mark);
                self.edges.push(g);
                if g == f as u32 {
                    self.members[f].cyclic = true;
                }
            }
            self.members[f].edge_end = self.edges.len() as u32;
        }
    }

    // The summary of member `f`.
    const fn fsum(self: &Recur, sums: &Vector<Sums>, f: u32) FnSum {
        let me = self.members.at(f as usize);
        return *sums.at(me.module as usize).fns.at(me.fi as usize);
    }

    // Point `x` of member `f`.
    const fn point(self: &Recur, sums: &Vector<Sums>, f: u32, x: u32) Point {
        let me = self.members.at(f as usize);
        let s = sums.at(me.module as usize);
        return *s.points.at((s.fns.at(me.fi as usize).first + x) as usize);
    }

    // The member a direct call of `d` reaches, or NONE.
    const fn member_of(self: &Recur, d: DefId) u32 {
        if d.node == NODE_NONE {
            return NONE;
        }
        return switch self.ix.get(&def_key(d.module, d.node)) {
            Some(v) => *v,
            None => NONE,
        };
    }

    // The call graph between the members; a self call makes its member's component cyclic.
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

    // Tarjan's strongly connected components, with an explicit stack: each member and each edge is
    // visited once.
    fn components(self: &mut Recur) {
        let mut next: u32 = 0;
        let mut stack = Vector::<u32>::new(); // members of the components in progress
        let mut frames = Vector::<u64>::new(); // member << 32 | its next edge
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

    // Pop the component rooted at `v`; more than one member makes it cyclic.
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

    // The member a direct call of `d` reaches inside component `c`, or NONE.
    const fn member_in(self: &Recur, d: DefId, c: u32) u32 {
        let g = self.member_of(d);
        if g == NONE || self.members[g as usize].comp != c {
            return NONE;
        }
        return g;
    }

    // Queue point `x` of member `f` unless it was queued before.
    fn visit(self: &mut Recur, f: u32, x: u32) {
        let at = (self.members[f as usize].seen_start + x) as usize;
        if self.seen[at] {
            return;
        }
        self.seen.set(at, true);
        self.work.push(f as u64 << 32 | x as u64);
    }

    // Queue the successors of point `pt` of member `f`.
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

    // Member `f` ends: every walk parked on it continues after its call.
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

    // The least set of component `c`'s members that end (see the top of this file), then the park of
    // each member that does not.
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
        // The calls still parked wait on members that do not end.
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

    // One error per member of a cyclic component that does not end, at its park, in module and item
    // order.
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
