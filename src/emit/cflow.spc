// Per-function control-flow analysis for the streaming C backend: derives jump threading,
// reachability, RPO layout, predecessor CSR lists, dominators, post-dominators, natural loops, and
// branch joins from one verified `CoreBody`. Read-only over Core IR with reusable per-emitter
// storage (`build_into` clears and refills in place without per-function allocation).
import ir::core as ir;

/// Sentinel for an absent block, RPO position, dominator, or follow target.
pub(package) const NONE: u32 = 0xFFFFFFFF;

/// Control-flow facts of one body; block-indexed vectors have length `n` (`ipdom` has `n + 1`,
/// where index `n` is the synthetic exit node).
pub(package) struct CFlow {
    pub(package) n: u32,
    pub(package) entry: u32, // threaded entry block
    pub(package) thread: Vector<u32>, // final target of empty-goto chain
    pub(package) reach: Vector<bool>,
    pub(package) rpo: Vector<u32>, // reverse-postorder index, NONE if unreachable
    pub(package) order: Vector<u32>, // reachable blocks in emission (RPO) order
    pub(package) preds: Vector<u32>, // reachable in-edge count
    pub(package) pred_start: Vector<u32>, // [n + 1] CSR offsets into pred_list
    pub(package) pred_list: Vector<u32>,
    pub(package) idom: Vector<u32>, // entry maps to itself, unreachable to NONE
    pub(package) tin: Vector<u32>, // domtree Euler entry stamp for O(1) dominance
    pub(package) tout: Vector<u32>, // domtree Euler exit stamp
    pub(package) ipdom: Vector<u32>, // [n + 1] immediate post-dominator (index n = synthetic exit)
    pub(package) is_header: Vector<bool>,
    pub(package) loop_follow: Vector<u32>, // header -> break target, NONE if none or infinite
    pub(package) loop_of: Vector<u32>, // innermost enclosing loop header, or NONE
    pub(package) loop_parent: Vector<u32>, // header -> enclosing loop header, or NONE
    pub(package) follow: Vector<u32>, // switch block -> structured join block, or NONE
    pub(package) reducible: bool, // true when every retreating edge is a back edge
    s_sstart: Vector<u32>,
    s_succ: Vector<u32>,
    s_state: Vector<u8>,
    s_stack: Vector<u32>,
    s_kidx: Vector<u32>,
    s_post: Vector<u32>,
    s_cstart: Vector<u32>,
    s_clist: Vector<u32>,
    s_rrpo: Vector<u32>,
    s_inloop: Vector<bool>,
    s_members: Vector<u32>,
    s_work: Vector<u32>,
}

const fn trivial(b: &ir::CoreBody, x: u32) bool {
    let blk = b.block(x);
    if blk.term.kind != ir::TM_GOTO {
        return false;
    }
    for i in 0..blk.stmt_len {
        let k = b.stmt(blk.stmt_start + i).kind;
        if k != ir::ST_STORAGE_LIVE && k != ir::ST_STORAGE_DEAD {
            return false;
        }
    }
    return true;
}

const fn n_succ(b: &ir::CoreBody, x: u32) u32 {
    let t = b.block(x).term;
    if t.kind == ir::TM_RETURN || t.kind == ir::TM_UNREACHABLE {
        return 0;
    }
    if t.kind == ir::TM_SWITCH {
        if ir::const_switch_edge(b, x) != ir::IR_NONE {
            return 1;
        }
        return t.sw_len + 1;
    }
    return 1;
}

const fn raw_succ(b: &ir::CoreBody, x: u32, k: u32) u32 {
    let t = b.block(x).term;
    if t.kind == ir::TM_SWITCH {
        let ce = ir::const_switch_edge(b, x);
        let sk = if ce == NONE {
            k
        } else {
            ce
        };
        if sk < t.sw_len {
            return (b.switch_pair((t.sw_start + sk) as usize) & 0xFFFFFFFFu64) as u32;
        }
        return t.t0;
    }
    return t.t0;
}

fn fill_none(v: &mut Vector<u32>, len: u32) {
    v.clear();
    v.resize_default(len as usize);
    for i in 0..len as usize {
        v[i] = NONE;
    }
}

extend CFlow {
    /// Return the jump-threaded `k`-th successor of block `x`.
    pub(package) const fn succ(self: &Self, b: &ir::CoreBody, x: u32, k: u32) u32 {
        return *self.thread.at(raw_succ(b, x, k) as usize);
    }

    pub(package) const fn new_empty() CFlow {
        return CFlow { reducible: true };
    }

    /// Rebuild all control-flow facts for `b` in place, reusing vector capacity across bodies.
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody) {
        let n = b.blocks_len() as u32;
        self.n = n;
        self.entry = 0;
        self.reducible = true;
        self.order.clear();
        self.pred_start.clear();
        self.pred_list.clear();
        self.ipdom.clear();
        self.thread.clear();
        self.thread.resize_default(n as usize);
        self.reach.clear();
        self.reach.resize_default(n as usize);
        self.preds.clear();
        self.preds.resize_default(n as usize);
        self.is_header.clear();
        self.is_header.resize_default(n as usize);
        fill_none(&mut self.rpo, n);
        fill_none(&mut self.idom, n);
        fill_none(&mut self.tin, n);
        fill_none(&mut self.tout, n);
        fill_none(&mut self.loop_follow, n);
        fill_none(&mut self.loop_of, n);
        fill_none(&mut self.loop_parent, n);
        fill_none(&mut self.follow, n);
        if n == 0 {
            return;
        }
        // Path-compressed empty-goto threading: s_state is 0 unresolved, 1 on path, 2 resolved.
        self.s_state.clear();
        self.s_state.resize_default(n as usize);
        self.s_stack.clear();
        for x in 0..n {
            if *self.s_state.at(x as usize) == 2 {
                continue;
            }
            self.s_stack.truncate(0);
            let mut c = x;
            while trivial(b, c) && *self.s_state.at(c as usize) == 0 {
                self.s_state.set(c as usize, 1);
                self.s_stack.push(c);
                c = b.block(c).term.t0;
            }
            let target = if *self.s_state.at(c as usize) == 2 {
                *self.thread.at(c as usize)
            } else {
                c
            };
            for i in 0..self.s_stack.len() {
                let p = *self.s_stack.at(i);
                self.thread.set(p as usize, target);
                self.s_state.set(p as usize, 2);
            }
            self.thread.set(x as usize, target);
            self.s_state.set(x as usize, 2);
        }
        self.entry = *self.thread.at(b.entry as usize);

        // Straight-line fast path: bodies without TM_SWITCH form a single chain unless cyclic.
        {
            let mut has_switch = false;
            for x in 0..n {
                if b.block(x).term.kind == ir::TM_SWITCH {
                    has_switch = true;
                    break;
                }
            }
            if !has_switch {
                let mut c = self.entry;
                let mut ok = true;
                loop {
                    if *self.reach.at(c as usize) {
                        ok = false;
                        break;
                    }
                    self.reach.set(c as usize, true);
                    self.rpo.set(c as usize, self.order.len() as u32);
                    self.order.push(c);
                    if n_succ(b, c) == 0 {
                        break;
                    }
                    c = self.succ(b, c, 0);
                }
                if ok {
                    let m = self.order.len();
                    for i in 0..m {
                        let x = *self.order.at(i);
                        if i != 0 {
                            self.preds.set(x as usize, 1);
                            self.idom.set(x as usize, *self.order.at(i - 1));
                        } else {
                            self.idom.set(x as usize, x);
                        }
                        self.tin.set(x as usize, i as u32);
                        self.tout.set(x as usize, (2 * m - i) as u32);
                    }
                    let mut acc = 0u32;
                    self.pred_start.reserve((n + 1) as usize);
                    for x in 0..n {
                        self.pred_start.push(acc);
                        acc += *self.preds.at(x as usize);
                    }
                    self.pred_start.push(acc);
                    self.pred_list.resize_default(acc as usize);
                    for i in 1..m {
                        let x = *self.order.at(i);
                        self.pred_list.set((*self.pred_start.at(x as usize)) as usize, *self.order.at(i - 1));
                    }
                    fill_none(&mut self.ipdom, n + 1);
                    for i in 0..m {
                        let x = *self.order.at(i);
                        let nx = if i + 1 < m {
                            *self.order.at(i + 1)
                        } else {
                            n
                        };
                        self.ipdom.set(x as usize, nx);
                    }
                    self.ipdom.set(n as usize, n);
                    return;
                }
                for i in 0..self.order.len() {
                    let x = *self.order.at(i);
                    self.reach.set(x as usize, false);
                    self.rpo.set(x as usize, NONE);
                }
                self.order.truncate(0);
            }
        }

        self.s_sstart.clear();
        self.s_sstart.reserve((n + 1) as usize);
        self.s_succ.clear();
        self.s_succ.reserve(n as usize);
        for x in 0..n {
            self.s_sstart.push(self.s_succ.len() as u32);
            for k in 0..n_succ(b, x) {
                self.s_succ.push(self.succ(b, x, k));
            }
        }
        self.s_sstart.push(self.s_succ.len() as u32);

        // Path-compressed empty-goto threading: s_state is 0 unresolved, 1 on path, 2 resolved.
        self.s_state.clear();
        self.s_state.resize_default(n as usize);
        self.s_stack.clear();
        self.s_kidx.clear();
        self.s_post.clear();
        self.s_stack.push(self.entry);
        self.s_kidx.push(*self.s_sstart.at(self.entry as usize));
        self.s_state.set(self.entry as usize, 1);
        self.reach.set(self.entry as usize, true);
        while self.s_stack.len() != 0 {
            let top = *self.s_stack.at(self.s_stack.len() - 1);
            let ki = *self.s_kidx.at(self.s_kidx.len() - 1);
            if ki < *self.s_sstart.at((top + 1) as usize) {
                self.s_kidx.set(self.s_kidx.len() - 1, ki + 1);
                let s = *self.s_succ.at(ki as usize);
                self.preds.set(s as usize, *self.preds.at(s as usize) + 1);
                if *self.s_state.at(s as usize) == 0 {
                    self.s_state.set(s as usize, 1);
                    self.reach.set(s as usize, true);
                    self.s_stack.push(s);
                    self.s_kidx.push(*self.s_sstart.at(s as usize));
                }
            } else {
                self.s_state.set(top as usize, 2);
                self.s_post.push(top);
                let _ = self.s_stack.pop();
                let _ = self.s_kidx.pop();
            }
        }
        let m = self.s_post.len();
        self.order.reserve(m);
        for i in 0..m {
            let blk = *self.s_post.at(m - 1 - i);
            self.order.push(blk);
            self.rpo.set(blk as usize, i as u32);
        }

        self.pred_start.resize_default((n + 1) as usize);
        let mut acc = 0u32;
        for x in 0..n {
            acc += *self.preds.at(x as usize);
            self.pred_start.set(x as usize, acc);
        }
        self.pred_start.set(n as usize, acc);
        self.pred_list.resize_default(acc as usize);
        for xi in 0..n {
            let x = n - 1 - xi;
            if !*self.reach.at(x as usize) {
                continue;
            }
            let ss = *self.s_sstart.at(x as usize);
            let se = *self.s_sstart.at((x + 1) as usize);
            for ki in 0..se - ss {
                let s = *self.s_succ.at((se - 1 - ki) as usize);
                let at = *self.pred_start.at(s as usize) - 1;
                self.pred_list.set(at as usize, x);
                self.pred_start.set(s as usize, at);
            }
        }

        // One Cooper-Harvey-Kennedy sweep converges on reducible CFGs; only irreducible graphs iterate.
        self.idom.set(self.entry as usize, self.entry);
        let _ = self.idom_round();
        self.compute_domtree();
        for x in 0..n {
            if !*self.reach.at(x as usize) {
                continue;
            }
            for k in *self.s_sstart.at(x as usize)..*self.s_sstart.at((x + 1) as usize) {
                let s = *self.s_succ.at(k as usize);
                if *self.rpo.at(s as usize) <= *self.rpo.at(x as usize) && !self.dominates(s, x) {
                    self.reducible = false;
                }
            }
        }
        if !self.reducible {
            let mut r: u32 = 0;
            while self.idom_round() {
                r += 1;
                assert(r <= n + 2);
            }
            self.compute_domtree();
        }
        self.compute_pdom();
        self.compute_loops();
        self.compute_follows(b);
    }

    const fn idom_round(self: &mut Self) bool {
        let mut changed = false;
        for i in 1..self.order.len() {
            let x = *self.order.at(i);
            let ps = *self.pred_start.at(x as usize);
            let pe = *self.pred_start.at((x + 1) as usize);
            let mut nd = NONE;
            for pi in ps..pe {
                let p = *self.pred_list.at(pi as usize);
                if *self.idom.at(p as usize) == NONE {
                    continue;
                }
                if nd == NONE {
                    nd = p;
                } else {
                    nd = self.intersect(p, nd);
                }
            }
            if nd != NONE && *self.idom.at(x as usize) != nd {
                self.idom.set(x as usize, nd);
                changed = true;
            }
        }
        return changed;
    }

    fn compute_pdom(self: &mut Self) {
        let n = self.n;
        let e = n;
        fill_none(&mut self.ipdom, n + 1);
        fill_none(&mut self.s_rrpo, n + 1);
        // Path-compressed empty-goto threading: s_state is 0 unresolved, 1 on path, 2 resolved.
        self.s_state.clear();
        self.s_state.resize_default((n + 1) as usize);
        self.s_stack.clear();
        self.s_kidx.clear();
        self.s_post.clear();
        self.s_stack.push(e);
        self.s_kidx.push(0);
        self.s_state.set(e as usize, 1);
        while self.s_stack.len() != 0 {
            let top = *self.s_stack.at(self.s_stack.len() - 1);
            let mut ki = *self.s_kidx.at(self.s_kidx.len() - 1);
            let mut nx = NONE;
            if top == e {
                while ki < n && nx == NONE {
                    if *self.reach.at(ki as usize) && *self.s_sstart.at(ki as usize) == *self.s_sstart.at(
                        (ki + 1) as usize,
                    ) {
                        nx = ki;
                    }
                    ki += 1;
                }
            } else if ki < *self.pred_start.at((top + 1) as usize) {
                nx = *self.pred_list.at(ki as usize);
                ki += 1;
            }
            if nx != NONE {
                self.s_kidx.set(self.s_kidx.len() - 1, ki);
                if *self.s_state.at(nx as usize) == 0 {
                    self.s_state.set(nx as usize, 1);
                    self.s_stack.push(nx);
                    self.s_kidx.push(*self.pred_start.at(nx as usize));
                }
            } else {
                self.s_state.set(top as usize, 2);
                self.s_post.push(top);
                let _ = self.s_stack.pop();
                let _ = self.s_kidx.pop();
            }
        }
        let m = self.s_post.len();
        for i in 0..m {
            self.s_rrpo.set((*self.s_post.at(m - 1 - i)) as usize, i as u32);
        }
        self.ipdom.set(e as usize, e);
        let _ = self.pdom_round();
        if !self.pdom_settled() {
            let mut r: usize = 0;
            while self.pdom_round() {
                r += 1;
                assert(r <= m + 2);
            }
        }
    }

    const fn pdom_round(self: &mut Self) bool {
        let e = self.n;
        let m = self.s_post.len();
        let mut changed = false;
        for i in 1..m {
            let x = *self.s_post.at(m - 1 - i);
            let ss = *self.s_sstart.at(x as usize);
            let se = *self.s_sstart.at((x + 1) as usize);
            let mut nd = NONE;
            if ss == se {
                nd = e;
            }
            for k in ss..se {
                let s = *self.s_succ.at(k as usize);
                if *self.s_rrpo.at(s as usize) == NONE || *self.ipdom.at(s as usize) == NONE {
                    continue;
                }
                if nd == NONE {
                    nd = s;
                } else {
                    nd = self.pintersect(s, nd);
                }
            }
            if nd != NONE && *self.ipdom.at(x as usize) != nd {
                self.ipdom.set(x as usize, nd);
                changed = true;
            }
        }
        return changed;
    }

    const fn pdom_settled(self: &Self) bool {
        let m = self.s_post.len();
        for i in 1..m {
            let x = *self.s_post.at(m - 1 - i);
            let xr = *self.s_rrpo.at(x as usize);
            for k in *self.s_sstart.at(x as usize)..*self.s_sstart.at((x + 1) as usize) {
                let s = *self.s_succ.at(k as usize);
                if *self.s_rrpo.at(s as usize) == NONE || *self.s_rrpo.at(s as usize) < xr {
                    continue;
                }
                let mut p = s;
                while *self.s_rrpo.at(p as usize) > xr {
                    p = *self.ipdom.at(p as usize);
                }
                if p != x {
                    return false;
                }
            }
        }
        return true;
    }

    const fn pintersect(self: &Self, a0: u32, b0: u32) u32 {
        let mut a = a0;
        let mut bb = b0;
        while a != bb {
            while *self.s_rrpo.at(a as usize) > *self.s_rrpo.at(bb as usize) {
                a = *self.ipdom.at(a as usize);
            }
            while *self.s_rrpo.at(bb as usize) > *self.s_rrpo.at(a as usize) {
                bb = *self.ipdom.at(bb as usize);
            }
        }
        return a;
    }

    const fn intersect(self: &Self, a0: u32, b0: u32) u32 {
        let mut a = a0;
        let mut bb = b0;
        while a != bb {
            while *self.rpo.at(a as usize) > *self.rpo.at(bb as usize) {
                a = *self.idom.at(a as usize);
            }
            while *self.rpo.at(bb as usize) > *self.rpo.at(a as usize) {
                bb = *self.idom.at(bb as usize);
            }
        }
        return a;
    }

    fn compute_domtree(self: &mut Self) {
        let m = self.order.len();
        self.s_cstart.clear();
        self.s_cstart.resize_default((self.n + 1) as usize);
        for i in 1..m {
            let p = (*self.idom.at((*self.order.at(i)) as usize)) as usize;
            self.s_cstart.set(p, *self.s_cstart.at(p) + 1);
        }
        let mut acc = 0u32;
        for x in 0..self.n {
            acc += *self.s_cstart.at(x as usize);
            self.s_cstart.set(x as usize, acc);
        }
        self.s_cstart.set(self.n as usize, acc);
        self.s_clist.clear();
        self.s_clist.resize_default(acc as usize);
        for i in 1..m {
            let x = *self.order.at(m - i);
            let p = (*self.idom.at(x as usize)) as usize;
            let at = *self.s_cstart.at(p) - 1;
            self.s_clist.set(at as usize, x);
            self.s_cstart.set(p, at);
        }
        self.s_stack.clear();
        self.s_kidx.clear();
        let mut timer = 0u32;
        self.s_stack.push(self.entry);
        self.s_kidx.push(*self.s_cstart.at(self.entry as usize));
        self.tin.set(self.entry as usize, timer);
        timer += 1;
        while self.s_stack.len() != 0 {
            let top = *self.s_stack.at(self.s_stack.len() - 1);
            let ki = *self.s_kidx.at(self.s_kidx.len() - 1);
            if ki < *self.s_cstart.at((top + 1) as usize) {
                self.s_kidx.set(self.s_kidx.len() - 1, ki + 1);
                let ch = *self.s_clist.at(ki as usize);
                self.tin.set(ch as usize, timer);
                timer += 1;
                self.s_stack.push(ch);
                self.s_kidx.push(*self.s_cstart.at(ch as usize));
            } else {
                self.tout.set(top as usize, timer);
                timer += 1;
                let _ = self.s_stack.pop();
                let _ = self.s_kidx.pop();
            }
        }
    }

    /// Return true iff block `x` dominates block `y` (O(1) via Euler-tour timestamps).
    pub(package) const fn dominates(self: &Self, x: u32, y: u32) bool {
        if *self.tin.at(y as usize) == NONE || *self.tin.at(x as usize) == NONE {
            return false;
        }
        return *self.tin.at(x as usize) <= *self.tin.at(y as usize) && *self.tout.at(y as usize) <= *self.tout.at(
            x as usize,
        );
    }

    fn compute_loops(self: &mut Self) {
        self.s_inloop.clear();
        self.s_inloop.resize_default(self.n as usize);
        self.s_members.clear();
        self.s_work.clear();
        for i in 0..self.order.len() {
            let h = *self.order.at(i);
            let ps = *self.pred_start.at(h as usize);
            let pe = *self.pred_start.at((h + 1) as usize);
            let mut is_hdr = false;
            for pi in ps..pe {
                let p = *self.pred_list.at(pi as usize);
                if self.dominates(h, p) {
                    is_hdr = true;
                }
            }
            if !is_hdr {
                continue;
            }
            self.loop_parent.set(h as usize, *self.loop_of.at(h as usize));
            self.is_header.set(h as usize, true);
            self.s_inloop.set(h as usize, true);
            self.s_members.push(h);
            for pi in ps..pe {
                let p = *self.pred_list.at(pi as usize);
                if self.dominates(h, p) && !*self.s_inloop.at(p as usize) {
                    self.s_inloop.set(p as usize, true);
                    self.s_members.push(p);
                    self.s_work.push(p);
                }
            }
            while self.s_work.len() != 0 {
                let x = *self.s_work.at(self.s_work.len() - 1);
                let _ = self.s_work.pop();
                let xs = *self.pred_start.at(x as usize);
                let xe = *self.pred_start.at((x + 1) as usize);
                for pi in xs..xe {
                    let p = *self.pred_list.at(pi as usize);
                    if !*self.s_inloop.at(p as usize) {
                        self.s_inloop.set(p as usize, true);
                        self.s_members.push(p);
                        self.s_work.push(p);
                    }
                }
            }
            for mi in 0..self.s_members.len() {
                let k = *self.s_members.at(mi);
                let cur = *self.loop_of.at(k as usize);
                if cur == NONE || *self.rpo.at(h as usize) > *self.rpo.at(cur as usize) {
                    self.loop_of.set(k as usize, h);
                }
            }
            let mut brk = NONE;
            for mi in 0..self.s_members.len() {
                let x = *self.s_members.at(mi);
                for k in *self.s_sstart.at(x as usize)..*self.s_sstart.at((x + 1) as usize) {
                    let s = *self.s_succ.at(k as usize);
                    if !*self.s_inloop.at(s as usize) {
                        if brk == NONE || *self.rpo.at(s as usize) < *self.rpo.at(brk as usize) {
                            brk = s;
                        }
                    }
                }
            }
            self.loop_follow.set(h as usize, brk);
            for mi in 0..self.s_members.len() {
                self.s_inloop.set((*self.s_members.at(mi)) as usize, false);
            }
            self.s_members.clear();
        }
    }

    const fn compute_follows(self: &mut Self, b: &ir::CoreBody) {
        for x in 0..self.n {
            if !*self.reach.at(x as usize) {
                continue;
            }
            let t = b.block(x).term;
            if t.kind != ir::TM_SWITCH {
                continue;
            }
            let mut m = *self.ipdom.at(x as usize);
            let h = *self.loop_of.at(x as usize);
            // When a multi-arm loop switch exits on one arm, `ipdom` lies outside the loop;
            // intersect post-dominators of the in-loop non-continue arms to recover an inner join.
            if !self.joins(x, m) && h != NONE && t.sw_len >= 2 {
                m = NONE;
                for k in 0..t.sw_len + 1 {
                    let s = self.succ(b, x, k);
                    if s == h || !self.in_loop(h, s) {
                        continue;
                    }
                    if *self.s_rrpo.at(s as usize) == NONE {
                        m = NONE;
                        break;
                    }
                    m = if m == NONE {
                        s
                    } else {
                        self.pintersect(m, s)
                    };
                }
            }
            if self.joins(x, m) {
                self.follow.set(x as usize, m);
            }
        }
    }

    const fn joins(self: &Self, x: u32, m: u32) bool {
        return m != NONE && m != self.n && m != x && self.dominates(x, m) && *self.loop_of.at(x as usize) == *self.loop_of.at(
            m as usize,
        );
    }

    const fn in_loop(self: &Self, h: u32, s: u32) bool {
        let mut g = *self.loop_of.at(s as usize);
        while g != NONE {
            if g == h {
                return true;
            }
            g = *self.loop_parent.at(g as usize);
        }
        return false;
    }
}
