// Initialization, move, and local-liveness dataflow over verified Core IR: dense bit sets at block
// boundaries, change-driven work queues, and per-block event replay for statement-exact move
// diagnostics. Merge lattice: maybe-init and maybe-moved join by union; definitely-init joins by
// intersection.
import lexer::token as tok;
import ir::core as ir;
import borrowck::move_paths as mp;
import borrowck::facts as bf;

/// Move/init error kinds for `MoveErr.kind`.
pub(package) const ME_UNINIT: u8 = 0; // read of a path uninitialized on some path
pub(package) const ME_MOVED: u8 = 1; // read of a maybe-moved path
pub(package) const ME_DOUBLE_MOVE: u8 = 2; // move from a maybe-moved path
pub(package) const ME_PARTIAL: u8 = 3; // whole-value use while a child path is moved out

/// Diagnostic record emitted during `MoveFlow` event replay for uninitialized, moved, or
/// partially-moved place uses.
pub(package) struct MoveErr {
    pub(package) kind: u8, // ME_UNINIT, ME_MOVED, ME_DOUBLE_MOVE, or ME_PARTIAL
    pub(package) path: u32, // move-path id in `MoveForest`
    pub(package) point: u32, // Core IR program point of the offending event
    pub(package) block: u32, // Core IR basic block of the offending event
    pub(package) span: tok::Span,
}

/// Block successor/predecessor CSR graph and reverse-postorder layout of one body.
pub(package) struct Cfg {
    pub(package) nblocks: u32,
    pub(package) succ: Vector<u32>,
    pub(package) succ_start: Vector<u32>, // [nblocks + 1] CSR offsets
    pub(package) pred: Vector<u32>,
    pub(package) pred_start: Vector<u32>, // empty until build_preds runs
    pub(package) rpo: Vector<u32>,
    pub(package) rpo_pos: Vector<u32>, // index in rpo, or 0xFFFFFFFF if unreachable
    pub(package) acyclic: bool, // true when one RPO sweep reaches the dataflow fixpoint
    s_cnt: Vector<u32>,
    s_color: Vector<u8>,
    s_stack: Vector<u64>,
}

pub(package) fn build_cfg(b: &ir::CoreBody) Cfg {
    let mut c = Cfg::empty();
    c.build_into(b);
    c.build_preds();
    return c;
}

extend Cfg {
    pub(package) const fn empty() Cfg {
        return Cfg { acyclic: true };
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.succ.capacity() * sizeof(u32) + self.succ_start.capacity() * sizeof(u32) + self.pred.capacity() * sizeof(u32) + self.pred_start.capacity() * sizeof(u32) + self.rpo.capacity() * sizeof(u32) + self.rpo_pos.capacity() * sizeof(u32) + self.s_cnt.capacity() * sizeof(u32) + self.s_color.capacity() * sizeof(u8) + self.s_stack.capacity() * sizeof(u64)) as u64;
    }

    /// Rebuild successors and RPO in place, keeping capacity; leaves predecessors empty until `build_preds`.
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody) {
        let c = self;
        let n = b.blocks_len() as u32;
        c.nblocks = n;
        c.succ.clear_copy();
        c.succ_start.clear_copy();
        c.pred.clear_copy();
        c.pred_start.clear_copy();
        for bi in 0..n {
            c.succ_start.push(c.succ.len() as u32);
            let t = b.block(bi).term;
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_ASSERT || t.kind == ir::TM_DROP {
                if t.t0 != ir::IR_NONE {
                    c.succ.push(t.t0);
                }
            } else if t.kind == ir::TM_SWITCH {
                for i in 0..t.sw_len {
                    let tgt = (b.switch_pair((t.sw_start + i) as usize) & 0xFFFFFFFFu64) as u32;
                    c.succ.push(tgt);
                }
                if t.t0 != ir::IR_NONE {
                    c.succ.push(t.t0);
                }
            }
        }
        c.succ_start.push(c.succ.len() as u32);
        c.rpo.clear_copy();
        c.acyclic = true;
        c.rpo_pos.assign_fill(n as usize, 0xFFFFFFFFu32);
        if n == 0 {
            return;
        }
        c.s_color.assign_fill(n as usize, 0);
        c.s_stack.clear_copy();
        c.s_stack.push(b.entry as u64 << 32);
        c.s_color.set(b.entry as usize, 1);
        while c.s_stack.len() != 0 {
            let fr = c.s_stack[c.s_stack.len() - 1];
            let node = (fr >> 32) as u32;
            let ei = (fr & 0xFFFFFFFFu64) as u32;
            let s0 = c.succ_start[node as usize];
            if s0 + ei < c.succ_start[node as usize + 1] {
                c.s_stack.set(c.s_stack.len() - 1, fr + 1);
                let t = c.succ[(s0 + ei) as usize];
                let col = c.s_color[t as usize];
                if col == 1 {
                    c.acyclic = false;
                } else if col == 0 {
                    c.s_color.set(t as usize, 1);
                    c.s_stack.push(t as u64 << 32);
                }
            } else {
                let _ = c.s_stack.pop();
                c.s_color.set(node as usize, 2);
                c.rpo.push(node);
            }
        }
        c.rpo.reverse();
        // Seed LIFO stack so reachable blocks pop in postorder (successors before predecessors);
        // unreachable blocks still run afterward to match an all-block seed.
        for i in 0..c.rpo.len() {
            c.rpo_pos.set(c.rpo[i] as usize, i as u32);
        }
    }

    /// Lazily invert successors into CSR predecessor lists (idempotent per `build_into`).
    /// Only liveness reads predecessors, so zero-loan bodies skip this pass.
    pub(package) fn build_preds(self: &mut Self) {
        let c = self;
        if c.pred_start.len() != 0 {
            return;
        }
        let n = c.nblocks;
        c.s_cnt.truncate(0);
        c.s_cnt.resize_default(n as usize);
        for bi in 0..n {
            for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                let t = c.succ[s as usize];
                c.s_cnt.set(t as usize, c.s_cnt[t as usize] + 1);
            }
        }
        let mut acc: u32 = 0;
        for bi in 0..n {
            c.pred_start.push(acc);
            acc += c.s_cnt[bi as usize];
            c.s_cnt.set(bi as usize, 0);
        }
        c.pred_start.push(acc);
        c.pred.resize_default(acc as usize);
        for bi in 0..n {
            for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                let t = c.succ[s as usize] as usize;
                c.pred.set((c.pred_start[t] + c.s_cnt[t]) as usize, bi);
                c.s_cnt.set(t, c.s_cnt[t] + 1);
            }
        }
    }
}

/// Backward local/drop-slot liveness bitsets (`[nblocks x words]`) solved to fixpoint over `Cfg`.
/// Reused across bodies via `build_into` to keep worklist and bitset heap capacity warm.
pub(package) struct Liveness {
    pub(package) words: u32, // 64-bit words per block (`BodyFacts.lwords`)
    pub(package) live_in: Vector<u64>, // flat `[bi * words + k]` live-on-entry bitset
    pub(package) live_out: Vector<u64>, // flat `[bi * words + k]` live-on-exit bitset
    pub(package) pushes: u32, // worklist push count bounded by `build_into`
    s_queue: Vector<u32>,
    s_queued: Vector<bool>,
}

pub(package) fn solve_liveness(f: &bf::BodyFacts, c: &Cfg) Liveness {
    let mut lv = Liveness::empty();
    lv.build_into(f, c);
    return lv;
}

extend Liveness {
    pub(package) fn empty() Liveness {
        return Liveness {
            words: 0,
            live_in: Vector::<u64>::new(),
            live_out: Vector::<u64>::new(),
            pushes: 0,
            s_queue: Vector::<u32>::new(),
            s_queued: Vector::<bool>::new(),
        };
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.live_in.capacity() * sizeof(u64) + self.live_out.capacity() * sizeof(u64) + self.s_queue.capacity() * sizeof(u32) + self.s_queued.capacity() * sizeof(bool)) as u64;
    }

    pub(package) fn build_into(self: &mut Self, f: &bf::BodyFacts, c: &Cfg) {
        let lv = self;
        let w = f.lwords;
        lv.words = w;
        let need = (c.nblocks * w) as usize;
        lv.live_in.truncate(0);
        lv.live_in.resize_default(need);
        lv.live_out.truncate(0);
        lv.live_out.resize_default(need);
        lv.s_queued.truncate(0);
        lv.s_queue.truncate(0);
        lv.s_queued.resize_default(c.nblocks as usize);
        // Seed LIFO stack so reachable blocks pop in postorder (successors before predecessors);
        // unreachable blocks still run afterward to match an all-block seed.
        for i in 0..c.rpo.len() {
            lv.s_queued.set(c.rpo[i] as usize, true);
        }
        for bi in 0..c.nblocks {
            if !lv.s_queued[bi as usize] {
                lv.s_queue.push(bi);
            }
        }
        // Seed LIFO stack so reachable blocks pop in postorder (successors before predecessors);
        // unreachable blocks still run afterward to match an all-block seed.
        for i in 0..c.rpo.len() {
            lv.s_queue.push(c.rpo[i]);
        }
        for bi in 0..c.nblocks {
            lv.s_queued.set(bi as usize, true);
        }
        lv.pushes = c.nblocks;
        let bound = c.nblocks as u64 + 128 * c.succ.len() as u64 * w as u64;
        while lv.s_queue.len() != 0 {
            let bi = lv.s_queue[lv.s_queue.len() - 1];
            let _ = lv.s_queue.pop();
            lv.s_queued.set(bi as usize, false);
            let base = (bi * w) as usize;
            let mut changed = false;
            for k in 0..w {
                let mut o: u64 = 0;
                for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                    o = o | lv.live_in[(c.succ[s as usize] * w + k) as usize];
                }
                let bk = base + k as usize;
                if o != lv.live_out[bk] {
                    lv.live_out[bk] = o;
                    changed = true;
                }
                let inw = f.luse[bk] | o & ~f.ldef[bk];
                if inw != lv.live_in[bk] {
                    lv.live_in[bk] = inw;
                    changed = true;
                }
            }
            if changed {
                for p in c.pred_start[bi as usize]..c.pred_start[bi as usize + 1] {
                    let pb = c.pred[p as usize];
                    if !lv.s_queued[pb as usize] {
                        lv.s_queued.set(pb as usize, true);
                        lv.s_queue.push(pb);
                        lv.pushes += 1;
                        assert(lv.pushes as u64 <= bound, "the liveness fixpoint stays within its bound");
                    }
                }
            }
        }
    }
}

/// Block-entry move/init bitsets and statement-level move errors for one body.
pub(package) struct MoveFlow {
    pub(package) npaths: u32,
    pub(package) words: u32,
    pub(package) mi: Vector<u64>, // maybe-initialized
    pub(package) di: Vector<u64>, // definitely-initialized
    pub(package) mm: Vector<u64>, // maybe-moved
    pub(package) errs: Vector<MoveErr>,
    pub(package) pushes: u32,
    s_reached: Vector<bool>,
    s_queue: Vector<u32>,
    s_queued: Vector<bool>,
    s_ctx: FlowCtx,
    s_scratch: Vector<u32>,
    s_sub: Vector<u32>,
}

// Working per-block `(maybe-init, definitely-init, maybe-moved)` bitset triple replayed across events.
struct FlowCtx {
    pub(package) mi: Vector<u64>,
    pub(package) di: Vector<u64>,
    pub(package) mm: Vector<u64>,
}

const fn bit_get(v: &Vector<u64>, i: u32) bool {
    let w = (i / 64) as usize;
    return (v[w] >> (i & 63) as u64 & 1u64) != 0;
}

const fn bit_set(v: &mut Vector<u64>, i: u32) {
    let w = (i / 64) as usize;
    v[w] |= 1u64 << (i & 63) as u64;
}

const fn bit_clear(v: &mut Vector<u64>, i: u32) {
    let w = (i / 64) as usize;
    v[w] &= ~(1u64 << (i & 63) as u64);
}

const fn copy_words(dst: []mut u64, src: []u64) {
    for k in 0..dst.len() {
        dst[k] = src[k];
    }
}

/// Apply one init/move transfer event to caller-held bitsets without emitting diagnostics.
/// Treats `EV_MOVE_CUT` as a move.
pub(package) fn apply_event(
    forest: &mp::MoveForest,
    ev: &bf::Event,
    scratch: &mut Vector<u32>,
    sub: &mut Vector<u32>,
    mi: &mut Vector<u64>,
    di: &mut Vector<u64>,
    mm: &mut Vector<u64>,
) {
    let k = ev.kind();
    if k == bf::EV_ASSIGN || k == bf::EV_DEAD || k == bf::EV_MOVE || k == bf::EV_MOVE_CUT {
        forest.subtree(ev.path(), scratch, sub);
        transfer(forest, k, ev.path(), sub, mi, di, mm);
    }
}

@always_inline
const fn transfer(
    forest: &mp::MoveForest,
    k: u8,
    path: u32,
    sub: &Vector<u32>,
    mi: &mut Vector<u64>,
    di: &mut Vector<u64>,
    mm: &mut Vector<u64>,
) {
    if k == bf::EV_ASSIGN {
        for i in 0..sub.len() {
            bit_set(mi, sub[i]);
            bit_set(di, sub[i]);
            bit_clear(mm, sub[i]);
        }
        // Partial initialization marks every ancestor maybe-init without marking it definitely-init.
        let mut p = forest.parent[path as usize];
        while p != mp::MP_NONE {
            bit_set(mi, p);
            p = forest.parent[p as usize];
        }
    } else if k == bf::EV_DEAD {
        for i in 0..sub.len() {
            bit_clear(mi, sub[i]);
            bit_clear(di, sub[i]);
            bit_clear(mm, sub[i]);
        }
    } else {
        for i in 0..sub.len() {
            bit_clear(mi, sub[i]);
            bit_clear(di, sub[i]);
            bit_set(mm, sub[i]);
        }
    }
}

extend FlowCtx {
    fn step(
        self: &mut Self,
        forest: &mp::MoveForest,
        bi: u32,
        ev: &bf::Event,
        scratch: &mut Vector<u32>,
        sub: &mut Vector<u32>,
        report: bool,
        errs: &mut Vector<MoveErr>,
    ) {
        if !report && ev.kind() != bf::EV_ASSIGN && ev.kind() != bf::EV_DEAD && ev.kind() != bf::EV_MOVE {
            return;
        }
        if forest.is_leaf(ev.path()) {
            sub.clear();
            sub.push(ev.path());
        } else {
            forest.subtree(ev.path(), scratch, sub);
        }
        if ev.kind() == bf::EV_ASSIGN || ev.kind() == bf::EV_DEAD {
            transfer(forest, ev.kind(), ev.path(), sub, &mut self.mi, &mut self.di, &mut self.mm);
            return;
        }
        if report {
            let mut di_any = bit_get(&self.di, ev.path());
            let mut mi_any = bit_get(&self.mi, ev.path());
            let mut mm_here = bit_get(&self.mm, ev.path());
            let mut p = forest.parent[ev.path() as usize];
            while p != mp::MP_NONE {
                if bit_get(&self.di, p) {
                    di_any = true;
                }
                if bit_get(&self.mi, p) {
                    mi_any = true;
                }
                if bit_get(&self.mm, p) {
                    mm_here = true;
                }
                p = forest.parent[p as usize];
            }
            if mm_here && !di_any {
                let mut k = ME_MOVED;
                if ev.kind() == bf::EV_MOVE {
                    k = ME_DOUBLE_MOVE;
                }
                errs.push(MoveErr { kind: k, path: ev.path(), point: ev.point, block: bi, span: ev.span });
            } else if !di_any {
                errs.push(MoveErr { kind: ME_UNINIT, path: ev.path(), point: ev.point, block: bi, span: ev.span });
            } else if !mm_here {
                for i in 0..sub.len() {
                    if bit_get(&self.mm, sub[i]) && !bit_get(&self.di, sub[i]) {
                        errs.push(MoveErr { kind: ME_PARTIAL, path: sub[i], point: ev.point, block: bi, span: ev.span });
                        break;
                    }
                }
            }
        }
        if ev.kind() == bf::EV_MOVE {
            transfer(forest, bf::EV_MOVE, ev.path(), sub, &mut self.mi, &mut self.di, &mut self.mm);
        }
    }
}

const fn path_covers(forest: &mp::MoveForest, ancestor: u32, target: u32) bool {
    let mut p = target;
    while p != mp::MP_NONE {
        if p == ancestor {
            return true;
        }
        p = forest.parent[p as usize];
    }
    return false;
}

pub(package) fn solve_moves(b: &ir::CoreBody, forest: &mp::MoveForest, f: &bf::BodyFacts, c: &Cfg) MoveFlow {
    let mut mf = MoveFlow::empty();
    mf.build_into(b, forest, f, c);
    return mf;
}

extend MoveFlow {
    pub(package) const fn empty() MoveFlow {
        return MoveFlow {};
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.mi.capacity() * sizeof(u64) + self.di.capacity() * sizeof(u64) + self.mm.capacity() * sizeof(u64) + self.errs.capacity() * sizeof(MoveErr) + self.s_reached.capacity() * sizeof(bool) + self.s_queue.capacity() * sizeof(u32) + self.s_queued.capacity() * sizeof(bool) + self.s_scratch.capacity() * sizeof(u32) + self.s_sub.capacity() * sizeof(u32) + (self.s_ctx.mi.capacity() + self.s_ctx.di.capacity() + self.s_ctx.mm.capacity()) * 8) as u64;
    }

    pub(package) const fn reached(self: &Self, bi: u32) bool {
        return bi as usize < self.s_reached.len() && self.s_reached[bi as usize];
    }

    /// Cold-path backward search for the reaching `EV_MOVE` span that moved `er.path` (or an ancestor).
    @cold
    pub(package) fn find_move_span(self: &Self, forest: &mp::MoveForest, f: &bf::BodyFacts, c: &Cfg, er: &MoveErr) tok::Span {
        if er.block >= c.nblocks {
            return tok::Span::new(0, 0);
        }
        // First scan backward inside `er.block` strictly before `er.point`.
        let mut killed_here = false;
        let es0 = f.mev_start[er.block as usize];
        let ee0 = f.mev_start[er.block as usize + 1];
        let mut idx = ee0;
        while idx > es0 {
            idx -= 1;
            let ev = *f.mev.at(idx as usize);
            if ev.point >= er.point {
                continue;
            }
            if !path_covers(forest, ev.path(), er.path) {
                continue;
            }
            if ev.kind() == bf::EV_MOVE {
                return ev.span;
            }
            if ev.kind() == bf::EV_ASSIGN || ev.kind() == bf::EV_DEAD {
                killed_here = true;
                break;
            }
        }
        if killed_here {
            return tok::Span::new(0, 0);
        }
        // Build predecessor CSR locally when `c.pred` has not been populated.
        let n = c.nblocks as usize;
        let mut pstart = Vector::<u32>::new();
        let mut preds = Vector::<u32>::new();
        let use_cfg_preds = c.pred_start.len() == n + 1;
        if !use_cfg_preds {
            let mut deg = Vector::<u32>::new();
            deg.assign_fill(n, 0);
            for u in 0..n {
                for s in c.succ_start[u]..c.succ_start[u + 1] {
                    let v = c.succ[s as usize] as usize;
                    if v < n {
                        deg.set(v, deg[v] + 1);
                    }
                }
            }
            pstart.reserve(n + 1);
            let mut acc: u32 = 0;
            for v in 0..n {
                pstart.push(acc);
                acc += deg[v];
            }
            pstart.push(acc);
            preds.assign_fill(acc as usize, 0);
            let mut cur = pstart.clone();
            for u in 0..n {
                for s in c.succ_start[u]..c.succ_start[u + 1] {
                    let v = c.succ[s as usize] as usize;
                    if v < n {
                        let pos = cur[v] as usize;
                        preds.set(pos, u as u32);
                        cur.set(v, cur[v] + 1);
                    }
                }
            }
        }
        let mut vis = Vector::<bool>::new();
        vis.assign_fill(n, false);
        let mut q = Vector::<u32>::new();
        let mut head: usize = 0;
        let ps0 = if use_cfg_preds {
            c.pred_start[er.block as usize]
        } else {
            pstart[er.block as usize]
        };
        let pe0 = if use_cfg_preds {
            c.pred_start[er.block as usize + 1]
        } else {
            pstart[er.block as usize + 1]
        };
        for pi in ps0..pe0 {
            let pb = if use_cfg_preds {
                c.pred[pi as usize]
            } else {
                preds[pi as usize]
            };
            if self.reached(pb) && !vis[pb as usize] {
                vis.set(pb as usize, true);
                q.push(pb);
            }
        }
        while head < q.len() {
            let pb = q[head];
            head += 1;
            let es = f.mev_start[pb as usize];
            let ee = f.mev_start[pb as usize + 1];
            let mut j = ee;
            let mut killed = false;
            while j > es {
                j -= 1;
                let ev = *f.mev.at(j as usize);
                if pb == er.block && ev.point < er.point {
                    break;
                }
                if !path_covers(forest, ev.path(), er.path) {
                    continue;
                }
                if ev.kind() == bf::EV_MOVE {
                    return ev.span;
                }
                if ev.kind() == bf::EV_ASSIGN || ev.kind() == bf::EV_DEAD {
                    killed = true;
                    break;
                }
            }
            if killed {
                continue;
            }
            let ps = if use_cfg_preds {
                c.pred_start[pb as usize]
            } else {
                pstart[pb as usize]
            };
            let pe = if use_cfg_preds {
                c.pred_start[pb as usize + 1]
            } else {
                pstart[pb as usize + 1]
            };
            for pi in ps..pe {
                let pp = if use_cfg_preds {
                    c.pred[pi as usize]
                } else {
                    preds[pi as usize]
                };
                if self.reached(pp) && !vis[pp as usize] {
                    vis.set(pp as usize, true);
                    q.push(pp);
                }
            }
        }
        return tok::Span::new(0, 0);
    }

    /// Return true when `path` (or any uncovered descendant) may hold a value before `point` in `bi`.
    pub(package) fn holds_at(
        self: &mut Self,
        forest: &mp::MoveForest,
        f: &bf::BodyFacts,
        bi: u32,
        point: u32,
        path: u32,
    ) bool {
        let w = self.words as usize;
        let base = bi as usize * w;
        for k in 0..w {
            self.s_ctx.mi.set(k, self.mi[base + k]);
            self.s_ctx.di.set(k, self.di[base + k]);
            self.s_ctx.mm.set(k, self.mm[base + k]);
        }
        for e in f.mev_start[bi as usize]..f.mev_start[bi as usize + 1] {
            let ev = *f.mev.at(e as usize);
            if ev.point >= point {
                break;
            }
            self.s_ctx.step(forest, bi, &ev, &mut self.s_scratch, &mut self.s_sub, false, &mut self.errs);
        }
        if forest.is_leaf(path) {
            return bit_get(&self.s_ctx.mi, path);
        }
        forest.subtree(path, &mut self.s_scratch, &mut self.s_sub);
        for i in 0..self.s_sub.len() {
            let p = self.s_sub[i];
            if bit_get(&self.s_ctx.mi, p) && (forest.is_leaf(p) || !bit_get(&forest.covered, p)) {
                return true;
            }
        }
        return false;
    }

    /// Solves forward maybe-init/definitely-init/maybe-moved dataflow over `c` and replays per-block
    /// events to populate `errs`. Acyclic CFGs fuse diagnostic replay into a single RPO pass; cyclic
    /// CFGs converge over mutating events (`mev`) first and replay full `events` once after fixpoint.
    /// Termination: monotone lattice joins bound worklist pushes to `2*B + 3*E*P`.
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody, forest: &mp::MoveForest, f: &bf::BodyFacts, c: &Cfg) {
        // Resize reusable per-block bitsets and seed entry arguments/statics as definitely initialized.
        let mf = self;
        let npaths = forest.paths.len() as u32;
        let mut w = (npaths + 63) / 64;
        if w == 0 {
            w = 1;
        }
        mf.npaths = npaths;
        mf.words = w;
        mf.errs.truncate(0);
        let need = (c.nblocks * w) as usize;
        mf.mi.truncate(0);
        mf.mi.resize_default(need);
        mf.di.truncate(0);
        mf.di.resize_default(need);
        mf.mm.truncate(0);
        mf.mm.resize_default(need);
        mf.s_reached.truncate(0);
        mf.s_reached.resize_default(c.nblocks as usize);
        mf.s_ctx.mi.truncate(0);
        mf.s_ctx.di.truncate(0);
        mf.s_ctx.mm.truncate(0);
        mf.s_ctx.mi.resize_default(w as usize);
        mf.s_ctx.di.resize_default(w as usize);
        mf.s_ctx.mm.resize_default(w as usize);
        mf.s_scratch.truncate(0);
        mf.s_sub.truncate(0);
        for l in 0..b.locals_len() {
            let st = b.local(l as u32).storage;
            let is_ret = l as u32 < b.returns;
            if (st == ir::LS_ARG || st == ir::LS_STATIC_REF) && !is_ret {
                let root = forest.local_root[l];
                forest.subtree(root, &mut mf.s_scratch, &mut mf.s_sub);
                for i in 0..mf.s_sub.len() {
                    let base = (b.entry * w) as usize;
                    let word = (mf.s_sub[i] / 64) as usize;
                    mf.mi.set(base + word, mf.mi[base + word] | 1u64 << (mf.s_sub[i] & 63) as u64);
                    mf.di.set(base + word, mf.di[base + word] | 1u64 << (mf.s_sub[i] & 63) as u64);
                }
            }
        }
        mf.s_reached.set(b.entry as usize, true);
        // Acyclic bodies fuse reporting into the single topological RPO sweep; cyclic bodies
        // converge over mutating events (`mev`) first, then replay full events once to report.
        let fused = c.acyclic;
        mf.s_queued.truncate(0);
        mf.s_queue.truncate(0);
        if !fused {
            mf.s_queued.resize_default(c.nblocks as usize);
        }
        let mut ri: usize = 0;
        mf.pushes = c.rpo.len() as u32;
        let bound = 2 * c.nblocks as u64 + 3 * c.succ.len() as u64 * npaths as u64;
        let wu = w as usize;
        // Forward RPO sweep followed by change-driven worklist until block-entry states reach fixpoint.
        loop {
            let mut bi: u32 = 0;
            let mut sweep = false;
            if ri < c.rpo.len() {
                bi = c.rpo[ri];
                ri += 1;
                sweep = true;
            } else if fused || mf.s_queue.len() == 0 {
                break;
            } else {
                bi = mf.s_queue[0];
                mf.s_queue.set(0, mf.s_queue[mf.s_queue.len() - 1]);
                let _ = mf.s_queue.pop();
                mf.s_queued.set(bi as usize, false);
            }
            let base = (bi * w) as usize;
            let mut from_ctx = false;
            let mut es = f.ev_start[bi as usize];
            let mut ee = f.ev_start[bi as usize + 1];
            if !fused {
                es = f.mev_start[bi as usize];
                ee = f.mev_start[bi as usize + 1];
            }
            if es != ee {
                copy_words(mf.s_ctx.mi[0..wu], mf.mi[base..base + wu]);
                copy_words(mf.s_ctx.di[0..wu], mf.di[base..base + wu]);
                copy_words(mf.s_ctx.mm[0..wu], mf.mm[base..base + wu]);
                for e in es..ee {
                    let ev = if fused {
                        *f.events.at(e as usize)
                    } else {
                        *f.mev.at(e as usize)
                    };
                    mf.s_ctx.step(forest, bi, &ev, &mut mf.s_scratch, &mut mf.s_sub, fused, &mut mf.errs);
                }
                from_ctx = true;
            }
            for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                let t = c.succ[s as usize];
                let tb = (t * w) as usize;
                let mut changed = false;
                if !mf.s_reached[t as usize] {
                    mf.s_reached.set(t as usize, true);
                    if from_ctx {
                        copy_words(mf.mi[tb..tb + wu], mf.s_ctx.mi[0..wu]);
                        copy_words(mf.di[tb..tb + wu], mf.s_ctx.di[0..wu]);
                        copy_words(mf.mm[tb..tb + wu], mf.s_ctx.mm[0..wu]);
                    } else {
                        for k in 0..wu {
                            mf.mi[tb + k] = mf.mi[base + k];
                            mf.di[tb + k] = mf.di[base + k];
                            mf.mm[tb + k] = mf.mm[base + k];
                        }
                    }
                    changed = true;
                } else {
                    for k in 0..wu {
                        let smi_k = if from_ctx {
                            mf.s_ctx.mi[k]
                        } else {
                            mf.mi[base + k]
                        };
                        let sdi_k = if from_ctx {
                            mf.s_ctx.di[k]
                        } else {
                            mf.di[base + k]
                        };
                        let smm_k = if from_ctx {
                            mf.s_ctx.mm[k]
                        } else {
                            mf.mm[base + k]
                        };
                        let mi2 = mf.mi[tb + k] | smi_k;
                        let di2 = mf.di[tb + k] & sdi_k;
                        let mm2 = mf.mm[tb + k] | smm_k;
                        if mi2 != mf.mi[tb + k] || mm2 != mf.mm[tb + k] || di2 != mf.di[tb + k] {
                            mf.mi[tb + k] = mi2;
                            mf.di[tb + k] = di2;
                            mf.mm[tb + k] = mm2;
                            changed = true;
                        }
                    }
                }
                if !fused && changed && !mf.s_queued[t as usize] {
                    // During the initial RPO sweep, forward targets have not been visited yet; queue back targets only.
                    if !sweep || c.rpo_pos[t as usize] < ri as u32 {
                        mf.s_queued.set(t as usize, true);
                        mf.s_queue.push(t);
                        mf.pushes += 1;
                        assert(mf.pushes as u64 <= bound, "the move/init fixpoint stays within its bound");
                    }
                }
            }
        }
        if fused {
            return;
        }
        // Post-fixpoint diagnostic replay for cyclic CFGs, fast-skipping clean `easy_blk` blocks.
        for bi in 0..c.nblocks {
            if !mf.s_reached[bi as usize] || !f.rep_blk[bi as usize] {
                continue;
            }
            let base = (bi * w) as usize;
            // Easy blocks have no internal move/dead events, so entry `di` and `mm` suffice to prove all uses clean.
            if f.easy_blk[bi as usize] {
                let lb = (bi * f.ewords) as usize;
                let mut bad: u64 = 0;
                for k in 0..f.ewords as usize {
                    let um = f.easy_use[lb + k];
                    bad = bad | mf.mm[base + k] & um | um & ~mf.di[base + k];
                }
                if bad == 0 {
                    continue;
                }
            }
            copy_words(mf.s_ctx.mi[0..wu], mf.mi[base..base + wu]);
            copy_words(mf.s_ctx.di[0..wu], mf.di[base..base + wu]);
            copy_words(mf.s_ctx.mm[0..wu], mf.mm[base..base + wu]);
            for e in f.ev_start[bi as usize]..f.ev_start[bi as usize + 1] {
                let ev = *f.events.at(e as usize);
                mf.s_ctx.step(forest, bi, &ev, &mut mf.s_scratch, &mut mf.s_sub, true, &mut mf.errs);
            }
        }
    }
}

spec fn df_sub(a: u64, b: u64) bool {
    return (a & ~b) == 0;
}

spec fn df_bit(w: u64, b: u64) bool
    requires b < 64
{
    return (w >> b & 1u64) != 0;
}

spec fn live_transfer(use_w: u64, def_w: u64, out_w: u64) u64 {
    return use_w | out_w & ~def_w;
}

lemma df_liveness_transfer_sound(use_w: u64, def_w: u64, o1: u64, o2: u64)
    requires df_sub(o1, o2)
    ensures df_sub(live_transfer(use_w, def_w, o1), live_transfer(use_w, def_w, o2))
    ensures df_sub(use_w, live_transfer(use_w, def_w, o1))
    ensures (live_transfer(use_w, def_w, o1) & (def_w & ~use_w)) == 0u64
    ensures df_sub(o1 & ~def_w, live_transfer(use_w, def_w, o1))
{}

lemma df_liveness_termination_bound(old_w: u64, add_w: u64)
    ensures df_sub(old_w, old_w | add_w)
    ensures (old_w | add_w) != old_w == ((add_w & ~old_w) != 0u64)
    ensures (old_w | add_w | add_w) == (old_w | add_w)
{}

spec fn mf_le(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64) bool {
    return df_sub(mi1, mi2) && df_sub(di2, di1) && df_sub(mm1, mm2);
}

spec fn mf_wf(mi: u64, di: u64) bool {
    return df_sub(di, mi);
}

lemma df_mf_order_laws(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, mi3: u64, di3: u64, mm3: u64)
    ensures mf_le(mi1, di1, mm1, mi1, di1, mm1)
    ensures mf_le(mi1, di1, mm1, mi2, di2, mm2) && mf_le(mi2, di2, mm2, mi1, di1, mm1) ==> mi1 == mi2 && di1 == di2 && mm1 == mm2
    ensures mf_le(mi1, di1, mm1, mi2, di2, mm2) && mf_le(mi2, di2, mm2, mi3, di3, mm3) ==> mf_le(
        mi1,
        di1,
        mm1,
        mi3,
        di3,
        mm3,
    )
{}

lemma df_mf_join_laws(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, umi: u64, udi: u64, umm: u64)
    ensures mf_le(mi1, di1, mm1, mi1 | mi2, di1 & di2, mm1 | mm2)
    ensures mf_le(mi2, di2, mm2, mi1 | mi2, di1 & di2, mm1 | mm2)
    ensures mf_le(mi1, di1, mm1, umi, udi, umm) && mf_le(mi2, di2, mm2, umi, udi, umm) ==> mf_le(
        mi1 | mi2,
        di1 & di2,
        mm1 | mm2,
        umi,
        udi,
        umm,
    )
    ensures mf_wf(mi1, di1) && mf_wf(mi2, di2) ==> mf_wf(mi1 | mi2, di1 & di2)
    ensures ((mi1 | mi2) != mi1 || (di1 & di2) != di1 || (mm1 | mm2) != mm1) == !mf_le(mi2, di2, mm2, mi1, di1, mm1)
{}

lemma df_transfer_assign_sound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, m: u64, anc: u64)
    requires mf_le(mi1, di1, mm1, mi2, di2, mm2)
    ensures mf_le(mi1 | m | anc, di1 | m, mm1 & ~m, mi2 | m | anc, di2 | m, mm2 & ~m)
    ensures mf_wf(mi1, di1) ==> mf_wf(mi1 | m | anc, di1 | m)
    ensures df_sub(m, mi1 | m | anc) && df_sub(m, di1 | m) && (mm1 & ~m & m) == 0u64
    ensures df_sub(anc, mi1 | m | anc)
    ensures ((mi1 | m | anc) & ~(m | anc)) == (mi1 & ~(m | anc))
    ensures ((di1 | m) & ~m) == (di1 & ~m)
    ensures (mm1 & ~m & ~m) == (mm1 & ~m)
{}

lemma df_transfer_dead_sound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, m: u64)
    requires mf_le(mi1, di1, mm1, mi2, di2, mm2)
    ensures mf_le(mi1 & ~m, di1 & ~m, mm1 & ~m, mi2 & ~m, di2 & ~m, mm2 & ~m)
    ensures mf_wf(mi1, di1) ==> mf_wf(mi1 & ~m, di1 & ~m)
    ensures (mi1 & ~m & m) == 0u64 && (di1 & ~m & m) == 0u64 && (mm1 & ~m & m) == 0u64
    ensures (mi1 & ~m & ~m) == (mi1 & ~m) && (di1 & ~m & ~m) == (di1 & ~m) && (mm1 & ~m & ~m) == (mm1 & ~m)
{}

lemma df_transfer_move_sound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, m: u64)
    requires mf_le(mi1, di1, mm1, mi2, di2, mm2)
    ensures mf_le(mi1 & ~m, di1 & ~m, mm1 | m, mi2 & ~m, di2 & ~m, mm2 | m)
    ensures mf_wf(mi1, di1) ==> mf_wf(mi1 & ~m, di1 & ~m)
    ensures (mi1 & ~m & m) == 0u64 && (di1 & ~m & m) == 0u64 && df_sub(m, mm1 | m)
    ensures (mi1 & ~m & ~m) == (mi1 & ~m) && (di1 & ~m & ~m) == (di1 & ~m) && ((mm1 | m) & ~m) == (mm1 & ~m)
{}

lemma df_easy_block_sound(di: u64, mm: u64, um: u64, a: u64, bit: u64)
    requires bit < 64 && (mm & um | um & ~di) == 0u64 && df_bit(um, bit)
    ensures df_bit(di, bit) && !df_bit(mm, bit)
    ensures df_bit(di | a, bit) && !df_bit(mm & ~a, bit)
{}

lemma df_moveflow_termination_bound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64)
    ensures mf_le(mi1, di1, mm1, mi1 | mi2, di1 & di2, mm1 | mm2)
    ensures ((mi1 | mi2) != mi1 || (di1 & di2) != di1 || (mm1 | mm2) != mm1) == ((mi2 & ~mi1) != 0u64 || (di1 & ~di2) != 0u64 || (mm2 & ~mm1) != 0u64)
    ensures (mi1 | mi2 | mi2) == (mi1 | mi2) && (di1 & di2 & di2) == (di1 & di2) && (mm1 | mm2 | mm2) == (mm1 | mm2)
{}

lemma df_bit_index_bounds(npaths: nat, i: nat)
    requires i < npaths
    ensures i / 64 < if npaths == 0 {
        1
    } else {
        (npaths + 63) / 64
    }
    ensures i % 64 < 64
{}
