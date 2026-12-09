// Initialization, move, and storage dataflow over Core IR: dense bit sets at block
// boundaries only, a change-driven work queue, and per-block event replay for statement-exact error
// checks. Merge rules: maybe-init and maybe-moved join by union, definitely-init by intersection.
import lexer::token as tok;
import ir::core as ir;
import borrowck::move_paths as mp;
import borrowck::facts as bf;

/// Move/init error kinds (MoveErr.kind).
pub(package) const ME_UNINIT: u8 = 0; // read of a never-initialized-on-some-path place
pub(package) const ME_MOVED: u8 = 1; // read of a maybe-moved place
pub(package) const ME_DOUBLE_MOVE: u8 = 2; // second move of a maybe-moved place
pub(package) const ME_PARTIAL: u8 = 3; // whole-value read while a sub-place is moved out

/// One use-after-move style error: kind, move path, and the offending point and span.
pub(package) struct MoveErr {
    pub(package) kind: u8,
    pub(package) path: u32,
    pub(package) point: u32,
    pub(package) span: tok::Span,
}

/// Block successor and predecessor lists of one body in CSR form, plus its RPO.
pub(package) struct Cfg {
    pub(package) nblocks: u32,
    pub(package) succ: Vector<u32>, // flat successor pool
    pub(package) succ_start: Vector<u32>, // per block (+ sentinel)
    pub(package) pred: Vector<u32>,
    pub(package) pred_start: Vector<u32>,
    pub(package) rpo: Vector<u32>, // reachable blocks in reverse postorder from the entry
    pub(package) rpo_pos: Vector<u32>, // per block: its index in `rpo` (unreachable: 0xFFFFFFFF)
    pub(package) acyclic: bool, // no back edge: one forward pass over `rpo` reaches the dataflow fixpoint
    s_cnt: Vector<u32>, // reused per-block counting scratch for the predecessor inversion
    s_color: Vector<u8>, // reused DFS colors (0 white / 1 grey / 2 black)
    s_stack: Vector<u64>, // reused DFS frames: block << 32 | next successor index
}

/// The control-flow graph of `b`, freshly allocated, with predecessors built.
pub(package) fn build_cfg(b: &ir::CoreBody) Cfg {
    let mut c = Cfg::empty();
    c.build_into(b);
    c.build_preds();
    return c;
}

extend Cfg {
    /// A graph with no blocks and no heap storage; `build_into` fills it.
    pub(package) const fn empty() Cfg {
        return Cfg { acyclic: true };
    }

    /// Heap bytes kept across bodies (capacity, not length).
    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.succ.capacity() * sizeof(u32) + self.succ_start.capacity() * sizeof(u32) + self.pred.capacity() * sizeof(u32) + self.pred_start.capacity() * sizeof(u32) + self.rpo.capacity() * sizeof(u32) + self.rpo_pos.capacity() * sizeof(u32) + self.s_cnt.capacity() * sizeof(u32) + self.s_color.capacity() * sizeof(u8) + self.s_stack.capacity() * sizeof(u64)) as u64;
    }

    /// Reset-and-fill in place, keeping vector capacity across bodies (the reusable-context path).
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody) {
        let c = self; // keep the body below identical to the by-value builder
        let n = b.blocks.len() as u32;
        c.nblocks = n;
        c.succ.truncate(0);
        c.succ_start.truncate(0);
        c.pred.truncate(0);
        c.pred_start.truncate(0);
        for bi in 0..n {
            c.succ_start.push(c.succ.len() as u32);
            let t = b.blocks.at(bi as usize).term;
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_ASSERT || t.kind == ir::TM_DROP {
                if t.t0 != ir::IR_NONE {
                    c.succ.push(t.t0);
                }
            } else if t.kind == ir::TM_SWITCH {
                for i in 0..t.sw_len {
                    let tgt = (b.switch_pool[(t.sw_start + i) as usize] & 0xFFFFFFFFu64) as u32;
                    c.succ.push(tgt);
                }
                if t.t0 != ir::IR_NONE {
                    c.succ.push(t.t0);
                }
            }
        }
        c.succ_start.push(c.succ.len() as u32);
        // Reverse postorder + back-edge detection from the entry (iterative three-color DFS).
        // On a DAG, RPO is a topological order, so one forward dataflow pass is the fixpoint.
        c.rpo.truncate(0);
        c.rpo_pos.truncate(0);
        c.acyclic = true;
        for _i in 0..n {
            c.rpo_pos.push(0xFFFFFFFFu32);
        }
        if n == 0 {
            return;
        }
        c.s_color.truncate(0);
        c.s_color.resize_default(n as usize);
        c.s_stack.truncate(0);
        c.s_stack.push(b.entry as u64 << 32);
        c.s_color.set(b.entry as usize, 1);
        while c.s_stack.len() != 0 {
            let fr = c.s_stack[c.s_stack.len() - 1];
            let node = (fr >> 32) as u32;
            let ei = (fr & 0xFFFFFFFFu64) as u32;
            if c.succ_start[node as usize] + ei < c.succ_start[node as usize + 1] {
                c.s_stack.set(c.s_stack.len() - 1, fr + 1);
                let t = c.succ[(c.succ_start[node as usize] + ei) as usize];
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
        for i in 0..c.rpo.len() {
            c.rpo_pos.set(c.rpo[i] as usize, i as u32);
        }
    }

    /// Invert successors into predecessor lists (two passes: counts, then fill). Liveness is the
    /// only consumer, so this runs lazily: zero-loan bodies never pay for it. Idempotent per body:
    /// build_into truncates pred_start, and a filled list is left alone.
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

/// Backward local liveness at block boundaries from the generator's use/def summaries.
pub(package) struct Liveness {
    pub(package) words: u32,
    pub(package) live_in: Vector<u64>, // per block * words
    pub(package) live_out: Vector<u64>,
    pub(package) pushes: u32, // fixpoint queue pushes, seeds included (asserted within the monotone bound)
    s_queue: Vector<u32>, // reused work queue / queued-flags for the fixpoint
    s_queued: Vector<bool>,
}

/// Per-block origin liveness of `f` over `c`, freshly allocated.
pub(package) fn solve_liveness(f: &bf::BodyFacts, c: &Cfg) Liveness {
    let mut lv = Liveness::empty();
    lv.build_into(f, c);
    return lv;
}

extend Liveness {
    /// A solution with no rows; `build_into` fills it.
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

    /// Heap bytes kept across bodies (capacity, not length).
    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.live_in.capacity() * sizeof(u64) + self.live_out.capacity() * sizeof(u64) + self.s_queue.capacity() * sizeof(u32) + self.s_queued.capacity() * sizeof(bool)) as u64;
    }

    /// Solve in place, keeping row capacity from earlier bodies.
    pub(package) fn build_into(self: &mut Self, f: &bf::BodyFacts, c: &Cfg) {
        let lv = self;
        let w = f.lwords;
        lv.words = w;
        // Rows keep their capacity from earlier bodies; the zero refill is one memset per row.
        let need = (c.nblocks * w) as usize;
        lv.live_in.truncate(0);
        lv.live_in.resize_default(need);
        lv.live_out.truncate(0);
        lv.live_out.resize_default(need);
        // Seed so the LIFO pops visit reachable blocks in POSTORDER (successors before
        // predecessors): liveness flows backward, so each block then sees converged successors on
        // its first visit instead of zeros. Unreachable blocks still run once, after them, so the
        // converged state matches the old every-block seed exactly.
        lv.s_queued.truncate(0);
        lv.s_queue.truncate(0);
        lv.s_queued.resize_default(c.nblocks as usize);
        for i in 0..c.rpo.len() {
            lv.s_queued.set(c.rpo[i] as usize, true);
        }
        for bi in 0..c.nblocks {
            if !lv.s_queued[bi as usize] {
                // Popped after the postorder run.
                lv.s_queue.push(bi);
            }
        }
        for i in 0..c.rpo.len() {
            lv.s_queue.push(c.rpo[i]);
        }
        for bi in 0..c.nblocks {
            lv.s_queued.set(bi as usize, true);
        }
        lv.pushes = c.nblocks;
        // Monotone bound: rows only gain bits, so a block's visit changes its rows at most 2 * 64 * w
        // times, and each change queues at most the block's predecessors.
        let bound = c.nblocks as u64 + 128 * c.succ.len() as u64 * w as u64;
        // Rows are sized once above; every `base/succ*w + k` is `< nblocks*w = row.len()`, so the
        // per-word inner loop indexes unchecked (super-c has no BCE pass, so this drops it by hand).
        let pin = lv.live_in.as_mut_ptr();
        let pout = lv.live_out.as_mut_ptr();
        let puse = f.luse.as_ptr();
        let pdef = f.ldef.as_ptr();
        while lv.s_queue.len() != 0 {
            let bi = lv.s_queue[lv.s_queue.len() - 1];
            let _ = lv.s_queue.pop();
            lv.s_queued.set(bi as usize, false);
            let base = (bi * w) as usize;
            let mut changed = false;
            for k in 0..w {
                let mut o: u64 = 0;
                for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                    o = o | unsafe *(pin + (c.succ[s as usize] * w + k) as usize);
                }
                unsafe {
                    let bk = base + k as usize;
                    if o != *(pout + bk) {
                        *(pout + bk) = o;
                        changed = true;
                    }
                    let inw = *(puse + bk) | o & ~*(pdef + bk);
                    if inw != *(pin + bk) {
                        *(pin + bk) = inw;
                        changed = true;
                    }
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

/// The move/init dataflow solution of one body: per-block entry states and the errors found.
pub(package) struct MoveFlow {
    pub(package) npaths: u32,
    pub(package) words: u32,
    pub(package) mi: Vector<u64>, // block-entry maybe-init
    pub(package) di: Vector<u64>, // block-entry definitely-init
    pub(package) mm: Vector<u64>, // block-entry maybe-moved
    pub(package) errs: Vector<MoveErr>,
    pub(package) pushes: u32, // fixpoint visits: the RPO sweep plus every queue push (asserted within the monotone bound)
    s_reached: Vector<bool>, // reused per-block reached markers + work queue for the fixpoint
    s_queue: Vector<u32>,
    s_queued: Vector<bool>,
    s_ctx: FlowCtx, // reused per-block scratch state (mi/di/mm) applied during event replay
    s_scratch: Vector<u32>, // reused move-forest DFS stack + subtree buffer
    s_sub: Vector<u32>,
}

struct FlowCtx {
    pub(package) mi: Vector<u64>,
    pub(package) di: Vector<u64>,
    pub(package) mm: Vector<u64>,
}

// Unchecked bit ops on a dataflow row. Precondition (held everywhere they are called): `i` is a
// move-path id < npaths and `v` holds ceil(npaths/64) words, so `w = i/64 < v.len()`. The
// id<npaths<->word-count invariant is not one bounds-check elimination proves, so this hot inner
// loop drops the guard by hand.
const fn bit_get(v: &Vector<u64>, i: u32) bool {
    let w = (i / 64) as usize;
    return (unsafe *(v.as_ptr() + w) >> (i & 63) as u64 & 1u64) != 0;
}

const fn bit_set(v: &mut Vector<u64>, i: u32) {
    let w = (i / 64) as usize;
    unsafe {
        let p = v.as_mut_ptr() + w;
        *p = *p | 1u64 << (i & 63) as u64;
    }
}

const fn bit_clear(v: &mut Vector<u64>, i: u32) {
    let w = (i / 64) as usize;
    unsafe {
        let p = v.as_mut_ptr() + w;
        *p = *p & ~(1u64 << (i & 63) as u64);
    }
}

// Copy the `w` words at `src` to `dst`. Unsafe: the caller promises `w` valid words at each, in rows
// that do not overlap. As views, a `[]mut` and a `[]` are apart, so the copy needs no overlap check.
unsafe const fn copy_row(dst: *mut u64, src: *const u64, w: usize) {
    copy_words(unsafe SliceMut::<u64> { ptr: dst, len: w }, unsafe Slice::<u64> { ptr: src, len: w });
}

const fn copy_words(dst: []mut u64, src: []u64) {
    for k in 0..dst.len() {
        dst[k] = src[k];
    }
}

/// Apply one init/move event to caller-held state rows (the transfer function, reporting-free).
/// EV_MOVE_CUT applies as a move.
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

// The state change of an event of kind `k` (EV_ASSIGN, EV_DEAD, or a move) on `path`, whose subtree
// is `sub`. Inlined into the hot replay so each caller keeps its own straight-line row updates.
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
        // A partial write leaves ancestors only maybe-initialized.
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
    // Apply one event to the scratch state; when `report` is set, emit errors against it.
    fn step(
        self: &mut Self,
        forest: &mp::MoveForest,
        ev: &bf::Event,
        scratch: &mut Vector<u32>,
        sub: &mut Vector<u32>,
        report: bool,
        errs: &mut Vector<MoveErr>,
    ) {
        // Reads (EV_USE, and EV_MOVE_CUT which never mutates here) only matter when reporting;
        // in the fixpoint's silent replays (the majority of all event work) they are no-ops,
        // so skip the subtree materialization entirely.
        if !report && ev.kind() != bf::EV_ASSIGN && ev.kind() != bf::EV_DEAD && ev.kind() != bf::EV_MOVE {
            return;
        }
        // Leaf paths (no tracked sub-places) are the overwhelming majority; inline their one-element
        // subtree here so the hot replay skips the out-of-line, cross-TU `subtree` call.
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
        // EV_MOVE / EV_USE: the read must see an initialized, unmoved place.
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
                errs.push(MoveErr { kind: k, path: ev.path(), point: ev.point, span: ev.span });
            } else if !di_any {
                // Not definitely initialized: uninitialized on at least one path.
                errs.push(MoveErr { kind: ME_UNINIT, path: ev.path(), point: ev.point, span: ev.span });
            } else if !mm_here {
                // Whole-value read while a sub-place is moved out and not reinitialized.
                for i in 0..sub.len() {
                    if bit_get(&self.mm, sub[i]) && !bit_get(&self.di, sub[i]) {
                        errs.push(MoveErr { kind: ME_PARTIAL, path: sub[i], point: ev.point, span: ev.span });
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

/// The move/init solution of `b`, freshly allocated; `errs` holds every move error.
pub(package) fn solve_moves(b: &ir::CoreBody, forest: &mp::MoveForest, f: &bf::BodyFacts, c: &Cfg) MoveFlow {
    let mut mf = MoveFlow::empty();
    mf.build_into(b, forest, f, c);
    return mf;
}

extend MoveFlow {
    /// A solution with no paths; `build_into` fills it.
    pub(package) const fn empty() MoveFlow {
        return MoveFlow {};
    }

    /// Heap bytes kept across bodies (capacity, not length).
    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.mi.capacity() * sizeof(u64) + self.di.capacity() * sizeof(u64) + self.mm.capacity() * sizeof(u64) + self.errs.capacity() * sizeof(MoveErr) + self.s_reached.capacity() * sizeof(bool) + self.s_queue.capacity() * sizeof(u32) + self.s_queued.capacity() * sizeof(bool) + self.s_scratch.capacity() * sizeof(u32) + self.s_sub.capacity() * sizeof(u32) + (self.s_ctx.mi.capacity() + self.s_ctx.di.capacity() + self.s_ctx.mm.capacity()) * 8) as u64;
    }

    /// True when block `bi` is reachable from `b.entry` in the solved CFG.
    pub(package) const fn reached(self: &Self, bi: u32) bool {
        return bi as usize < self.s_reached.len() && self.s_reached[bi as usize];
    }

    /// May move path `path` hold a value just before `point` of block `bi` (after `build_into`)? The
    /// block's state-changing events before the point replay over its entry row. A path holds a value
    /// when a path of its subtree may be initialized and is a leaf or has storage no child tracks
    /// (`MoveForest.covered`): moving every member out one by one empties the whole.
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
            self.s_ctx.step(forest, &ev, &mut self.s_scratch, &mut self.s_sub, false, &mut self.errs);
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

    /// Solve in place, keeping capacity from earlier bodies.
    pub(package) fn build_into(self: &mut Self, b: &ir::CoreBody, forest: &mp::MoveForest, f: &bf::BodyFacts, c: &Cfg) {
        let mf = self;
        let npaths = forest.paths.len() as u32;
        let mut w = (npaths + 63) / 64;
        if w == 0 {
            w = 1;
        }
        mf.npaths = npaths;
        mf.words = w;
        mf.errs.truncate(0);
        // Entry states: nothing reachable yet except the entry block, whose arguments and item-storage
        // roots are fully initialized. Unreached blocks start all-empty and fill by union/intersection
        // as predecessors reach them, so the DI intersection needs a reached marker to avoid treating
        // untouched blocks as "everything definite".
        // Rows keep their capacity from earlier bodies; the zero refill is one memset per row.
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
        // Seed the entry block.
        mf.s_scratch.truncate(0);
        mf.s_sub.truncate(0);
        for l in 0..b.locals.len() {
            let st = b.locals.at(l).storage;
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
        // Acyclic bodies (the common case): RPO is a topological order, so every block's entry
        // state is final on first touch: one fused pass replays events WITH reporting and
        // propagates, and both the change-driven queue and the separate reporting pass vanish.
        // Cyclic bodies keep the queue and report after convergence.
        let fused = c.acyclic;
        mf.s_queued.truncate(0);
        mf.s_queue.truncate(0);
        if !fused {
            mf.s_queued.resize_default(c.nblocks as usize);
        }
        let mut ri: usize = 0;
        mf.pushes = c.rpo.len() as u32;
        // Monotone bound: a block's entry row changes once on first reach, then only when one of
        // its 3 * npaths bits flips one way; each change queues the block at most once.
        let bound = 2 * c.nblocks as u64 + 3 * c.succ.len() as u64 * npaths as u64;
        // Raw row pointers: mf.mi/di/mm and ctx.mi/di/mm are sized once above and never grow inside
        // the fixpoint (errors only accumulate under `fused`/reporting replays), so these stay
        // valid. Every `base/tb + k` is `< nblocks*w = row.len()`, so the per-word loops index unchecked.
        let pmi = mf.mi.as_mut_ptr();
        let pdi = mf.di.as_mut_ptr();
        let pmm = mf.mm.as_mut_ptr();
        let qmi = mf.s_ctx.mi.as_mut_ptr();
        let qdi = mf.s_ctx.di.as_mut_ptr();
        let qmm = mf.s_ctx.mm.as_mut_ptr();
        loop {
            let mut bi: u32 = 0;
            let mut sweep = false;
            if ri < c.rpo.len() {
                // First (both modes): one exact-RPO sweep, so every block's first visit sees all
                // its already-swept predecessors converged; only back edges re-enter via the queue.
                bi = c.rpo[ri];
                ri += 1;
                sweep = true;
            } else if fused || mf.s_queue.len() == 0 {
                break;
            } else {
                bi = mf.s_queue[0];
                // Take the front slot and move the last entry into it: O(1), in no topological order.
                mf.s_queue.set(0, mf.s_queue[mf.s_queue.len() - 1]);
                let _ = mf.s_queue.pop();
                mf.s_queued.set(bi as usize, false);
            }
            let base = (bi * w) as usize;
            // A block with no move events has an identity transfer, so its exit state IS its entry
            // row: skip the copy-to-ctx and the event pass, and propagate straight from mf's row.
            let mut smi = pmi;
            let mut sdi = pdi;
            let mut smm = pmm;
            let mut soff = base;
            // The fused single pass replays the full stream (reads feed its reporting); the silent
            // queue replays stream only the state-changing events, so read-only blocks keep the
            // identity fast path.
            let mut es = f.ev_start[bi as usize];
            let mut ee = f.ev_start[bi as usize + 1];
            if !fused {
                es = f.mev_start[bi as usize];
                ee = f.mev_start[bi as usize + 1];
            }
            if es != ee {
                unsafe {
                    copy_row(qmi, pmi + base, w as usize);
                    copy_row(qdi, pdi + base, w as usize);
                    copy_row(qmm, pmm + base, w as usize);
                }
                for e in es..ee {
                    let ev = if fused {
                        *f.events.at(e as usize)
                    } else {
                        *f.mev.at(e as usize)
                    };
                    mf.s_ctx.step(forest, &ev, &mut mf.s_scratch, &mut mf.s_sub, fused, &mut mf.errs);
                }
                smi = qmi;
                sdi = qdi;
                smm = qmm;
                soff = 0;
            }
            for s in c.succ_start[bi as usize]..c.succ_start[bi as usize + 1] {
                let t = c.succ[s as usize];
                let tb = (t * w) as usize;
                let mut changed = false;
                if !mf.s_reached[t as usize] {
                    mf.s_reached.set(t as usize, true);
                    // `bi` was reached before its visit (an earlier predecessor in the sweep, or the queue),
                    // so `t`, not reached yet, is another block: its row is apart from the source row.
                    unsafe {
                        copy_row(pmi + tb, smi + soff, w as usize);
                        copy_row(pdi + tb, sdi + soff, w as usize);
                        copy_row(pmm + tb, smm + soff, w as usize);
                    }
                    changed = true;
                } else {
                    for k in 0..w as usize {
                        unsafe {
                            let mi2 = *(pmi + tb + k) | *(smi + soff + k);
                            let di2 = *(pdi + tb + k) & *(sdi + soff + k);
                            let mm2 = *(pmm + tb + k) | *(smm + soff + k);
                            if mi2 != *(pmi + tb + k) || mm2 != *(pmm + tb + k) || di2 != *(pdi + tb + k) {
                                *(pmi + tb + k) = mi2;
                                *(pdi + tb + k) = di2;
                                *(pmm + tb + k) = mm2;
                                changed = true;
                            }
                        }
                    }
                }
                if !fused && changed && !mf.s_queued[t as usize] {
                    // During the sweep, forward targets get their visit later in RPO anyway; only a
                    // back (or self) edge needs the queue.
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
            // The single pass already reported.
            return;
        }
        // Reporting pass: replay every reached block once against its fixpoint entry state. A block
        // with no events (or none the replay could report on) skips entirely.
        for bi in 0..c.nblocks {
            if !mf.s_reached[bi as usize] || !f.rep_blk[bi as usize] {
                continue;
            }
            let base = (bi * w) as usize;
            if f.easy_blk[bi as usize] {
                // Easy block (assigns + root-leaf uses only): a use can only error if its path's
                // entry maybe-moved bit is set or its entry definitely-init bit is clear: the
                // block's own assigns strictly improve both. Clean entry bits are proof; a dirty
                // word falls through to the exact replay.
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
            unsafe {
                copy_row(qmi, pmi + base, w as usize);
                copy_row(qdi, pdi + base, w as usize);
                copy_row(qmm, pmm + base, w as usize);
            }
            for e in f.ev_start[bi as usize]..f.ev_start[bi as usize + 1] {
                let ev = *f.events.at(e as usize);
                mf.s_ctx.step(forest, &ev, &mut mf.s_scratch, &mut mf.s_sub, true, &mut mf.errs);
            }
        }
    }
}

// ---- Dataflow lattice, transfer-function, and termination-bound proofs -----------------------------------

spec fn df_sub(a: u64, b: u64) bool {
    return (a & ~b) == 0;
}

spec fn df_bit(w: u64, b: u64) bool
    requires b < 64
{
    return (w >> b & 1u64) != 0;
}

/// Backward liveness word transfer: `live_in = use | (live_out & ~def)`.
spec fn live_transfer(use_w: u64, def_w: u64, out_w: u64) u64 {
    return use_w | out_w & ~def_w;
}

/// Liveness transfer is monotone in `live_out` and preserves exact gen/kill semantics.
lemma df_liveness_transfer_sound(use_w: u64, def_w: u64, o1: u64, o2: u64)
    requires df_sub(o1, o2)
    ensures df_sub(live_transfer(use_w, def_w, o1), live_transfer(use_w, def_w, o2))
    ensures df_sub(use_w, live_transfer(use_w, def_w, o1))
    ensures (live_transfer(use_w, def_w, o1) & (def_w & ~use_w)) == 0u64
    ensures df_sub(o1 & ~def_w, live_transfer(use_w, def_w, o1))
{}

/// Liveness join strict-progress invariant: joining `add_w` into `old_w` preserves every set bit
/// (`df_sub(old_w, old_w | add_w)`), and whenever the word changes (`(old_w | add_w) != old_w`),
/// at least one previously-clear bit becomes set (`(add_w & ~old_w) != 0`), so each 64-bit word
/// can change at most 64 times.
lemma df_liveness_termination_bound(old_w: u64, add_w: u64)
    ensures df_sub(old_w, old_w | add_w)
    ensures (old_w | add_w) != old_w == ((add_w & ~old_w) != 0u64)
    ensures (old_w | add_w | add_w) == (old_w | add_w)
{}

/// Move/init lattice partial order: maybe-init and maybe-moved grow; definitely-init shrinks.
spec fn mf_le(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64) bool {
    return df_sub(mi1, mi2) && df_sub(di2, di1) && df_sub(mm1, mm2);
}

/// Move/init lattice well-formedness: every definitely-initialized path is also maybe-initialized.
spec fn mf_wf(mi: u64, di: u64) bool {
    return df_sub(di, mi);
}

/// Move/init lattice order is reflexive, antisymmetric, and transitive.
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

/// Move/init join `(mi1 | mi2, di1 & di2, mm1 | mm2)` is the least upper bound, preserves `di <= mi`,
/// and detects change iff the incoming state is not already `<=` the target state.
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

/// `EV_ASSIGN` transfer on subtree mask `m` and ancestor mask `anc`: preserves `di <= mi`, is
/// monotone in `(mi, di, mm)`, sets `mi`/`di` and clears `mm` on `m`, marks `anc` maybe-init,
/// and leaves all unrelated paths untouched.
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

/// `EV_DEAD` transfer on subtree mask `m`: preserves `di <= mi`, is monotone, clears all three bits
/// on `m`, and frames all other paths.
lemma df_transfer_dead_sound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, m: u64)
    requires mf_le(mi1, di1, mm1, mi2, di2, mm2)
    ensures mf_le(mi1 & ~m, di1 & ~m, mm1 & ~m, mi2 & ~m, di2 & ~m, mm2 & ~m)
    ensures mf_wf(mi1, di1) ==> mf_wf(mi1 & ~m, di1 & ~m)
    ensures (mi1 & ~m & m) == 0u64 && (di1 & ~m & m) == 0u64 && (mm1 & ~m & m) == 0u64
    ensures (mi1 & ~m & ~m) == (mi1 & ~m) && (di1 & ~m & ~m) == (di1 & ~m) && (mm1 & ~m & ~m) == (mm1 & ~m)
{}

/// `EV_MOVE` / `EV_MOVE_CUT` transfer on subtree mask `m`: preserves `di <= mi`, is monotone,
/// clears `mi`/`di` and sets `mm` on `m`, and frames all other paths.
lemma df_transfer_move_sound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64, m: u64)
    requires mf_le(mi1, di1, mm1, mi2, di2, mm2)
    ensures mf_le(mi1 & ~m, di1 & ~m, mm1 | m, mi2 & ~m, di2 & ~m, mm2 | m)
    ensures mf_wf(mi1, di1) ==> mf_wf(mi1 & ~m, di1 & ~m)
    ensures (mi1 & ~m & m) == 0u64 && (di1 & ~m & m) == 0u64 && df_sub(m, mm1 | m)
    ensures (mi1 & ~m & ~m) == (mi1 & ~m) && (di1 & ~m & ~m) == (di1 & ~m) && ((mm1 | m) & ~m) == (mm1 & ~m)
{}

/// Easy-block fast path (`MoveFlow::build_into`): when `(mm & um) | (um & ~di) == 0`, every used
/// path is definitely initialized and not maybe-moved, and any local assign `a` in the block keeps
/// that invariant true.
lemma df_easy_block_sound(di: u64, mm: u64, um: u64, a: u64, bit: u64)
    requires bit < 64 && (mm & um | um & ~di) == 0u64 && df_bit(um, bit)
    ensures df_bit(di, bit) && !df_bit(mm, bit)
    ensures df_bit(di | a, bit) && !df_bit(mm & ~a, bit)
{}

/// Move/init fixpoint strict-progress invariant: every non-trivial join moves strictly upward in
/// `mf_le` by flipping at least one `mi`/`mm` bit from 0 to 1 or one `di` bit from 1 to 0, and
/// joining is idempotent once absorbed.
lemma df_moveflow_termination_bound(mi1: u64, di1: u64, mm1: u64, mi2: u64, di2: u64, mm2: u64)
    ensures mf_le(mi1, di1, mm1, mi1 | mi2, di1 & di2, mm1 | mm2)
    ensures ((mi1 | mi2) != mi1 || (di1 & di2) != di1 || (mm1 | mm2) != mm1) == ((mi2 & ~mi1) != 0u64 || (di1 & ~di2) != 0u64 || (mm2 & ~mm1) != 0u64)
    ensures (mi1 | mi2 | mi2) == (mi1 | mi2) && (di1 & di2 & di2) == (di1 & di2) && (mm1 | mm2 | mm2) == (mm1 | mm2)
{}

/// Unchecked bit-index bounds for `bit_get`/`bit_set`/`bit_clear` over `ceil(npaths/64)` words.
lemma df_bit_index_bounds(npaths: nat, i: nat)
    requires i < npaths
    ensures i / 64 < if npaths == 0 {
        1
    } else {
        (npaths + 63) / 64
    }
    ensures i % 64 < 64
{}
