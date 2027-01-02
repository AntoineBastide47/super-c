// Shared codegen CFG block layout, loop/frequency analysis, slot coloring, and spans.
import codegen::live::core as *;
import codegen::live::folds as *;
import codegen::live::assign as *;
import lir::ir as *;
import lir::verify as lv;
import ast::ast as ast;

extend Live {
    pub(package) const fn uses_of(self: &Self, i: u32) Slice<Value> {
        let a = self.ua[i as usize] as usize;
        return self.uv[a..a + self.un[i as usize] as usize];
    }

    pub(package) const fn advance(self: &mut Self, b: &Body, i: u32) {
        let a = self.ua[i as usize];
        for u in a..a + self.un[i as usize] {
            let x = self.vix(b, self.uv[u as usize]);
            self.next[x as usize] = self.use_next[u as usize];
        }
    }

    pub(package) fn back_param(self: &Self, b: &Body, t: Inst, v: Value, pos: u32) u32 {
        let ne = jb_edges(t);
        for e in 0..ne {
            let x = edge_of(b, t, e);
            let tk = b.edge_target(x);
            if self.pos[tk as usize] > pos {
                continue;
            }
            let tb = b.blocks[tk as usize];
            for q in 0..b.edge_nargs(x) {
                if self.arg(b, x, q) != v {
                    continue;
                }
                let px = b.insts.len() as u32 + tb.param_start + q;
                if ne == 2 {
                    let ob = b.edge_target(edge_of(b, t, 1 - e));
                    let o = self.pos[ob as usize];
                    if self.lend[tk as usize] == NONE || self.in_loop(tk, ob) || o != NONE && self.end[px as usize] >= o && reads_before(
                        self,
                        b,
                        ob,
                        tk,
                        VPARAM | px - b.insts.len() as u32,
                        &self.pos,
                        self.end[px as usize],
                    ) {
                        return NONE;
                    }
                }
                return px;
            }
        }
        return NONE;
    }

    /// Mark shrink-wrap framed region (`self.after`): every block reachable from `framed` plus
    /// enclosing loops so no warm block enters and leaves a frame inside a loop.
    pub(package) fn set_after(self: &mut Self, b: &Body, framed: &Vector<bool>) {
        let nb = b.blocks.len();
        let mut root = replace(&mut self.tmp_u32a, Vector::<u32>::new());
        let mut es = replace(&mut self.tmp_es, Vector::<u32>::new());
        let mut fr = replace(&mut self.tmp_b1, Vector::<bool>::new());
        let mut looped = replace(&mut self.tmp_b2, Vector::<bool>::new());
        let mut seen = replace(&mut self.tmp_seen, Vector::<bool>::new());
        let mut work = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        defer {
            self.tmp_u32a = root;
            self.tmp_es = es;
            self.tmp_b1 = fr;
            self.tmp_b2 = looped;
            self.tmp_seen = seen;
            self.tmp_u32b = work;
        }
        root.truncate(0);
        for k in 0..nb {
            root.push(k as u32);
        }
        es.truncate(0);
        for k in 0..nb {
            if !self.rare[k] {
                continue;
            }
            let bk = b.blocks[k];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
            for e in 0..es.len() {
                let s = b.edge_target(es[e]);
                if self.rare[s as usize] {
                    let x = find_root(&mut root, k as u32);
                    let y = find_root(&mut root, s);
                    if x != y {
                        root[x.max(y) as usize] = x.min(y);
                    }
                }
            }
        }
        fill(&mut fr, nb, false);
        for k in 0..nb {
            if framed[k] {
                fr[find_root(&mut root, k as u32) as usize] = true;
            }
        }
        fill(&mut looped, nb, false);
        for k in 0..nb {
            if framed[k] && !self.rare[k] && self.inner[k] != NONE {
                looped[self.outermost(k as u32) as usize] = true;
            }
        }
        self.after.truncate(0);
        for k in 0..nb {
            self.after.push(
                self.rare[k] && fr[find_root(&mut root, k as u32) as usize] || framed[k] || self.inner[k] != NONE && looped[self.outermost(
                    k as u32,
                ) as usize],
            );
        }
        fill(&mut seen, nb, false);
        work.truncate(0);
        if nb != 0 && !self.after[0] {
            seen[0] = true;
            work.push(0);
        }
        while let Some(k) = work.pop() {
            let bk = b.blocks[k as usize];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
            for e in 0..es.len() {
                let s = b.edge_target(es[e]) as usize;
                if !seen[s] && !self.after[s] {
                    seen[s] = true;
                    work.push(s as u32);
                }
            }
        }
        for k in 0..nb {
            if self.rpo[k] != NONE && !seen[k] {
                self.after[k] = true;
            }
        }
    }

    const fn outermost(self: &Self, k: u32) u32 {
        let mut h = self.inner[k as usize];
        while self.parent[h as usize] != NONE {
            h = self.parent[h as usize];
        }
        return h;
    }

    pub(package) fn lives_across(self: &mut Self, p: &Package, b: &Body, d: u32, i: u32) u32 {
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let pd = self.pos[d as usize];
        let res = if (b.pool[b.sig as usize + 2] & AGG) != 0 {
            ni + b.blocks[0].param_start + b.pool[b.sig as usize]
        } else {
            NONE
        };
        let mut n: u32 = 0;
        for x in 0..self.end.len() as u32 {
            let k = self.def_blk[x as usize];
            if x == i || x == res || k == NONE || self.pos[k as usize] == NONE || x < ni && remat_inst(p, b, x) {
                continue;
            }
            let before = if k == d {
                x >= ni && x < nv || x < i || x >= nv && (x - nv) as usize < self.flag_inst.len() && self.flag_inst[(x - nv) as usize] < i
            } else {
                self.pos[k as usize] < pd
            };
            let v = self.val_of(b, x);
            if v != VNONE && before && (self.end[x as usize] > pd || self.end[x as usize] == pd && self.reads_after(
                b,
                d,
                i,
                v,
            )) {
                n += 1;
            }
        }
        return n;
    }

    pub(package) const fn around_cost(self: &Self, d: u32, n: u32, per: u32) u64 {
        return self.freq[d as usize] * 2 * ((n + per - 1) / per) as u64;
    }

    pub(package) fn after_into(self: &mut Self, b: &Body) u64 {
        if self.after[0] {
            return FREQ_MAX;
        }
        return self.after_edges(b, false, false);
    }

    pub(package) fn after_out(self: &mut Self, b: &Body) u64 {
        return self.after_edges(b, true, false);
    }

    pub(package) fn after_out_for(self: &mut Self, b: &Body) u64 {
        return self.after_edges(b, true, true);
    }

    fn after_edges(self: &mut Self, b: &Body, leave: bool, skip_pure_exit: bool) u64 {
        let mut into: u64 = 0;
        for p in 0..b.blocks.len() {
            if self.rpo[p] == NONE || self.after[p] != leave {
                continue;
            }
            let bk = b.blocks[p];
            let tm = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(tm, &mut self.fedges);
            let mut total: u64 = 0;
            for e in 0..self.fedges.len() {
                total += self.edge_weight(tm, e, b.edge_target(self.fedges[e]));
            }
            for e in 0..self.fedges.len() {
                let t = b.edge_target(self.fedges[e]);
                if self.after[t as usize] == leave {
                    continue;
                }
                if skip_pure_exit {
                    let tbk = b.blocks[t as usize];
                    if tbk.len >= 1 && tbk.len <= 18 {
                        let ttm = b.insts[(tbk.start + tbk.len - 1) as usize];
                        if ttm.op == O_RET || ttm.op == O_UNREACHABLE {
                            let mut pure_t = true;
                            for ti in tbk.start..tbk.start + tbk.len - 1 {
                                let top = b.insts[ti as usize].op;
                                if top == O_CALL || top == O_ASM {
                                    pure_t = false;
                                    break;
                                }
                            }
                            if pure_t {
                                continue;
                            }
                        }
                    }
                }
                let mut share = self.freq[p] * self.edge_weight(tm, e, t) / total;
                let mut h = self.inner[p];
                while h != NONE && !self.in_loop(h, t) {
                    share /= FREQ_LOOP;
                    h = self.parent[h as usize];
                }
                into += share;
            }
        }
        return into;
    }

    pub(package) const fn frame_pays(self: &Self, into: u64, around: u64) bool {
        return 3 * into + around < ast::pick(around != 0, 4u64, 2u64) * FREQ_ENTRY;
    }

    pub(package) const fn frame_keeps(self: &Self, into: u64, out: u64, n: u32, per: u32) bool {
        let saves = 2 * ((n + per - 1) / per) as u64;
        return (3 + saves + n as u64) * into + (2 + n as u64) * out < (2 + saves) * FREQ_ENTRY;
    }

    pub(package) const fn frame_half(self: &Self, into: u64, out: u64) bool {
        return 2 * into + out <= FREQ_ENTRY;
    }

    pub(package) const fn frame_half_for(self: &Self, into: u64, out: u64) bool {
        return 2 * into + out <= FREQ_ENTRY || out == 0 && 10 * into <= 9 * FREQ_ENTRY;
    }

    pub(package) fn reads_after(self: &mut Self, b: &Body, k: u32, i: u32, v: Value) bool {
        let bk = b.blocks[k as usize];
        let mut out = replace(&mut self.rd, Vector::<Value>::new());
        let mut found = false;
        for j in i + 1..bk.start + bk.len {
            self.uses_at(b, j, &mut out);
            for u in 0..out.len() {
                found = found || out[u] == v;
            }
            if found {
                break;
            }
        }
        self.rd = out;
        return found;
    }

    pub(package) fn slot_partner(self: &Self, b: &Body, m: u32, px: u32) bool {
        let d = self.def_blk[m as usize];
        let h = self.def_blk[px as usize];
        if self.sole[px as usize] != m || d == NONE || h == NONE || self.pos[d as usize] == NONE || self.pos[h as usize] == NONE {
            return false;
        }
        let ph = self.pos[h as usize];
        let mut l = self.inner[d as usize];
        while l != NONE {
            if ph < self.pos[l as usize] || ph > self.lend[l as usize] {
                return false;
            }
            l = self.parent[l as usize];
        }
        let ni = b.insts.len() as u32;
        let q = px - ni - b.blocks[h as usize].param_start;
        let lo = self.pos[d as usize];
        let hi = self.end[m as usize];
        let mut live = Vector::<bool>::new();
        for p in lo..hi + 1 {
            let t = term(b, self.order[p as usize]);
            let mut other = false;
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                let j = b.edge_target(ed);
                if j == h {
                    other = other || self.arg(b, ed, q) != m;
                    continue;
                }
                let jt = term(b, j);
                if jt.op != O_JMP || b.edge_target(jt.a) != h {
                    continue;
                }
                let jb = b.blocks[j as usize];
                let a = self.arg(b, jt.a, q);
                other = other || (a & VPARAM) != 0 && (a & ~VPARAM) >= jb.param_start && (a & ~VPARAM) < jb.param_start + jb.param_len as u32 && self.arg(
                    b,
                    ed,
                    (a & ~VPARAM) - jb.param_start,
                ) != m;
            }
            if !other {
                continue;
            }
            if live.len() == 0 {
                self.live_into(b, m, d, lo, hi, &mut live);
            }
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                let sp = self.pos[b.edge_target(ed) as usize];
                if sp >= lo && sp <= hi && live[(sp - lo) as usize] {
                    return false;
                }
                for a in 0..b.edge_nargs(ed) {
                    if self.arg(b, ed, a) == m {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    pub(package) fn live_in(self: &Self, b: &Body, x: u32, k: u32) bool {
        let d = self.def_blk[x as usize];
        if d == NONE || d == k || self.pos[d as usize] == NONE || self.pos[k as usize] == NONE {
            return false;
        }
        let lo = self.pos[d as usize];
        let hi = self.end[x as usize];
        let p = self.pos[k as usize];
        if p < lo || p > hi {
            return false;
        }
        let v = self.val_of(b, x);
        if v == VNONE {
            return false;
        }
        let mut out = Vector::<bool>::new();
        self.live_into(b, v, d, lo, hi, &mut out);
        return out[(p - lo) as usize];
    }

    fn live_into(self: &Self, b: &Body, m: u32, d: u32, lo: u32, hi: u32, out: &mut Vector<bool>) {
        let n = (hi - lo + 1) as usize;
        let mut reads = Vector::<bool>::with_capacity(n);
        for p in lo..hi + 1 {
            let bk = b.blocks[self.order[p as usize] as usize];
            let mut r = false;
            for i in bk.start..bk.start + bk.len {
                let us = self.uses_of(i);
                for u in 0..us.len() {
                    r = r || us[u] == m;
                }
            }
            reads.push(r);
        }
        self.live_spread(b, d, lo, hi, &reads, out);
    }

    fn live_spread(self: &Self, b: &Body, d: u32, lo: u32, hi: u32, reads: &Vector<bool>, out: &mut Vector<bool>) {
        let n = (hi - lo + 1) as usize;
        fill(out, n, false);
        let mut changed = true;
        let mut passes: usize = 0;
        while changed && passes <= n {
            changed = false;
            passes += 1;
            for k in 0..n {
                let p = hi - k as u32;
                let blk = self.order[p as usize];
                if blk == d || out[n - 1 - k] {
                    continue;
                }
                let mut l = reads[n - 1 - k];
                let t = term(b, blk);
                for e in 0..edge_count(t) {
                    let sp = self.pos[b.edge_target(edge_of(b, t, e)) as usize];
                    l = l || sp >= lo && sp <= hi && out[(sp - lo) as usize];
                }
                if l {
                    out[n - 1 - k] = true;
                    changed = true;
                }
            }
        }
    }

    pub(module) const fn fold_addrs(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let mut any_m = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for j in bk.start..bk.start + bk.len {
                let pa = self.addr_of(b, j);
                if pa == NONE || self.fold[j as usize] {
                    continue;
                }
                let p = b.insts[pa as usize];
                if p.op != O_PTRADD || p.b == VNONE || p.c != 0 || scale_of(p) != 1 && scale_of(p) != 2 && scale_of(p) != 4 && scale_of(
                    p,
                ) != 8 || self.pfold[pa as usize] || self.count[pa as usize] == 0 {
                    continue;
                }
                if !any_m {
                    fill(&mut self.cnd, ni, 0);
                    fill(&mut self.andu, ni, 0);
                    any_m = true;
                }
                self.cnd[pa as usize] += 1;
                let pb = self.def_blk[pa as usize];
                let ub = k as u32;
                if ub != pb {
                    if self.freq[ub as usize] > self.freq[pb as usize] {
                        self.andu[pa as usize] |= 2;
                    } else {
                        self.andu[pa as usize] |= 1;
                    }
                }
            }
        }
        if !any_m {
            return;
        }
        for j in 0..ni {
            if self.fold[j] {
                continue;
            }
            let pa = self.addr_of(b, j as u32);
            if pa == NONE {
                continue;
            }
            let cnt = self.count[pa as usize];
            if self.cnd[pa as usize] != cnt || (self.andu[pa as usize] & 2) != 0 {
                continue;
            }
            if !self.pfold[pa as usize] {
                let p = b.insts[pa as usize];
                let pb = self.def_blk[pa as usize];
                let cross = (self.andu[pa as usize] & 1) != 0;
                let ok = if !cross {
                    true
                } else if cnt > 4 {
                    false
                } else {
                    let va = self.seen(p.a);
                    let mut vb = self.seen(p.b);
                    if is_inst(vb) && b.insts[vb as usize].op == O_ZEXT && b.type_of(b.insts[vb as usize].a) == T_I32 && b.insts[vb as usize].ty == T_I64 {
                        let za = b.insts[vb as usize].a;
                        let op32 = (self.fold_ops & FOLD_ZX32) != 0 && is_inst(za) && self.def_blk[za as usize] == self.def_blk[vb as usize] && (b.insts[za as usize].op == O_ADD || b.insts[za as usize].op == O_SUB || b.insts[za as usize].op == O_AND || b.insts[za as usize].op == O_OR || b.insts[za as usize].op == O_XOR);
                        if self.zero_above(b, za, ZERO_DEPTH) || op32 {
                            vb = za;
                        }
                    }
                    let a_shared = (va & (VPARAM | VFLAG)) != 0 || self.count[va as usize] > 1 || self.def_blk[va as usize] != pb;
                    let b_shared = (vb & (VPARAM | VFLAG)) != 0 || self.count[vb as usize] > 1 || self.def_blk[vb as usize] != pb;
                    a_shared && b_shared
                };
                if !ok {
                    self.cnd[pa as usize] = 0;
                    continue;
                }
                self.pfold[pa as usize] = true;
            }
            self.fold[j] = true;
        }
    }

    const fn addr_of(self: &Self, b: &Body, j: u32) u32 {
        let t = b.insts[j as usize];
        if t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || (t.a & (VPARAM | VFLAG)) != 0 || t.op == O_STORE && t.b == t.a {
            return NONE;
        }
        let ty = if t.op == O_LOAD {
            t.ty
        } else {
            b.type_of(t.b)
        };
        let n = type_bytes(ty, 8);
        return ast::pick(is_vec(ty) && n != 8 && n != 16 || ty == T_I128, NONE, t.a);
    }

    pub(package) const fn zero_param(self: &Self, b: &Body, v: Value) bool {
        if (v & VPARAM) == 0 {
            return false;
        }
        let k = self.def_blk[self.vix(b, v) as usize];
        if k == 0 {
            return false;
        }
        let q = (v & ~VPARAM) - b.blocks[k as usize].param_start;
        for j in self.pat[k as usize]..self.pat[k as usize + 1] {
            let pb = b.blocks[self.preds[j as usize] as usize];
            let t = b.insts[(pb.start + pb.len - 1) as usize];
            let ne = edge_count(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                let mut c: u64 = 0;
                if b.edge_target(ed) == k && !const_of(b, self.arg(b, ed, q), &mut c) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) const fn relays_slot(self: &Self, b: &Body, s: u32) bool {
        for q in 0..self.relayed.len() {
            if b.insts[b.insts[(self.relayed[q] & 0xFFFFFFFF) as usize].a as usize].a == s {
                return true;
            }
        }
        return false;
    }

    /// Return the last instruction index in block `k` using wide-vector load `j` when all uses of `j`
    /// stay inside `k` (works both with `ranges` and in `layout_only` mode), or `0` if `j` escapes `k`.
    fn wide_load_last_in_blk(self: &Self, b: &Body, k: usize, j: u32, us: &mut Vector<Value>) u32 {
        if j as usize < self.end.len() && j as usize < self.last.len() {
            let l = self.last[j as usize];
            return ast::pick(self.end[j as usize] == self.pos[k] && l != 0, l, 0);
        }
        if j as usize >= self.uses.len() {
            return 0;
        }
        let bk = b.blocks[k];
        let mut in_blk: u32 = 0;
        let mut last_u: u32 = 0;
        for u in j + 1..bk.start + bk.len {
            self.uses_at(b, u, us);
            for q in 0..us.len() {
                if us[q] == j {
                    in_blk += 1;
                    last_u = u;
                }
            }
        }
        return ast::pick(in_blk == self.uses[j as usize] && last_u != 0, last_u, 0);
    }

    /// Assign aligned stack offsets (`off`) for live LIR slots starting at `at`, reusing bytes across
    /// non-interfering non-escaped slots via single-block interval or multi-block graph coloring (`spans`).
    /// Returns the new frame top offset.
    pub(package) fn place_slots(self: &mut Self, pk: &Package, b: &Body, at: u32, off: &mut Vector<u32>) u32 {
        let ns = b.slots.len();
        let ni = b.insts.len();
        fill(&mut self.slot_end, ns, NONE);
        let mut sp = replace(&mut self.spans, Spans {});
        sp.multi_colored = false;
        fill(off, ns, 0);
        let share = ns > 1;
        // Phase 1: propagate `O_SLOTADDR`/`O_PTRADD` provenance, mark escapes, and record per-slot access windows.
        if share {
            fill(&mut sp.of, ni, NONE);
            fill(&mut sp.pos, ni, NONE);
            fill(&mut sp.blk, ns, NONE);
            fill(&mut sp.first, ns, NONE);
            fill(&mut sp.last, ns, 0);
            fill(&mut sp.own, ns, false);
            fill(&mut sp.esc, ns, false);
            const OF_BOTH: u32 = NONE - 1;
            for j in 0..ni {
                let t0 = b.insts[j];
                if t0.op == O_SLOTADDR {
                    sp.of[j] = t0.a;
                }
            }
            for _ in 0..ni + 1 {
                let mut chg = false;
                for j in 0..ni {
                    let t0 = b.insts[j];
                    if sp.of[j] == OF_BOTH {
                        continue;
                    }
                    if t0.op == O_PTRADD || t0.op == O_BITCAST && t0.ty == T_PTR {
                        if is_inst(t0.a) {
                            let sa = sp.of[t0.a as usize];
                            if sa != NONE && sa != sp.of[j] {
                                sp.of[j] = sa;
                                chg = true;
                            }
                        }
                    } else if t0.op == O_SELECT && t0.ty == T_PTR {
                        let sb = if is_inst(t0.b) {
                            sp.of[t0.b as usize]
                        } else {
                            NONE
                        };
                        let sc = if is_inst(t0.c) {
                            sp.of[t0.c as usize]
                        } else {
                            NONE
                        };
                        let mut ns0 = NONE;
                        if sb == OF_BOTH || sc == OF_BOTH {
                            ns0 = OF_BOTH;
                        } else if sb != NONE && sc != NONE {
                            ns0 = ast::pick(sb == sc, sb, OF_BOTH);
                        } else if sb != NONE {
                            ns0 = sb;
                        } else if sc != NONE {
                            ns0 = sc;
                        }
                        if ns0 != NONE && ns0 != sp.of[j] {
                            sp.of[j] = ns0;
                            chg = true;
                        }
                    }
                }
                if !chg {
                    break;
                }
            }
            for j in 0..ni {
                if sp.of[j] == OF_BOTH {
                    sp.of[j] = NONE;
                }
            }
            let mut i = ni;
            while i > 0 {
                i -= 1;
                if sp.pos[i] == NONE {
                    sp.pos[i] = i as u32;
                }
                let t = b.insts[i];
                let op = t.op;
                let pass_ptr = (op == O_SELECT || op == O_BITCAST) && t.ty == T_PTR && sp.of[i] != NONE;
                let pass_sys = op == O_SYS && sys_no_escape_ptr(t.aux);
                let other = op != O_SLOTADDR && op != O_PTRADD && op != O_LOAD && op != O_STORE && op != O_MEMCPY && op != O_MEMSET && op != O_CALL && op != O_CALLIND && !pass_ptr && !pass_sys;
                each_use(b, t, &mut sp.us);
                for q in 0..sp.us.len() {
                    let v = sp.us[q];
                    if is_inst(v) && (self.pfold[v as usize] || self.sunk[v as usize]) && (sp.pos[v as usize] == NONE || sp.pos[v as usize] < sp.pos[i]) {
                        sp.pos[v as usize] = sp.pos[i];
                    }
                    if other {
                        sp.escape(v);
                    }
                }
            }
            for k in 0..b.blocks.len() {
                if k < self.rpo.len() && self.rpo[k] == NONE || k < self.pos.len() && self.pos[k] == NONE {
                    continue;
                }
                let bk = b.blocks[k];
                for j in bk.start..bk.start + bk.len {
                    let t = b.insts[j as usize];
                    let p = sp.pos[j as usize];
                    let cross = p < bk.start || p >= bk.start + bk.len;
                    let kb = ast::pick(!cross, k as u32, SPAN_BLOCKS);
                    if t.op == O_PTRADD {
                        sp.escape(t.b);
                    } else if t.op == O_SELECT && t.ty == T_PTR {
                        sp.escape(t.a);
                    } else if t.op == O_LOAD {
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, false);
                        }
                        if wide_vec(t.ty) {
                            let l = if !cross {
                                self.wide_load_last_in_blk(b, k, j, &mut sp.us)
                            } else {
                                0
                            };
                            if l != 0 {
                                sp.access(t.a, kb, sp.pos[l as usize], false);
                            } else {
                                sp.escape(t.a);
                            }
                        }
                    } else if t.op == O_STORE {
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, true);
                        }
                        sp.escape(t.b);
                        if !cross && is_inst(t.b) && into_store(b, t.b) == j {
                            sp.access(t.a, kb, sp.pos[t.b as usize], true);
                        }
                    } else if t.op == O_MEMCPY || t.op == O_MEMSET {
                        if t.op == O_MEMCPY && !cross {
                            sp.access(t.b, kb, p, false);
                        } else {
                            sp.escape(t.b);
                        }
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, true);
                        }
                        sp.escape(t.c);
                    } else if t.op == O_SYS && sys_no_escape_ptr(t.aux) {
                        if cross {
                            sp.escape(t.a);
                        } else {
                            sp.access(t.a, kb, p, sys_write_bytes(t.aux) != 0);
                        }
                        if t.b != VNONE {
                            sp.escape(t.b);
                        }
                        if t.c != VNONE {
                            sp.escape(t.c);
                        }
                    } else if t.op == O_CALL || t.op == O_CALLIND {
                        let esc = if t.op == O_CALL {
                            pk.syms[b.syms[t.a as usize] as usize].esc
                        } else {
                            sp.escape(t.a);
                            ~0u64
                        };
                        let np = b.pool[t.b as usize];
                        let sret = (b.pool[t.b as usize + 2] & AGG) != 0;
                        for q in 0..t.aux as u32 {
                            let v = b.pool[(t.c + q) as usize];
                            if !cross && q < np && ((b.pool[(t.b + 3 + q) as usize] & AGG) != 0 || q < 64 && (esc >> q as u64 & 1) == 0) {
                                sp.access(v, kb, p, false);
                            } else if !cross && q == np && sret {
                                sp.access(v, kb, p, true);
                            } else {
                                sp.escape(v);
                            }
                        }
                    }
                }
            }
            let nb = b.blocks.len();
            if nb > 1 && nb <= 2048 && ns <= 256 && self.rpo.len() == nb && self.pos.len() == nb {
                let mut n_multi: u32 = 0;
                let mut n_col: u32 = 0;
                for k in 0..ns {
                    if self.slot_al[k] != 0 && !sp.esc[k] && sp.blk[k] != NONE {
                        n_col += 1;
                        if sp.blk[k] == SPAN_BLOCKS {
                            n_multi += 1;
                        }
                    }
                }
                if n_multi != 0 && n_col > 1 {
                    self.spans = sp;
                    return self.color_multi_slots(pk, b, at, off);
                }
            }
        }
        // Phase 2: place small dedicated slots first, pack single-block reusable slots by start-pos sweep, then large dedicated slots.
        let mut end = at;
        sp.order.truncate(0);
        let mut has_large_ded = false;
        for k in 0..ns {
            let al = self.slot_al[k];
            if al == 0 {
                continue;
            }
            if !share || sp.own[k] || sp.blk[k] == NONE || sp.blk[k] == SPAN_BLOCKS {
                if b.slots[k].size <= 64 {
                    end = end + al - 1 & ~(al - 1);
                    off[k] = end;
                    end += b.slots[k].size;
                } else {
                    has_large_ded = true;
                }
            } else {
                sp.order.push(sp.first[k] as u64 << 32 | k as u64);
            }
        }
        let base = end;
        let mut top = end;
        sp.order.sort();
        let mut blk = NONE;
        for e in 0..sp.order.len() {
            let k = (sp.order[e] as u32) as usize;
            if sp.blk[k] != blk {
                blk = sp.blk[k];
                sp.live.truncate(0);
            }
            let first = sp.first[k];
            let mut w: usize = 0;
            for q in 0..sp.live.len() {
                if (sp.live[q] >> 32) as u32 >= first {
                    sp.live.set(w, sp.live[q]);
                    w += 1;
                }
            }
            sp.live.truncate(w);
            let al = self.slot_al[k];
            let size = b.slots[k].size;
            let mut o = base + al - 1 & ~(al - 1);
            for _ in 0..sp.live.len() + 1 {
                let mut moved = false;
                for q in 0..sp.live.len() {
                    let lk = (sp.live[q] as u32) as usize;
                    if o < off[lk] + b.slots[lk].size && off[lk] < o + size {
                        o = off[lk] + b.slots[lk].size + al - 1 & ~(al - 1);
                        moved = true;
                    }
                }
                if !moved {
                    break;
                }
            }
            off[k] = o;
            top = top.max(o + size);
            sp.live.push(sp.last[k] as u64 << 32 | k as u64);
            self.slot_end.set(k, sp.last[k]);
        }
        if has_large_ded {
            for k in 0..ns {
                let al = self.slot_al[k];
                if al == 0 || b.slots[k].size <= 64 {
                    continue;
                }
                if !share || sp.own[k] || sp.blk[k] == NONE || sp.blk[k] == SPAN_BLOCKS {
                    top = top + al - 1 & ~(al - 1);
                    off[k] = top;
                    top += b.slots[k].size;
                }
            }
        }
        self.spans = sp;
        return top;
    }

    // Multi-block stack-slot graph colorer invoked by `place_slots` when unescaped slots span
    // multiple blocks (`nb <= 2048`, `ns <= 256`). Computes forward `born` and backward `need`
    // bitvector dataflow to build an exact interference matrix (`sp.interf`), then greedily packs
    // slots (small-before-large, largest/most-aligned first within each tier) into aligned offsets.
    fn color_multi_slots(self: &mut Self, pk: &Package, b: &Body, at: u32, off: &mut Vector<u32>) u32 {
        let ns = b.slots.len();
        let nb = b.blocks.len();
        let mut sp = replace(&mut self.spans, Spans {});
        defer {
            self.spans = sp;
        }
        sp.multi_colored = true;
        let mut end = at;
        fill(&mut sp.c_id, ns, NONE);
        sp.c_slot.truncate(0);
        let mut has_large_ded = false;
        for k in 0..ns {
            let al = self.slot_al[k];
            if al == 0 {
                continue;
            }
            if sp.esc[k] || sp.blk[k] == NONE {
                if b.slots[k].size <= 64 {
                    end = end + al - 1 & ~(al - 1);
                    off[k] = end;
                    end += b.slots[k].size;
                } else {
                    has_large_ded = true;
                }
            } else {
                sp.c_id[k] = sp.c_slot.len() as u32;
                sp.c_slot.push(k as u32);
            }
        }
        let base = end;
        let m = sp.c_slot.len();
        let wcnt = (m + 63) / 64;
        let tw = nb * wcnt;
        fill(&mut sp.rpo_blk, nb, NONE);
        for k in 0..nb {
            let r = self.rpo[k];
            if r != NONE && self.pos[k] != NONE && r as usize < nb {
                sp.rpo_blk[r as usize] = k as u32;
            }
        }
        fill(&mut sp.has_write, tw, 0);
        fill(&mut sp.up_read, tw, 0);
        fill(&mut sp.kill, tw, 0);
        fill(&mut sp.t_seen, m, NONE);
        fill(&mut sp.t_lo, m, NONE);
        fill(&mut sp.t_hi, m, 0);
        fill(&mut sp.blk_at, nb + 1, 0);
        sp.blk_s.truncate(0);
        sp.blk_lo.truncate(0);
        sp.blk_hi.truncate(0);

        // Phase 1: collect per-block slot read/write/full-kill summaries and local `[t_lo, t_hi]` intervals.
        let mut wmask = Vector::<u64>::new();
        fill(&mut wmask, m, 0);
        for k in 0..nb {
            sp.blk_at[k] = sp.blk_s.len() as u32;
            if self.rpo[k] == NONE || self.pos[k] == NONE {
                continue;
            }
            let kb = k * wcnt;
            let bk = b.blocks[k];
            sp.touched.truncate(0);
            for j in bk.start..bk.start + bk.len {
                let t = b.insts[j as usize];
                let p = sp.pos[j as usize];
                if t.op == O_LOAD {
                    let s = if is_inst(t.a) {
                        sp.of[t.a as usize]
                    } else {
                        NONE
                    };
                    let mut covered = false;
                    if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR {
                        let ci = sp.c_id[s as usize];
                        let off_b = (t.c as i32) as i64;
                        let sz_b = type_bytes(t.ty, pk.ptr_bytes) as i64;
                        if ci != NONE && sp.t_seen[ci as usize] == k as u32 && off_b >= 0 && sz_b > 0 && off_b + sz_b <= 64 {
                            let rm: u64 = if sz_b == 64 {
                                ~0u64
                            } else {
                                (1u64 << sz_b as u64) - 1 << off_b as u64
                            };
                            covered = (wmask[ci as usize] & rm) == rm;
                        }
                    }
                    sp.note_col(t.a, k as u32, kb, p, !covered, false, false);
                    if wide_vec(t.ty) {
                        let l = self.wide_load_last_in_blk(b, k, j, &mut sp.us);
                        if l != 0 {
                            sp.note_col(t.a, k as u32, kb, sp.pos[l as usize], !covered, false, false);
                        }
                    }
                } else if t.op == O_STORE {
                    let s = if is_inst(t.a) {
                        sp.of[t.a as usize]
                    } else {
                        NONE
                    };
                    let sz_b = type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
                    let mut fk = s != NONE && b.insts[t.a as usize].op == O_SLOTADDR && t.c == 0 && sz_b >= b.slots[s as usize].size as i64;
                    if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR {
                        let ci = sp.c_id[s as usize];
                        let off_b = (t.c as i32) as i64;
                        let ssz = b.slots[s as usize].size as i64;
                        if ci != NONE && off_b >= 0 && sz_b > 0 && off_b + sz_b <= 64 {
                            if sp.t_seen[ci as usize] != k as u32 {
                                wmask[ci as usize] = 0;
                            }
                            let wm: u64 = if sz_b == 64 {
                                ~0u64
                            } else {
                                (1u64 << sz_b as u64) - 1 << off_b as u64
                            };
                            wmask[ci as usize] |= wm;
                            if ssz > 0 && ssz <= 64 {
                                let full: u64 = if ssz == 64 {
                                    ~0u64
                                } else {
                                    (1u64 << ssz as u64) - 1
                                };
                                fk = fk || (wmask[ci as usize] & full) == full;
                            }
                        }
                    }
                    sp.note_col(t.a, k as u32, kb, p, false, true, fk);
                    if is_inst(t.b) && into_store(b, t.b) == j {
                        sp.note_col(t.a, k as u32, kb, sp.pos[t.b as usize], false, true, fk);
                    }
                } else if t.op == O_MEMCPY || t.op == O_MEMSET {
                    if t.op == O_MEMCPY {
                        sp.note_col(t.b, k as u32, kb, p, true, false, false);
                    }
                    let s = if is_inst(t.a) {
                        sp.of[t.a as usize]
                    } else {
                        NONE
                    };
                    let mut fk = false;
                    if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR && is_inst(t.c) {
                        let ci_inst = b.insts[t.c as usize];
                        if ci_inst.op == O_ICONST && ci_inst.ty != T_I128 {
                            let n = ci_inst.a as u64 | ci_inst.b as u64 << 32;
                            let ssz = b.slots[s as usize].size as u64;
                            fk = n >= ssz;
                            let ci = sp.c_id[s as usize];
                            if ci != NONE && n > 0 {
                                if sp.t_seen[ci as usize] != k as u32 {
                                    wmask[ci as usize] = 0;
                                }
                                let cl = n.min(64);
                                let wm: u64 = if cl == 64 {
                                    ~0u64
                                } else {
                                    (1u64 << cl) - 1
                                };
                                wmask[ci as usize] |= wm;
                                if ssz > 0 && ssz <= 64 {
                                    let full: u64 = if ssz == 64 {
                                        ~0u64
                                    } else {
                                        (1u64 << ssz) - 1
                                    };
                                    fk = fk || (wmask[ci as usize] & full) == full;
                                }
                            }
                        }
                    }
                    sp.note_col(t.a, k as u32, kb, p, false, true, fk);
                } else if t.op == O_SYS && sys_no_escape_ptr(t.aux) {
                    let wb = sys_write_bytes(t.aux) as u64;
                    if wb != 0 {
                        let s = if is_inst(t.a) {
                            sp.of[t.a as usize]
                        } else {
                            NONE
                        };
                        let mut fk = false;
                        if s != NONE && b.insts[t.a as usize].op == O_SLOTADDR {
                            let ssz = b.slots[s as usize].size as u64;
                            fk = wb >= ssz;
                            let ci = sp.c_id[s as usize];
                            if ci != NONE {
                                if sp.t_seen[ci as usize] != k as u32 {
                                    wmask[ci as usize] = 0;
                                }
                                let cl = wb.min(64);
                                let wm: u64 = if cl == 64 {
                                    ~0u64
                                } else {
                                    (1u64 << cl) - 1
                                };
                                wmask[ci as usize] |= wm;
                                if ssz > 0 && ssz <= 64 {
                                    let full: u64 = if ssz == 64 {
                                        ~0u64
                                    } else {
                                        (1u64 << ssz) - 1
                                    };
                                    fk = fk || (wmask[ci as usize] & full) == full;
                                }
                            }
                        }
                        sp.note_col(t.a, k as u32, kb, p, false, true, fk);
                    } else {
                        sp.note_col(t.a, k as u32, kb, p, true, false, false);
                    }
                } else if t.op == O_CALL || t.op == O_CALLIND {
                    let esc = if t.op == O_CALL {
                        pk.syms[b.syms[t.a as usize] as usize].esc
                    } else {
                        ~0u64
                    };
                    let np = b.pool[t.b as usize];
                    let rt = b.pool[t.b as usize + 2];
                    let sret = (rt & AGG) != 0;
                    for q in 0..t.aux as u32 {
                        let v = b.pool[(t.c + q) as usize];
                        if q < np && (b.pool[(t.b + 3 + q) as usize] & AGG) != 0 {
                            sp.note_col(v, k as u32, kb, p, true, false, false);
                        } else if q < np && q < 64 && (esc >> q as u64 & 1) == 0 {
                            sp.note_col(v, k as u32, kb, p, true, true, false);
                        } else if q == np && sret {
                            let s = if is_inst(v) {
                                sp.of[v as usize]
                            } else {
                                NONE
                            };
                            let fk = s != NONE && b.insts[v as usize].op == O_SLOTADDR && b.pool[(rt & ~AGG) as usize] >= b.slots[s as usize].size;
                            if fk {
                                let ci = sp.c_id[s as usize];
                                if ci != NONE {
                                    wmask[ci as usize] = ~0u64;
                                }
                            }
                            sp.note_col(v, k as u32, kb, p, false, true, fk);
                        }
                    }
                }
            }
            for q in 0..sp.touched.len() {
                let ci = sp.touched[q] as usize;
                wmask[ci] = 0;
                sp.blk_s.push(ci as u32);
                sp.blk_lo.push(sp.t_lo[ci]);
                sp.blk_hi.push(sp.t_hi[ci]);
            }
        }
        sp.blk_at[nb] = sp.blk_s.len() as u32;

        // Phase 2: forward `born` fixpoint (seeding entry for any upward-exposed uninitialized read) and backward `need` fixpoint.
        fill(&mut sp.born_in, tw, 0);
        fill(&mut sp.born_out, tw, 0);
        for _ in 0..nb + 2 {
            let mut changed = false;
            for r in 0..nb {
                let k = sp.rpo_blk[r];
                if k == NONE {
                    continue;
                }
                let kb = k as usize * wcnt;
                let p0 = self.pat[k as usize] as usize;
                let p1 = self.pat[k as usize + 1] as usize;
                for w in 0..wcnt {
                    let mut bi: u64 = 0;
                    for pi in p0..p1 {
                        let pr = self.preds[pi] as usize;
                        if self.rpo[pr] != NONE && self.pos[pr] != NONE {
                            bi |= sp.born_out[pr * wcnt + w];
                        }
                    }
                    let bo = bi | sp.has_write[kb + w];
                    if bi != sp.born_in[kb + w] || bo != sp.born_out[kb + w] {
                        sp.born_in[kb + w] = bi;
                        sp.born_out[kb + w] = bo;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut uninit = false;
        for w in 0..wcnt {
            let mut mask: u64 = 0;
            for r in 0..nb {
                let k = sp.rpo_blk[r];
                if k != NONE {
                    let kb = k as usize * wcnt + w;
                    mask |= sp.up_read[kb] & ~sp.born_in[kb];
                }
            }
            if mask != 0 {
                sp.born_in[w] |= mask;
                sp.born_out[w] |= mask;
                uninit = true;
            }
        }
        if uninit {
            for _ in 0..nb + 2 {
                let mut changed = false;
                for r in 0..nb {
                    let k = sp.rpo_blk[r];
                    if k == NONE {
                        continue;
                    }
                    let kb = k as usize * wcnt;
                    let p0 = self.pat[k as usize] as usize;
                    let p1 = self.pat[k as usize + 1] as usize;
                    for w in 0..wcnt {
                        let mut bi = if k == 0 {
                            sp.born_in[w]
                        } else {
                            0u64
                        };
                        for pi in p0..p1 {
                            let pr = self.preds[pi] as usize;
                            if self.rpo[pr] != NONE && self.pos[pr] != NONE {
                                bi |= sp.born_out[pr * wcnt + w];
                            }
                        }
                        let bo = bi | sp.has_write[kb + w];
                        if bi != sp.born_in[kb + w] || bo != sp.born_out[kb + w] {
                            sp.born_in[kb + w] = bi;
                            sp.born_out[kb + w] = bo;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }

        fill(&mut sp.need_in, tw, 0);
        fill(&mut sp.need_out, tw, 0);
        for _ in 0..nb + 2 {
            let mut changed = false;
            let mut r = nb;
            while r > 0 {
                r -= 1;
                let k = sp.rpo_blk[r];
                if k == NONE {
                    continue;
                }
                let kb = k as usize * wcnt;
                let bk = b.blocks[k as usize];
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut sp.es);
                for w in 0..wcnt {
                    let mut no: u64 = 0;
                    for e in 0..sp.es.len() {
                        let s = b.edge_target(sp.es[e]) as usize;
                        if self.rpo[s] != NONE && self.pos[s] != NONE {
                            no |= sp.need_in[s * wcnt + w];
                        }
                    }
                    let ni = sp.up_read[kb + w] | no & ~sp.kill[kb + w];
                    if ni != sp.need_in[kb + w] || no != sp.need_out[kb + w] {
                        sp.need_in[kb + w] = ni;
                        sp.need_out[kb + w] = no;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        for ci in 0..m {
            let s = sp.c_slot[ci] as usize;
            if sp.blk[s] != SPAN_BLOCKS && !sp.own[s] {
                self.slot_end[s] = sp.last[s];
            }
        }

        // Phase 3: construct symmetric slot interference matrix (`born & need` at block boundaries and intra-block overlaps).
        fill(&mut sp.interf, m * wcnt, 0);
        for r in 0..nb {
            let k = sp.rpo_blk[r];
            if k == NONE {
                continue;
            }
            let kb = k as usize * wcnt;
            let a0 = sp.blk_at[k as usize] as usize;
            let a1 = sp.blk_at[k as usize + 1] as usize;
            if wcnt == 1 {
                let li = sp.born_in[kb] & sp.need_in[kb];
                if (li & li.wrapping_sub(1)) != 0 {
                    let mut ml = li;
                    while ml != 0 {
                        let ci = ml.trailing_zeros();
                        ml &= ml - 1;
                        sp.interf[ci] |= li;
                    }
                }
                let lo = sp.born_out[kb] & sp.need_out[kb];
                if (lo & lo.wrapping_sub(1)) != 0 {
                    let mut mo = lo;
                    while mo != 0 {
                        let ci = mo.trailing_zeros();
                        mo &= mo - 1;
                        sp.interf[ci] |= lo;
                    }
                }
            } else {
                for w in 0..wcnt {
                    let li = sp.born_in[kb + w] & sp.need_in[kb + w];
                    let lo = sp.born_out[kb + w] & sp.need_out[kb + w];
                    let mut ml = li;
                    while ml != 0 {
                        let bit_i = ml.trailing_zeros();
                        ml &= ml - 1;
                        let ci = w * 64 + bit_i;
                        for w2 in 0..wcnt {
                            let li2 = sp.born_in[kb + w2] & sp.need_in[kb + w2];
                            sp.interf[ci * wcnt + w2] |= li2;
                        }
                    }
                    let mut mo = lo;
                    while mo != 0 {
                        let bit_i = mo.trailing_zeros();
                        mo &= mo - 1;
                        let ci = w * 64 + bit_i;
                        for w2 in 0..wcnt {
                            let lo2 = sp.born_out[kb + w2] & sp.need_out[kb + w2];
                            sp.interf[ci * wcnt + w2] |= lo2;
                        }
                    }
                }
            }
            for i in a0..a1 {
                let ca = sp.blk_s[i] as usize;
                let wa = ca >> 6;
                let ba = 1u64 << (ca & 63) as u64;
                let a_in = (sp.born_in[kb + wa] & sp.need_in[kb + wa] & ba) != 0;
                let a_out = (sp.born_out[kb + wa] & sp.need_out[kb + wa] & ba) != 0;
                let alo = ast::pick(a_in, 0u32, sp.blk_lo[i]);
                let ahi = ast::pick(a_out, u32::MAX, sp.blk_hi[i]);
                for w2 in 0..wcnt {
                    let th = sp.born_in[kb + w2] & sp.need_in[kb + w2] & sp.born_out[kb + w2] & sp.need_out[kb + w2];
                    if th != 0 {
                        sp.interf[ca * wcnt + w2] |= th;
                        let mut mt = th;
                        while mt != 0 {
                            let bit_j = mt.trailing_zeros();
                            mt &= mt - 1;
                            let cb = w2 * 64 + bit_j;
                            sp.interf[cb * wcnt + wa] |= ba;
                        }
                    }
                }
                for j in i + 1..a1 {
                    let cb = sp.blk_s[j] as usize;
                    let wb = cb >> 6;
                    let bb = 1u64 << (cb & 63) as u64;
                    let b_in = (sp.born_in[kb + wb] & sp.need_in[kb + wb] & bb) != 0;
                    let b_out = (sp.born_out[kb + wb] & sp.need_out[kb + wb] & bb) != 0;
                    let blo = ast::pick(b_in, 0u32, sp.blk_lo[j]);
                    let bhi = ast::pick(b_out, u32::MAX, sp.blk_hi[j]);
                    if alo <= bhi && blo <= ahi {
                        sp.interf[ca * wcnt + wb] |= bb;
                        sp.interf[cb * wcnt + wa] |= ba;
                    }
                }
            }
        }

        // Phase 4: greedily place colored slots at lowest non-overlapping aligned offsets, followed by large dedicated slots.
        sp.order.truncate(0);
        for ci in 0..m {
            let s = sp.c_slot[ci] as usize;
            let big: u64 = if b.slots[s].size > 64 {
                1u64 << 63
            } else {
                0u64
            };
            let sz_inv = (~b.slots[s].size & 0x7FFFFFFF) as u64;
            let al_inv = (~self.slot_al[s] & 0xFFFF) as u64;
            sp.order.push(big | sz_inv << 32 | al_inv << 16 | ci as u64);
        }
        sp.order.sort();
        sp.placed.truncate(0);
        let mut top = base;
        for q in 0..sp.order.len() {
            let ci = (sp.order[q] & 0xFFFF) as usize;
            let s = sp.c_slot[ci] as usize;
            let al = self.slot_al[s];
            let size = b.slots[s].size;
            let mut o = base + al - 1 & ~(al - 1);
            for _ in 0..sp.placed.len() + 1 {
                let mut moved = false;
                for p in 0..sp.placed.len() {
                    let cj = sp.placed[p] as usize;
                    if (sp.interf[ci * wcnt + (cj >> 6)] >> (cj & 63) as u64 & 1) == 0 {
                        continue;
                    }
                    let sj = sp.c_slot[cj] as usize;
                    let oj = off[sj];
                    let sj_sz = b.slots[sj].size;
                    if o < oj + sj_sz && oj < o + size {
                        o = oj + sj_sz + al - 1 & ~(al - 1);
                        moved = true;
                    }
                }
                if !moved {
                    break;
                }
            }
            off[s] = o;
            top = top.max(o + size);
            sp.placed.push(ci as u32);
        }
        if has_large_ded {
            for k in 0..ns {
                let al = self.slot_al[k];
                if al == 0 || b.slots[k].size <= 64 {
                    continue;
                }
                if sp.esc[k] || sp.blk[k] == NONE {
                    top = top + al - 1 & ~(al - 1);
                    off[k] = top;
                    top += b.slots[k].size;
                }
            }
        }
        return top;
    }

    pub(package) fn uses_at(self: &Self, b: &Body, i: u32, out: &mut Vector<Value>) {
        if self.pfold[i as usize] || self.relay.len() != 0 && self.relay[i as usize] != NONE || self.seen(i) != i {
            out.truncate(0);
            return;
        }
        each_use(b, b.insts[i as usize], out);
        let mut u: usize = 0;
        let mut n: u32 = 0;
        while u < out.len() {
            let v = self.seen(out[u]);
            out[u] = v;
            if (v & (VPARAM | VFLAG)) != 0 || !self.pfold[v as usize] {
                u += 1;
                continue;
            }
            n += 1;
            assert(n <= FOLD_DEPTH, "live: more folded instructions in one use than FOLD_DEPTH");
            let p = b.insts[v as usize];
            out.swap_remove(u);
            if p.op == O_SPLAT && (is_inst(p.a) && self.pfold[p.a as usize] || (self.fold_ops & FOLD_LANE_MUL) != 0 && is_float(
                lane_type(p.ty),
            )) {
                out.push(p.a);
            } else if p.op == O_SPLAT || p.op == O_WCONST {} else {
                lv::uses_into(b, p, out);
            }
        }
        let (lo, hi) = self.relayed_of(i);
        for q in lo..hi {
            out.push(self.seen(b.insts[(self.relayed[q as usize] & 0xFFFFFFFF) as usize].b));
        }
    }

    pub(package) const fn relayed_of(self: &Self, i: u32) (u32, u32) {
        if self.relay_lo.len() == 0 || self.relay_lo[i as usize] == NONE {
            return (0, 0);
        }
        let lo = self.relay_lo[i as usize];
        let mut hi = lo;
        while hi as usize < self.relayed.len() && (self.relayed[hi as usize] >> 32) as u32 == i {
            hi += 1;
        }
        return (lo, hi);
    }

    pub(module) fn reverse_postorder(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let mut seen = replace(&mut self.tmp_seen, Vector::<bool>::new());
        defer {
            self.tmp_seen = seen;
        }
        fill(&mut seen, nb, false);
        self.work.truncate(0);
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let x = self.stack.pop().unwrap();
            let k = x >> 1;
            if (x & 1) != 0 {
                self.work.push(k);
                continue;
            }
            if seen[k as usize] {
                continue;
            }
            seen[k as usize] = true;
            self.stack.push(k << 1 | 1);
            let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            let flip = t.op == O_BR && t.aux as u32 > BR_ODDS / 2 + 1;
            let n = self.succ.len();
            for q in 0..n {
                let e = ast::pick(flip, q, n - 1 - q);
                let s = b.edge_target(self.succ[e]);
                if !seen[s as usize] {
                    self.stack.push(s << 1);
                }
            }
        }
        let n = self.work.len() as u32;
        for i in 0..self.work.len() {
            self.rpo[self.work[i] as usize] = n - 1 - i as u32;
        }
    }

    pub(module) fn loops(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let mut start = replace(&mut self.pat, Vector::<u32>::new());
        start.truncate(0);
        let mut acc: u32 = 0;
        for k in 0..nb {
            start.push(acc);
            acc += self.npred[k];
        }
        start.push(acc);
        let mut fillp = replace(&mut self.tmp_u32a, Vector::<u32>::new());
        let mut hdrs = replace(&mut self.tmp_u64, Vector::<u64>::new());
        let mut mark = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        defer {
            self.tmp_u32a = fillp;
            self.tmp_u64 = hdrs;
            self.tmp_u32b = mark;
        }
        fillp.truncate(0);
        fillp.extend_copy(&start);
        let mut preds = replace(&mut self.preds, Vector::<u32>::new());
        fill(&mut preds, acc as usize, 0);
        hdrs.truncate(0);
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let t = b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                preds[fillp[s as usize] as usize] = k as u32;
                fillp[s as usize] += 1;
                if self.rpo[s as usize] <= self.rpo[k] {
                    hdrs.push(self.rpo[s as usize] as u64 << 32 | s as u64);
                }
            }
        }
        hdrs.sort();
        hdrs.dedup();
        fill(&mut mark, nb, NONE);
        let mut i = hdrs.len();
        while i > 0 {
            i -= 1;
            let h = hdrs[i] as u32;
            self.stack.truncate(0);
            mark[h as usize] = h;
            for q in start[h as usize]..start[h as usize + 1] {
                let p = preds[q as usize];
                if self.rpo[p as usize] >= self.rpo[h as usize] && mark[p as usize] != h {
                    mark[p as usize] = h;
                    self.stack.push(p);
                }
            }
            if self.inner[h as usize] == NONE {
                self.inner[h as usize] = h;
            }
            while self.stack.len() != 0 {
                let x = self.stack.pop().unwrap();
                if self.inner[x as usize] == NONE {
                    self.inner[x as usize] = h;
                } else if self.inner[x as usize] == x && self.parent[x as usize] == NONE && x != h {
                    self.parent[x as usize] = h;
                }
                for q in start[x as usize]..start[x as usize + 1] {
                    let p = preds[q as usize];
                    if self.rpo[p as usize] != NONE && mark[p as usize] != h {
                        mark[p as usize] = h;
                        self.stack.push(p);
                    }
                }
            }
        }
        self.pat = start;
        self.preds = preds;
    }

    pub(module) fn rare_blocks(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.rare.truncate(0);
        let marked = (b.blocks[0].flags & BLOCK_RARE) != 0 || self.in_place;
        if marked {
            fill(&mut self.rare, nb, false);
            return;
        }
        let mut any_rare = false;
        for k in 0..nb {
            if self.rpo[k] != NONE && (b.blocks[k].flags & BLOCK_RARE) != 0 {
                any_rare = true;
                break;
            }
        }
        if !any_rare {
            fill(&mut self.rare, nb, false);
            return;
        }
        for k in 0..nb {
            self.rare.push(self.rpo[k] != NONE);
        }
        self.rare[0] = false;
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let k = self.stack.pop().unwrap();
            let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                if self.rare[s as usize] && (b.blocks[s as usize].flags & BLOCK_RARE) == 0 {
                    self.rare[s as usize] = false;
                    self.stack.push(s);
                }
            }
        }
    }

    const fn layout_cold(self: &Self, b: &Body, k: u32, pgo_trace: bool) bool {
        if self.in_place || k == 0 {
            return false;
        }
        let bk = b.blocks[k as usize];
        if (bk.flags & BLOCK_COLD) != 0 {
            return true;
        }
        if pgo_trace {
            return b.counts[k as usize] == 0;
        }
        if bk.len != 0 {
            let op = b.insts[(bk.start + bk.len - 1) as usize].op;
            return op == O_PANIC || op == O_UNREACHABLE;
        }
        return false;
    }

    const fn layout_key(self: &Self, b: &Body, k: u32, pgo_trace: bool, pgo_shift: u32) u64 {
        let rkey = 0xFFFFFFu64 - self.rpo[k as usize].min(0xFFFFFF) as u64;
        if self.in_place {
            return rkey;
        }
        let hot: u64 = ast::pick(self.layout_cold(b, k, pgo_trace), 0u64, 1u64);
        let max_f: u64 = (1u64 << 38) - 1;
        let fscore: u64 = if pgo_trace {
            let c = b.counts[k as usize];
            if c == 0 {
                0u64
            } else {
                (c >> pgo_shift as u64).max(1).min(max_f)
            }
        } else {
            (self.freq[k as usize] >> 2).min(max_f)
        };
        let bk = b.blocks[k as usize];
        let not_ret: u64 = if bk.len != 0 && b.insts[(bk.start + bk.len - 1) as usize].op == O_RET {
            0u64
        } else {
            1u64
        };
        return hot << 63 | fscore << 25 | not_ret << 24 | rkey;
    }

    fn layout_place(
        self: &mut Self,
        b: &Body,
        u: u32,
        nb: usize,
        pgo_trace: bool,
        pgo_shift: u32,
        placed: &mut Vector<bool>,
    ) {
        placed[u as usize] = true;
        self.order.push(u);
        let bu = b.blocks[u as usize];
        if bu.len == 0 {
            return;
        }
        let tu = b.insts[(bu.start + bu.len - 1) as usize];
        b.succ_edges(tu, &mut self.fedges);
        let urpo = self.rpo[u as usize];
        for e in 0..self.fedges.len() {
            let v = b.edge_target(self.fedges[e]);
            if v as usize >= nb || self.rpo[v as usize] == NONE || self.rare[v as usize] || self.rpo[v as usize] <= urpo {
                continue;
            }
            if self.lay_fdeg[v as usize] > 0 {
                self.lay_fdeg[v as usize] -= 1;
                if self.lay_fdeg[v as usize] == 0 && !placed[v as usize] {
                    let sv = if self.inner[v as usize] == v {
                        self.parent[v as usize]
                    } else {
                        self.inner[v as usize]
                    };
                    let slot = if sv == NONE {
                        0u32
                    } else {
                        self.lay_slot[sv as usize]
                    };
                    if slot != NONE {
                        let key = self.layout_key(b, v, pgo_trace, pgo_shift);
                        heap_push(self.lay_heaps.index_mut(slot as usize), key);
                    }
                }
            }
        }
    }

    // Compute final linear block layout `order` and inverse map `pos` from RPO, loop nesting, and
    // PGO/static edge weights. Uses a scoped-loop priority queue to keep each loop contiguous while
    // following hot fallthrough edges, hoists early returns before loops, splices rare blocks at
    // their enclosing warm loop's end, and sinks shrink-wrap `after` blocks to the function tail.
    pub(module) fn layout(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.keys.truncate(0);
        for k in 0..nb {
            if self.rpo[k] != NONE && !self.rare[k] {
                self.keys.push(self.rpo[k] as u64 << 32 | k as u64);
            }
        }
        let warm_n = self.keys.len();
        self.order.truncate(0);
        let mut placed = replace(&mut self.tmp_seen, Vector::<bool>::new());
        defer {
            self.tmp_seen = placed;
        }
        fill(&mut placed, nb, false);
        let pgo_trace = b.counts.len() == nb && nb != 0 && b.counts[0] != 0;
        let mut pgo_shift: u32 = 0;
        if pgo_trace {
            let mut max_c: u64 = 0;
            for i in 0..warm_n {
                let c = b.counts[(self.keys[i] as u32) as usize];
                if c > max_c {
                    max_c = c;
                }
            }
            while pgo_shift < 27 && max_c >> pgo_shift as u64 >= 1u64 << 38 {
                pgo_shift += 1;
            }
        }
        // Phase 1: place warm blocks via nested loop-scope heaps, preferring hot fallthrough successors.
        if warm_n != 0 && nb < 0x1000000 {
            fill(&mut self.lay_fdeg, nb, 0);
            for i in 0..warm_n {
                let u = self.keys[i] as u32;
                let bu = b.blocks[u as usize];
                if bu.len == 0 {
                    continue;
                }
                let tu = b.insts[(bu.start + bu.len - 1) as usize];
                b.succ_edges(tu, &mut self.fedges);
                let urpo = self.rpo[u as usize];
                for e in 0..self.fedges.len() {
                    let v = b.edge_target(self.fedges[e]);
                    if v as usize < nb && self.rpo[v as usize] != NONE && !self.rare[v as usize] && self.rpo[v as usize] > urpo {
                        self.lay_fdeg[v as usize] += 1;
                    }
                }
            }
            fill(&mut self.lay_slot, nb, NONE);
            let mut scopes = replace(&mut self.tmp_u32a, Vector::<u32>::new());
            defer {
                self.tmp_u32a = scopes;
            }
            scopes.truncate(0);
            scopes.push(NONE);
            if self.lay_heaps.len() == 0 {
                self.lay_heaps.push(Vector::<u64>::new());
            } else {
                self.lay_heaps.index_mut(0).truncate(0);
            }
            if self.rpo[0] != NONE && !self.rare[0] {
                if self.inner[0] == 0 {
                    scopes.push(0);
                    self.lay_slot[0] = 1;
                    if self.lay_heaps.len() <= 1 {
                        self.lay_heaps.push(Vector::<u64>::new());
                    } else {
                        self.lay_heaps.index_mut(1).truncate(0);
                    }
                }
                self.layout_place(b, 0, nb, pgo_trace, pgo_shift, &mut placed);
            }
            for i in 0..warm_n {
                let k = self.keys[i] as u32;
                if placed[k as usize] || self.lay_fdeg[k as usize] != 0 {
                    continue;
                }
                let sv = if self.inner[k as usize] == k {
                    self.parent[k as usize]
                } else {
                    self.inner[k as usize]
                };
                if sv == NONE {
                    let key = self.layout_key(b, k, pgo_trace, pgo_shift);
                    heap_push(self.lay_heaps.index_mut(0), key);
                }
            }
            let mut prev_blk = if self.order.len() != 0 {
                self.order[self.order.len() - 1]
            } else {
                NONE
            };
            let max_it = 4 * warm_n + 4;
            for _ in 0..max_it {
                if scopes.len() == 0 {
                    break;
                }
                let top = scopes.len() - 1;
                let l = scopes[top];
                if !self.in_place && prev_blk != NONE {
                    let pb = b.blocks[prev_blk as usize];
                    if pb.len != 0 {
                        let tm = b.insts[(pb.start + pb.len - 1) as usize];
                        b.succ_edges(tm, &mut self.fedges);
                        let ne = self.fedges.len();
                        if ne != 0 {
                            let h0 = self.inner[prev_blk as usize];
                            let mut ns: u64 = 0;
                            let mut nx: u64 = 0;
                            let mut total: u64 = 0;
                            if !pgo_trace {
                                let (s0, e0) = self.loop_exit_counts(b, prev_blk, tm);
                                ns = s0;
                                nx = e0;
                                for e in 0..ne {
                                    let t = b.edge_target(self.fedges[e]);
                                    total += self.loop_edge_weight(tm, e, t, h0, ns, nx);
                                }
                            }
                            let mut max_ew: u64 = 0;
                            for e in 0..ne {
                                let t = b.edge_target(self.fedges[e]);
                                if t as usize >= nb || placed[t as usize] || self.rare[t as usize] || self.rpo[t as usize] == NONE {
                                    continue;
                                }
                                let same_l = self.inner[t as usize] == l || self.inner[t as usize] == t && self.parent[t as usize] == l;
                                if !same_l || self.layout_cold(b, t, pgo_trace) {
                                    continue;
                                }
                                let ew = if pgo_trace {
                                    if ne == 1 {
                                        b.counts[prev_blk as usize]
                                    } else if self.npred[t as usize] <= 1 {
                                        b.counts[t as usize]
                                    } else {
                                        b.counts[prev_blk as usize].min(b.counts[t as usize])
                                    }
                                } else {
                                    self.freq[prev_blk as usize] * self.loop_edge_weight(tm, e, t, h0, ns, nx) / total.max(
                                        1,
                                    )
                                };
                                if ew > max_ew {
                                    max_ew = ew;
                                }
                            }
                            let mut best_t = NONE;
                            let mut best_ew: u64 = 0;
                            let mut best_key: u64 = 0;
                            for e in 0..ne {
                                let t = b.edge_target(self.fedges[e]);
                                if t as usize >= nb || placed[t as usize] || self.rare[t as usize] || self.rpo[t as usize] == NONE || self.lay_fdeg[t as usize] != 0 {
                                    continue;
                                }
                                let same_l = self.inner[t as usize] == l || self.inner[t as usize] == t && self.parent[t as usize] == l;
                                if !same_l || self.layout_cold(b, t, pgo_trace) {
                                    continue;
                                }
                                let ew = if pgo_trace {
                                    if ne == 1 {
                                        b.counts[prev_blk as usize]
                                    } else if self.npred[t as usize] <= 1 {
                                        b.counts[t as usize]
                                    } else {
                                        b.counts[prev_blk as usize].min(b.counts[t as usize])
                                    }
                                } else {
                                    self.freq[prev_blk as usize] * self.loop_edge_weight(tm, e, t, h0, ns, nx) / total.max(
                                        1,
                                    )
                                };
                                if max_ew > 0 && ew * 4 <= max_ew {
                                    continue;
                                }
                                let key = self.layout_key(b, t, pgo_trace, pgo_shift);
                                if best_t == NONE || ew > best_ew || ew == best_ew && key > best_key {
                                    best_t = t;
                                    best_ew = ew;
                                    best_key = key;
                                }
                            }
                            if best_t != NONE {
                                if self.inner[best_t as usize] == best_t && l != best_t {
                                    let idx = scopes.len() as u32;
                                    scopes.push(best_t);
                                    self.lay_slot[best_t as usize] = idx;
                                    if self.lay_heaps.len() <= idx as usize {
                                        self.lay_heaps.push(Vector::<u64>::new());
                                    } else {
                                        self.lay_heaps.index_mut(idx as usize).truncate(0);
                                    }
                                }
                                self.layout_place(b, best_t, nb, pgo_trace, pgo_shift, &mut placed);
                                prev_blk = best_t;
                                continue;
                            }
                        }
                    }
                }
                if self.lay_heaps[top].len() == 0 {
                    let _ = scopes.pop();
                    if l != NONE {
                        self.lay_slot[l as usize] = NONE;
                    }
                    continue;
                }
                let entry = heap_pop(self.lay_heaps.index_mut(top));
                let r = (0xFFFFFFu64 - (entry & 0xFFFFFFu64)) as usize;
                let k = self.fby[r];
                if k == NONE || placed[k as usize] {
                    continue;
                }
                if self.inner[k as usize] == k && l != k {
                    let idx = scopes.len() as u32;
                    scopes.push(k);
                    self.lay_slot[k as usize] = idx;
                    if self.lay_heaps.len() <= idx as usize {
                        self.lay_heaps.push(Vector::<u64>::new());
                    } else {
                        self.lay_heaps.index_mut(idx as usize).truncate(0);
                    }
                }
                self.layout_place(b, k, nb, pgo_trace, pgo_shift, &mut placed);
                prev_blk = k;
            }
        }
        if self.order.len() < warm_n {
            self.keys.sort();
            for i in 0..warm_n {
                let k = self.keys[i] as u32;
                if !placed[k as usize] {
                    placed[k as usize] = true;
                    self.order.push(k);
                }
            }
        }
        // Phase 2: hoist early returns, splice rare blocks after their enclosing warm loop, and push `after` blocks last.
        self.early_returns(b);
        self.loop_ends();
        self.keys.truncate(0);
        for k in 0..nb {
            if self.rare[k] {
                self.keys.push(self.rpo[k] as u64 << 32 | k as u64);
            }
        }
        self.keys.sort();
        let mut tail = replace(&mut self.tmp_u64, Vector::<u64>::new());
        let mut out = replace(&mut self.tmp_out, Vector::<u32>::new());
        defer {
            self.tmp_u64 = tail;
            self.tmp_out = out;
        }
        tail.truncate(0);
        for j in 0..self.keys.len() {
            let h = self.warm_loop(self.keys[j] as u32);
            if h != NONE {
                tail.push(self.lend[h as usize] as u64 << 32 | j as u64);
            }
        }
        tail.sort();
        let warm = self.order.len();
        out.truncate(0);
        let mut t: usize = 0;
        for i in 0..warm {
            out.push(self.order[i]);
            while t < tail.len() && (tail[t] >> 32) as usize == i {
                out.push(self.keys[(tail[t] as u32) as usize] as u32);
                t += 1;
            }
        }
        for j in 0..self.keys.len() {
            if self.warm_loop(self.keys[j] as u32) == NONE {
                out.push(self.keys[j] as u32);
            }
        }
        if self.after.len() == nb {
            let mut atail = replace(&mut self.tmp_u32b, Vector::<u32>::new());
            defer {
                self.tmp_u32b = atail;
            }
            atail.truncate(0);
            let mut j: usize = 0;
            for i in 0..out.len() {
                if self.after[out[i] as usize] {
                    atail.push(out[i]);
                } else {
                    out[j] = out[i];
                    j += 1;
                }
            }
            out.truncate(j);
            out.extend_copy(&atail);
        }
        out = replace(&mut self.order, out);
        for i in 0..self.order.len() {
            self.pos[self.order[i] as usize] = i as u32;
        }
        fill(&mut self.lend, nb, 0);
        self.loop_ends();
    }

    fn early_returns(self: &mut Self, b: &Body) {
        let n = self.order.len();
        let nb = b.blocks.len();
        for i in 0..n {
            self.pos[self.order[i] as usize] = i as u32;
        }
        let mut next = replace(&mut self.tmp_u32b, Vector::<u32>::new());
        let mut mv = replace(&mut self.tmp_u64, Vector::<u64>::new());
        defer {
            self.tmp_u32b = next;
            self.tmp_u64 = mv;
        }
        fill(&mut next, n + 1, 0);
        next[n] = n as u32;
        for r in 0..n {
            let i = n - 1 - r;
            let h = self.order[i];
            next[i] = if self.inner[h as usize] == h && self.parent[h as usize] == NONE {
                i as u32
            } else {
                next[i + 1]
            };
        }
        mv.truncate(0);
        for j in 0..n {
            let k = self.order[j];
            if self.inner[k as usize] != NONE || term(b, k).op != O_RET || self.pat[k as usize] + 1 != self.pat[k as usize + 1] || !self.enters_with(
                b,
                k,
            ) {
                continue;
            }
            let mut last: u32 = 0;
            for q in self.pat[k as usize]..self.pat[k as usize + 1] {
                let pp = self.pos[self.preds[q as usize] as usize];
                last = if pp == NONE {
                    n as u32
                } else {
                    last.max(pp)
                };
            }
            let h = if last < n as u32 {
                next[last as usize + 1]
            } else {
                n as u32
            };
            if h < j as u32 {
                mv.push(last as u64 + 1 << 32 | j as u64);
            }
        }
        fill(&mut self.pos, nb, NONE);
        if mv.len() == 0 {
            return;
        }
        mv.sort();
        let mut out = replace(&mut self.tmp_out, Vector::<u32>::new());
        let mut gone = replace(&mut self.tmp_b1, Vector::<bool>::new());
        defer {
            self.tmp_out = out;
            self.tmp_b1 = gone;
        }
        out.truncate(0);
        let mut m: usize = 0;
        fill(&mut gone, n, false);
        for q in 0..mv.len() {
            gone[(mv[q] as u32) as usize] = true;
        }
        for i in 0..n {
            while m < mv.len() && (mv[m] >> 32) as usize == i {
                out.push(self.order[(mv[m] as u32) as usize]);
                m += 1;
            }
            if !gone[i] {
                out.push(self.order[i]);
            }
        }
        out = replace(&mut self.order, out);
    }

    fn enters_with(self: &mut Self, b: &Body, k: u32) bool {
        let p = self.preds[self.pat[k as usize] as usize];
        let mut es = replace(&mut self.tmp_es, Vector::<u32>::new());
        defer {
            self.tmp_es = es;
        }
        b.succ_edges(term(b, p), &mut es);
        let bk = b.blocks[k as usize];
        for e in 0..es.len() {
            let h = b.edge_target(es[e]);
            if self.inner[h as usize] != h {
                continue;
            }
            for a in 0..b.edge_nargs(es[e]) {
                let v = self.arg(b, es[e], a);
                if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && (b.insts[v as usize].op == O_ICONST || b.insts[v as usize].op == O_FCONST) {
                    return false;
                }
            }
            for a in 0..b.edge_nargs(es[e]) {
                let v = self.arg(b, es[e], a);
                for i in bk.start..bk.start + bk.len {
                    each_use(b, b.insts[i as usize], &mut self.succ);
                    for u in 0..self.succ.len() {
                        if self.succ[u] == v {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    const fn warm_loop(self: &Self, k: u32) u32 {
        let mut h = self.inner[k as usize];
        while h != NONE && self.rare[h as usize] {
            h = self.parent[h as usize];
        }
        return h;
    }

    const fn loop_ends(self: &mut Self) {
        for i in 0..self.order.len() {
            let k = self.order[i];
            let mut h = self.inner[k as usize];
            while h != NONE {
                if self.lend[h as usize] < i as u32 {
                    self.lend[h as usize] = i as u32;
                }
                h = self.parent[h as usize];
            }
        }
    }

    /// Compute per-value use counts, frequency weights (`wt`), layout-order live ends (`end`),
    /// instruction operand CSR (`ua`/`un`/`uv`), and reverse next-use chains (`use_next`/`next`).
    /// Must run after `folds` and `layout`; appends synthetic flag values (`VFLAG`) past block params.
    pub(package) fn ranges(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        fill(&mut self.flag_of, ni, NONE);
        let mut nf: u32 = 0;
        self.work.truncate(0);
        let mut checked = false;
        for k in 0..ni {
            checked = checked || op_form(b.insts[k].op) == F_OVF;
        }
        let scan = ast::pick(checked, ni, 0);
        for k in 0..scan {
            let t = b.insts[k];
            each_use(b, t, &mut self.succ);
            for u in 0..self.succ.len() {
                let v = self.succ[u];
                if (v & (VPARAM | VFLAG)) == VFLAG && self.flag_of[(v & ~VFLAG) as usize] == NONE {
                    self.flag_of[(v & ~VFLAG) as usize] = nv as u32 + nf;
                    self.work.push(v & ~VFLAG);
                    nf += 1;
                }
            }
        }
        let n = nv + nf as usize;
        self.def_blocks(b, n);
        fill(&mut self.end, n, 0);
        fill(&mut self.uses, n, 0);
        fill(&mut self.last, n, 0);
        fill(&mut self.sole, n, NONE);
        fill(&mut self.rlast, n, NONE);
        fill(&mut self.ep_read, nv, 0);
        self.ep_gen = 0;
        self.ep_head = NONE;
        self.ep_min_ok = false;
        self.past_ok = false;
        fill(&mut self.wpos, n, NONE);
        fill(&mut self.wn, n, 0);
        self.flag_inst.truncate(0);
        for f in 0..nf as usize {
            self.flag_inst.push(self.work[f]);
            self.def_blk[nv + f] = self.def_blk[self.work[f] as usize];
        }
        if nf != 0 && self.view.len() == ni {
            if self.wide.len() > ni {
                self.wide.truncate(ni);
            }
            for k in 0..ni {
                let r = self.view[k];
                if r != VNONE && b.insts[k].op == O_ZEXT && (r & VFLAG) != 0 {
                    let fx = self.flag_of[(r & ~VFLAG) as usize];
                    if fx != NONE {
                        if self.wide.len() < n {
                            self.wide.resize_default(n);
                        }
                        self.wide[fx as usize] = true;
                    }
                }
            }
        }
        for v in 0..n {
            if self.def_blk[v] != NONE && self.pos[self.def_blk[v] as usize] != NONE {
                self.end[v] = self.pos[self.def_blk[v] as usize];
            }
        }
        let mut kept = replace(&mut self.kept, Vector::<bool>::new());
        fill(&mut kept, n, false);
        fill(&mut self.ua, ni, 0);
        fill(&mut self.un, ni, 0);
        self.uv.truncate(0);
        let np = self.order.len();
        fill(&mut self.au, n, 0);
        fill(&mut self.wt, n, 0);
        let mut us = replace(&mut self.ru, Vector::<u32>::new());
        // Phase 1: sweep blocks in layout order to record uses, loop-extended live ends, and edge-param weights.
        for p in 0..np {
            let k = self.order[p];
            let bk = b.blocks[k as usize];
            let f = self.freq[k as usize];
            for i in bk.start..bk.start + bk.len {
                self.wt[i as usize] += f;
                self.uses_at(b, i, &mut us);
                self.ua[i as usize] = self.uv.len() as u32;
                self.un[i as usize] = us.len() as u32;
                self.uv.extend_copy(&us);
                for u in 0..us.len() {
                    let x = self.vix(b, us[u]);
                    self.uses[x as usize] += 1;
                    self.wt[x as usize] += f;
                    self.au[x as usize] += 1;
                    if i > self.last[x as usize] {
                        self.last[x as usize] = i;
                    }
                    self.rlast[x as usize] = p as u32;
                    if x as usize >= ni && x as usize < nv && self.sole[x as usize] != i {
                        self.sole[x as usize] = ast::pick(self.sole[x as usize] == NONE, i, READERS);
                    }
                    let mut e = p as u32;
                    let dp = self.pos[self.def_blk[x as usize] as usize];
                    let mut h = self.inner[k as usize];
                    while h != NONE && !(self.pos[h as usize] <= dp && dp <= self.lend[h as usize]) {
                        e = self.lend[h as usize];
                        h = self.parent[h as usize];
                        kept[x as usize] = true;
                    }
                    if e > self.end[x as usize] {
                        self.end[x as usize] = e;
                    }
                }
            }
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(t, &mut self.succ);
            let ne = self.succ.len();
            let mut has_params = false;
            for e in 0..ne {
                if b.blocks[b.edge_target(self.succ[e]) as usize].param_len != 0 {
                    has_params = true;
                    break;
                }
            }
            if has_params {
                let mut ns: u64 = 0;
                let mut nx: u64 = 0;
                let mut total: u64 = 0;
                let h0 = self.inner[k as usize];
                if ne > 1 {
                    self.fedges.truncate(0);
                    self.fedges.extend_copy(&self.succ);
                    let (s0, e0) = self.loop_exit_counts(b, k, t);
                    ns = s0;
                    nx = e0;
                    for e in 0..ne {
                        total += self.loop_edge_weight(t, e, b.edge_target(self.succ[e]), h0, ns, nx);
                    }
                }
                for e in 0..ne {
                    let ed = self.succ[e];
                    let tk = b.edge_target(ed);
                    let sb = b.blocks[tk as usize];
                    if sb.param_len == 0 {
                        continue;
                    }
                    let mut ef = f;
                    if ne > 1 {
                        ef = f * self.loop_edge_weight(t, e, tk, h0, ns, nx) / total.max(1);
                        let mut h = if ns != 0 && !self.rare[tk as usize] && !self.in_loop(h0, tk) {
                            self.parent[h0 as usize]
                        } else {
                            h0
                        };
                        while h != NONE && !self.in_loop(h, tk) {
                            ef /= FREQ_LOOP;
                            h = self.parent[h as usize];
                        }
                    }
                    for q in 0..sb.param_len as u32 {
                        let pv = VPARAM | sb.param_start + q;
                        let x = ni + (sb.param_start + q) as usize;
                        let a = self.seen(b.pool[(ed + 2 + q) as usize]);
                        self.uses[x] += 1;
                        self.wn[x] += 1;
                        if a == pv {
                            if self.wt[x] >= f {
                                self.wt[x] -= f;
                            }
                        } else {
                            self.wt[x] += ef;
                            if ef < f && a != VNONE && ((a & (VPARAM | VFLAG)) != 0 || !self.pfold[a as usize]) {
                                let ax = self.vix(b, a) as usize;
                                if self.wt[ax] >= f - ef {
                                    self.wt[ax] -= f - ef;
                                }
                            }
                        }
                        self.au[x] += 1;
                        if self.wpos[x] == NONE || p as u32 > self.wpos[x] {
                            self.wpos[x] = p as u32;
                        }
                        if p as u32 > self.end[x] {
                            self.end[x] = p as u32;
                        }
                    }
                }
            }
        }
        // Phase 2: fold rare-block entry demand and build backward next-use ordinal chains for eviction heuristics.
        self.ru = us;
        self.rare_entries(b, &mut kept);
        fill(&mut self.next, n, NONE);
        fill(&mut self.use_next, self.uv.len(), NONE);
        let mut ordinal = ni as u32;
        for q in 0..self.order.len() {
            let bk = b.blocks[self.order[self.order.len() - 1 - q] as usize];
            for j in 0..bk.len {
                let i = bk.start + bk.len - 1 - j;
                ordinal -= 1;
                let a = self.ua[i as usize];
                let nu = self.un[i as usize];
                for r in 0..nu {
                    let u = (a + nu - 1 - r) as usize;
                    let x = self.vix(b, self.uv[u]) as usize;
                    self.use_next[u] = self.next[x];
                    self.next[x] = ordinal;
                }
            }
        }
        for x in 0..n {
            if kept[x] {
                self.uses[x] += 1;
            }
        }
        self.kept = kept;
    }

    pub(package) const fn runs(self: &Self, k: u32, unit: u32) u32 {
        return (self.freq[k as usize] / (FREQ_ENTRY / unit as u64)).min(0xFFFFFFFF) as u32;
    }

    pub(module) fn frequencies(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.freq.truncate(0);
        self.freq.resize_default(nb);
        fill(&mut self.fmass, nb, 0);
        fill(&mut self.fby, nb, NONE);
        for k in 0..nb {
            if self.rpo[k] != NONE {
                self.fby[self.rpo[k] as usize] = k as u32;
            }
        }
        if nb == 0 {
            return;
        }
        if b.counts.len() == nb && b.counts[0] != 0 {
            let entry = b.counts[0] as u128;
            for k in 0..nb {
                let cnt = b.counts[k];
                if self.rpo[k] == NONE || (b.blocks[k].flags & BLOCK_COLD) != 0 {
                    continue;
                }
                if cnt == 0 {
                    self.freq[k] = 1u64;
                    continue;
                }
                let scaled = (cnt as u128 * FREQ_ENTRY + entry / 2) / entry;
                self.freq[k] = if scaled == 0 {
                    1u64
                } else if scaled > FREQ_MAX {
                    FREQ_MAX
                } else {
                    scaled as u64
                };
            }
            return;
        }
        self.fmass[0] = FREQ_ENTRY;
        for r in 0..nb {
            let k = self.fby[r];
            if k == NONE {
                break;
            }
            let bk = b.blocks[k as usize];
            let mut m = self.fmass[k as usize];
            if self.inner[k as usize] == k {
                if !self.rare[k as usize] && (bk.flags & BLOCK_COLD) == 0 && m != 0 {
                    let pf = if self.parent[k as usize] != NONE {
                        self.freq[self.parent[k as usize] as usize]
                    } else {
                        FREQ_ENTRY
                    };
                    m = m.max(pf / 2);
                }
                m = (m * FREQ_LOOP).min(FREQ_MAX);
            }
            if (bk.flags & BLOCK_COLD) != 0 {
                continue;
            }
            self.freq[k as usize] = m;
            let tm = b.insts[(bk.start + bk.len - 1) as usize];
            b.succ_edges(tm, &mut self.fedges);
            let (ns, ne) = self.loop_exit_counts(b, k, tm);
            let h0 = self.inner[k as usize];
            let mut total: u64 = 0;
            for e in 0..self.fedges.len() {
                total += self.loop_edge_weight(tm, e, b.edge_target(self.fedges[e]), h0, ns, ne);
            }
            for e in 0..self.fedges.len() {
                let t = b.edge_target(self.fedges[e]);
                if self.rpo[t as usize] == NONE || self.rpo[t as usize] <= r as u32 {
                    continue;
                }
                let mut share = m * self.loop_edge_weight(tm, e, t, h0, ns, ne) / total;
                let mut h = if ns != 0 && !self.rare[t as usize] && !self.in_loop(h0, t) {
                    self.parent[h0 as usize]
                } else {
                    h0
                };
                while h != NONE && !self.in_loop(h, t) {
                    share /= FREQ_LOOP;
                    h = self.parent[h as usize];
                }
                self.fmass[t as usize] += share.max((m != 0) as u64);
            }
        }
    }

    const fn loop_exit_counts(self: &Self, b: &Body, k: u32, tm: Inst) (u64, u64) {
        let h = self.inner[k as usize];
        if h == NONE || tm.op == O_BR && tm.aux != 0 || self.fedges.len() > 32 {
            return (0, 0);
        }
        let mut ns: u64 = 0;
        let mut ne: u64 = 0;
        for e in 0..self.fedges.len() {
            let t = b.edge_target(self.fedges[e]);
            if self.rare[t as usize] {
                continue;
            }
            if self.in_loop(h, t) {
                ns += 1;
            } else {
                ne += 1;
            }
        }
        return if ns != 0 && ne != 0 {
            (ns, ne)
        } else {
            (0, 0)
        };
    }

    const fn loop_edge_weight(self: &Self, tm: Inst, e: usize, t: u32, h: u32, ns: u64, ne: u64) u64 {
        if ns == 0 {
            return self.edge_weight(tm, e, t);
        }
        if self.rare[t as usize] {
            return ns * ne;
        }
        if self.in_loop(h, t) {
            return FREQ_SPLIT * ne * (FREQ_LOOP - 1);
        }
        return FREQ_SPLIT * ns;
    }

    const fn freq_weight(self: &Self, t: u32) u64 {
        return ast::pick(self.rare[t as usize], 1u64, FREQ_SPLIT);
    }

    const fn edge_weight(self: &Self, tm: Inst, e: usize, t: u32) u64 {
        if tm.op == O_BR && tm.aux != 0 {
            let q = (tm.aux - 1) as u64;
            return ast::pick(e == 0, q, BR_ODDS as u64 - q).max(1);
        }
        return self.freq_weight(t);
    }

    pub(package) const fn in_loop(self: &Self, h: u32, t: u32) bool {
        let mut l = self.inner[t as usize];
        while l != NONE {
            if l == h {
                return true;
            }
            l = self.parent[l as usize];
        }
        return false;
    }

    pub(package) const fn last_read(self: &Self, b: &Body, x: u32) u32 {
        let ni = b.insts.len() as u32;
        let e = self.end[x as usize];
        let l = self.last[x as usize];
        let read = if x < ni {
            self.uses[x as usize] != 0
        } else {
            x < ni + b.params.len() as u32 && self.uses[x as usize] > self.wn[x as usize] && (self.wpos[x as usize] == NONE || self.wpos[x as usize] < e)
        };
        return ast::pick(read && !self.kept[x as usize] && self.pos[self.def_blk[l as usize] as usize] == e, l, NONE);
    }
}

extend Live {
    /// Whether every block segment `s` holds its value through is one of `after`.
    pub(package) const fn seg_framed(self: &Self, s: u32) bool {
        for q in self.seg_a[s as usize]..self.seg_b[s as usize] + 1 {
            if self.holds_at(s, q) && !self.after[self.order[q as usize] as usize] {
                return false;
            }
        }
        return true;
    }

    pub(package) const fn seg_val(self: &Self, x: u32) bool {
        return x as usize < self.segd.len() && self.segd[x as usize];
    }

    pub(package) const fn seg_of(self: &Self, x: u32, q: u32) u32 {
        if self.seg_x.len() == 0 || x as usize >= self.vseg.len() {
            return NONE;
        }
        return self.held(x, q);
    }

    pub(package) const fn seg_sink_at(self: &Self, x: u32) bool {
        return x as usize < self.seg_sink.len() && self.seg_sink[x as usize];
    }

    pub(package) const fn homeless(self: &Self, want: &Vector<u8>) bool {
        for x in 0..self.end.len() {
            let d = self.def_blk[x];
            let held = x < self.segd.len() && self.segd[x] && !self.seg_mem[x];
            if (want[x] & (WANT_CALLEE | WANT_SCRATCH)) != 0 && (want[x] & WANT_REMAT) == 0 && !held && self.au[x] != 0 && d != NONE && self.pos[d as usize] != NONE && !self.after[d as usize] {
                return true;
            }
        }
        return false;
    }

    pub(module) fn pair_parts(self: &mut Self, b: &Body) {
        let mut ks = Vector::<u32>::new();
        self.scan_ops([O_OR, O_TRUNC]);
        for q in 0..self.scan.len() {
            let i = self.scan[q];
            let t = b.insts[i as usize];
            if t.op == O_TRUNC {
                if is_inst(t.a) && is_int(t.ty) && t.ty != T_I128 && self.count[t.a as usize] == 1 && !self.pfold[t.a as usize] && self.by64(
                    b,
                    t.a,
                    O_LSHR,
                ) {
                    self.pfold[t.a as usize] = true;
                    ks.push(b.insts[t.a as usize].b);
                }
                continue;
            }
            if t.ty != T_I128 {
                continue;
            }
            for side in 0..2u32 {
                let (s, z) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
                if !is_inst(s) || self.count[s as usize] != 1 || self.pfold[s as usize] || !self.by64(b, s, O_SHL) || !self.word_ext(
                    b,
                    b.insts[s as usize].a,
                ) || !self.word_ext(b, z) {
                    continue;
                }
                self.pfold[s as usize] = true;
                self.pfold[b.insts[s as usize].a as usize] = true;
                self.pfold[z as usize] = true;
                ks.push(b.insts[s as usize].b);
                break;
            }
        }
        ks.sort();
        let mut q: usize = 0;
        while q < ks.len() {
            let mut e = q + 1;
            while e < ks.len() && ks[e] == ks[q] {
                e += 1;
            }
            self.pfold[ks[q] as usize] = self.count[ks[q] as usize] == (e - q) as u32;
            q = e;
        }
    }

    const fn by64(self: &Self, b: &Body, s: u32, op: u8) bool {
        let t = b.insts[s as usize];
        if t.op != op || t.ty != T_I128 || !is_inst(t.b) || self.pfold[t.b as usize] {
            return false;
        }
        let k = b.insts[t.b as usize];
        return k.op == O_WCONST && k.b == 2 && b.words[k.a as usize] == 64 && b.words[k.a as usize + 1] == 0;
    }

    const fn word_ext(self: &Self, b: &Body, v: Value) bool {
        if !is_inst(v) || self.count[v as usize] != 1 || self.pfold[v as usize] {
            return false;
        }
        let t = b.insts[v as usize];
        return t.op == O_ZEXT && t.ty == T_I128 && b.type_of(t.a) == T_I64;
    }

    pub(module) fn carries(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        let ao = O_ADDO as usize;
        let so = O_SUBO as usize;
        if self.op_at[ao + 1] == self.op_at[ao] && self.op_at[so + 1] == self.op_at[so] {
            return;
        }
        fill(&mut self.cnd, ni, 0);
        for i in 0..ni {
            each_use(b, b.insts[i], &mut self.succ);
            for u in 0..self.succ.len() {
                let v = self.succ[u];
                if (v & (VPARAM | VFLAG)) == VFLAG {
                    self.cnd[(v & ~VFLAG) as usize] += 1;
                }
            }
        }
        self.scan_ops([O_ADD, O_ADDO, O_SUB, O_SUBO]);
        for q in 0..self.scan.len() {
            let i = self.scan[q];
            if self.pfold[i as usize] {
                continue;
            }
            let t = b.insts[i as usize];
            let sub = t.op == O_SUB || t.op == O_SUBO;
            let j = self.join_of(b, i, sub);
            let is_or8 = j == i + 1;
            let fl = j == NONE && self.flag_link(b, i, sub);
            if j == NONE && !fl && !self.wrapping(b, i, sub) {
                continue;
            }
            for side in 0..2u32 {
                if sub && side == 0 {
                    continue;
                }
                let (z, h) = if side == 0 {
                    (t.a, t.b)
                } else {
                    (t.b, t.a)
                };
                if !is_inst(z) || self.count[z as usize] != 1 || self.pfold[z as usize] || (h & VFLAG) != 0 || is_inst(
                    h,
                ) && self.pfold[h as usize] {
                    continue;
                }
                let zh = if j == NONE {
                    NONE
                } else if is_or8 {
                    ast::pick(b.insts[j as usize].a == (VFLAG | i), b.insts[j as usize].b, b.insts[j as usize].a)
                } else {
                    ast::pick(b.insts[j as usize].a == i + 1, b.insts[j as usize].b, b.insts[j as usize].a)
                };
                let folded = is_inst(h) && self.count[h as usize] == 1 && (j == NONE && !fl && self.wrapping(b, h, sub) || is_or8 && h == i - 1 && zh == (VFLAG | h) && b.insts[h as usize].op == ast::pick(
                    sub,
                    O_SUBO,
                    O_ADDO,
                ) && b.insts[h as usize].aux != OV_SIGNED && b.insts[h as usize].ty == t.ty && self.cnd[h as usize] == 1 || !is_or8 && j != NONE && self.flag_ext(
                    b,
                    zh,
                    h,
                    t,
                ));
                if !folded && j != NONE {
                    continue;
                }
                let zt = b.insts[z as usize];
                let link = zt.op == O_OR && self.carry[z as usize] == CARRY_JOIN;
                let lo = if link {
                    z - 2
                } else if zt.op == O_ZEXT && zt.ty == t.ty && (zt.a & (VPARAM | VFLAG)) == VFLAG {
                    zt.a & ~VFLAG
                } else {
                    continue;
                };
                let lt = b.insts[lo as usize];
                if lt.op != ast::pick(sub, O_SUBO, O_ADDO) || lt.aux == OV_SIGNED || lt.ty != t.ty || !link && (self.cnd[lo as usize] != 1 || self.pfold[lo as usize]) {
                    continue;
                }
                if folded {
                    let ht = b.insts[h as usize];
                    if is_inst(ht.a) && self.pfold[ht.a as usize] || is_inst(ht.b) && self.pfold[ht.b as usize] {
                        continue;
                    }
                }
                let mut ok = lo < z && z < i && (!folded || lo < h && h < i);
                for k in lo + 1..i {
                    ok = ok && (k == z || folded && k == h || !is_or8 && k == zh || link && k == lo + 1 || flagless(
                        b,
                        k,
                    ));
                }
                if ok {
                    self.pfold[z as usize] = true;
                    if folded {
                        self.pfold[h as usize] = true;
                        self.carry[h as usize] = CARRY_PART;
                    }
                    if !link {
                        if self.carry[lo as usize] != CARRY_ADCS {
                            self.carry[lo as usize] = CARRY_LO;
                        }
                        self.carry[z as usize] = CARRY_PART;
                    }
                    self.carry[i as usize] = ast::pick(j == NONE && !fl, CARRY_ADC, CARRY_ADCS);
                    if j != NONE {
                        if !is_or8 {
                            self.pfold[i as usize + 1] = true;
                            self.pfold[zh as usize] = true;
                            self.carry[i as usize + 1] = CARRY_PART;
                            self.carry[zh as usize] = CARRY_PART;
                        }
                        self.carry[j as usize] = CARRY_JOIN;
                        if self.count[j as usize] == 1 && self.zero_test(b, j + 1, j) {
                            self.pfold[j as usize] = true;
                            self.pfold[j as usize + 1] = false;
                            self.carry[j as usize + 1] = CARRY_JOIN;
                        }
                    }
                    for k in lo + 1..i {
                        if self.carry[k as usize] == CARRY_NONE {
                            self.carry[k as usize] = CARRY_GAP;
                        }
                    }
                    if (self.fold_ops & FOLD_LDOP) != 0 {
                        if !link && self.carry[lo as usize] == CARRY_LO {
                            self.carry_load(b, lo, lo);
                        }
                        if folded {
                            self.carry_load(b, h, i);
                        }
                    }
                    break;
                }
            }
        }
    }

    const fn join_of(self: &Self, b: &Body, i: u32, sub: bool) u32 {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, 8);
        if t.op != ast::pick(sub, O_SUBO, O_ADDO) || t.aux == OV_SIGNED || self.cnd[i as usize] != 1 || !is_int(t.ty) || bits != 32 && bits != 64 || i as usize + 1 >= b.insts.len() {
            return NONE;
        }
        let e = b.insts[i as usize + 1];
        if e.op == O_OR && e.ty == T_I8 && !self.pfold[i as usize + 1] && (e.a == (VFLAG | i) && (e.b & (VPARAM | VFLAG)) == VFLAG || e.b == (VFLAG | i) && (e.a & (VPARAM | VFLAG)) == VFLAG) {
            return i + 1;
        }
        if i as usize + 2 >= b.insts.len() {
            return NONE;
        }
        let j = b.insts[i as usize + 2];
        if e.op != O_ZEXT || e.a != (VFLAG | i) || e.ty != t.ty || self.count[i as usize + 1] != 1 || self.pfold[i as usize + 1] || j.op != O_OR || j.ty != t.ty || self.pfold[i as usize + 2] || j.a != i + 1 && j.b != i + 1 {
            return NONE;
        }
        return i + 2;
    }

    const fn flag_link(self: &Self, b: &Body, i: u32, sub: bool) bool {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, 8);
        if t.op != ast::pick(sub, O_SUBO, O_ADDO) || t.aux == OV_SIGNED || self.cnd[i as usize] != 1 || !is_int(t.ty) || bits != 32 && bits != 64 || i as usize + 1 >= b.insts.len() {
            return false;
        }
        let e = b.insts[i as usize + 1];
        return e.op == O_ZEXT && e.a == (VFLAG | i) && (e.ty == t.ty || e.ty == T_I8) && self.count[i as usize + 1] == 1 && !self.pfold[i as usize + 1];
    }

    const fn zero_test(self: &Self, b: &Body, k: u32, v: Value) bool {
        if k as usize + 1 >= b.insts.len() {
            return false;
        }
        let n = b.insts[k as usize + 1];
        if self.pfold[k as usize] && (n.op != O_BR || n.a != k || self.count[k as usize] != 1) {
            return false;
        }
        let t = b.insts[k as usize];
        let z = ast::pick(t.a == v, t.b, t.a);
        return t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (t.a == v || t.b == v) && is_inst(z) && b.insts[z as usize].op == O_ICONST && b.insts[z as usize].a == 0 && b.insts[z as usize].b == 0;
    }

    const fn flag_ext(self: &Self, b: &Body, e: Value, h: u32, t: Inst) bool {
        if !is_inst(e) || self.count[e as usize] != 1 || self.pfold[e as usize] {
            return false;
        }
        let et = b.insts[e as usize];
        let ht = b.insts[h as usize];
        return et.op == O_ZEXT && et.a == (VFLAG | h) && et.ty == t.ty && ht.op == ast::pick(
            t.op == O_SUBO,
            O_SUBO,
            O_ADDO,
        ) && ht.aux != OV_SIGNED && ht.ty == t.ty && self.cnd[h as usize] == 1;
    }

    const fn carry_load(self: &mut Self, b: &Body, s: u32, at: u32) {
        let t = b.insts[s as usize];
        let sub = t.op == O_SUB || t.op == O_SUBO;
        for side in 0..2u32 {
            let o = ast::pick(side == 0, t.b, t.a);
            if side == 1 && sub || !is_inst(o) || o > s || self.count[o as usize] != 1 || self.pfold[o as usize] {
                continue;
            }
            let l = b.insts[o as usize];
            if l.op != O_LOAD || l.ty != t.ty || (l.aux & MEM_VOLATILE) != 0 || self.reg_param(b, l.a) || result_load(
                b,
                o,
                self.ret_regs,
            ) {
                continue;
            }
            let mut clear = true;
            for j in o + 1..at {
                clear = clear && !writes_mem(b.insts[j as usize]);
            }
            if clear {
                self.pfold[o as usize] = true;
                return;
            }
        }
    }

    pub(module) const fn reg_param(self: &Self, b: &Body, v: Value) bool {
        if !agg_param(b, v) {
            return false;
        }
        let q = (v & ~VPARAM) - b.blocks[0].param_start;
        return q >= 64 || (self.mem_params >> q as u64 & 1) == 0;
    }

    const fn wrapping(self: &Self, b: &Body, i: u32, sub: bool) bool {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, 8);
        let (plain, ovf) = if sub {
            (O_SUB, O_SUBO)
        } else {
            (O_ADD, O_ADDO)
        };
        return (t.op == plain || t.op == ovf && self.cnd[i as usize] == 0) && is_int(t.ty) && (bits == 32 || bits == 64);
    }

    pub(module) const fn exit_partner(self: &Self, b: &Body, x: u32) u32 {
        let ni = b.insts.len() as u32;
        if x < ni || x >= ni + b.params.len() as u32 {
            return NONE;
        }
        let k = self.def_blk[x as usize];
        if k == 0 || k == NONE || self.pos[k as usize] == NONE {
            return NONE;
        }
        let q = x - ni - b.blocks[k as usize].param_start;
        let mut px = NONE;
        let mut h = NONE;
        for j in self.pat[k as usize]..self.pat[k as usize + 1] {
            let pb = self.preds[j as usize];
            if self.pos[pb as usize] != NONE && self.pos[pb as usize] >= self.pos[k as usize] {
                return NONE;
            }
            let hh = self.left(b, pb);
            if self.pos[pb as usize] == NONE || hh == NONE || self.pos[k as usize] <= self.lend[hh as usize] {
                continue;
            }
            let t = term(b, pb);
            let ne = jb_edges(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != k {
                    continue;
                }
                let p = self.exit_value(b, hh, t, ed, q);
                if p == NONE || px != NONE && p != px {
                    return NONE;
                }
                px = p;
                h = hh;
            }
        }
        if px == NONE || b.params[(px - ni) as usize] != b.params[(x - ni) as usize] || self.end[px as usize] > self.lend[h as usize] {
            return NONE;
        }
        for j in self.pat[k as usize]..self.pat[k as usize + 1] {
            let pb = self.preds[j as usize];
            let pp = self.pos[pb as usize];
            if pp == NONE {
                continue;
            }
            let inside = pp >= self.pos[h as usize] && pp <= self.lend[h as usize] || self.left(b, pb) == h;
            if !inside && pp >= self.pos[h as usize] {
                return NONE;
            }
            if inside {
                let t = term(b, pb);
                if t.op != O_JMP && t.op != O_BR {
                    return NONE;
                }
                let ne = edge_count(t);
                for e in 0..ne {
                    let ed = edge_of(b, t, e);
                    if b.edge_target(ed) == k && self.exit_value(b, h, t, ed, q) != px {
                        return NONE;
                    }
                }
            }
        }
        return px;
    }

    /// Whether value index `x` of `b`, in a register by its range at instruction `i` of a rare block or of
    /// a block laid out last (`after`), is
    /// dead past `i`: no instruction after `i` in its block reads it (`uses_at`: an edge's arguments too),
    /// and it is not live into a block the block's edges enter. A range runs to the last block in the
    /// layout that reads the value, through the rare blocks before it that no path joins to a read. Only
    /// of an instruction with a caller-saved home or a segment: a parameter's register may hold the value
    /// an edge passes it (a loop's step), which no read of the parameter shows.
    pub(package) fn dead_past(self: &mut Self, b: &Body, x: u32, i: u32) bool {
        if x as usize >= b.insts.len() {
            return false;
        }
        if !self.past_ok {
            self.pasts(b);
        }
        let id = self.past_id[x as usize];
        if id == NONE {
            return false;
        }
        let bk = b.blocks[self.def_blk[i as usize] as usize];
        for j in i + 1..bk.start + bk.len {
            let a = self.ua[j as usize];
            for u in a..a + self.un[j as usize] {
                if self.uv[u as usize] == x {
                    return false;
                }
            }
        }
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        let w = self.past_w as usize;
        for q in 0..edge_count(t) {
            let p = self.pos[b.edge_target(edge_of(b, t, q)) as usize];
            if p != NONE && (self.past_in[p as usize * w + (id / 64) as usize] >> id % 64 & 1) != 0 {
                return false;
            }
        }
        return true;
    }

    fn pasts(self: &mut Self, b: &Body) {
        self.past_ok = true;
        let ni = b.insts.len();
        let np = self.order.len();
        fill(&mut self.past_id, ni, NONE);
        self.work.truncate(0);
        self.work.push(0);
        let aft = self.after.len() != 0;
        for p in 0..np {
            let k = self.order[p] as usize;
            self.work.push(self.work[p] + (self.rare[k] || aft && self.after[k]) as u32);
        }
        let mut n: u32 = 0;
        for x in 0..ni {
            let d = self.def_blk[x];
            if d == NONE || self.pos[d as usize] == NONE {
                continue;
            }
            if self.seg_val(x as u32) && self.work[self.end[x] as usize + 1] != self.work[self.pos[d as usize] as usize] {
                self.past_id[x] = n;
                n += 1;
            }
        }
        let w = (n as usize + 63) / 64;
        self.past_w = w as u32;
        fill(&mut self.past_in, np * w, 0);
        fill(&mut self.past_def, np * w, 0);
        if n == 0 {
            return;
        }
        for p in 0..np {
            let k = self.order[p];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let id = self.past_id[i as usize];
                if id != NONE {
                    self.past_def[p * w + (id / 64) as usize] |= 1u64 << id % 64;
                }
                let a = self.ua[i as usize];
                for u in a..a + self.un[i as usize] {
                    let v = self.uv[u as usize];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    let iu = self.past_id[v as usize];
                    if iu != NONE && self.def_blk[v as usize] != k {
                        self.past_in[p * w + (iu / 64) as usize] |= 1u64 << iu % 64;
                    }
                }
            }
        }
        let mut changed = true;
        for _ in 0..np + 1 {
            if !changed {
                break;
            }
            changed = false;
            for q in 0..np {
                let p = np - 1 - q;
                let bk = b.blocks[self.order[p] as usize];
                let t = b.insts[(bk.start + bk.len - 1) as usize];
                for e in 0..edge_count(t) {
                    let sp = self.pos[b.edge_target(edge_of(b, t, e)) as usize];
                    if sp == NONE {
                        continue;
                    }
                    for j in 0..w {
                        let add = self.past_in[sp as usize * w + j] & ~self.past_def[p * w + j] & ~self.past_in[p * w + j];
                        if add != 0 {
                            self.past_in[p * w + j] |= add;
                            changed = true;
                        }
                    }
                }
            }
        }
        assert(!changed, "live: the rare calls' live values do not settle");
    }

    // The loop block `k` of `b` leaves: its innermost one, or for a lone jump whose one predecessor is in a
    // loop the block is outside of (a split exit edge), that loop. NONE else.
    pub(module) const fn left(self: &Self, b: &Body, k: u32) u32 {
        let h = self.inner[k as usize];
        if h != NONE {
            return h;
        }
        if b.blocks[k as usize].len != 1 || term(b, k).op != O_JMP || self.pat[k as usize + 1] - self.pat[k as usize] != 1 {
            return NONE;
        }
        let p = self.preds[self.pat[k as usize] as usize];
        let hp = self.inner[p as usize];
        return ast::pick(
            hp == NONE || self.pos[k as usize] == NONE || self.pos[k as usize] >= self.pos[hp as usize] && self.pos[k as usize] <= self.lend[hp as usize],
            NONE,
            hp,
        );
    }

    const fn exit_value(self: &Self, b: &Body, h: u32, t: Inst, ed: u32, q: u32) u32 {
        let v = self.arg(b, ed, q);
        if t.op == O_BR {
            let o = ast::pick(ed == t.b, t.c, t.b);
            if b.edge_target(o) == h {
                let hb = b.blocks[h as usize];
                for j in 0..hb.param_len as u32 {
                    if self.arg(b, o, j) == v {
                        return b.insts.len() as u32 + hb.param_start + j;
                    }
                }
            }
        }
        return self.header_of_value(b, h, v);
    }

    const fn header_of_value(self: &Self, b: &Body, h: u32, v: Value) u32 {
        let ni = b.insts.len() as u32;
        let hb = b.blocks[h as usize];
        if v != VNONE && (v & VFLAG) == 0 && (v & VPARAM) != 0 {
            let p = v & ~VPARAM;
            return if p >= hb.param_start && p < hb.param_start + hb.param_len as u32 {
                ni + p
            } else {
                NONE
            };
        }
        for j in self.pat[h as usize]..self.pat[h as usize + 1] {
            let pb = self.preds[j as usize];
            let pp = self.pos[pb as usize];
            if pp == NONE || pp < self.pos[h as usize] || pp > self.lend[h as usize] {
                continue;
            }
            let t = term(b, pb);
            let ne = jb_edges(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                if b.edge_target(ed) != h {
                    continue;
                }
                for q in 0..hb.param_len as u32 {
                    if self.arg(b, ed, q) == v {
                        return ni + hb.param_start + q;
                    }
                }
            }
        }
        return NONE;
    }

    fn rare_entries(self: &mut Self, b: &Body, kept: &mut Vector<bool>) {
        let np = self.order.len();
        let mut best = replace(&mut self.rare_best, Vector::<u32>::new());
        fill(&mut best, np, 0);
        let mut any = false;
        for p in 0..np {
            let bk = b.blocks[self.order[p] as usize];
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
            for e in 0..self.succ.len() {
                let q = self.pos[b.edge_target(self.succ[e]) as usize] as usize;
                if q < p && best[q] < p as u32 {
                    best[q] = p as u32;
                    any = true;
                }
            }
        }
        if !any {
            self.rare_best = best;
            return;
        }
        let mut levels: usize = 1;
        while 1usize << levels <= np {
            levels += 1;
        }
        let mut sp = replace(&mut self.rare_sp, Vector::<u32>::new());
        sp.truncate(0);
        sp.reserve(levels * np);
        sp.extend_copy(&best);
        self.rare_best = best;
        for j in 1..levels {
            let h = 1usize << j - 1;
            for i in 0..np {
                let a = sp[(j - 1) * np + i];
                let c = if i + h < np {
                    sp[(j - 1) * np + i + h]
                } else {
                    0u32
                };
                sp.push(ast::pick(a > c, a, c));
            }
        }
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        for x in 0..self.end.len() {
            let d = self.def_blk[x];
            if d == NONE || self.pos[d as usize] == NONE {
                continue;
            }
            let lo = self.pos[d as usize] as usize + (x < ni || x >= nv) as usize;
            loop {
                let hi = self.end[x] as usize;
                if lo > hi {
                    break;
                }
                let j = 8 * sizeof(usize) - 1 - (hi - lo + 1).leading_zeros();
                let a = sp[j * np + lo];
                let c = sp[j * np + hi + 1 - (1usize << j)];
                let e = ast::pick(a > c, a, c);
                if e < self.end[x] || e == 0 {
                    break;
                }
                kept[x] = true;
                if e == self.end[x] {
                    break;
                }
                self.end[x] = e;
            }
        }
        self.rare_sp = sp;
    }
}

pub(package) const SEG_WT: u64 = (1u64 << 40) - 1;
pub(module) const EDGE_BLOCK: u64 = 8;
pub(module) const SAVE_COST: u64 = 2 * FREQ_ENTRY;
pub(module) const ZERO_DEPTH: u32 = 4;
pub(module) const EVICT_SCAN: u32 = 64;
pub(module) const SEG_PARTS: u32 = 6;

extend Live {
    pub(module) fn edge_freq(self: &mut Self, b: &Body, p: u32, k: u32) u64 {
        let tm = term(b, p);
        b.succ_edges(tm, &mut self.fedges);
        let (ns, ne) = self.loop_exit_counts(b, p, tm);
        let h0 = self.inner[p as usize];
        let mut total: u64 = 0;
        let mut mine: u64 = 0;
        for e in 0..self.fedges.len() {
            let t = b.edge_target(self.fedges[e]);
            let w = self.loop_edge_weight(tm, e, t, h0, ns, ne);
            total += w;
            if t == k {
                mine += w;
            }
        }
        let mut f = self.freq[p as usize] * mine / total.max(1);
        let mut h = if ns != 0 && !self.rare[k as usize] && !self.in_loop(h0, k) {
            self.parent[h0 as usize]
        } else {
            h0
        };
        while h != NONE && !self.in_loop(h, k) {
            f /= FREQ_LOOP;
            h = self.parent[h as usize];
        }
        return f;
    }
}
fn heap_push(h: &mut Vector<u64>, v: u64) {
    let mut i = h.len();
    h.push(v);
    while i > 0 {
        let p = (i - 1) / 2;
        if h[p] >= h[i] {
            break;
        }
        let tmp = h[p];
        h[p] = h[i];
        h[i] = tmp;
        i = p;
    }
}

fn heap_pop(h: &mut Vector<u64>) u64 {
    let top = h[0];
    let last = h.pop().unwrap();
    let n = h.len();
    if n == 0 {
        return top;
    }
    h[0] = last;
    let mut i: usize = 0;
    while 2 * i + 1 < n {
        let l = 2 * i + 1;
        let r = l + 1;
        let best = if r < n && h[r] > h[l] {
            r
        } else {
            l
        };
        if h[i] >= h[best] {
            break;
        }
        let tmp = h[i];
        h[i] = h[best];
        h[best] = tmp;
        i = best;
    }
    return top;
}
pub(package) fn reads_slot(b: &Body, t: Inst, s: u32, us: &mut Vector<Value>) bool {
    each_use(b, t, us);
    for q in 0..us.len() {
        let v = us[q];
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR && b.insts[v as usize].a == s {
            return true;
        }
    }
    return false;
}

pub(module) const BACK_SCAN: u32 = 32;

const READERS: u32 = 0xFFFFFFFE;

pub(package) const SPAN_BLOCKS: u32 = 0xFFFFFFFE; /// `Spans.blk` sentinel: slot accessed in multiple blocks

/// Reusable single-block and multi-block slot liveness/coloring tables populated by `Live::place_slots`
/// and validated by `codegen::verify::verify_slot_layout_with`.
pub(package) struct Spans {
    pub(package) multi_colored: bool,
    pub(package) of: Vector<u32>,
    pub(package) pos: Vector<u32>,
    pub(package) blk: Vector<u32>,
    pub(package) first: Vector<u32>,
    pub(package) last: Vector<u32>,
    pub(package) own: Vector<bool>,
    pub(package) esc: Vector<bool>,
    pub(module) order: Vector<u64>,
    pub(module) live: Vector<u64>,
    pub(module) us: Vector<Value>,
    pub(package) c_id: Vector<u32>,
    pub(package) c_slot: Vector<u32>,
    pub(package) rpo_blk: Vector<u32>,
    pub(package) has_write: Vector<u64>,
    pub(package) up_read: Vector<u64>,
    pub(package) kill: Vector<u64>,
    pub(package) born_in: Vector<u64>,
    pub(package) born_out: Vector<u64>,
    pub(package) need_in: Vector<u64>,
    pub(package) need_out: Vector<u64>,
    pub(package) interf: Vector<u64>,
    pub(module) placed: Vector<u32>,
    pub(module) t_seen: Vector<u32>,
    pub(module) t_lo: Vector<u32>,
    pub(module) t_hi: Vector<u32>,
    pub(module) touched: Vector<u32>,
    pub(package) blk_at: Vector<u32>,
    pub(package) blk_s: Vector<u32>,
    pub(package) blk_lo: Vector<u32>,
    pub(package) blk_hi: Vector<u32>,
    pub(module) es: Vector<u32>,
}

extend Spans {
    const fn access(self: &mut Self, v: Value, k: u32, p: u32, w: bool) {
        if !is_inst(v) || self.of[v as usize] == NONE {
            return;
        }
        let s = self.of[v as usize] as usize;
        if self.blk[s] == NONE {
            self.blk[s] = k;
            self.first[s] = p;
            self.own[s] = self.own[s] || !w;
        } else if self.blk[s] != k {
            self.blk[s] = SPAN_BLOCKS;
        }
        self.first[s] = self.first[s].min(p);
        self.last[s] = self.last[s].max(p);
    }

    const fn escape(self: &mut Self, v: Value) {
        if is_inst(v) && self.of[v as usize] != NONE {
            let s = self.of[v as usize] as usize;
            self.own[s] = true;
            self.esc[s] = true;
        }
    }

    fn note_col(self: &mut Self, v: Value, k: u32, kb: usize, p: u32, is_read: bool, is_write: bool, is_kill: bool) {
        if !is_inst(v) || self.of[v as usize] == NONE {
            return;
        }
        let s = self.of[v as usize] as usize;
        let ci = self.c_id[s];
        if ci == NONE {
            return;
        }
        let cu = ci as usize;
        let wi = kb + (cu >> 6);
        let bit_c = 1u64 << (cu & 63) as u64;
        if is_read && (self.kill[wi] & bit_c) == 0 {
            self.up_read[wi] |= bit_c;
        }
        if is_write {
            self.has_write[wi] |= bit_c;
        }
        if is_kill {
            self.kill[wi] |= bit_c;
        }
        if self.t_seen[cu] != k {
            self.t_seen[cu] = k;
            self.t_lo[cu] = p;
            self.t_hi[cu] = p;
            self.touched.push(ci);
        } else {
            if p < self.t_lo[cu] {
                self.t_lo[cu] = p;
            }
            if p > self.t_hi[cu] {
                self.t_hi[cu] = p;
            }
        }
    }
}
