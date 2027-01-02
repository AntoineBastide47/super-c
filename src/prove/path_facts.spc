// Incremental trail-based congruence closure and integer difference/interval bounds over path conditions.
// Synced against a path's condition list via longest-common-prefix undo/replay in O(delta).
// Rules match exact-integer and congruence semantics of `kernel.spc` and `terms.spc`;
// floating-point operations are excluded so IEEE-754 NaN and signed-zero rules remain with `blast.spc`.

import prove::terms as *;

const PF_TERMS_MAX: usize = 512;
const PF_BFS_DEPTH: u8 = 6;
const PF_BFS_VIS: usize = 32;
const PF_EXP_DEPTH: u32 = 12;
const PF_ENT_DEPTH: u32 = 12;

// Trail rollback watermark capturing undo-log lengths and `unsat` flag at one path-condition depth.
struct PfMark {
    uf_n: u32,
    reg_n: u32,
    use_n: u32,
    sig_n: u32,
    lin_n: u32,
    bnd_n: u32,
    diff_n: u32,
    bool_n: u32,
    neq_n: u32,
    unsat: bool,
}

// Undo entry restoring a term `t`'s prior `i64` lower/upper interval bounds on backtrack.
struct PfBndUndo {
    t: u32,
    has_lo: bool,
    has_hi: bool,
    lo: i64,
    hi: i64,
}

/// Trail-based per-path congruence closure, linear definitions, and `i64` interval/difference bounds.
/// Uses union-by-size without path compression plus circular class lists so every undo is O(1) exact.
pub(package) struct PathFacts {
    pc: Vector<u32>,
    marks: Vector<PfMark>,
    pub(package) unsat: bool,
    pub(package) gen: u32,
    pub(package) last_work: u32,
    uf_par: Vector<u32>,
    uf_sz: Vector<u32>,
    c_next: Vector<u32>,
    uf_log: Vector<u32>,
    reg_flag: Vector<bool>,
    reg_log: Vector<u32>,
    use_head: Vector<u32>,
    use_term: Vector<u32>,
    use_next: Vector<u32>,
    use_log: Vector<u32>,
    sig_tbl: HashU64U32,
    sig_log_k: Vector<u64>,
    sig_log_v: Vector<u32>,
    lin_def: Vector<u32>,
    lin_log_t: Vector<u32>,
    lin_log_v: Vector<u32>,
    has_lo: Vector<bool>,
    has_hi: Vector<bool>,
    lo: Vector<i64>,
    hi: Vector<i64>,
    bnd_log: Vector<PfBndUndo>,
    diff_head: Vector<u32>,
    diff_to: Vector<u32>,
    diff_w: Vector<i64>,
    diff_next: Vector<u32>,
    diff_log: Vector<u32>,
    bval: Vector<u8>,
    bool_log_t: Vector<u32>,
    bool_log_v: Vector<u8>,
    neq_a: Vector<u32>,
    neq_b: Vector<u32>,
    pending_a: Vector<u32>,
    pending_b: Vector<u32>,
    lin_buf: Vector<LinTerm>,
    lin_st: Vector<LinTerm>,
    ops_a: Vector<u32>,
    ops_b: Vector<u32>,
    bfs_node: Vector<u32>,
    bfs_dist: Vector<i128>,
    bfs_depth: Vector<u8>,
    bfs_vis: Vector<u32>,
    pub(package) vis_atoms: Vector<u32>,
}

const fn mix_u64(h: u64, v: u64) u64 {
    let mut x = h ^ v.wrapping_mul(0x9E3779B97F4A7C15u64);
    x = (x ^ x >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    return x ^ x >> 27;
}

const fn fits_i64_i128(v: i128) bool {
    return v >= i64::MIN && v <= i64::MAX;
}

const fn is_atomic_lin(op: u8) bool {
    return op == T_CALL || op == T_VAR || op == T_SEL || op == T_LOAD || op == T_CAST || op == T_TAG || op == T_DIV || op == T_REM || op == T_BAND || op == T_BOR || op == T_BXOR || op == T_SHL || op == T_SHR || op == T_BNOT;
}

const fn is_cc_op(op: u8) bool {
    if float_op(op) {
        return false;
    }
    return op == T_CALL || op == T_SEL || op == T_AGG || op == T_UPD || op == T_ADD || op == T_SUB || op == T_MUL || op == T_NEG || op == T_DIV || op == T_REM || op == T_BAND || op == T_BOR || op == T_BXOR || op == T_SHL || op == T_SHR || op == T_BNOT || op == T_CAST || op == T_REF || op == T_LOAD || op == T_VIEW || op == T_DOWN || op == T_ORD || op == T_TAG || op == T_CLZ;
}

extend PathFacts {
    pub(package) fn new() PathFacts {
        return PathFacts {
            pc: Vector::<u32>::new(),
            marks: Vector::<PfMark>::new(),
            unsat: false,
            gen: 1,
            last_work: 0,
            uf_par: Vector::<u32>::new(),
            uf_sz: Vector::<u32>::new(),
            c_next: Vector::<u32>::new(),
            uf_log: Vector::<u32>::new(),
            reg_flag: Vector::<bool>::new(),
            reg_log: Vector::<u32>::new(),
            use_head: Vector::<u32>::new(),
            use_term: Vector::<u32>::new(),
            use_next: Vector::<u32>::new(),
            use_log: Vector::<u32>::new(),
            sig_tbl: HashU64U32::new(),
            sig_log_k: Vector::<u64>::new(),
            sig_log_v: Vector::<u32>::new(),
            lin_def: Vector::<u32>::new(),
            lin_log_t: Vector::<u32>::new(),
            lin_log_v: Vector::<u32>::new(),
            has_lo: Vector::<bool>::new(),
            has_hi: Vector::<bool>::new(),
            lo: Vector::<i64>::new(),
            hi: Vector::<i64>::new(),
            bnd_log: Vector::<PfBndUndo>::new(),
            diff_head: Vector::<u32>::new(),
            diff_to: Vector::<u32>::new(),
            diff_w: Vector::<i64>::new(),
            diff_next: Vector::<u32>::new(),
            diff_log: Vector::<u32>::new(),
            bval: Vector::<u8>::new(),
            bool_log_t: Vector::<u32>::new(),
            bool_log_v: Vector::<u8>::new(),
            neq_a: Vector::<u32>::new(),
            neq_b: Vector::<u32>::new(),
            pending_a: Vector::<u32>::new(),
            pending_b: Vector::<u32>::new(),
            lin_buf: Vector::<LinTerm>::new(),
            lin_st: Vector::<LinTerm>::new(),
            ops_a: Vector::<u32>::new(),
            ops_b: Vector::<u32>::new(),
            bfs_node: Vector::<u32>::new(),
            bfs_dist: Vector::<i128>::new(),
            bfs_depth: Vector::<u8>::new(),
            bfs_vis: Vector::<u32>::new(),
            vis_atoms: Vector::<u32>::new(),
        };
    }

    pub(package) fn reset(self: &mut Self) {
        if self.uf_par.len() == 0 && self.pc.len() == 0 && !self.unsat {
            return;
        }
        self.pc.clear_copy();
        self.marks.clear_copy();
        self.unsat = false;
        self.last_work = 0;
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.gen = 1;
        }
        self.uf_par.clear_copy();
        self.uf_sz.clear_copy();
        self.c_next.clear_copy();
        self.uf_log.clear_copy();
        self.reg_flag.clear_copy();
        self.reg_log.clear_copy();
        self.use_head.clear_copy();
        self.use_term.clear_copy();
        self.use_next.clear_copy();
        self.use_log.clear_copy();
        if self.sig_tbl.len() != 0 {
            self.sig_tbl.clear_keeping(4096);
        }
        self.sig_log_k.clear_copy();
        self.sig_log_v.clear_copy();
        self.lin_def.clear_copy();
        self.lin_log_t.clear_copy();
        self.lin_log_v.clear_copy();
        self.has_lo.clear_copy();
        self.has_hi.clear_copy();
        self.lo.clear_copy();
        self.hi.clear_copy();
        self.bnd_log.clear_copy();
        self.diff_head.clear_copy();
        self.diff_to.clear_copy();
        self.diff_w.clear_copy();
        self.diff_next.clear_copy();
        self.diff_log.clear_copy();
        self.bval.clear_copy();
        self.bool_log_t.clear_copy();
        self.bool_log_v.clear_copy();
        self.neq_a.clear_copy();
        self.neq_b.clear_copy();
        self.pending_a.clear_copy();
        self.pending_b.clear_copy();
    }

    pub(package) const fn cap_over(self: &Self) bool {
        return self.uf_par.capacity() > 16384 || self.diff_to.capacity() > 16384;
    }

    /// Shrinks per-worker `PathFacts` union-find and difference-logic arrays back to `16 KiB` (`VA_CAP = 64 KiB`).
    pub(package) fn shrink(self: &mut Self) {
        const KEEP: usize = 16384;
        const VA_CAP: usize = 65536;
        vec_decommit_keep(&mut self.pc, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.marks, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uf_par, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uf_sz, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.c_next, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uf_log, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.reg_flag, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.reg_log, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.use_head, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.use_term, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.use_next, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.use_log, KEEP, VA_CAP);
        if self.sig_tbl.slots.len() != 0 {
            self.sig_tbl.clear_keeping(4096);
        }
        vec_decommit_keep(&mut self.sig_log_k, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.sig_log_v, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin_def, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin_log_t, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin_log_v, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.has_lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.has_hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bnd_log, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_head, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_to, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_w, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_next, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_log, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bval, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bool_log_t, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bool_log_v, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.neq_a, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.neq_b, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.pending_a, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.pending_b, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin_buf, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin_st, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ops_a, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ops_b, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bfs_node, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bfs_dist, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bfs_depth, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.bfs_vis, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.vis_atoms, KEEP, VA_CAP);
        self.reset();
    }

    pub(package) fn ensure_cap(self: &mut Self, tm: &Terms) {
        let nt = tm.ts.len();
        let cur = self.uf_par.len();
        if cur >= nt {
            return;
        }
        self.uf_par.resize_default(nt);
        self.uf_sz.resize_default(nt);
        self.c_next.resize_default(nt);
        self.reg_flag.resize_default(nt);
        self.use_head.resize_default(nt);
        self.lin_def.resize_default(nt);
        self.has_lo.resize_default(nt);
        self.has_hi.resize_default(nt);
        self.lo.resize_default(nt);
        self.hi.resize_default(nt);
        self.diff_head.resize_default(nt);
        self.bval.resize_default(nt);
        let up = self.uf_par.as_mut_slice();
        let szp = self.uf_sz.as_mut_slice();
        let cnp = self.c_next.as_mut_slice();
        let uhp = self.use_head.as_mut_slice();
        let ldp = self.lin_def.as_mut_slice();
        let hlop = self.has_lo.as_mut_slice();
        let hhip = self.has_hi.as_mut_slice();
        let lop = self.lo.as_mut_slice();
        let hip = self.hi.as_mut_slice();
        let dhp = self.diff_head.as_mut_slice();
        let ts = tm.ts.as_slice();
        for i in cur..nt {
            up[i] = i as u32;
            szp[i] = 1;
            cnp[i] = i as u32;
            uhp[i] = NONE;
            ldp[i] = NONE;
            dhp[i] = NONE;
            let x = &ts[i];
            if x.w == W_NAT && tm.nat_valued(i as u32, 0) {
                hlop[i] = true;
                lop[i] = 0;
            } else if bounded_atom(x) {
                if !x.sg {
                    hlop[i] = true;
                    lop[i] = 0;
                    if x.w <= 62 {
                        hhip[i] = true;
                        hip[i] = (1i64 << x.w as i64) - 1;
                    }
                } else if x.w <= 64 {
                    hlop[i] = true;
                    hhip[i] = true;
                    if x.w == 64 {
                        lop[i] = i64::MIN;
                        hip[i] = i64::MAX;
                    } else {
                        let half = 1i64 << x.w as i64 - 1;
                        lop[i] = -half;
                        hip[i] = half - 1;
                    }
                }
            }
        }
    }

    @inline
    pub(package) const fn find(self: &Self, t0: u32) u32 {
        let mut t = t0;
        let n = self.uf_par.len();
        if t as usize >= n {
            return t;
        }
        let mut p = self.uf_par[t as usize];
        while p != t {
            t = p;
            p = self.uf_par[t as usize];
        }
        return t;
    }

    @inline
    pub(package) const fn same(self: &Self, a: u32, b: u32) bool {
        return a == b || self.find(a) == self.find(b);
    }

    @inline
    pub(package) const fn class_next(self: &Self, t: u32) u32 {
        return if t as usize < self.c_next.len() {
            self.c_next[t as usize]
        } else {
            t
        };
    }

    pub(package) fn lookup_cong(self: &Self, tm: &Terms, t: u32) u32 {
        if !is_cc_op(tm.ref_at(t).op) {
            return NONE;
        }
        let h = self.sig_hash(tm, t);
        let prev = switch self.sig_tbl.get(&h) {
            Some(v) => *v,
            None => NONE,
        };
        if prev != NONE && self.congruent_terms(tm, prev, t) {
            return prev;
        }
        return NONE;
    }

    const fn lo_bound(self: &Self, _tm: &Terms, r: u32) (bool, i64) {
        let ri = r as usize;
        if ri < self.has_lo.len() && self.has_lo[ri] {
            return (true, self.lo[ri]);
        }
        return (false, 0i64);
    }

    const fn make_mark(self: &Self) PfMark {
        return PfMark {
            uf_n: self.uf_log.len() as u32,
            reg_n: self.reg_log.len() as u32,
            use_n: self.use_log.len() as u32,
            sig_n: self.sig_log_k.len() as u32,
            lin_n: self.lin_log_t.len() as u32,
            bnd_n: self.bnd_log.len() as u32,
            diff_n: self.diff_log.len() as u32,
            bool_n: self.bool_log_t.len() as u32,
            neq_n: self.neq_a.len() as u32,
            unsat: self.unsat,
        };
    }

    fn unwind(self: &mut Self, m: PfMark) {
        self.unsat = m.unsat;
        while self.uf_log.len() > m.uf_n as usize {
            let rb = self.uf_log.pop().unwrap();
            let ra = self.uf_par[rb as usize];
            self.uf_par.set(rb as usize, rb);
            self.uf_sz.set(ra as usize, self.uf_sz[ra as usize] - self.uf_sz[rb as usize]);
            // Circular list splice is self-inverse, restoring both pre-merge class rings in O(1).
            let na = self.c_next[ra as usize];
            let nb = self.c_next[rb as usize];
            self.c_next.set(ra as usize, nb);
            self.c_next.set(rb as usize, na);
        }
        while self.reg_log.len() > m.reg_n as usize {
            let t = self.reg_log.pop().unwrap();
            self.reg_flag.set(t as usize, false);
        }
        while self.use_log.len() > m.use_n as usize {
            let c = self.use_log.pop().unwrap();
            let h = self.use_head[c as usize];
            self.use_head.set(c as usize, self.use_next[h as usize]);
            self.use_term.pop();
            self.use_next.pop();
        }
        while self.sig_log_k.len() > m.sig_n as usize {
            let k = self.sig_log_k.pop().unwrap();
            let v = self.sig_log_v.pop().unwrap();
            self.sig_tbl.insert(k, v);
        }
        while self.lin_log_t.len() > m.lin_n as usize {
            let t = self.lin_log_t.pop().unwrap();
            let v = self.lin_log_v.pop().unwrap();
            self.lin_def.set(t as usize, v);
        }
        while self.bnd_log.len() > m.bnd_n as usize {
            let b = self.bnd_log.pop().unwrap();
            self.has_lo.set(b.t as usize, b.has_lo);
            self.has_hi.set(b.t as usize, b.has_hi);
            self.lo.set(b.t as usize, b.lo);
            self.hi.set(b.t as usize, b.hi);
        }
        while self.diff_log.len() > m.diff_n as usize {
            let u = self.diff_log.pop().unwrap();
            let h = self.diff_head[u as usize];
            self.diff_head.set(u as usize, self.diff_next[h as usize]);
            self.diff_to.pop();
            self.diff_w.pop();
            self.diff_next.pop();
        }
        while self.bool_log_t.len() > m.bool_n as usize {
            let t = self.bool_log_t.pop().unwrap();
            let v = self.bool_log_v.pop().unwrap();
            self.bval.set(t as usize, v);
        }
        self.neq_a.truncate_copy(m.neq_n as usize);
        self.neq_b.truncate_copy(m.neq_n as usize);
    }

    pub(package) fn sync(self: &mut Self, tm: &Terms, pc: &Vector<u32>) {
        self.last_work = 0;
        self.ensure_cap(tm);
        if tm.true_id != NONE && tm.true_id as usize < self.bval.len() && self.bval[tm.true_id as usize] != 2 {
            self.bval.set(tm.true_id as usize, 2);
        }
        if tm.false_id != NONE && tm.false_id as usize < self.bval.len() && self.bval[tm.false_id as usize] != 1 {
            self.bval.set(tm.false_id as usize, 1);
        }
        let mut common: usize = 0;
        let lim = self.pc.len().min(pc.len());
        while common < lim && self.pc[common] == pc[common] {
            common += 1;
        }
        if common == self.pc.len() && common == pc.len() {
            return;
        }
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.gen = 1;
        }
        if common < self.pc.len() {
            self.last_work = self.last_work.saturating_add((self.pc.len() - common) as u32);
            let m = self.marks[common];
            self.unwind(m);
            self.pc.truncate_copy(common);
            self.marks.truncate_copy(common);
        }
        for i in common..pc.len() {
            self.last_work = self.last_work.saturating_add(1);
            let f = pc[i];
            self.marks.push(self.make_mark());
            self.pc.push(f);
            if !self.unsat {
                self.assert_lit(tm, f, true, 0);
            }
        }
    }

    fn set_bval(self: &mut Self, t: u32, v: u8) {
        let r = self.find(t);
        if r as usize >= self.bval.len() {
            return;
        }
        let cur = self.bval[r as usize];
        if cur == v {
            return;
        }
        if cur != 0 {
            self.unsat = true;
            return;
        }
        self.bool_log_t.push(r);
        self.bool_log_v.push(cur);
        self.bval.set(r as usize, v);
    }

    fn set_lin_def(self: &mut Self, t: u32, rhs: u32) {
        if t as usize < self.lin_def.len() && self.lin_def[t as usize] == NONE {
            self.lin_log_t.push(t);
            self.lin_log_v.push(NONE);
            self.lin_def.set(t as usize, rhs);
        }
    }

    fn tighten_lo(self: &mut Self, t: u32, v: i64) {
        let r = self.find(t) as usize;
        if r >= self.has_lo.len() || self.has_lo[r] && self.lo[r] >= v {
            return;
        }
        self.bnd_log.push(
            PfBndUndo { t: r as u32, has_lo: self.has_lo[r], has_hi: self.has_hi[r], lo: self.lo[r], hi: self.hi[r] },
        );
        self.has_lo.set(r, true);
        self.lo.set(r, v);
        if self.has_hi[r] && self.lo[r] > self.hi[r] {
            self.unsat = true;
        }
    }

    fn tighten_hi(self: &mut Self, t: u32, v: i64) {
        let r = self.find(t) as usize;
        if r >= self.has_hi.len() || self.has_hi[r] && self.hi[r] <= v {
            return;
        }
        self.bnd_log.push(
            PfBndUndo { t: r as u32, has_lo: self.has_lo[r], has_hi: self.has_hi[r], lo: self.lo[r], hi: self.hi[r] },
        );
        self.has_hi.set(r, true);
        self.hi.set(r, v);
        if self.has_lo[r] && self.lo[r] > self.hi[r] {
            self.unsat = true;
        }
    }

    fn add_diff_edge(self: &mut Self, u: u32, v: u32, w: i64) {
        if u == v {
            if w < 0 {
                self.unsat = true;
            }
            return;
        }
        if u as usize >= self.diff_head.len() {
            return;
        }
        let idx = self.diff_to.len() as u32;
        self.diff_to.push(v);
        self.diff_w.push(w);
        self.diff_next.push(self.diff_head[u as usize]);
        self.diff_head.set(u as usize, idx);
        self.diff_log.push(u);
    }

    fn sig_hash(self: &Self, tm: &Terms, t: u32) u64 {
        let x = tm.ref_at(t);
        let mut h = mix_u64(0x517CC1B727220A95u64, x.op);
        if has_k(x.op) {
            let kn = tm.num_ref(x);
            h = mix_u64(h, kn.limb(0));
            h = mix_u64(h, kn.limb(1));
        }
        if !exact_op(x.op) && x.op != T_INT {
            h = mix_u64(h, x.w as u64 << 1 | x.sg as u64);
        }
        if pooled(x.op) {
            h = mix_u64(h, x.b);
            for j in x.a..x.a + x.b {
                h = mix_u64(h, self.find(tm.args[j as usize]));
            }
            return h;
        }
        if x.op == T_INT || x.op == T_BOOL || x.op == T_VAR || x.op == T_MREF || x.op == T_PREF {
            return h;
        }
        if unary_op(x.op) {
            return mix_u64(h, self.find(x.a));
        }
        let ra = self.find(x.a);
        let rb = self.find(x.b);
        if commutes(x.op) {
            let (lo_r, hi_r) = if ra <= rb {
                (ra, rb)
            } else {
                (rb, ra)
            };
            h = mix_u64(h, lo_r);
            return mix_u64(h, hi_r);
        }
        h = mix_u64(h, ra);
        return mix_u64(h, rb);
    }

    const fn congruent_terms(self: &Self, tm: &Terms, a: u32, b: u32) bool {
        let x = tm.ref_at(a);
        let y = tm.ref_at(b);
        if !same_op(tm, x, y) {
            return false;
        }
        if pooled(x.op) {
            if x.b != y.b {
                return false;
            }
            for j in 0..x.b {
                if self.find(tm.args[(x.a + j) as usize]) != self.find(tm.args[(y.a + j) as usize]) {
                    return false;
                }
            }
            return true;
        }
        if x.op == T_INT || x.op == T_BOOL || x.op == T_VAR || x.op == T_MREF || x.op == T_PREF {
            return false;
        }
        if unary_op(x.op) {
            return self.find(x.a) == self.find(y.a);
        }
        let ra1 = self.find(x.a);
        let rb1 = self.find(x.b);
        let ra2 = self.find(y.a);
        let rb2 = self.find(y.b);
        return ra1 == ra2 && rb1 == rb2 || commutes(x.op) && ra1 == rb2 && rb1 == ra2;
    }

    fn insert_sig(self: &mut Self, tm: &Terms, t: u32) {
        let h = self.sig_hash(tm, t);
        let prev = switch self.sig_tbl.get(&h) {
            Some(v) => *v,
            None => NONE,
        };
        if prev != NONE && prev != t && self.congruent_terms(tm, prev, t) {
            if self.find(prev) != self.find(t) {
                self.pending_a.push(prev);
                self.pending_b.push(t);
            }
            return;
        }
        if prev == t {
            return;
        }
        self.sig_log_k.push(h);
        self.sig_log_v.push(prev);
        self.sig_tbl.insert(h, t);
    }

    fn register_term(self: &mut Self, tm: &Terms, root: u32) {
        if self.reg_log.len() >= PF_TERMS_MAX {
            return;
        }
        self.ops_a.clear_copy();
        self.ops_a.push(root);
        let mut steps: usize = 0;
        while self.ops_a.len() != 0 && steps < 64 && self.reg_log.len() < PF_TERMS_MAX {
            steps += 1;
            let t = self.ops_a.pop().unwrap();
            if t == NONE || t as usize >= self.reg_flag.len() || self.reg_flag[t as usize] {
                continue;
            }
            let x = tm.ref_at(t);
            if !is_cc_op(x.op) {
                continue;
            }
            self.reg_flag.set(t as usize, true);
            self.reg_log.push(t);
            if pooled(x.op) {
                for j in x.a..x.a + x.b {
                    self.push_use(t, tm.args[j as usize]);
                }
            } else if unary_op(x.op) {
                self.push_use(t, x.a);
            } else {
                self.push_use(t, x.a);
                self.push_use(t, x.b);
            }
            self.insert_sig(tm, t);
        }
    }

    @inline
    fn push_use(self: &mut Self, t: u32, c: u32) {
        if c != NONE && c as usize < self.use_head.len() {
            let idx = self.use_term.len() as u32;
            self.use_term.push(t);
            self.use_next.push(self.use_head[c as usize]);
            self.use_head.set(c as usize, idx);
            self.use_log.push(c);
            self.ops_a.push(c);
        }
    }

    fn drain_pending(self: &mut Self, tm: &Terms) {
        let mut merges: usize = 0;
        while self.pending_a.len() != 0 && !self.unsat && merges < 256 {
            merges += 1;
            let a = self.pending_a.pop().unwrap();
            let b = self.pending_b.pop().unwrap();
            let mut ra = self.find(a);
            let mut rb = self.find(b);
            if ra == rb || ra as usize >= self.uf_sz.len() || rb as usize >= self.uf_sz.len() {
                continue;
            }
            if self.uf_sz[ra as usize] < self.uf_sz[rb as usize] {
                let tmp = ra;
                ra = rb;
                rb = tmp;
            }
            self.uf_par.set(rb as usize, ra);
            self.uf_sz.set(ra as usize, self.uf_sz[ra as usize] + self.uf_sz[rb as usize]);
            let na = self.c_next[ra as usize];
            let nb = self.c_next[rb as usize];
            self.c_next.set(ra as usize, nb);
            self.c_next.set(rb as usize, na);
            self.uf_log.push(rb);
            let bv = self.bval[rb as usize];
            if bv != 0 {
                self.set_bval(ra, bv);
            }
            if self.has_lo[rb as usize] {
                self.tighten_lo(ra, self.lo[rb as usize]);
            }
            if self.has_hi[rb as usize] {
                self.tighten_hi(ra, self.hi[rb as usize]);
            }
            if self.lin_def[ra as usize] == NONE && self.lin_def[rb as usize] != NONE {
                self.set_lin_def(ra, self.lin_def[rb as usize]);
            }
            let mut cur = rb;
            let mut visited: usize = 0;
            while visited < 64 {
                visited += 1;
                let mut u = self.use_head[cur as usize];
                let mut ulim: usize = 0;
                while u != NONE && ulim < 64 {
                    ulim += 1;
                    let p = self.use_term[u as usize];
                    self.insert_sig(tm, p);
                    u = self.use_next[u as usize];
                }
                cur = self.c_next[cur as usize];
                if cur == rb {
                    break;
                }
            }
        }
        self.pending_a.clear_copy();
        self.pending_b.clear_copy();
    }

    fn merge(self: &mut Self, tm: &Terms, a0: u32, b0: u32) {
        self.pending_a.push(a0);
        self.pending_b.push(b0);
        self.drain_pending(tm);
    }

    fn add_le_lin(self: &mut Self, tm: &Terms, a: u32, b: u32, off: i64) {
        self.lin_buf.clear_copy();
        let mut k = Num::from_i64(off);
        if !lin_form(tm, a, Num::one(), &mut k, &mut self.lin_buf, &mut self.lin_st) {
            return;
        }
        if !lin_form(tm, b, Num::from_i64(-1), &mut k, &mut self.lin_buf, &mut self.lin_st) {
            return;
        }
        let n = self.lin_buf.len();
        let e = switch merge_terms(&mut self.lin_buf, 0, n) {
            Some(v) => v,
            None => {
                return;
            },
        };
        if !fits_i64(&k) {
            return;
        }
        let ki = k.limb(0) as i64;
        if e == 0 {
            if ki > 0 {
                self.unsat = true;
            }
            return;
        }
        if e == 1 {
            let c0 = self.lin_buf[0].c;
            if !fits_i64(&c0) {
                return;
            }
            let c0i = c0.limb(0) as i64;
            let u = self.lin_buf[0].atom;
            if c0i == 1 {
                let hi_v = 0i128 - ki;
                if fits_i64_i128(hi_v) {
                    self.tighten_hi(u, hi_v as i64);
                }
            } else if c0i == -1 {
                self.tighten_lo(u, ki);
            }
            return;
        }
        if e == 2 {
            let c0 = self.lin_buf[0].c;
            let c1 = self.lin_buf[1].c;
            if !fits_i64(&c0) || !fits_i64(&c1) {
                return;
            }
            let c0i = c0.limb(0) as i64;
            let c1i = c1.limb(0) as i64;
            let u = self.lin_buf[0].atom;
            let v = self.lin_buf[1].atom;
            let w128 = 0i128 - ki;
            if !fits_i64_i128(w128) {
                return;
            }
            if c0i == 1 && c1i == -1 {
                self.add_diff_edge(u, v, w128 as i64);
            } else if c0i == -1 && c1i == 1 {
                self.add_diff_edge(v, u, w128 as i64);
            }
        }
    }

    fn assert_lit(self: &mut Self, tm: &Terms, t: u32, pos: bool, depth: u32) {
        if self.unsat || depth >= 16 || t == NONE {
            return;
        }
        let x = tm.ref_at(t);
        let op = x.op;
        if float_op(op) {
            return;
        }
        if op == T_BOOL {
            if tm.is_true(t) != pos {
                self.unsat = true;
            }
            return;
        }
        if op == T_NOT {
            self.assert_lit(tm, x.a, !pos, depth + 1);
            return;
        }
        if op == T_AND && pos || op == T_OR && !pos {
            self.assert_lit(tm, x.a, pos, depth + 1);
            self.assert_lit(tm, x.b, pos, depth + 1);
            return;
        }
        if op == T_AND || op == T_OR {
            return;
        }
        if op == T_EQ || op == T_NE {
            let is_eq = op == T_EQ == pos;
            let xa = x.a;
            let xb = x.b;
            let ints = tm.is_int(xa) && tm.is_int(xb);
            if is_eq {
                self.register_term(tm, xa);
                self.register_term(tm, xb);
                self.merge(tm, xa, xb);
                if ints {
                    self.add_le_lin(tm, xa, xb, 0);
                    self.add_le_lin(tm, xb, xa, 0);
                    let oa = tm.ref_at(xa).op;
                    let ob = tm.ref_at(xb).op;
                    if is_atomic_lin(oa) && !is_atomic_lin(ob) {
                        self.set_lin_def(xa, xb);
                        self.set_lin_def(self.find(xa), xb);
                    } else if is_atomic_lin(ob) && !is_atomic_lin(oa) {
                        self.set_lin_def(xb, xa);
                        self.set_lin_def(self.find(xb), xa);
                    }
                }
            } else {
                if self.same(xa, xb) || ints && self.entails_lin_eq(tm, xa, xb) {
                    self.unsat = true;
                    return;
                }
                self.neq_a.push(xa);
                self.neq_b.push(xb);
                if ints {
                    let ta = tm.ref_at(xa);
                    let tb = tm.ref_at(xb);
                    let (v, k_t) = if tb.op == T_INT && ta.op != T_INT {
                        (xa, xb)
                    } else if ta.op == T_INT && tb.op != T_INT {
                        (xb, xa)
                    } else {
                        (NONE, NONE)
                    };
                    if v != NONE {
                        let kn = tm.num_ref(tm.ref_at(k_t));
                        if fits_i64(kn) {
                            let kv = kn.limb(0) as i64;
                            let rv = self.find(v) as usize;
                            if self.has_lo[rv] && self.lo[rv] == kv && kv < i64::MAX {
                                self.tighten_lo(v, kv + 1);
                            }
                            if self.has_hi[rv] && self.hi[rv] == kv && kv > i64::MIN {
                                self.tighten_hi(v, kv - 1);
                            }
                        }
                    }
                }
            }
            return;
        }
        if (op == T_LT || op == T_LE) && tm.is_int(x.a) && tm.is_int(x.b) {
            if pos {
                self.add_le_lin(
                    tm,
                    x.a,
                    x.b,
                    if op == T_LT {
                        1i64
                    } else {
                        0i64
                    },
                );
            } else {
                self.add_le_lin(
                    tm,
                    x.b,
                    x.a,
                    if op == T_LT {
                        0i64
                    } else {
                        1i64
                    },
                );
            }
            return;
        }
        self.register_term(tm, t);
        if self.pending_a.len() != 0 {
            self.drain_pending(tm);
        }
        self.set_bval(
            t,
            if pos {
                2u8
            } else {
                1u8
            },
        );
    }

    /// Expands `c * t` into linear terms `out` and constant `k` modulo class representatives and
    /// path `lin_def` equalities, using `vis_atoms` to break cyclic definitions.
    pub(package) fn expand_lin_into(
        self: &mut Self,
        tm: &Terms,
        t: u32,
        c: Num,
        k: &mut Num,
        out: &mut Vector<LinTerm>,
        depth: u32,
    ) bool {
        let x = tm.ref_at(t);
        if x.op == T_INT {
            return add_product(k, c, tm.num(x));
        }
        if depth < PF_EXP_DEPTH {
            if x.op == T_ADD {
                return self.expand_lin_into(tm, x.a, c, k, out, depth + 1) && self.expand_lin_into(
                    tm,
                    x.b,
                    c,
                    k,
                    out,
                    depth + 1,
                );
            }
            if x.op == T_SUB {
                let nb = switch ck(Num::zero().checked_sub(&c)) {
                    Some(v) => v,
                    None => {
                        return false;
                    },
                };
                return self.expand_lin_into(tm, x.a, c, k, out, depth + 1) && self.expand_lin_into(
                    tm,
                    x.b,
                    nb,
                    k,
                    out,
                    depth + 1,
                );
            }
            if x.op == T_NEG {
                let nb = switch ck(Num::zero().checked_sub(&c)) {
                    Some(v) => v,
                    None => {
                        return false;
                    },
                };
                return self.expand_lin_into(tm, x.a, nb, k, out, depth + 1);
            }
            if x.op == T_MUL {
                let xa = tm.ref_at(x.a);
                let xb = tm.ref_at(x.b);
                if xa.op == T_INT {
                    let sc = switch ck(c.checked_mul(tm.num_ref(xa))) {
                        Some(v) => v,
                        None => {
                            return false;
                        },
                    };
                    return self.expand_lin_into(tm, x.b, sc, k, out, depth + 1);
                }
                if xb.op == T_INT {
                    let sc = switch ck(c.checked_mul(tm.num_ref(xb))) {
                        Some(v) => v,
                        None => {
                            return false;
                        },
                    };
                    return self.expand_lin_into(tm, x.a, sc, k, out, depth + 1);
                }
            }
            let r = self.find(t);
            let mut def = if t as usize < self.lin_def.len() {
                self.lin_def[t as usize]
            } else {
                NONE
            };
            if def == NONE && r as usize < self.lin_def.len() {
                def = self.lin_def[r as usize];
            }
            if def != NONE && !self.vis_atoms.contains(&r) {
                self.vis_atoms.push(r);
                let ok = self.expand_lin_into(tm, def, c, k, out, depth + 1);
                self.vis_atoms.pop();
                return ok;
            }
            if r as usize < self.has_lo.len() && self.has_lo[r as usize] && self.has_hi[r as usize] && self.lo[r as usize] == self.hi[r as usize] {
                return add_product(k, c, Num::from_i64(self.lo[r as usize]));
            }
            out.push(LinTerm { c: c, atom: r });
            return true;
        }
        out.push(LinTerm { c: c, atom: self.find(t) });
        return true;
    }

    /// Reports whether path equalities and `lin_def` rewrites entail `a == b`.
    pub(package) fn entails_lin_eq(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        if !tm.is_int(a) || !tm.is_int(b) {
            return false;
        }
        let mut out = replace(&mut self.lin_buf, Vector::<LinTerm>::new());
        out.clear_copy();
        let mut k = Num::zero();
        self.vis_atoms.clear_copy();
        let ok = self.expand_lin_into(tm, a, Num::one(), &mut k, &mut out, 0) && {
            self.vis_atoms.clear_copy();
            self.expand_lin_into(tm, b, Num::from_i64(-1), &mut k, &mut out, 0)
        };
        let mut res = false;
        if ok {
            let n = out.len();
            if let Some(e) = merge_terms(&mut out, 0, n) {
                res = e == 0 && k.is_zero();
            }
        }
        self.lin_buf = out;
        return res;
    }

    fn diff_reaches(self: &mut Self, src_rep: u32, dst_rep: u32, bound: i128) bool {
        if src_rep == dst_rep {
            return 0i128 <= bound;
        }
        self.bfs_node.clear_copy();
        self.bfs_dist.clear_copy();
        self.bfs_depth.clear_copy();
        self.bfs_vis.clear_copy();
        self.bfs_node.push(src_rep);
        self.bfs_dist.push(0);
        self.bfs_depth.push(0);
        self.bfs_vis.push(src_rep);
        let mut head: usize = 0;
        while head < self.bfs_node.len() {
            let cur_rep = self.bfs_node[head];
            let dist = self.bfs_dist[head];
            let dep = self.bfs_depth[head];
            head += 1;
            if dep >= PF_BFS_DEPTH {
                continue;
            }
            let mut m = cur_rep;
            let mut mlim: usize = 0;
            while mlim < 16 {
                mlim += 1;
                if m as usize < self.diff_head.len() {
                    let mut e = self.diff_head[m as usize];
                    let mut elim: usize = 0;
                    while e != NONE && elim < 32 {
                        elim += 1;
                        let nxt = self.find(self.diff_to[e as usize]);
                        let nd = dist + self.diff_w[e as usize];
                        if nxt == dst_rep && nd <= bound {
                            return true;
                        }
                        if self.bfs_vis.len() < PF_BFS_VIS && !self.bfs_vis.contains(&nxt) {
                            self.bfs_vis.push(nxt);
                            self.bfs_node.push(nxt);
                            self.bfs_dist.push(nd);
                            self.bfs_depth.push(dep + 1);
                        }
                        e = self.diff_next[e as usize];
                    }
                }
                if m as usize >= self.c_next.len() {
                    break;
                }
                m = self.c_next[m as usize];
                if m == cur_rep {
                    break;
                }
            }
        }
        return false;
    }

    fn entails_lin_le(self: &mut Self, tm: &Terms, out: &mut Vector<LinTerm>, k: &Num) bool {
        let n = out.len();
        let e = switch merge_terms(out, 0, n) {
            Some(v) => v,
            None => {
                return false;
            },
        };
        if !fits_i64(k) {
            return false;
        }
        let ki = (k.limb(0) as i64) as i128;
        if e == 0 {
            return ki <= 0;
        }
        if e == 1 {
            let c0 = out[0].c;
            if !fits_i64(&c0) {
                return false;
            }
            let c0i = (c0.limb(0) as i64) as i128;
            let r = self.find(out[0].atom);
            let ri = r as usize;
            if c0i > 0 {
                if ri < self.has_hi.len() && self.has_hi[ri] {
                    let bv = self.hi[ri] as i128;
                    if let Some(p) = c0i.checked_mul(&bv) {
                        if let Some(s) = p.checked_add(&ki) {
                            return s <= 0;
                        }
                    }
                }
            } else if c0i < 0 {
                let (hl, lv) = self.lo_bound(tm, r);
                if hl {
                    let bv = lv as i128;
                    if let Some(p) = c0i.checked_mul(&bv) {
                        if let Some(s) = p.checked_add(&ki) {
                            return s <= 0;
                        }
                    }
                }
            }
            return false;
        }
        if e == 2 {
            let c0 = out[0].c;
            let c1 = out[1].c;
            if fits_i64(&c0) && fits_i64(&c1) {
                let c0i = c0.limb(0) as i64;
                let c1i = c1.limb(0) as i64;
                let ru = self.find(out[0].atom);
                let rv = self.find(out[1].atom);
                if c0i == 1 && c1i == -1 {
                    let (hl, lv) = self.lo_bound(tm, rv);
                    if ru as usize < self.has_hi.len() && self.has_hi[ru as usize] && hl && self.hi[ru as usize] as i128 - lv + ki <= 0 {
                        return true;
                    }
                    if self.diff_reaches(ru, rv, 0i128 - ki) {
                        return true;
                    }
                } else if c0i == -1 && c1i == 1 {
                    let (hl, lv) = self.lo_bound(tm, ru);
                    if rv as usize < self.has_hi.len() && self.has_hi[rv as usize] && hl && self.hi[rv as usize] as i128 - lv + ki <= 0 {
                        return true;
                    }
                    if self.diff_reaches(rv, ru, 0i128 - ki) {
                        return true;
                    }
                }
            }
        }
        if e <= 8 {
            let mut sum = ki;
            for j in 0..e {
                let cj_num = out[j].c;
                if !fits_i64(&cj_num) {
                    return false;
                }
                let cj = (cj_num.limb(0) as i64) as i128;
                let rj = self.find(out[j].atom);
                let bnd = if cj > 0 {
                    if rj as usize < self.has_hi.len() && self.has_hi[rj as usize] {
                        self.hi[rj as usize] as i128
                    } else {
                        return false;
                    }
                } else if cj < 0 {
                    let (hl, lv) = self.lo_bound(tm, rj);
                    if hl {
                        lv as i128
                    } else {
                        return false;
                    }
                } else {
                    0i128
                };
                if let Some(p) = cj.checked_mul(&bnd) {
                    if let Some(s) = sum.checked_add(&p) {
                        sum = s;
                    } else {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            return sum <= 0;
        }
        return false;
    }

    /// Reports whether path interval/difference bounds and equalities entail `a - b + off <= 0`.
    pub(package) fn entails_le(self: &mut Self, tm: &Terms, a: u32, b: u32, off: i64) bool {
        if self.unsat {
            return true;
        }
        if !tm.is_int(a) || !tm.is_int(b) {
            return false;
        }
        let mut out = replace(&mut self.lin_buf, Vector::<LinTerm>::new());
        out.clear_copy();
        let mut k = Num::from_i64(off);
        self.vis_atoms.clear_copy();
        let ok = self.expand_lin_into(tm, a, Num::one(), &mut k, &mut out, 0) && {
            self.vis_atoms.clear_copy();
            self.expand_lin_into(tm, b, Num::from_i64(-1), &mut k, &mut out, 0)
        };
        let res = if ok {
            self.entails_lin_le(tm, &mut out, &k)
        } else {
            false
        };
        self.lin_buf = out;
        return res;
    }

    /// Reports whether path bounds entail `x >= c` without allocating terms.
    pub(package) fn entails_ge_const(self: &mut Self, tm: &Terms, x: u32, c: i64) bool {
        if self.unsat {
            return true;
        }
        if !tm.is_int(x) {
            return false;
        }
        let tx = tm.ref_at(x);
        if tx.op == T_INT {
            let n = tm.num(tx);
            return fits_i64(&n) && n.limb(0) as i64 >= c;
        }
        let r = self.find(x);
        let (hl, lv) = self.lo_bound(tm, r);
        if hl && lv >= c {
            return true;
        }
        let mut out = replace(&mut self.lin_buf, Vector::<LinTerm>::new());
        out.clear_copy();
        let mut k = Num::from_i64(c);
        self.vis_atoms.clear_copy();
        let ok = self.expand_lin_into(tm, x, Num::from_i64(-1), &mut k, &mut out, 0);
        let res = if ok {
            self.entails_lin_le(tm, &mut out, &k)
        } else {
            false
        };
        self.lin_buf = out;
        return res;
    }

    const fn has_neq(self: &Self, a: u32, b: u32) bool {
        let ra = self.find(a);
        let rb = self.find(b);
        for i in 0..self.neq_a.len() {
            let u = self.find(self.neq_a[i]);
            let v = self.find(self.neq_b[i]);
            if u == ra && v == rb || u == rb && v == ra {
                return true;
            }
        }
        return false;
    }

    pub(package) fn entails_eq(self: &mut Self, tm: &Terms, a: u32, b: u32, depth: u32) bool {
        if self.unsat {
            return true;
        }
        if a == b || self.same(a, b) {
            return true;
        }
        if depth >= PF_ENT_DEPTH {
            return false;
        }
        let x = tm.ref_at(a);
        let y = tm.ref_at(b);
        if float_op(x.op) || float_op(y.op) {
            return false;
        }
        if tm.is_bool(a) && tm.is_bool(b) {
            let ra = self.find(a) as usize;
            let rb = self.find(b) as usize;
            if ra < self.bval.len() && rb < self.bval.len() && self.bval[ra] != 0 && self.bval[ra] == self.bval[rb] {
                return true;
            }
        }
        if tm.is_int(a) && tm.is_int(b) && self.entails_lin_eq(tm, a, b) {
            return true;
        }
        if !same_op(tm, x, y) || !is_cc_op(x.op) {
            return false;
        }
        if pooled(x.op) {
            if x.b != y.b {
                return false;
            }
            for j in 0..x.b {
                if !self.entails_eq(tm, tm.args[(x.a + j) as usize], tm.args[(y.a + j) as usize], depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if unary_op(x.op) {
            return self.entails_eq(tm, x.a, y.a, depth + 1);
        }
        if self.entails_eq(tm, x.a, y.a, depth + 1) && self.entails_eq(tm, x.b, y.b, depth + 1) {
            return true;
        }
        return commutes(x.op) && self.entails_eq(tm, x.a, y.b, depth + 1) && self.entails_eq(tm, x.b, y.a, depth + 1);
    }

    pub(package) fn entails(self: &mut Self, tm: &Terms, g: u32) bool {
        return self.entails_rec(tm, g, 0);
    }

    pub(package) fn refutes(self: &mut Self, tm: &Terms, g: u32) bool {
        return self.refutes_rec(tm, g, 0);
    }

    fn entails_rec(self: &mut Self, tm: &Terms, g: u32, depth: u32) bool {
        if self.unsat {
            return true;
        }
        if depth >= PF_ENT_DEPTH || g == NONE {
            return false;
        }
        let x = tm.ref_at(g);
        let op = x.op;
        if float_op(op) {
            return false;
        }
        if op == T_BOOL {
            return tm.is_true(g);
        }
        let rg = self.find(g) as usize;
        if rg < self.bval.len() && self.bval[rg] == 2 {
            return true;
        }
        if op == T_NOT {
            return self.refutes_rec(tm, x.a, depth + 1);
        }
        if op == T_AND {
            return self.entails_rec(tm, x.a, depth + 1) && self.entails_rec(tm, x.b, depth + 1);
        }
        if op == T_OR {
            return self.entails_rec(tm, x.a, depth + 1) || self.entails_rec(tm, x.b, depth + 1);
        }
        if op == T_EQ {
            return self.entails_eq(tm, x.a, x.b, depth + 1);
        }
        if op == T_NE {
            if tm.is_int(x.a) && tm.is_int(x.b) {
                if self.entails_le(tm, x.a, x.b, 1) || self.entails_le(tm, x.b, x.a, 1) {
                    return true;
                }
            }
            return self.has_neq(x.a, x.b);
        }
        if op == T_LT && tm.is_int(x.a) && tm.is_int(x.b) {
            return self.entails_le(tm, x.a, x.b, 1);
        }
        if op == T_LE && tm.is_int(x.a) && tm.is_int(x.b) {
            return self.entails_le(tm, x.a, x.b, 0);
        }
        return false;
    }

    fn refutes_rec(self: &mut Self, tm: &Terms, g: u32, depth: u32) bool {
        if self.unsat {
            return true;
        }
        if depth >= PF_ENT_DEPTH || g == NONE {
            return false;
        }
        let x = tm.ref_at(g);
        let op = x.op;
        if float_op(op) {
            return false;
        }
        if op == T_BOOL {
            return tm.is_false(g);
        }
        let rg = self.find(g) as usize;
        if rg < self.bval.len() && self.bval[rg] == 1 {
            return true;
        }
        if op == T_NOT {
            return self.entails_rec(tm, x.a, depth + 1);
        }
        if op == T_AND {
            return self.refutes_rec(tm, x.a, depth + 1) || self.refutes_rec(tm, x.b, depth + 1);
        }
        if op == T_OR {
            return self.refutes_rec(tm, x.a, depth + 1) && self.refutes_rec(tm, x.b, depth + 1);
        }
        if op == T_EQ {
            if tm.is_int(x.a) && tm.is_int(x.b) {
                if self.entails_le(tm, x.a, x.b, 1) || self.entails_le(tm, x.b, x.a, 1) {
                    return true;
                }
            }
            return self.has_neq(x.a, x.b);
        }
        if op == T_NE {
            return self.entails_eq(tm, x.a, x.b, depth + 1);
        }
        if op == T_LT && tm.is_int(x.a) && tm.is_int(x.b) {
            return self.entails_le(tm, x.b, x.a, 0);
        }
        if op == T_LE && tm.is_int(x.a) && tm.is_int(x.b) {
            return self.entails_le(tm, x.b, x.a, 1);
        }
        return false;
    }
}
