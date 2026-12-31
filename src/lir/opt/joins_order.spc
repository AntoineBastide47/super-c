// LIR loop param/edge bounds, join-fact merging, float classes, and relational order checks.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::ranges as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import ast::ast as ast;

extend Opt {
    pub(module) fn param_bounds(self: &mut Self, pk: &Package, b: &Body, h: u32) {
        let hb = b.blocks[h as usize];
        let th = term(b, h);
        if hb.param_len == 0 {
            return;
        }
        let is_br = th.op == O_BR && b.edge_target(th.b) != b.edge_target(th.c);
        let tin = is_br && self.in_loop(h, b.edge_target(th.b));
        let one_in = is_br && tin != self.in_loop(h, b.edge_target(th.c));
        let (x, y, neg) = if is_br {
            Opt::as_ult(b, th.a)
        } else {
            (VNONE, VNONE, false)
        };
        let lt = x != VNONE && one_in && tin != neg;
        let (sx, _, sneg) = if is_br {
            Opt::as_slt(b, th.a)
        } else {
            (VNONE, VNONE, false)
        };
        let slt = sx != VNONE && one_in && tin != sneg;
        let mut ne_a = VNONE;
        let mut ne_b = VNONE;
        if one_in && th.a != VNONE && (th.a & (VPARAM | VFLAG)) == 0 && b.insts[th.a as usize].op == O_ICMP && !is_vec(
            b.insts[th.a as usize].ty,
        ) {
            let ci = b.insts[th.a as usize];
            if tin && ci.aux == C_NE || !tin && ci.aux == C_EQ {
                ne_a = ci.a;
                ne_b = ci.b;
            }
        }
        for q in 0..hb.param_len as u32 {
            let p = VPARAM | hb.param_start + q;
            let mut e = VNONE;
            let mut ok = true;
            let mut halves = false;
            let mut nz = true;
            let hz = one_in && self.nonzero_on(pk, b, th, tin, p, false);
            let mut up = slt && sx == p;
            let ne_lim = if ne_a == p && self.outside(ne_b, h) {
                ne_b
            } else if ne_b == p && self.outside(ne_a, h) {
                ne_a
            } else {
                VNONE
            };
            let mut ne_up = ne_lim != VNONE;
            let mut rise = true;
            let hroom = if one_in {
                self.step_room(pk, b, th.a, tin, p)
            } else {
                0u64
            };
            // The least value each edge in passes (`edge_floor`): a step down by at most it wraps nowhere.
            let (lbp, lbf) = self.edge_floor(pk, b, h, q, p);
            let mut eo = true;
            let mut pe = PredEdges::new(self, h);
            while pe.next(self, b, h) {
                let pb = pe.pb;
                let ed = pe.ed;
                let a = b.edge_arg(ed, q);
                let tp = term(b, pb);
                nz = nz && (a == p || self.add_nonzero_at(pk, b, pb, ed, a) || tp.op == O_BR && b.edge_target(tp.b) != b.edge_target(
                    tp.c,
                ) && self.nonzero_on(pk, b, tp, ed == tp.b, a, !self.in_loop(h, pb)) || tp.op != O_BR && !self.in_loop(
                    h,
                    pb,
                ) && self.nonzero_on(pk, b, tp, true, a, true));
                if !self.in_loop(h, pb) {
                    eo = eo && (e == VNONE || e == a) && self.outside(a, h);
                    ok = ok && (e == VNONE || e == a) && self.outside(a, h);
                    up = up && (e == VNONE || e == a) && int_bits(b, a).is_some() && self.nonneg(pk, b, a);
                    ne_up = ne_up && int_bits(b, a) == Some(0u64);
                    e = a;
                } else {
                    let lo = ast::pick(lt && y == p, x, VNONE);
                    let (h0, h1) = half_sum(b, a);
                    let half = lo != VNONE && (h0 == lo && h1 == p || h0 == p && h1 == lo);
                    halves = halves || half;
                    ok = ok && (self.below_param(b, a, p, lo, MIN_DEPTH) || minus_one(b, a, p) || half || lbp != 0 && step_of(
                        b,
                        a,
                        p,
                    ) < 0 && (-step_of(b, a, p)) as u64 <= lbp);
                    let k = step_of(b, a, p);
                    up = up && k == 1;
                    ne_up = ne_up && k == 1;
                    let (c, holds) = self.edge_cond(b, pb, ed);
                    let eroom = if c != VNONE {
                        self.step_room(pk, b, c, holds, p)
                    } else {
                        0u64
                    };
                    rise = rise && k > 0 && hroom.max(eroom) >= k as u64;
                }
            }
            let down = !(hz || nz || lbp != 0) && self.steps_down_from(b, h, q, p);
            let eu = self.ubound(pk, b, e, UB_DEPTH);
            let wraps = halves && (eu.is_none() || eu.unwrap() > width_mask(b.type_of(p), pk.ptr_bytes) >> 1);
            if ok && !down && !wraps && e != VNONE && int_bits(b, e).is_none() {
                self.note_le(p, e);
            }
            if ok && !down && !wraps && e != VNONE && (e & VFLAG) == 0 && int_bits(b, e).is_some() && self.ub.get(
                &(p as u64),
            ).is_none() {
                self.enter(LOG_UB, p, e << 1);
            }
            if nz && e != VNONE {
                self.enter(LOG_UB, NZ_KEY | p as u64, 1);
            }
            if lbp != 0 && self.lbound(pk, b, p, 0).unwrap_or(0) < lbp {
                self.enter(LOG_UB, LB_KEY | p as u64, lbf);
            }

            if up && e != VNONE {
                self.enter(LOG_UB, NN_KEY | p as u64, 1);
            }
            if ne_up && e != VNONE {
                self.enter(LOG_REL, rel_key(ne_lim, p), 0);
                self.note_le(p, ne_lim);
            }
            if rise && eo && e != VNONE && (e & VFLAG) == 0 {
                if int_bits(b, e).is_some() {
                    self.enter(LOG_UB, LB_KEY | p as u64, e << 1);
                } else {
                    self.enter(LOG_REL, rel_key(p, e), 0);
                }
            }
        }
        let mut done = 0u64;
        for _ in 0..2u32 {
            for q in 0..(hb.param_len as u32).min(64) {
                let p = VPARAM | hb.param_start + q;
                if (done >> q & 1) != 0 {
                    continue;
                }
                let yb = self.edge_bound(pk, b, h, q, p, ast::pick(one_in, th.a, VNONE), tin);
                if yb == VNONE {
                    continue;
                }
                done |= 1u64 << q;
                self.enter(LOG_REL, rel_key(p, yb), 1);
                if int_bits(b, yb).is_some() {
                    self.enter(LOG_UB, p, yb << 1 | 1);
                } else {
                    self.note_le(p, yb);
                }
            }
        }
        for q in 0..(hb.param_len as u32).min(64) {
            let p = VPARAM | hb.param_start + q;
            if (done >> q & 1) != 0 {
                continue;
            }
            let w = self.edge_le(pk, b, h, q, p);
            if w == VNONE {
                continue;
            }
            if int_bits(b, w).is_none() {
                self.note_le(p, w);
            } else if self.ub.get(&(p as u64)).is_none() {
                self.enter(LOG_UB, p, w << 1);
            }
        }
        for q in 0..(hb.param_len as u32).min(64) {
            let p = VPARAM | hb.param_start + q;
            if self.ub.get(&(p as u64)).is_some() || !is_int(b.type_of(p)) || b.type_of(p) == T_I128 || is_vec(
                b.type_of(p),
            ) {
                continue;
            }
            let u = self.edge_ub(pk, b, h, q, p, ast::pick(one_in, th.a, VNONE), tin);
            if u.is_some() && u.unwrap() < width_mask(b.type_of(p), pk.ptr_bytes) {
                let c = self.known_const(b, b.type_of(p), u.unwrap());
                if c != NONE {
                    self.enter(LOG_UB, p, c << 1);
                } else {
                    let c1 = self.known_const(b, b.type_of(p), u.unwrap() + 1);
                    if c1 != NONE {
                        self.enter(LOG_UB, p, c1 << 1 | 1);
                    }
                }
            }
        }
        for q in 0..hb.param_len as u32 {
            self.signed_counter(pk, b, h, q, VPARAM | hb.param_start + q, ast::pick(one_in, th.a, VNONE), tin);
        }
    }

    fn edge_ub(self: &mut Self, pk: &Package, b: &Body, h: u32, q: u32, p: Value, hc: Value, tin: bool) Option<u64> {
        let m = width_mask(b.type_of(p), pk.ptr_bytes);
        let mut best: u64 = 0;
        let mut pe = PredEdges::new(self, h);
        while pe.next(self, b, h) {
            let (pb, ed) = (pe.pb, pe.ed);
            let inl = self.in_loop(h, pb);
            let a0 = self.val(b.edge_arg(ed, q));
            let a = self.edge_value(b, a0);
            if a == p {
                continue;
            }
            let k = ast::pick(step_of(b, a, p) != 0, step_of(b, a, p), step_of(b, a0, p));
            let mut u = Option::<u64>::None;
            if inl && k > 0 {
                let (c, holds) = self.edge_cond(b, pb, ed);
                for side in 0..2u32 {
                    let (cc, hh) = ast::pick(side == 0, (c, holds), (hc, tin));
                    let (x, y, neg) = Opt::as_ult(b, cc);
                    let lt = x != VNONE && hh != neg;
                    let lim = if lt && x == p && int_bits(b, y).is_some() && (int_bits(b, y).unwrap() & m) != 0 {
                        Some((int_bits(b, y).unwrap() & m) - 1)
                    } else if x != VNONE && !lt && y == p && int_bits(b, x).is_some() {
                        Some(int_bits(b, x).unwrap() & m)
                    } else {
                        Option::<u64>::None
                    };
                    if lim.is_some() && lim.unwrap() <= m - k as u64 && (u.is_none() || lim.unwrap() + k as u64 < u.unwrap()) {
                        u = Some(lim.unwrap() + k as u64);
                    }
                }
            }
            if u.is_none() {
                u = self.ubound(pk, b, a, UB_DEPTH);
            }
            if u.is_none() {
                return None;
            }
            best = best.max(u.unwrap());
        }
        return Some(best);
    }

    fn signed_counter(self: &mut Self, pk: &Package, b: &Body, h: u32, q: u32, p: Value, hc: Value, tin: bool) {
        if is_vec(b.type_of(p)) || type_bits(b.type_of(p), pk.ptr_bytes) > 64 {
            return;
        }
        let mut e = VNONE;
        let mut k: i64 = 0;
        let mut ek = VNONE;
        let mut ea: i32 = 0;
        let mut edges_ok = true;
        let mut pe = PredEdges::new(self, h);
        while pe.next(self, b, h) {
            let (pb, ed) = (pe.pb, pe.ed);
            let a = b.edge_arg(ed, q);
            if !self.in_loop(h, pb) {
                if (a & VFLAG) != 0 || !self.outside(a, h) || e != VNONE && e != a {
                    return;
                }
                e = a;
                continue;
            }
            let st = step_of(b, a, p);
            if st == 0 || k != 0 && k != st {
                return;
            }
            k = st;
            let (ec, eh) = self.edge_cond(b, pb, ed);
            let (bk, adj) = if ec != VNONE {
                Opt::limit_of(b, ec, eh, a, st > 0)
            } else {
                (VNONE, 0)
            };
            if bk == VNONE || ek != VNONE && (ek != bk || ea != adj) || int_bits(b, bk).is_none() && !self.outside(
                bk,
                h,
            ) {
                edges_ok = false;
            } else {
                ek = bk;
                ea = adj;
            }
        }
        if e == VNONE || k == 0 {
            return;
        }
        let up = k > 0;
        let w = type_bits(b.type_of(p), pk.ptr_bytes);
        let tmax64 = (width_mask(b.type_of(p), pk.ptr_bytes) >> 1) as i64;
        let (tmax, tmin) = (tmax64 as i128, (-tmax64 - 1) as i128);
        let fits = |v: i128| v + k <= tmax && v + k >= tmin;
        let (hk, ha) = if hc != VNONE {
            Opt::limit_of(b, hc, tin, p, up)
        } else {
            (VNONE, 0)
        };
        let hn = self.bound_num(pk, b, h, hk, ha, up);
        if int_bits(b, e).is_none() {
            let lo = switch self.ub.get(&(SLO_KEY | e as u64)) {
                Some(f) => *f,
                None => VNONE,
            };
            if hn.is_some() && fits(hn.unwrap()) {
                if !up {
                    self.enter(LOG_UB, SHV_KEY | p as u64, e);
                    if let Some(ehi) = self.ub.get(&(SHI_KEY | e as u64)) {
                        self.note_signed_raw(pk, b, p, false, *ehi);
                    }
                } else if lo != VNONE {
                    self.enter(LOG_UB, SLO_KEY | p as u64, lo);
                }
                return;
            }
            if !edges_ok || ek == VNONE || int_bits(b, ek).is_none() {
                return;
            }
            let bv = sign_extend(int_bits(b, ek).unwrap(), w) as i128 + ea;
            let entry_ok = self.entry_limit(b, h, e, up) == (ek, ea) || self.srange(pk, b, e, UB_DEPTH).is_some_and(
                |r| ast::pick(up, r.1 as i128 <= bv, r.0 as i128 >= bv),
            );
            if !entry_ok || !fits(bv) {
                return;
            }
            self.note_signed(pk, b, p, !up, ek, ea);
            if !up {
                self.enter(LOG_UB, SHV_KEY | p as u64, e);
                if let Some(ehi) = self.ub.get(&(SHI_KEY | e as u64)) {
                    self.note_signed_raw(pk, b, p, false, *ehi);
                }
                self.shv_le(pk, b, p);
            } else if lo != VNONE {
                self.enter(LOG_UB, SLO_KEY | p as u64, lo);
            }
            return;
        }
        let ev = sign_extend(int_bits(b, e).unwrap(), w) as i128;
        if hn.is_some() {
            let hv = hn.unwrap();
            if !fits(hv) {
                return;
            }
            self.note_signed(pk, b, p, up, e, 0);
            let far = ha as i64 + k;
            if int_bits(b, hk).is_some() {
                if ast::pick(up, ev > hv + k, ev < hv + k) {
                    self.note_signed(pk, b, p, !up, e, 0);
                } else if far >= -1 && far <= 2 {
                    self.note_signed(pk, b, p, !up, hk, far as i32);
                }
            }
            return;
        }
        if !edges_ok || ek == VNONE {
            return;
        }
        let bn = self.bound_num(pk, b, h, ek, ea, up);
        if bn.is_none() {
            return;
        }
        let bv = bn.unwrap();
        if int_bits(b, ek).is_some() {
            if fits(bv) && ast::pick(up, ev <= bv, ev >= bv) {
                self.note_signed(pk, b, p, up, e, 0);
                self.note_signed(pk, b, p, !up, ek, ea);
            }
            return;
        }
        if !fits(ast::pick(up == ev > bv, ev, bv)) {
            return;
        }
        self.note_signed(pk, b, p, up, e, 0);
        let nlo = switch self.srange(pk, b, ek, UB_DEPTH) {
            Some(r) => r.0 as i128,
            None => tmin,
        };
        if up && ev >= 0 && ea == -1 && (nlo > ev || self.entry_limit(b, h, e, true) == (ek, -1)) {
            self.enter(LOG_REL, rel_key(p, ek), 1);
            self.note_le(p, ek);
            self.note_signed(pk, b, ek, true, e, 1);
        }
    }

    fn bound_num(self: &Self, pk: &Package, b: &Body, h: u32, k: Value, adj: i32, up: bool) Option<i128> {
        if k == VNONE {
            return None;
        }
        let w = type_bits(b.type_of(k), pk.ptr_bytes);
        if int_bits(b, k).is_some() {
            return Some(sign_extend(int_bits(b, k).unwrap(), w) as i128 + adj);
        }
        if !self.outside(k, h) {
            return None;
        }
        let tmax64 = (mask_of(w) >> 1) as i64;
        let tmin64 = -tmax64 - 1;
        return switch self.srange(pk, b, k, UB_DEPTH) {
            Some(r) => Some(ast::pick(up, r.1, r.0) as i128 + adj),
            None => Some(ast::pick(up, tmax64, tmin64) as i128 + adj),
        };
    }

    fn entry_limit(self: &mut Self, b: &Body, h: u32, e: Value, up: bool) (Value, i32) {
        let mut r = (VNONE, 0i32);
        let mut first = true;
        let mut pe = PredEdges::new(self, h);
        while pe.next(self, b, h) {
            if self.in_loop(h, pe.pb) {
                continue;
            }
            let (ec, eh) = self.edge_cond(b, pe.pb, pe.ed);
            let l = if ec != VNONE {
                Opt::limit_of(b, ec, eh, e, up)
            } else {
                (VNONE, 0)
            };
            if l.0 == VNONE || !first && l != r {
                return (VNONE, 0);
            }
            r = l;
            first = false;
        }
        return r;
    }

    pub(module) fn shv_le(self: &mut Self, pk: &Package, b: &Body, v: Value) {
        let e = switch self.ub.get(&(SHV_KEY | v as u64)) {
            Some(f) => *f,
            None => VNONE,
        };
        let nn = e != VNONE && (switch self.srange(pk, b, v, 0) {
            Some(r) => r.0 >= 0,
            None => false,
        });
        if nn {
            self.note_le(v, e);
            if is_op(b, e, O_SUB) && int_bits(b, b.insts[e as usize].b) == Some(1u64) {
                self.enter(LOG_REL, rel_key(v, b.insts[e as usize].a), 1);
            }
        }
    }

    @always_inline
    pub(module) fn set_jat(self: &mut Self, j: u32, v: u32) {
        let ji = j as usize;
        if unlikely(ji >= self.jat.len()) {
            let want = (ji + 1).max(self.jat.len() * 2);
            self.jat.resize_default(want);
            self.jcnt.resize_default(want);
        }
        if self.jat[ji] == 0 {
            self.jdirty.push(j);
        }
        self.jat[ji] = v;
    }

    @always_inline
    pub(module) fn join_out(self: &mut Self, pk: &Package, b: &mut Body, k: u32, t0: Inst, t: Inst) {
        if t0.op != O_JMP && t0.op != O_BR {
            return;
        }
        if t.op == t0.op && t.a == t0.a && t.b == t0.b && t.c == t0.c {
            if t0.op == O_JMP {
                let j = b.edge_target(t0.a);
                let np = self.pred_at[j as usize + 1] - self.pred_at[j as usize];
                if b.blocks[j as usize].param_len == 0 || np < 2 || np > JOIN_PREDS || self.inner[j as usize] == j || j == k || j as usize < self.jat.len() && self.jat[j as usize] == JOIN_BAD {
                    return;
                }
            } else {
                let j0 = b.edge_target(t0.b);
                let np0 = self.pred_at[j0 as usize + 1] - self.pred_at[j0 as usize];
                let ok0 = b.blocks[j0 as usize].param_len != 0 && np0 >= 2 && np0 <= JOIN_PREDS && self.inner[j0 as usize] != j0 && j0 != k && !(j0 as usize < self.jat.len() && self.jat[j0 as usize] == JOIN_BAD);
                if !ok0 {
                    let j1 = b.edge_target(t0.c);
                    let np1 = self.pred_at[j1 as usize + 1] - self.pred_at[j1 as usize];
                    if b.blocks[j1 as usize].param_len == 0 || np1 < 2 || np1 > JOIN_PREDS || self.inner[j1 as usize] == j1 || j1 == k || j1 as usize < self.jat.len() && self.jat[j1 as usize] == JOIN_BAD {
                        return;
                    }
                }
            }
        }
        self.join_out_slow(pk, b, k, t0, t);
    }

    @noinline
    fn join_out_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, t0: Inst, t: Inst) {
        let mut eds: [u32; 2] = [NONE; 2];
        let mut ne: usize = 1;
        if t0.op == O_JMP {
            eds[0] = t0.a;
        } else if t0.op == O_BR {
            eds[0] = t0.b;
            eds[1] = t0.c;
            ne = 2;
        } else {
            return;
        }
        let split = t.op == O_BR && b.edge_target(t.b) != b.edge_target(t.c) && int_bits(b, t.a).is_none();
        let mut tes: [u32; 2] = [NONE; 2];
        if t.op == O_JMP {
            tes[0] = t.a;
        } else if t.op == O_BR {
            tes[0] = t.b;
            tes[1] = t.c;
        }
        for d in 0..2usize {
            if tes[d] != NONE && tes[d] != eds[0] && tes[d] != eds[1] {
                self.set_jat(b.edge_target(tes[d]), JOIN_BAD);
            }
        }
        for d in 0..ne {
            let ed = eds[d];
            let j = b.edge_target(ed);
            let np = self.pred_at[j as usize + 1] - self.pred_at[j as usize];
            let jb = b.blocks[j as usize];
            if jb.param_len == 0 || np < 2 || np > JOIN_PREDS || self.inner[j as usize] == j || j == k || j as usize < self.jat.len() && self.jat[j as usize] == JOIN_BAD {
                continue;
            }
            let mut listed = false;
            for x in self.pred_at[j as usize]..self.pred_at[j as usize + 1] {
                listed = listed || self.preds[x as usize] == k;
            }
            if !listed {
                self.set_jat(j, JOIN_BAD);
                continue;
            }
            let nq = (jb.param_len as u32).min(JOIN_MAX);
            let live = t.op == O_JMP && t.a == ed || t.op == O_BR && (t.b == ed || t.c == ed);
            if j as usize >= self.jat.len() || self.jat[j as usize] == 0 {
                self.set_jat(j, self.jfacts.len() as u32 + 1);
                for _ in 0..nq {
                    self.jfacts.push(
                        JoinFact {
                            lo: u64::MAX,
                            hi: 0,
                            slo: i64::MAX,
                            shi: i64::MIN,
                            sk: true,
                            w: [VNONE; 2],
                            ws: [false; 2],
                            nw: NONE,
                            sw: NONE,
                            dead: false,
                            z0: false,
                        },
                    );
                }
            }
            if !live {
                self.jcnt[j as usize] += 1;
                continue;
            }
            let mark = self.log.len();
            if split {
                let holds = ed == t.b;
                self.enter(LOG_COND, t.a, holds as u32);
                self.cond_parts(pk, b, t.a, holds, MIN_DEPTH);
            }
            let base = self.jat[j as usize] - 1;
            for q in 0..nq {
                let mut f = self.jfacts[(base + q) as usize];
                if !f.dead {
                    let a = self.val(b.edge_arg(ed, q));
                    self.join_arg(pk, b, j, a, &mut f);
                    self.jfacts[(base + q) as usize] = f;
                }
            }
            self.unwind(mark);
            self.jcnt[j as usize] += 1;
        }
    }

    fn join_arg(self: &Self, pk: &Package, b: &Body, j: u32, a: Value, f: &mut JoinFact) {
        let ty = b.type_of(a);
        if a == VNONE || (a & VFLAG) != 0 || !is_int(ty) || ty == T_I128 || is_vec(ty) {
            f.dead = true;
            return;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        f.hi = f.hi.max(self.ubound(pk, b, a, UB_DEPTH).unwrap_or(m));
        f.lo = f.lo.min(self.lbound(pk, b, a, UB_DEPTH).unwrap_or(0));
        switch self.srange(pk, b, a, UB_DEPTH) {
            Some(r) => {
                f.slo = f.slo.min(r.0);
                f.shi = f.shi.max(r.1);
            },
            None => {
                f.sk = false;
            },
        }
        if f.sw == NONE {
            f.sw = self.sle_first(b, j, a);
        } else if f.sw != VNONE && !self.sle_of(pk, b, a, f.sw) {
            f.sw = VNONE;
        }
        let c = int_bits(b, a);
        if c.is_some() && (c.unwrap() & m) == 0 {
            if f.nw == NONE {
                f.z0 = true;
            } else {
                for q in 0..f.nw as usize {
                    if f.ws[q] && self.lbound(pk, b, f.w[q], UB_DEPTH).unwrap_or(0) == 0 {
                        f.ws[q] = false;
                    }
                }
            }
            return;
        }
        if f.nw == NONE {
            f.nw = 0;
            if c.is_some() {
                return;
            }
            let mut us: [(Value, i64); 3] = [(VNONE, 0); 3];
            let n = self.uppers(pk, b, a, &mut us);
            for q in 0..n {
                let (u, d) = us[q];
                let du = self.def_blk(u);
                if d <= 0 && f.nw < 2 && u != VNONE && (u & VFLAG) == 0 && int_bits(b, u).is_none() && du != NONE && du != j && self.dominates(
                    du,
                    j,
                ) {
                    f.w[f.nw as usize] = u;
                    f.ws[f.nw as usize] = d < 0 && !f.z0;
                    f.nw += 1;
                }
            }
            return;
        }
        let mut kept: u32 = 0;
        for q in 0..f.nw as usize {
            let w = f.w[q];
            let s = if c.is_some() {
                let lw = self.lbound(pk, b, w, UB_DEPTH);
                if lw.is_none() || lw.unwrap() < (c.unwrap() & m) {
                    0u32
                } else {
                    ast::pick(lw.unwrap() > (c.unwrap() & m), 2u32, 1u32)
                }
            } else {
                self.le_of(pk, b, a, w)
            };
            if s != 0 {
                f.w[kept as usize] = w;
                f.ws[kept as usize] = f.ws[q] && s == 2;
                kept += 1;
            }
        }
        f.nw = kept;
    }

    const fn sle_first(self: &Self, b: &Body, j: u32, a: Value) Value {
        if a == VNONE || (a & VFLAG) != 0 || int_bits(b, a).is_some() {
            return VNONE;
        }
        let da = self.def_blk(a);
        if da != NONE && da != j && self.dominates(da, j) {
            return a;
        }
        if !self.ub_has(SHV_KEY) {
            return VNONE;
        }
        return switch self.ub.get(&(SHV_KEY | a as u64)) {
            Some(f) => *f,
            None => VNONE,
        };
    }

    fn sle_of(self: &Self, pk: &Package, b: &Body, a: Value, w: Value) bool {
        if a == w {
            return true;
        }
        let mut p = a;
        if is_op(b, a, O_SUB) && int_bits(b, b.insts[a as usize].b).is_some() && (b.insts[a as usize].a & VFLAG) == 0 {
            let t = b.insts[a as usize];
            let bits = type_bits(t.ty, pk.ptr_bytes);
            let k = sign_extend(int_bits(b, t.b).unwrap(), bits) as i128;
            let tmin = (-((width_mask(t.ty, pk.ptr_bytes) >> 1) as i64) - 1) as i128;
            let lo = switch self.srange(pk, b, t.a, UB_DEPTH) {
                Some(r) => r.0 as i128,
                None => tmin,
            };
            if k >= 0 && lo >= tmin + k {
                p = t.a;
            }
        }
        if p == w {
            return true;
        }
        if !self.ub_has(SHV_KEY) {
            return false;
        }
        return switch self.ub.get(&(SHV_KEY | p as u64)) {
            Some(f) => *f == w,
            None => false,
        };
    }

    fn le_of(self: &Self, pk: &Package, b: &Body, a: Value, w: Value) u32 {
        if a == w {
            return 1;
        }
        if self.below(a, w) || self.offset_order(pk, b, a, w) == Some(true) {
            return 2;
        }
        return ast::pick(self.known_le(a, w) || self.offset_order(pk, b, w, a) == Some(false), 1u32, 0u32);
    }

    pub(module) fn join_in(self: &mut Self, pk: &Package, b: &Body, j: u32) {
        if self.jdirty.len() == 0 || j as usize >= self.jat.len() {
            return;
        }
        let raw = self.jat[j as usize];
        if raw == 0 || raw == JOIN_BAD || self.jcnt[j as usize] != self.pred_at[j as usize + 1] - self.pred_at[j as usize] {
            return;
        }
        let base = raw - 1;
        let jb = b.blocks[j as usize];
        for q in 0..(jb.param_len as u32).min(JOIN_MAX) {
            let f = self.jfacts[(base + q) as usize];
            let p = VPARAM | jb.param_start + q;
            if f.dead || self.val(p) != p {
                continue;
            }
            let ty = b.type_of(p);
            let m = width_mask(ty, pk.ptr_bytes);
            let tmax = (m >> 1) as i64;
            let hc = ast::pick(f.hi < m, self.known_const(b, ty, f.hi), NONE);
            let lc = ast::pick(f.lo > 0, self.known_const(b, ty, f.lo), NONE);
            let sl = ast::pick(f.sk && f.slo > -tmax - 1, self.known_const(b, ty, f.slo as u64 & m), NONE);
            let sh = ast::pick(f.sk && f.shi < tmax, self.known_const(b, ty, f.shi as u64 & m), NONE);
            if self.ub.get(&(p as u64)).is_none() && f.hi < m {
                if hc != NONE {
                    self.enter(LOG_UB, p, hc << 1);
                } else {
                    let hc1 = self.known_const(b, ty, f.hi + 1);
                    if hc1 != NONE {
                        self.enter(LOG_UB, p, hc1 << 1 | 1);
                    }
                }
            }
            if self.ub.get(&(LB_KEY | p as u64)).is_none() && f.lo > 0 {
                if lc != NONE {
                    self.enter(LOG_UB, LB_KEY | p as u64, lc << 1);
                } else {
                    let lc1 = self.known_const(b, ty, f.lo - 1);
                    if lc1 != NONE {
                        self.enter(LOG_UB, LB_KEY | p as u64, lc1 << 1 | 1);
                    }
                }
            }
            if sl != NONE {
                self.note_signed(pk, b, p, true, sl, 0);
            } else if f.sk && f.slo > -tmax - 1 {
                let sl1 = self.known_const(b, ty, (f.slo - 1) as u64 & m);
                if sl1 != NONE {
                    self.note_signed(pk, b, p, true, sl1, 1);
                }
            }
            if sh != NONE {
                self.note_signed(pk, b, p, false, sh, 0);
            } else if f.sk && f.shi < tmax {
                let sh1 = self.known_const(b, ty, (f.shi + 1) as u64 & m);
                if sh1 != NONE {
                    self.note_signed(pk, b, p, false, sh1, -1);
                }
            }
            if f.sw != NONE && f.sw != VNONE {
                self.enter(LOG_UB, SHV_KEY | p as u64, f.sw);
            }
            if f.nw != NONE {
                for i in 0..f.nw as usize {
                    self.note_le(p, f.w[i]);
                    if f.ws[i] {
                        self.enter(LOG_REL, rel_key(p, f.w[i]), 1);
                    }
                }
            }
        }
    }

    const fn limit_of(b: &Body, c: Value, holds: bool, v: Value, up: bool) (Value, i32) {
        if holds && (c & (VPARAM | VFLAG)) == 0 && c != VNONE && is_op(b, c, O_AND) && !is_vec(b.insts[c as usize].ty) {
            let l = Opt::limit_of(b, b.insts[c as usize].a, true, v, up);
            let r = Opt::limit_of(b, b.insts[c as usize].b, true, v, up);
            return ast::pick(l.0 != VNONE && (int_bits(b, l.0).is_some() || r.0 == VNONE), l, r);
        }
        let (x, y, neg) = Opt::as_slt(b, c);
        if x == VNONE || (x & VFLAG) != 0 || (y & VFLAG) != 0 {
            return (VNONE, 0);
        }
        let lt = holds != neg;
        if up && lt && x == v {
            return (y, -1);
        }
        if up && !lt && y == v {
            return (x, 0);
        }
        if !up && lt && y == v {
            return (x, 1);
        }
        if !up && !lt && x == v {
            return (y, 0);
        }
        return (VNONE, 0);
    }

    // True when `a` is an unsigned non-overflowing add of a nonzero constant whose non-overflow
    // guarantee holds at edge `ed` leaving block `pb`.
    const fn add_nonzero_at(self: &Self, pk: &Package, b: &Body, pb: u32, ed: u32, a: Value) bool {
        if a == VNONE || (a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let at = b.insts[a as usize];
        if (at.op != O_ADDO || (at.aux & OV_SIGNED) != 0) && (at.op != O_ADD || (at.aux & ARITH_NUW) == 0) {
            return false;
        }
        let m = width_mask(at.ty, pk.ptr_bytes);
        let kb = int_bits(b, at.b);
        let ka = int_bits(b, at.a);
        let has_nz = kb.is_some() && (kb.unwrap() & m) != 0 || ka.is_some() && (ka.unwrap() & m) != 0;
        if !has_nz {
            return false;
        }
        if at.op == O_ADD {
            return true;
        }
        let ab = self.blk_of[a as usize];
        let tb = term(b, ab);
        if tb.op != O_BR || tb.a != (VFLAG | a) {
            return false;
        }
        if ab == pb {
            return ed == tb.c;
        }
        let ok_blk = b.edge_target(tb.c);
        return ok_blk != b.edge_target(tb.b) && self.pred_at[(ok_blk + 1) as usize] - self.pred_at[ok_blk as usize] == 1 && self.dominates(
            ok_blk,
            pb,
        );
    }

    fn nonzero_on(self: &Self, pk: &Package, b: &Body, t: Inst, holds: bool, a: Value, out: bool) bool {
        if a == VNONE || (a & VFLAG) != 0 {
            return false;
        }
        let k = int_bits(b, a);
        if k.is_some() {
            return (k.unwrap() & width_mask(b.type_of(a), pk.ptr_bytes)) != 0;
        }
        if out {
            let lo = self.lbound(pk, b, a, UB_DEPTH);
            if lo.is_some() && lo.unwrap() != 0 {
                return true;
            }
        }
        if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || b.insts[t.a as usize].op != O_ICMP {
            return false;
        }
        let c = b.insts[t.a as usize];
        let zero = |v: Value| int_bits(b, v) == Option::<u64>::Some(0);
        if (c.aux == C_NE && holds || c.aux == C_EQ && !holds) && (c.a == a && zero(c.b) || c.b == a && zero(c.a)) {
            return true;
        }
        let (x, y, neg) = Opt::as_ult(b, t.a);
        let lt = holds != neg;
        return x != VNONE && (lt && y == a || !lt && x == a && int_bits(b, y) == Option::<u64>::Some(1));
    }

    fn edge_bound(self: &mut Self, pk: &Package, b: &Body, h: u32, q: u32, p: Value, hc: Value, tin: bool) Value {
        let (hx, hw, hn) = Opt::as_ult(b, hc);
        let hlt = hc != VNONE && hx != VNONE && tin != hn;
        let mut y = VNONE;
        for pass in 0..2u32 {
            let mut pe = PredEdges::new(self, h);
            while pe.next(self, b, h) {
                let (pb, ed) = (pe.pb, pe.ed);
                let tp = term(b, pb);
                let a = self.edge_value(b, self.val(b.edge_arg(ed, q)));
                let split = tp.op == O_BR && b.edge_target(tp.b) != b.edge_target(tp.c);
                if pass == 0 {
                    if y == VNONE && split && self.in_loop(h, pb) {
                        let (x, w, neg) = Opt::as_ult(b, tp.a);
                        if x == a && x != VNONE && ed == tp.b != neg && self.outside(w, h) {
                            y = w;
                        }
                    }
                    if y == VNONE && hlt && hx == a && self.in_loop(h, pb) && self.outside(hw, h) {
                        y = hw;
                    }
                    if y == VNONE && self.in_loop(h, pb) && is_op(b, a, O_SELECT) {
                        let s = b.insts[a as usize];
                        let (sx, sw, sn) = Opt::as_ult(b, self.val(s.a));
                        if sx != VNONE {
                            let (sxv, swv) = (self.val(sx), self.val(sw));
                            let (sb, sc) = (self.val(s.b), self.val(s.c));
                            if self.outside(swv, h) && (!sn && sb == sxv && int_bits(b, sc) == Some(0u64) || sn && sc == sxv && int_bits(
                                b,
                                sb,
                            ) == Some(0u64)) {
                                let lw = self.lbound(pk, b, swv, UB_DEPTH);
                                if lw.is_some() && lw.unwrap() >= 1 {
                                    y = swv;
                                }
                            }
                        }
                    }
                    for key in [UP_KEY, UP2_KEY] {
                        if let Some(f) = self.ub.get(&(key | a as u64)) {
                            if y == VNONE && self.in_loop(h, pb) && self.below(a, *f) && self.outside(*f, h) {
                                y = *f;
                            }
                        }
                    }
                } else if !self.edge_below(pk, b, tp, split && ed == tp.b, split, a, y, !self.in_loop(h, pb)) && a != p && !(hlt && hx == a && hw == y && self.in_loop(
                    h,
                    pb,
                )) {
                    return VNONE;
                }
            }
            if y == VNONE {
                return VNONE;
            }
        }
        return y;
    }

    const fn edge_value(self: &Self, b: &Body, v: Value) Value {
        let mut a = v;
        for _ in 0..THROUGH_MAX {
            if a == VNONE || (a & VPARAM) == 0 || (a & ~VPARAM) as usize >= self.pblock.len() {
                return a;
            }
            let k = self.pblock[(a & ~VPARAM) as usize];
            if k == NONE || k == 0 || self.pred_at[k as usize + 1] - self.pred_at[k as usize] != 1 {
                return a;
            }
            let t = term(b, self.preds[self.pred_at[k as usize] as usize]);
            let e = if t.op == O_JMP {
                t.a
            } else if t.op == O_BR && b.edge_target(t.b) != b.edge_target(t.c) {
                ast::pick(b.edge_target(t.b) == k, t.b, t.c)
            } else {
                return a;
            };
            if b.edge_target(e) != k {
                return a;
            }
            a = self.val(b.edge_arg(e, (a & ~VPARAM) - b.blocks[k as usize].param_start));
        }
        return a;
    }

    fn edge_below(self: &Self, pk: &Package, b: &Body, t: Inst, holds: bool, split: bool, a: Value, y: Value, out: bool) bool {
        if a == VNONE || (a & VFLAG) != 0 {
            return false;
        }
        let k = int_bits(b, a);
        if self.below(a, y) {
            return true;
        }
        if is_op(b, a, O_SELECT) {
            let s = b.insts[a as usize];
            let (sx, sw, sn) = Opt::as_ult(b, self.val(s.a));
            if sx != VNONE && self.val(sw) == y {
                let (sxv, sb, sc) = (self.val(sx), self.val(s.b), self.val(s.c));
                if !sn && sb == sxv && int_bits(b, sc) == Some(0u64) || sn && sc == sxv && int_bits(b, sb) == Some(0u64) {
                    let ly = self.lbound(pk, b, y, UB_DEPTH);
                    if ly.is_some() && ly.unwrap() >= 1 {
                        return true;
                    }
                }
            }
        }
        if out {
            let ly = self.lbound(pk, b, y, UB_DEPTH);
            if k.is_some() && ly.is_some() && (k.unwrap() & width_mask(b.type_of(a), pk.ptr_bytes)) < ly.unwrap() {
                return true;
            }
            if ly.is_some() && ly.unwrap() >= 1 {
                if is_op(b, a, O_UREM) && self.val(b.insts[a as usize].b) == y {
                    return true;
                }
                let mut sides: [Value; 3] = [a, VNONE, VNONE];
                if is_op(b, a, O_AND) {
                    sides[1] = self.val(b.insts[a as usize].a);
                    sides[2] = self.val(b.insts[a as usize].b);
                }
                for q in 0..3usize {
                    let s = sides[q];
                    if s != VNONE && is_op(b, s, O_SUB) && self.val(b.insts[s as usize].a) == y {
                        if let Some(kv) = int_bits(b, b.insts[s as usize].b) {
                            let km = kv & width_mask(b.type_of(y), pk.ptr_bytes);
                            if km != 0 && ly.unwrap() >= km {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        if !split {
            return false;
        }
        let (x, w, neg) = Opt::as_ult(b, t.a);
        if x == VNONE || w != y || holds == neg {
            return false;
        }
        if x == a {
            return true;
        }
        return k.is_some() && (k.unwrap() & width_mask(b.type_of(a), pk.ptr_bytes)) == 0;
    }

    const fn edge_le(self: &mut Self, pk: &Package, b: &Body, h: u32, q: u32, p: Value) Value {
        let mut w = VNONE;
        for pass in 0..2u32 {
            let mut pe = PredEdges::new(self, h);
            while pe.next(self, b, h) {
                let (pb, ed) = (pe.pb, pe.ed);
                let inl = self.in_loop(h, pb);
                let a0 = self.val(b.edge_arg(ed, q));
                let a = self.edge_value(b, a0);
                let (c, holds) = self.edge_cond(b, pb, ed);
                let (x, y, neg) = Opt::as_ult(b, c);
                let lt = x != VNONE && holds != neg;
                let tw = if lt && (x == a || x == a0 || inl && x == p && (step_of(b, a, p) == 1 || step_of(b, a0, p) == 1)) {
                    y
                } else if x != VNONE && !lt && (y == a || y == a0) {
                    x
                } else {
                    VNONE
                };
                if pass == 0 {
                    if w == VNONE && inl && tw != VNONE && self.outside(tw, h) {
                        w = tw;
                    }
                } else if !(a == p || inl && tw == w || !inl && (int_bits(b, a) == Some(0u64) || a == w || tw == w || self.known_le(
                    a,
                    w,
                ) || self.ubound(pk, b, a, UB_DEPTH).is_some_and(
                    |ua| self.lbound(pk, b, w, UB_DEPTH).is_some_and(|lw| ua <= lw),
                ))) {
                    return VNONE;
                }
            }
            if w == VNONE {
                return VNONE;
            }
        }
        return w;
    }

    const fn edge_floor(self: &mut Self, pk: &Package, b: &Body, h: u32, q: u32, p: Value) (u64, u32) {
        let mut best: (u64, u32) = (u64::MAX, 0);
        let mut pe = PredEdges::new(self, h);
        while pe.next(self, b, h) {
            let (pb, ed) = (pe.pb, pe.ed);
            let inl = self.in_loop(h, pb);
            let a0 = self.val(b.edge_arg(ed, q));
            let a = self.edge_value(b, a0);
            if a == p {
                continue;
            }
            if a == VNONE || (a & VFLAG) != 0 || !is_int(b.type_of(a)) || b.type_of(a) == T_I128 {
                return (0, 0);
            }
            let m = width_mask(b.type_of(a), pk.ptr_bytes);
            let (c, holds) = self.edge_cond(b, pb, ed);
            let (x, y, neg) = Opt::as_ult(b, c);
            let lt = x != VNONE && holds != neg;
            let mut f: (u64, u32) = (0, 0);
            if lt && (y == a || y == a0) && int_bits(b, x).is_some() && (int_bits(b, x).unwrap() & m) < m {
                f = ((int_bits(b, x).unwrap() & m) + 1, x << 1 | 1);
            } else if x != VNONE && !lt && (x == a || x == a0) && int_bits(b, y).is_some() {
                f = (int_bits(b, y).unwrap() & m, y << 1);
            } else {
                let (sx, sy, sneg) = Opt::as_slt(b, c);
                let slt = sx != VNONE && holds != sneg;
                let w = type_bits(b.type_of(a), pk.ptr_bytes);
                if slt && (sy == a || sy == a0) && int_bits(b, sx).is_some() {
                    let sv = sign_extend(int_bits(b, sx).unwrap(), w);
                    if sv >= 0 && sv as u64 < m >> 1 {
                        f = (sv as u64 + 1, sx << 1 | 1);
                    }
                } else if sx != VNONE && !slt && (sx == a || sx == a0) && int_bits(b, sy).is_some() {
                    let sv = sign_extend(int_bits(b, sy).unwrap(), w);
                    if sv > 0 {
                        f = (sv as u64, sy << 1);
                    }
                }
            }
            if f.0 == 0 && !inl && int_bits(b, a).is_some() {
                f = (int_bits(b, a).unwrap() & m, a << 1);
            } else if f.0 == 0 && !inl {
                if let Some(e) = self.ub.get(&(LB_KEY | a as u64)) {
                    let c = int_bits(b, *e >> 1).unwrap() & m;
                    if (*e & 1) == 0 || c < m {
                        f = (c + (*e & 1) as u64, *e);
                    }
                }
            }
            if f.0 == 0 {
                return (0, 0);
            }
            if f.0 < best.0 {
                best = f;
            }
        }
        return ast::pick(best.0 == u64::MAX, (0u64, 0u32), best);
    }

    const fn edge_cond(self: &Self, b: &Body, pb: u32, ed: u32) (Value, bool) {
        let tp = term(b, pb);
        if tp.op == O_BR && b.edge_target(tp.b) != b.edge_target(tp.c) {
            return (tp.a, ed == tp.b);
        }
        if tp.op != O_JMP || self.pred_at[pb as usize + 1] - self.pred_at[pb as usize] != 1 {
            return (VNONE, false);
        }
        let tq = term(b, self.preds[self.pred_at[pb as usize] as usize]);
        if tq.op != O_BR || b.edge_target(tq.b) == b.edge_target(tq.c) {
            return (VNONE, false);
        }
        return (tq.a, b.edge_target(tq.b) == pb);
    }

    fn step_room(self: &Self, pk: &Package, b: &Body, c: Value, holds: bool, p: Value) u64 {
        let (x, y, neg) = Opt::as_ult(b, c);
        if x == VNONE || !is_int(b.type_of(p)) || b.type_of(p) == T_I128 {
            return 0;
        }
        let lt = holds != neg;
        let m = width_mask(b.type_of(p), pk.ptr_bytes);
        if lt && x == p {
            return self.room(pk, b, y, ROOM_DEPTH).min(m - 1) + 1;
        }
        return ast::pick(!lt && y == p, self.room(pk, b, x, ROOM_DEPTH), 0u64);
    }

    const fn steps_down_from(self: &Self, b: &Body, h: u32, q: u32, p: Value) bool {
        let mut pe = PredEdges::new(self, h);
        while pe.next(self, b, h) {
            if self.in_loop(h, pe.pb) && minus_one(b, b.edge_arg(pe.ed, q), p) {
                return true;
            }
        }
        return false;
    }

    fn below_param(self: &Self, b: &Body, a: Value, p: Value, lo: Value, depth: u32) bool {
        if a == p {
            return true;
        }
        if depth == 0 || (a & (VPARAM | VFLAG)) != 0 || a == VNONE {
            return false;
        }
        let t = b.insts[a as usize];
        if t.op == O_SELECT && !is_vec(t.ty) {
            return self.below_param(b, t.b, p, lo, depth - 1) && self.below_param(b, t.c, p, lo, depth - 1);
        }
        return lo != VNONE && midpoint(b, a, lo, p);
    }

    @always_inline
    pub(module) const fn val_known(self: &Self, v: Value) Value {
        if likely((v & (VPARAM | VFLAG)) == 0) {
            if likely(v as usize < self.repl.len()) {
                let r = self.repl[v as usize];
                if likely(r == VNONE) {
                    return v;
                }
                return self.val_slow(r);
            }
            return v;
        }
        if v == VNONE || (v & VPARAM) != 0 && (v & ~VPARAM) as usize >= self.prepl.len() || (v & VPARAM) == 0 && (v & ~VFLAG) as usize >= self.repl.len() {
            return v;
        }
        if (v & VFLAG) != 0 && (v & ~VFLAG) as usize >= self.frepl.len() {
            return v;
        }
        return self.val_slow(v);
    }

    fn low_zeros(self: &Self, b: &Body, v: Value, p: Value, assume: u32, depth: u32) u32 {
        if v == p {
            return assume;
        }
        if v == VNONE || (v & VFLAG) != 0 || is_vec(b.type_of(v)) {
            return 0;
        }
        let w = type_bits(b.type_of(v), 8);
        let k = int_bits(b, v);
        if k.is_some() {
            return ast::pick(k.unwrap() == 0, w, (k.unwrap().trailing_zeros() as u32).min(w));
        }
        if depth == 0 {
            return 0;
        }
        if (v & VPARAM) != 0 {
            return if p == VNONE {
                self.param_zeros(b, v, depth - 1)
            } else {
                0
            };
        }
        let t = b.insts[v as usize];
        if t.op != O_ADD && t.op != O_SUB && t.op != O_AND && t.op != O_MUL && t.op != O_SHL {
            return 0;
        }
        let (x, y) = (self.val_known(t.a), self.val_known(t.b));
        if t.op == O_ADD || t.op == O_SUB {
            return self.low_zeros(b, x, p, assume, depth - 1).min(self.low_zeros(b, y, p, assume, depth - 1));
        }
        if t.op == O_AND {
            return self.low_zeros(b, x, p, assume, depth - 1).max(self.low_zeros(b, y, p, assume, depth - 1));
        }
        if t.op == O_MUL {
            return (self.low_zeros(b, x, p, assume, depth - 1) + self.low_zeros(b, y, p, assume, depth - 1)).min(w);
        }
        if t.op == O_SHL && int_bits(b, y).is_some() && int_bits(b, y).unwrap() < w as u64 {
            return (self.low_zeros(b, x, p, assume, depth - 1) + int_bits(b, y).unwrap() as u32).min(w);
        }
        return 0;
    }

    const fn param_fan_block(self: &Self, a: Value) u32 {
        let k = if (a & ~VPARAM) as usize < self.pblock.len() {
            self.def_blk(a)
        } else {
            NONE
        };
        if k == NONE || k == 0 || k as usize >= self.rpo.len() || k as usize + 1 >= self.pred_at.len() || self.rpo[k as usize] == NONE {
            return NONE;
        }
        let np = self.pred_at[k as usize + 1] - self.pred_at[k as usize];
        return ast::pick(np != 0 && np <= IMPLY_FAN, k, NONE);
    }

    fn param_zeros(self: &Self, b: &Body, a: Value, depth: u32) u32 {
        let k = self.param_fan_block(a);
        if k == NONE {
            return 0;
        }
        let q = (a & ~VPARAM) - b.blocks[k as usize].param_start;
        let mut s: u32 = 64;
        for pass in 0..2u32 {
            let assume = s;
            let mut m: u32 = 64;
            let mut pe = PredEdges::new(self, k);
            while pe.next(self, b, k) {
                m = m.min(self.low_zeros(b, self.val_known(b.edge_arg(pe.ed, q)), a, assume, depth));
            }
            if pass == 1 && m < s {
                return 0;
            }
            s = m;
            if s == 0 {
                return 0;
            }
        }
        return s.min(type_bits(b.type_of(a), 8));
    }

    fn fclass(self: &Self, pk: &Package, b: &Body, v: Value, p: Value, assume: u8, depth: u32) u8 {
        if v == p {
            return assume;
        }
        if v == VNONE || (v & VFLAG) != 0 {
            return 0;
        }
        if self.ub_has(FKNOWN_KEY) {
            if let Some(fk) = self.ub.get(&(FKNOWN_KEY | v as u64)) {
                if (*fk & (AF_NONNAN | AF_FINITE) as u32) != 0 {
                    return FC_NUMBER;
                }
            }
        }
        if (v & VPARAM) != 0 {
            return if depth == 0 {
                0
            } else {
                self.param_fclass(pk, b, v, p, assume, depth - 1)
            };
        }
        let t = b.insts[v as usize];
        let lt = ast::pick(is_vec(t.ty), lane_type(t.ty), t.ty);
        if lt != T_F32 && lt != T_F64 {
            return 0;
        }
        if t.op == O_FCONST {
            return bits_fclass(lt, t.b as u64 << 32 | t.a as u64);
        }
        if t.op == O_WCONST {
            let lb = type_bits(lt, 8) as u64;
            let mut c = FC_NUMBER;
            for q in 0..lanes(t.ty) as u64 {
                let x = b.words[t.a as usize + (q * lb / 64) as usize] >> q * lb % 64;
                c &= bits_fclass(lt, ast::pick(lb == 64, x, x & 0xFFFFFFFF));
            }
            return c;
        }
        if t.op == O_SPLAT {
            return self.fclass(pk, b, self.val_known(t.a), p, assume, depth);
        }
        if depth == 0 {
            return 0;
        }
        if t.op == O_SITOFP || t.op == O_UITOFP {
            return FC_NUMBER;
        }
        if t.op == O_FADD {
            let (x, y) = (self.val_known(t.a), self.val_known(t.b));
            let zx = float_splat(b, x);
            let zy = float_splat(b, y);
            let sign = 1u64 << (type_bits(lt, 8) - 1) as u64;
            if zy.is_some() && (zy.unwrap() & ~sign) == 0 {
                return FC_QUIET | self.fclass(pk, b, x, p, assume, depth - 1);
            }
            if zx.is_some() && (zx.unwrap() & ~sign) == 0 {
                return FC_QUIET | self.fclass(pk, b, y, p, assume, depth - 1);
            }
        }
        if t.op >= O_FADD && t.op <= O_FDIV || t.op == O_FMA || t.op == O_FSQRT || t.op >= O_FPEXT && t.op <= O_FPTRUNC {
            return FC_QUIET;
        }
        if !minmax_vop(t) {
            return 0;
        }
        let ca = if (t.aux & VOP_NUMBER) != 0 {
            FC_NUMBER
        } else {
            self.fclass(pk, b, self.val_known(b.pool[t.a as usize]), p, assume, depth - 1)
        };
        let cb = self.fclass(pk, b, self.val_known(b.pool[t.a as usize + 1]), p, assume, depth - 1);
        let both = ca & cb & FC_QUIET;
        if (t.aux & VOP_NUM) != 0 && pk.vminnum != VMIN_NUM && pk.vminnum != VMIN_EXACT {
            let num = (ca == FC_NUMBER || cb == FC_NUMBER) && both != 0;
            return ast::pick(num, FC_NUMBER, ast::pick(pk.vminnum == VMIN_QUIET, FC_QUIET, both));
        }
        return ast::pick(ca == FC_NUMBER || cb == FC_NUMBER, FC_NUMBER, both);
    }

    fn param_fclass(self: &Self, pk: &Package, b: &Body, a: Value, p: Value, assume: u8, depth: u32) u8 {
        let k = self.param_fan_block(a);
        if k == NONE {
            return 0;
        }
        let q = (a & ~VPARAM) - b.blocks[k as usize].param_start;
        let mut s = FC_NUMBER;
        for pass in 0..2u32 {
            let mut m = FC_NUMBER;
            let mut pe = PredEdges::new(self, k);
            while pe.next(self, b, k) {
                let v = self.val_known(b.edge_arg(pe.ed, q));
                m &= if p == VNONE {
                    self.fclass(pk, b, v, a, s, depth)
                } else {
                    self.fclass(pk, b, v, p, assume, depth)
                };
            }
            if p != VNONE || m == 0 {
                return m;
            }
            if pass == 1 && m != s {
                return 0;
            }
            s = m;
        }
        return s;
    }

    pub(module) fn float_known(self: &mut Self, pk: &Package, b: &mut Body, i: u32, t: &mut Inst) bool {
        if t.op == O_FCMP && !is_vec(b.type_of(t.a)) && t.a == t.b {
            let finite = ((pk.fmath | b.fmath) & FM_FINITE) != 0;
            if finite || self.fclass(pk, b, t.a, VNONE, 0, UB_DEPTH) == FC_NUMBER {
                let res = t.aux == C_OEQ || t.aux == C_OLE || t.aux == C_OGE || t.aux == C_UEQ;
                *t = iconst(t.ty, res as u64);
                return true;
            }
            return false;
        }
        let lt = ast::pick(is_vec(t.ty), lane_type(t.ty), t.ty);
        if lt != T_F32 && lt != T_F64 {
            return false;
        }
        if t.op == O_FADD {
            let neg0 = 1u64 << (type_bits(lt, 8) - 1) as u64;
            let x = if float_splat(b, t.b) == Some(neg0) {
                t.a
            } else if float_splat(b, t.a) == Some(neg0) {
                t.b
            } else {
                VNONE
            };
            if x != VNONE && (self.fclass(pk, b, x, VNONE, 0, UB_DEPTH) & FC_QUIET) != 0 {
                self.repl[i as usize] = x;
                return true;
            }
            let zp = if float_splat(b, t.b) == Some(0u64) {
                t.a
            } else if float_splat(b, t.a) == Some(0u64) {
                t.b
            } else {
                VNONE
            };
            if zp != VNONE {
                if let Some(fk) = self.ub.get(&(FKNOWN_KEY | zp as u64)) {
                    if (*fk & (AF_NONNAN | AF_NO_NEG0) as u32) == (AF_NONNAN | AF_NO_NEG0) as u32 {
                        self.repl[i as usize] = zp;
                        return true;
                    }
                }
            }
            return false;
        }
        if !minmax_vop(*t) {
            return false;
        }
        let (x, y) = (b.pool[t.a as usize], b.pool[t.a as usize + 1]);
        let cx = self.fclass(pk, b, x, VNONE, 0, UB_DEPTH);
        if x == y && (cx & FC_QUIET) != 0 {
            self.repl[i as usize] = x;
            return true;
        }
        if (t.aux & VOP_NUMBER) != 0 {
            return false;
        }
        if cx != FC_NUMBER {
            if self.fclass(pk, b, y, VNONE, 0, UB_DEPTH) != FC_NUMBER {
                return false;
            }
            b.pool[t.a as usize] = y;
            b.pool[t.a as usize + 1] = x;
        }
        t.aux |= VOP_NUMBER;
        return true;
    }

    // Soundness of each algebraic rule is proved by the `od_*` / `ub_*` lemmas at the bottom of this file.
    pub(module) fn order_decided(self: &Self, pk: &Package, b: &Body, c: Value) Option<u64> {
        if c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
            return None;
        }
        let t = b.insts[c as usize];
        if t.op != O_ICMP || is_vec(t.ty) {
            return None;
        }
        return self.order_decided_slow(pk, b, c);
    }

    @inline
    const fn add_one_base(b: &Body, v: Value) Value {
        if !is_op(b, v, O_ADD) {
            return VNONE;
        }
        let t = b.insts[v as usize];
        if int_bits(b, t.b) == Some(1u64) {
            return t.a;
        }
        if int_bits(b, t.a) == Some(1u64) {
            return t.b;
        }
        return VNONE;
    }

    @inline
    const fn sub_one_base(pk: &Package, b: &Body, v: Value) Value {
        if is_op(b, v, O_SUB) {
            let t = b.insts[v as usize];
            return ast::pick(int_bits(b, t.b) == Some(1u64), t.a, VNONE);
        }
        if is_op(b, v, O_ADD) {
            let t = b.insts[v as usize];
            if t.ty != T_I128 && !is_vec(t.ty) {
                let m = width_mask(t.ty, pk.ptr_bytes);
                if int_bits(b, t.b).is_some() && (int_bits(b, t.b).unwrap() & m) == m {
                    return t.a;
                }
                if int_bits(b, t.a).is_some() && (int_bits(b, t.a).unwrap() & m) == m {
                    return t.b;
                }
            }
        }
        return VNONE;
    }

    const fn srel_decided(self: &Self, pk: &Package, b: &Body, sx: Value, sy: Value, sneg: bool) Option<u64> {
        if self.srel.len() == 0 {
            return None;
        }
        if let Some(r) = self.srel.get(&rel_key(sx, sy)) {
            return Some((*r != 0 != sneg) as u64);
        }
        if let Some(r) = self.srel.get(&rel_key(sy, sx)) {
            if *r != 0 {
                return Some(sneg as u64);
            }
            if self.known_ne(sx, sy) {
                return Some((!sneg) as u64);
            }
        }
        // Exact 2's-complement unit-offset implications (no overflow assumptions needed):
        //   ya <s sx  ==>  ya != SMAX  ==>  ya + 1 <=s sx  ==>  !(sx <s ya + 1)
        //   sy <s xa  ==>  xa != SMIN  ==>  sy <=s xa - 1  ==>  !(xa - 1 <s sy)
        let ya = Opt::add_one_base(b, sy);
        if ya != VNONE {
            if let Some(r) = self.srel.get(&rel_key(ya, sx)) {
                if *r != 0 {
                    return Some(sneg as u64);
                }
                if (b.insts[sy as usize].aux & ARITH_NSW) != 0 {
                    return Some((!sneg) as u64);
                }
            } else {
                if ya == sx && (b.insts[sy as usize].aux & ARITH_NSW) != 0 {
                    return Some((!sneg) as u64);
                }
            }
        }
        let xa = Opt::sub_one_base(pk, b, sx);
        if xa != VNONE {
            if let Some(r) = self.srel.get(&rel_key(sy, xa)) {
                if *r != 0 {
                    return Some(sneg as u64);
                }
                if is_op(b, sx, O_SUB) && (b.insts[sx as usize].aux & ARITH_NSW) != 0 {
                    return Some((!sneg) as u64);
                }
            } else {
                if xa == sy && is_op(b, sx, O_SUB) && (b.insts[sx as usize].aux & ARITH_NSW) != 0 {
                    return Some((!sneg) as u64);
                }
            }
        }
        let xap = Opt::add_one_base(b, sx);
        if xap != VNONE && (b.insts[sx as usize].aux & ARITH_NSW) != 0 {
            if xap == sy {
                return Some(sneg as u64);
            }
            if let Some(r) = self.srel.get(&rel_key(xap, sy)) {
                if *r == 0 {
                    return Some(sneg as u64);
                }
            }
        }
        let yam = Opt::sub_one_base(pk, b, sy);
        if yam != VNONE && is_op(b, sy, O_SUB) && (b.insts[sy as usize].aux & ARITH_NSW) != 0 {
            if sx == yam {
                return Some(sneg as u64);
            }
            if let Some(r) = self.srel.get(&rel_key(sx, yam)) {
                if *r == 0 {
                    return Some(sneg as u64);
                }
            }
        }
        return None;
    }

    // Decides whether integer comparison `c` is statically `0` or `1` under active dominator-scoped
    // `rel`/`srel`/`ub` facts. Handles equality/inequality against zero, direct and transitive unsigned/
    // signed orderings, unit-step affine implications, bit-alignment and midpoint bounds, `nuw`
    // product/sum bounds, and recursive `O_SELECT` arm ordering. Read-only; never mutates IR or scoped tables.
    @noinline
    fn order_decided_slow(self: &Self, pk: &Package, b: &Body, c: Value) Option<u64> {
        let (mut x, mut y, mut neg) = Opt::as_ult(b, c);
        if x == VNONE {
            let (sx, sy, sneg) = Opt::as_slt(b, c);
            if sx != VNONE {
                if let Some(v) = self.srel_decided(pk, b, sx, sy, sneg) {
                    return Some(v);
                }
                if self.nonneg(pk, b, sx) && self.nonneg(pk, b, sy) {
                    x = sx;
                    y = sy;
                    neg = sneg;
                }
            }
        }
        if x == VNONE {
            let t = b.insts[c as usize];
            if (t.aux == C_EQ || t.aux == C_NE) && t.a != t.b {
                if self.known_eq(t.a, t.b) {
                    return Some((t.aux == C_EQ) as u64);
                }
                if self.known_ne(t.a, t.b) {
                    return Some((t.aux == C_NE) as u64);
                }
            }
            let v = ast::pick(
                int_bits(b, t.b) == Option::<u64>::Some(0),
                t.a,
                ast::pick(int_bits(b, t.a) == Option::<u64>::Some(0), t.b, VNONE),
            );
            if (t.aux == C_EQ || t.aux == C_NE) && v != VNONE && (v & VFLAG) == 0 && b.type_of(v) != T_I128 {
                let lo = self.lbound(pk, b, v, UB_DEPTH);
                if lo.is_some() && lo.unwrap() != 0 {
                    return Some((t.aux == C_NE) as u64);
                }
                if is_op(b, v, O_SUB) && self.below(b.insts[v as usize].b, b.insts[v as usize].a) {
                    return Some((t.aux == C_NE) as u64);
                }
                if is_op(b, v, O_ADD) && int_bits(b, b.insts[v as usize].b) == Some(1u64) {
                    let a = b.insts[v as usize].a;
                    for key in [UP_KEY, UP2_KEY] {
                        if let Some(f) = self.ub.get(&(key | a as u64)) {
                            if self.below(a, *f) {
                                return Some((t.aux == C_NE) as u64);
                            }
                        }
                    }
                }
            }
            return None;
        }
        // Direct relational lookup and structural subtraction/shift/extension order proofs.
        if let Some(r) = self.rel.get(&rel_key(x, y)) {
            return Some((*r != 0 != neg) as u64);
        }
        if self.below(y, x) {
            return Some(neg as u64);
        }
        if b.type_of(x) != T_I128 && !is_vec(b.type_of(x)) && self.ub.len() != 0 {
            if self.le_sub_offset(pk, b, x, y) != 0 {
                return Some(neg as u64);
            }
            if self.le_sub_offset(pk, b, y, x) == 2 {
                return Some((!neg) as u64);
            }
        }
        let ya = Opt::add_one_base(b, y);
        if ya != VNONE {
            if let Some(r) = self.rel.get(&rel_key(ya, x)) {
                if *r != 0 {
                    return Some(neg as u64);
                }
            }
        }
        let xa = Opt::sub_one_base(pk, b, x);
        if xa != VNONE {
            if let Some(r) = self.rel.get(&rel_key(y, xa)) {
                if *r != 0 {
                    return Some(neg as u64);
                }
            }
        }
        if b.type_of(x) == T_I128 {
            return None;
        }
        let (yi, yk, yd) = self.scaled_affine(pk, b, y);
        if yi != VNONE && yd <= yk && self.div_bound_le(pk, b, yi, yk, x, true) {
            return Some(neg as u64);
        }
        let (xi, xk, xd) = self.scaled_affine(pk, b, x);
        if xi != VNONE && xd < xk && self.div_bound_le(pk, b, xi, xk, y, true) {
            return Some((!neg) as u64);
        }
        let (p, strict) = self.at_most_of(pk, b, x);
        if p != VNONE {
            let lt = switch self.rel.get(&rel_key(p, y)) {
                Some(r) => *r != 0,
                None => false,
            };
            if lt || strict && (self.known_le(p, y) || self.at_most_of(pk, b, p).0 == y) {
                return Some((!neg) as u64);
            }
        }
        let mut sides: [Value; 3] = [x, VNONE, VNONE];
        if is_op(b, x, O_AND) {
            sides[1] = b.insts[x as usize].a;
            sides[2] = b.insts[x as usize].b;
        }
        for q in 0..3usize {
            let s = sides[q];
            if s != VNONE && is_op(b, s, O_SUB) && b.insts[s as usize].a == y && int_bits(b, b.insts[s as usize].b).is_some() {
                let k = int_bits(b, b.insts[s as usize].b).unwrap() & width_mask(b.type_of(y), pk.ptr_bytes);
                let lo = self.lbound(pk, b, y, UB_DEPTH);
                if k != 0 && lo.is_some() && lo.unwrap() >= k {
                    return Some((!neg) as u64);
                }
            }
        }
        if is_op(b, y, O_LSHR) && int_bits(b, b.insts[y as usize].b) == Some(1u64) && is_op(
            b,
            b.insts[y as usize].a,
            O_ADD,
        ) {
            let s = b.insts[b.insts[y as usize].a as usize];
            let hx = self.ubound(pk, b, x, UB_DEPTH);
            if s.a == x && int_bits(b, s.b) == Some(1u64) && hx.is_some() && hx.unwrap() < width_mask(
                b.type_of(x),
                pk.ptr_bytes,
            ) {
                return Some(neg as u64);
            }
        }
        if is_op(b, x, O_ZEXT) && is_op(b, b.insts[x as usize].a, O_SUB) {
            let d = b.insts[b.insts[x as usize].a as usize];
            let lo = self.lbound(pk, b, d.a, UB_DEPTH);
            if int_bits(b, d.b) == Some(1u64) && lo.is_some() && lo.unwrap() >= 1 {
                let z = Inst { op: O_ZEXT, ty: b.type_of(x), aux: 0, a: d.a, b: VNONE, c: VNONE };
                if let Some(zv) = self.pure.get(&value_hash(b, z)) {
                    if same_value(b, b.insts[(*zv) as usize], z) && self.below(*zv, y) {
                        return Some((!neg) as u64);
                    }
                }
            }
        }
        if is_op(b, x, O_ZEXT) && (b.insts[x as usize].a & VFLAG) == 0 {
            let a = b.insts[x as usize].a;
            let tr = Inst { op: O_TRUNC, ty: b.type_of(a), aux: 0, a: y, b: VNONE, c: VNONE };
            if let Some(tv) = self.pure.get(&value_hash(b, tr)) {
                if same_value(b, b.insts[(*tv) as usize], tr) && self.below(a, *tv) {
                    return Some((!neg) as u64);
                }
            }
        }
        if is_op(b, y, O_SUB) && b.insts[y as usize].a == x {
            let w = b.insts[y as usize].b;
            let le = switch self.rel.get(&rel_key(x, w)) {
                Some(r) => *r == 0,
                None => false,
            };
            if le || self.below(w, x) || self.ubound(pk, b, w, UB_DEPTH).is_some_and(
                |uw| self.lbound(pk, b, x, UB_DEPTH).is_some_and(|lx| uw <= lx),
            ) {
                return Some(neg as u64);
            }
        }
        if (x & (VPARAM | VFLAG)) == 0 && !is_vec(b.type_of(x)) {
            let d = b.insts[x as usize];
            if d.op == O_SUB || d.op == O_SUBO && (d.aux & OV_SIGNED) == 0 {
                let da = self.val_known(d.a);
                let db = self.val_known(d.b);
                if da != VNONE && (da & (VPARAM | VFLAG)) == 0 {
                    let dt = b.insts[da as usize];
                    if dt.op == O_SUB || dt.op == O_SUBO && (dt.aux & OV_SIGNED) == 0 {
                        let base = self.val_known(dt.a);
                        if let Some(kv) = int_bits(b, dt.b) {
                            let km = kv & width_mask(dt.ty, pk.ptr_bytes);
                            if km >= 1 && (base == y || self.known_le(base, y) || self.le_holds(pk, b, base, y, 2)) {
                                if km == 1 && self.lt_holds(pk, b, db, base, 3) {
                                    return Some((!neg) as u64);
                                }
                                let base_ok = dt.op == O_SUBO && (switch self.cond.get(&((VFLAG | da) as u64)) {
                                    Some(f) => *f == 0,
                                    None => false,
                                }) || self.lbound(pk, b, base, UB_DEPTH).is_some_and(|lb| lb >= km);
                                if base_ok && self.le_holds(pk, b, db, da, 3) {
                                    return Some((!neg) as u64);
                                }
                            }
                        }
                    }
                }
                if db != VNONE && (db & (VPARAM | VFLAG)) == 0 && (da == y || self.known_le(da, y) || self.le_holds(
                    pk,
                    b,
                    da,
                    y,
                    2,
                )) {
                    let bt = b.insts[db as usize];
                    if (bt.op == O_ADD || bt.op == O_ADDO && (bt.aux & OV_SIGNED) == 0) && !is_vec(bt.ty) {
                        let m = width_mask(bt.ty, pk.ptr_bytes);
                        let (idx, one_ok) = if int_bits(b, bt.b).is_some_and(|kv| (*kv & m) == 1) {
                            (bt.a, true)
                        } else if int_bits(b, bt.a).is_some_and(|kv| (*kv & m) == 1) {
                            (bt.b, true)
                        } else {
                            (VNONE, false)
                        };
                        if one_ok && self.lt_holds(pk, b, idx, da, 3) {
                            return Some((!neg) as u64);
                        }
                    }
                }
            }
        }
        if is_op(b, y, O_SUB) && !is_vec(b.type_of(y)) {
            let d = b.insts[y as usize];
            if half_of(b, d.b, d.a) {
                if let Some(r) = self.rel.get(&rel_key(x, d.b)) {
                    if *r != 0 {
                        return Some((!neg) as u64);
                    }
                }
            }
        }
        if is_op(b, x, O_ADD) && !is_vec(b.type_of(x)) {
            let ad = b.insts[x as usize];
            let k = int_bits(b, ad.b);
            let w = type_bits(ad.ty, 8);
            if k.is_some() && k.unwrap() != 0 && 64 - k.unwrap().leading_zeros() as u32 < w {
                let s = 64 - k.unwrap().leading_zeros() as u32;
                let p = self.val_known(ad.a);
                if self.low_zeros(b, p, VNONE, 0, UB_DEPTH) >= s {
                    let mut ms: [Value; 3] = [y, VNONE, VNONE];
                    for q in 0..2usize {
                        if let Some(f) = self.ub.get(&(ast::pick(q == 0, UP_KEY, UP2_KEY) | p as u64)) {
                            ms[q + 1] = *f;
                        }
                    }
                    for q in 0..3usize {
                        let m = ms[q];
                        if m == VNONE {
                            continue;
                        }
                        let lt = switch self.rel.get(&rel_key(p, m)) {
                            Some(r) => *r != 0,
                            None => false,
                        };
                        let le = m == y || is_op(b, m, O_AND) && (b.insts[m as usize].a == y || b.insts[m as usize].b == y) || self.known_le(
                            m,
                            y,
                        );
                        if lt && le && self.low_zeros(b, m, VNONE, 0, UB_DEPTH) >= s {
                            return Some((!neg) as u64);
                        }
                    }
                }
            }
        }
        // Transitive upper-bound, midpoint, and overflow-free product/sum ordering proofs.
        let mut parts: [Value; 2] = [VNONE, VNONE];
        let np = max_parts(b, x, &mut parts);
        if np != 0 {
            let mut all = true;
            for q in 0..np as usize {
                all = all && (switch self.rel.get(&rel_key(parts[q], y)) {
                    Some(r) => *r != 0,
                    None => false,
                });
            }
            if all {
                return Some((!neg) as u64);
            }
        }
        for key in [UP_KEY, UP2_KEY] {
            if let Some(f) = self.ub.get(&(key | x as u64)) {
                let (pw, sw) = self.at_most_of(pk, b, *f);
                if self.below(*f, y) || pw != VNONE && (self.below(pw, y) || sw && self.known_le(pw, y)) {
                    return Some((!neg) as u64);
                }
            }
        }
        if is_op(b, x, O_ZEXT) || is_op(b, x, O_SEXT) {
            let e = b.insts[x as usize];
            for key in [UP_KEY, UP2_KEY] {
                if let Some(f) = self.ub.get(&(key | e.a as u64)) {
                    let n = *f;
                    let lt = switch self.rel.get(&rel_key(e.a, n)) {
                        Some(r) => *r != 0,
                        None => false,
                    };
                    let w = Inst { op: e.op, ty: e.ty, aux: 0, a: n, b: VNONE, c: VNONE };
                    if lt {
                        if let Some(z) = self.pure.get(&value_hash(b, w)) {
                            if same_value(b, b.insts[(*z) as usize], w) && self.known_le(*z, y) {
                                return Some((!neg) as u64);
                            }
                        }
                    }
                }
            }
        }
        if is_op(b, x, O_ADD) {
            let ad = b.insts[x as usize];
            for side in 0..2u32 {
                let l = ast::pick(side == 0, ad.a, ad.b);
                let hi = mid_top(b, x, l);
                let holds = hi != VNONE && (switch self.rel.get(&rel_key(l, hi)) {
                    Some(r) => *r != 0,
                    None => false,
                });
                if holds && self.known_le(hi, y) {
                    return Some((!neg) as u64);
                }
            }
        }
        let (l0, l1) = half_sum(b, x);
        if l0 != VNONE && b.type_of(x) != T_I128 {
            let m = width_mask(b.type_of(x), pk.ptr_bytes);
            let u0 = self.ubound(pk, b, l0, UB_DEPTH);
            let u1 = self.ubound(pk, b, l1, UB_DEPTH);
            let fits = u0.is_some() && u1.is_some() && u0.unwrap() <= m - u1.unwrap();
            if fits && (self.below(l0, l1) && self.known_le(l1, y) || self.below(l1, l0) && self.known_le(l0, y)) {
                return Some((!neg) as u64);
            }
        }
        if (x & (VPARAM | VFLAG)) == 0 && as_plain(b.insts[x as usize]).op == O_ADD && (b.insts[x as usize].aux & OV_SIGNED) == 0 && !is_vec(
            b.insts[x as usize].ty,
        ) {
            let ad = as_plain(b.insts[x as usize]);
            for side in 0..2u32 {
                let (mv, z) = ast::pick(side == 0, (ad.a, ad.b), (ad.b, ad.a));
                if (mv & (VPARAM | VFLAG)) != 0 || as_plain(b.insts[mv as usize]).op != O_MUL || (b.insts[mv as usize].aux & OV_SIGNED) != 0 {
                    continue;
                }
                let mt = b.insts[mv as usize];
                for fs in 0..2u32 {
                    let (q, w) = ast::pick(fs == 0, (mt.a, mt.b), (mt.b, mt.a));
                    if !self.below(z, w) {
                        continue;
                    }
                    for key in [UP_KEY, UP2_KEY] {
                        if let Some(f) = self.ub.get(&(key | q as u64)) {
                            if self.below(q, *f) && self.product_le(pk, b, w, *f, y) {
                                return Some((!neg) as u64);
                            }
                        }
                    }
                }
            }
            for side in 0..2u32 {
                let (a0, b0) = ast::pick(side == 0, (ad.a, ad.b), (ad.b, ad.a));
                let mut u2s: [Value; 3] = [VNONE, VNONE, VNONE];
                let mut nu2: usize = 0;
                if let Some(f) = self.ub.get(&(UP_KEY | b0 as u64)) {
                    u2s[0] = *f;
                    nu2 = 1;
                }
                if let Some(f) = self.ub.get(&(UP2_KEY | b0 as u64)) {
                    u2s[nu2] = *f;
                    nu2 += 1;
                }
                if (self.ub_tags & UB_PLAIN_TAG) != 0 && (self.ub_bloom & bloom_bit(b0)) != 0 {
                    if let Some(f) = self.ub.get(&(b0 as u64)) {
                        u2s[nu2] = *f >> 1;
                        nu2 += 1;
                    }
                }
                if nu2 == 0 {
                    continue;
                }
                let n2 = nu2.min(3);
                for key in [UP_KEY, UP2_KEY] {
                    if let Some(u1) = self.ub.get(&(key | a0 as u64)) {
                        if !self.below(a0, *u1) {
                            continue;
                        }
                        for qi in 0..n2 {
                            if self.sum_le(pk, b, *u1, u2s[qi], y) {
                                return Some((!neg) as u64);
                            }
                        }
                    }
                }
            }
        }
        let lo = self.lbound(pk, b, y, UB_DEPTH);
        if is_op(b, x, O_ADD) {
            let ad = b.insts[x as usize];
            let k = int_bits(b, ad.b);
            let m = width_mask(ad.ty, pk.ptr_bytes);
            let mut ws: [Value; 3] = [y, VNONE, VNONE];
            for q in 0..2usize {
                if let Some(f) = self.ub.get(&(ast::pick(q == 0, UP_KEY, UP2_KEY) | y as u64)) {
                    if self.known_le(*f, y) {
                        ws[q + 1] = *f;
                    }
                }
            }
            for q in 0..3usize {
                let w = ws[q];
                if w == VNONE || k.is_none() || (k.unwrap() & m) == 0 {
                    continue;
                }
                let lw = ast::pick(q == 0, lo, self.lbound(pk, b, w, UB_DEPTH));
                if lw.is_none() || lw.unwrap() < (k.unwrap() & m) {
                    continue;
                }
                let s = Inst { op: O_SUB, ty: ad.ty, aux: 0, a: w, b: ad.b, c: VNONE };
                if let Some(z) = self.pure.get(&value_hash(b, s)) {
                    if same_value(b, as_plain(b.insts[(*z) as usize]), s) {
                        if let Some(r) = self.rel.get(&rel_key(ad.a, *z)) {
                            if *r != 0 {
                                return Some((!neg) as u64);
                            }
                        }
                    }
                }
            }
        }
        // Interval separation, select-arm recursion, and constant-offset fallback.
        if lo.is_some() && lo.unwrap() != 0 {
            let hi = self.ubound(pk, b, x, UB_DEPTH);
            if hi.is_some() && hi.unwrap() < lo.unwrap() || is_op(b, x, O_UREM) && b.insts[x as usize].b == y {
                return Some((!neg) as u64);
            }
        }
        let hy = self.ubound(pk, b, y, UB_DEPTH);
        if hy.is_some() {
            let lx = self.lbound(pk, b, x, UB_DEPTH);
            if lx.is_some() && lx.unwrap() >= hy.unwrap() {
                return Some(neg as u64);
            }
        }
        let (ma, mb) = extreme_arms(b, x, false);
        if ma != VNONE && self.srange(pk, b, ma, UB_DEPTH).unwrap_or((-1, 0)).0 >= 0 && self.srange(pk, b, mb, UB_DEPTH).unwrap_or(
            (-1, 0),
        ).0 >= 0 {
            for v in [ma, mb] {
                if self.below(v, y) || self.offset_order(pk, b, v, y) == Some(true) {
                    return Some((!neg) as u64);
                }
            }
        }
        if self.arms_below(pk, b, x, y, MIN_DEPTH) {
            return Some((!neg) as u64);
        }
        return switch self.offset_order(pk, b, x, y) {
            Some(lt) => Some((lt != neg) as u64),
            None => None,
        };
    }

    fn arms_below(self: &Self, pk: &Package, b: &Body, x: Value, y: Value, depth: u32) bool {
        if depth == 0 || x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !is_op(b, x, O_SELECT) || is_vec(b.type_of(x)) {
            return false;
        }
        let t = b.insts[x as usize];
        let lo = self.lbound(pk, b, y, UB_DEPTH);
        for side in 0..2u32 {
            let a = ast::pick(side == 0, t.b, t.c);
            let k = int_bits(b, a);
            let ok = self.below(a, y) || k.is_some() && lo.is_some() && (k.unwrap() & width_mask(
                b.type_of(a),
                pk.ptr_bytes,
            )) < lo.unwrap() || self.arms_below(pk, b, a, y, depth - 1);
            if !ok {
                return false;
            }
        }
        return true;
    }

    pub(module) fn offset_order(self: &Self, pk: &Package, b: &Body, x: Value, y: Value) Option<bool> {
        let ty = b.type_of(x);
        if ty < T_I8 || ty > T_I64 || ((x | y) & VFLAG) != 0 {
            return None;
        }
        let (xa, dx) = self.offset_form(pk, b, x);
        let (ya, dy) = self.offset_form(pk, b, y);
        let has_up = self.ub_has(UP_KEY | UP2_KEY);
        if !has_up && self.rel.len() == 0 {
            if xa == ya {
                return Some(dx < dy);
            }
            return None;
        }
        if !has_up || (self.ub_bloom & (bloom_bit(xa) | bloom_bit(ya))) == 0 {
            if dx < dy {
                if xa == ya || self.below(xa, ya) || self.known_le(xa, ya) {
                    return Some(true);
                }
            } else if dx == dy {
                if xa != ya && self.below(xa, ya) {
                    return Some(true);
                }
            }
            if dy <= dx {
                if ya == xa || self.below(ya, xa) || self.known_le(ya, xa) {
                    return Some(false);
                }
            } else if dy as i128 == dx as i128 + 1 {
                if ya != xa && self.below(ya, xa) {
                    return Some(false);
                }
            }
            return None;
        }
        let mut ux: [(Value, i64); 3] = [(VNONE, 0); 3];
        let nx = self.uppers(pk, b, xa, &mut ux);
        for q in 0..nx {
            let (u, d) = ux[q];
            let s: i128 = d as i128 + dx;
            if s < dy {
                if u == ya || self.below(u, ya) || self.known_le(u, ya) {
                    return Some(true);
                }
            } else if s == dy {
                if u != ya && self.below(u, ya) {
                    return Some(true);
                }
            }
        }
        let mut uy: [(Value, i64); 3] = [(VNONE, 0); 3];
        let ny = self.uppers(pk, b, ya, &mut uy);
        for q in 0..ny {
            let (u, d) = uy[q];
            let s: i128 = d as i128 + dy;
            if s <= dx {
                if u == xa || self.below(u, xa) || self.known_le(u, xa) {
                    return Some(false);
                }
            } else if s == dx as i128 + 1 {
                if u != xa && self.below(u, xa) {
                    return Some(false);
                }
            }
        }
        return None;
    }

    @always_inline
    fn offset_form(self: &Self, pk: &Package, b: &Body, v: Value) (Value, i64) {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (v, 0);
        }
        let t = b.insts[v as usize];
        if t.op != O_ADD && t.op != O_SUB && t.op != O_ADDO && t.op != O_SUBO {
            return (v, 0);
        }
        return self.offset_form_slow(pk, b, v);
    }

    @noinline
    fn offset_form_slow(self: &Self, pk: &Package, b: &Body, v: Value) (Value, i64) {
        if is_vec(b.type_of(v)) || b.type_of(v) == T_I128 {
            return (v, 0);
        }
        let t = b.insts[v as usize];
        let unsigned = (t.aux & OV_SIGNED) == 0;
        let sub = t.op == O_SUB || t.op == O_SUBO && unsigned;
        if !sub && t.op != O_ADD && !(t.op == O_ADDO && unsigned) || (t.a & VFLAG) != 0 || int_bits(b, t.a).is_some() {
            return (v, 0);
        }
        let kb = int_bits(b, t.b);
        if kb.is_none() {
            return (v, 0);
        }
        let m = width_mask(t.ty, pk.ptr_bytes);
        let mut k = kb.unwrap() & m;
        let mut down = sub;
        if k > m >> 1 {
            k = m - k + 1;
            down = !down;
        }
        if k == 0 || k > 1u64 << 62 {
            return (v, 0);
        }
        let exact = if down {
            let lo = self.lbound(pk, b, t.a, UB_DEPTH);
            let hi = self.ubound(pk, b, v, UB_DEPTH);
            lo.is_some() && lo.unwrap() >= k || hi.is_some() && hi.unwrap() <= m - k
        } else {
            let lo = self.lbound(pk, b, v, UB_DEPTH);
            self.room(pk, b, t.a, ROOM_DEPTH) >= k || lo.is_some() && lo.unwrap() >= k
        };
        return ast::pick(exact, (t.a, ast::pick(down, -(k as i64), k as i64)), (v, 0i64));
    }

    fn uppers(self: &Self, pk: &Package, b: &Body, a: Value, out: &mut [(Value, i64); 3]) usize {
        out[0] = (a, 0);
        if a == VNONE || (a & VFLAG) != 0 || !self.ub_has(UP_KEY | UP2_KEY) || (self.ub_bloom & bloom_bit(a)) == 0 {
            return 1;
        }
        return self.uppers_slow(pk, b, a, out);
    }

    @noinline
    fn uppers_slow(self: &Self, pk: &Package, b: &Body, a: Value, out: &mut [(Value, i64); 3]) usize {
        let mut n: usize = 1;
        for key in [UP_KEY, UP2_KEY] {
            if let Some(f) = self.ub.get(&(key | a as u64)) {
                if *f == a || (*f & VFLAG) != 0 || b.type_of(*f) != b.type_of(a) {
                    continue;
                }
                let (u, d) = self.offset_form(pk, b, *f);
                out[n] = (u, d - self.below(a, *f) as i64);
                n += 1;
            }
        }
        return n;
    }

    pub(module) fn room(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32) u64 {
        return self.room_in(pk, b, v, depth, NONE);
    }

    fn room_in(self: &Self, pk: &Package, b: &Body, v0: Value, depth: u32, dom_k: u32) u64 {
        let v = self.val_known(v0);
        if v == VNONE || (v & VFLAG) != 0 || !is_int(b.type_of(v)) || is_vec(b.type_of(v)) || b.type_of(v) == T_I128 {
            return 0;
        }
        let m = width_mask(b.type_of(v), pk.ptr_bytes);
        if let Some(kc) = int_bits(b, v) {
            return m - (kc & m);
        }
        let mut dk = dom_k;
        if dk != NONE {
            let db = self.def_blk(v);
            if db != NONE && db != dk && self.dominates(db, dk) {
                dk = NONE;
            }
        }
        let mut best: u64 = 0;
        if dk == NONE {
            if let Some(u) = self.ubound(pk, b, v, UB_DEPTH) {
                best = m - u.min(m);
            }
            if self.ub_has(ROOM_KEY) {
                if let Some(rk) = self.ub.get(&(ROOM_KEY | v as u64)) {
                    best = best.max(((*rk) as u64).min(m));
                }
            }
        }
        if depth == 0 {
            return best;
        }
        if dk == NONE && (self.ub_bloom & bloom_bit(v)) != 0 && self.ub_has(UP_KEY | UP2_KEY) {
            for key in [UP_KEY, UP2_KEY] {
                if let Some(f) = self.ub.get(&(key | v as u64)) {
                    if *f != v && (*f & VFLAG) == 0 && b.type_of(*f) == b.type_of(v) {
                        let r = self.room_in(pk, b, *f, depth - 1, NONE).saturating_add(self.below(v, *f) as u64).min(m);
                        best = best.max(r);
                    }
                }
            }
        }
        if (v & VPARAM) == 0 {
            let t = b.insts[v as usize];
            if t.op == O_AND {
                best = best.max(self.room_in(pk, b, t.a, depth - 1, dk));
                best = best.max(self.room_in(pk, b, t.b, depth - 1, dk));
            } else if t.op == O_SUB || t.op == O_SUBO && (t.aux & OV_SIGNED) == 0 {
                if dk == NONE {
                    let k = int_bits(b, t.b);
                    if k.is_some() && (k.unwrap() & m) <= m >> 1 && (t.a & VFLAG) == 0 {
                        let lo = self.lbound(pk, b, t.a, UB_DEPTH);
                        if lo.is_some() && lo.unwrap() >= (k.unwrap() & m) {
                            best = best.max(
                                self.room_in(pk, b, t.a, depth - 1, NONE).saturating_add(k.unwrap() & m).min(m),
                            );
                        }
                    }
                }
            }
        } else {
            let pi = (v & ~VPARAM) as usize;
            if pi < self.pblock.len() {
                let bk = self.pblock[pi];
                if bk != 0 && bk != NONE && (dk == NONE || self.dominates(bk, dk)) {
                    let ps = b.blocks[bk as usize].param_start;
                    let q = pi as u32 - ps;
                    let mut pe = PredEdges::new(self, bk);
                    let mut phi_min = m;
                    let mut saw = false;
                    while pe.next(self, b, bk) {
                        if q >= b.edge_nargs(pe.ed) {
                            phi_min = 0;
                            break;
                        }
                        let arg = self.val_known(b.edge_arg(pe.ed, q));
                        if arg == v {
                            continue;
                        }
                        saw = true;
                        let r = self.room_in(pk, b, arg, depth - 1, bk);
                        if r < phi_min {
                            phi_min = r;
                            if phi_min == 0 {
                                break;
                            }
                        }
                    }
                    if saw {
                        best = best.max(phi_min);
                    }
                }
            }
        }
        return best;
    }
}
