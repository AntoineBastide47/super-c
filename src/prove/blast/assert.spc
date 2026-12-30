// Bit-blaster assertion encoding, model verification, simulation, and lemmas.
import prove::blast::core as *;
import prove::blast::build as *;
import prove::terms as *;
import std::simd;

extend Blaster {
    pub(package) fn assert(self: &mut Self, tm: &Terms, t: u32, pos: bool) bool {
        if self.bits {
            let (t1, p1) = Blaster::peel_not(tm, t, pos);
            let x = tm.at(t1);
            if Blaster::is_cmp(tm, &x) && (x.op == T_EQ || x.op == T_NE) {
                let is_eq = x.op == T_EQ && p1 || x.op == T_NE && !p1;
                return if is_eq {
                    self.assert_eq_int(tm, x.a, x.b)
                } else {
                    self.assert_ne_int(tm, x.a, x.b)
                };
            }
        }
        let l = self.form(tm, t);
        if l == NONE {
            return false;
        }
        self.cnf.push_unit(l ^ (!pos) as u32);
        return self.ok;
    }

    pub(package) fn assert_guarded(self: &mut Self, tm: &Terms, t: u32, pos: bool) u32 {
        let l = self.form(tm, t);
        if l == NONE {
            return NONE;
        }
        let act = self.fresh();
        self.cnf.push_binary(act ^ 1, l ^ (!pos) as u32);
        if !self.ok {
            return NONE;
        }
        return act;
    }

    /// Asserts theory literals in bit-blasting mode: tightens fixed-width leaf bit-domains, aliases
    /// equated leaves acyclically (blasting expressions before re-checking `!vk.contains_key(leaf)`),
    /// and marks every contributing literal `BLIT_FIXED` so UNSAT core extraction retains it.
    pub(package) fn assert_tlits(self: &mut Self, tm: &Terms, lits: &Vector<u64>) bool {
        self.blit_span.clear_copy();
        self.blit_span.resize_default(lits.len());
        if self.bits {
            // Phase 1: fixed-point propagation of leaf-to-constant integer equalities.
            let mut kv = self.take_v();
            let max_passes = lits.len().min(16);
            let mut unsat = false;
            for _pass in 0..max_passes {
                let mut changed = false;
                for j in 0..lits.len() {
                    let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                    if a == NONE || !is_eq {
                        continue;
                    }
                    let la = Blaster::is_leaf(tm.at(a).op);
                    let lb = Blaster::is_leaf(tm.at(b).op);
                    let mut st: u8 = 0;
                    if la && self.const_bits(tm, b, &mut kv) {
                        st = self.fix_leaf(tm, a, &kv);
                    } else if lb && self.const_bits(tm, a, &mut kv) {
                        st = self.fix_leaf(tm, b, &kv);
                    } else if tm.at(a).op == T_INT && tm.at(b).op == T_INT {
                        if tm.at(a).k_ix != tm.at(b).k_ix && tm.num_at(a) != tm.num_at(b) {
                            self.cnf.push_unit(L_FALSE);
                            st = 2;
                        }
                    }
                    if !self.ok || st == 3 {
                        self.put_v(kv);
                        return false;
                    }
                    if st == 2 {
                        self.blit_span.set(j, BLIT_FIXED);
                        unsat = true;
                        break;
                    }
                    if st == 1 {
                        self.blit_span.set(j, BLIT_FIXED);
                        changed = true;
                    }
                }
                if unsat || !changed {
                    break;
                }
            }
            self.put_v(kv);
            if unsat {
                return self.ok;
            }
            // Phase 2: harvest per-leaf interval bounds (`[lo, hi]`) and known-bit masks (`m0`/`m1`)
            // from asserted inequalities, modular masks, and bit-test literals.
            let mut bd_v = self.take_v();
            let mut bd_has_lo = self.take_v();
            let mut bd_has_hi = self.take_v();
            let mut bd_lo_j = self.take_v();
            let mut bd_hi_j = self.take_v();
            let mut bd_lo = replace(&mut self.s_bd_lo, Vector::<u64>::new());
            let mut bd_hi = replace(&mut self.s_bd_hi, Vector::<u64>::new());
            let mut bd_m0 = replace(&mut self.s_bd_m0, Vector::<u64>::new());
            let mut bd_m1 = replace(&mut self.s_bd_m1, Vector::<u64>::new());
            bd_lo.clear_copy();
            bd_hi.clear_copy();
            bd_m0.clear_copy();
            bd_m1.clear_copy();
            let mut bd_mj_v = self.take_v();
            let mut bd_mj_j = self.take_v();
            for j in 0..lits.len() {
                let l = lits[j];
                let (ea, eb, is_eq) = Blaster::decode_int_eq(tm, l);
                if ea != NONE && is_eq {
                    let (op_t, c_t) = if tm.ref_at(eb).op == T_INT {
                        (ea, eb)
                    } else if tm.ref_at(ea).op == T_INT {
                        (eb, ea)
                    } else {
                        (NONE, NONE)
                    };
                    if op_t != NONE {
                        let ox = tm.at(op_t);
                        if (ox.op == T_BAND || ox.op == T_BOR) && !exact_w(ox.w) && ox.w <= 64 {
                            let (v, k_t) = if tm.ref_at(ox.b).op == T_INT {
                                (ox.a, ox.b)
                            } else if tm.ref_at(ox.a).op == T_INT {
                                (ox.b, ox.a)
                            } else {
                                (NONE, NONE)
                            };
                            if v != NONE {
                                let xv = tm.at(v);
                                if Blaster::is_leaf(xv.op) && !exact_w(xv.w) && xv.w == ox.w && xv.sg == ox.sg {
                                    let wm = width_mask(xv.w);
                                    let km = bits_of(tm.num_at(k_t), xv.w) & wm;
                                    let cm = bits_of(tm.num_at(c_t), xv.w) & wm;
                                    let mut m0: u64 = 0;
                                    let mut m1: u64 = 0;
                                    let mut bad_mask = false;
                                    if ox.op == T_BAND {
                                        if (cm & ~km & wm) != 0 {
                                            bad_mask = true;
                                        } else {
                                            m1 = km & cm;
                                            m0 = km & ~cm & wm;
                                        }
                                    } else if (cm & km) != km {
                                        bad_mask = true;
                                    } else {
                                        let free_k = ~km & wm;
                                        m1 = free_k & cm;
                                        m0 = free_k & ~cm & wm;
                                    }
                                    if bad_mask {
                                        self.cnf.push_unit(L_FALSE);
                                        self.blit_span.set(j, BLIT_FIXED);
                                        self.put_bd_scratch(
                                            bd_lo,
                                            bd_hi,
                                            bd_m0,
                                            bd_m1,
                                            bd_mj_j,
                                            bd_mj_v,
                                            bd_hi_j,
                                            bd_lo_j,
                                            bd_has_hi,
                                            bd_has_lo,
                                            bd_v,
                                        );
                                        return self.ok;
                                    }
                                    if (m0 | m1) != 0 {
                                        let n = self.nat_of(tm, v);
                                        if !self.ok {
                                            self.put_bd_scratch(
                                                bd_lo,
                                                bd_hi,
                                                bd_m0,
                                                bd_m1,
                                                bd_mj_j,
                                                bd_mj_v,
                                                bd_hi_j,
                                                bd_lo_j,
                                                bd_has_hi,
                                                bd_has_lo,
                                                bd_v,
                                            );
                                            return false;
                                        }
                                        if !self.vk.contains_key(&(v as u64 << 16 | n as u64)) {
                                            let mut fi = NONE;
                                            for ui in 0..bd_v.len() {
                                                if bd_v[ui] == v {
                                                    fi = ui as u32;
                                                    break;
                                                }
                                            }
                                            if fi == NONE {
                                                fi = bd_v.len() as u32;
                                                bd_v.push(v);
                                                bd_has_lo.push(0);
                                                bd_has_hi.push(0);
                                                bd_lo_j.push(NONE);
                                                bd_hi_j.push(NONE);
                                                bd_lo.push(0);
                                                bd_hi.push(0);
                                                bd_m0.push(m0);
                                                bd_m1.push(m1);
                                            } else {
                                                let u = fi as usize;
                                                bd_m0.set(u, bd_m0[u] | m0);
                                                bd_m1.set(u, bd_m1[u] | m1);
                                            }
                                            bd_mj_v.push(fi);
                                            bd_mj_j.push(j as u32);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                let t0 = (l >> 3) as u32;
                let sel = l >> 1 & 3;
                let pos0 = (l & 1) != 0;
                let mut v = NONE;
                let mut kt = NONE;
                let mut is_hi = false;
                let mut strict = false;
                if sel == SEL_ATOM {
                    let (t, pos) = Blaster::peel_not(tm, t0, pos0);
                    let x = tm.at(t);
                    if x.op == T_LT || x.op == T_LE {
                        if pos {
                            if tm.ref_at(x.b).op == T_INT {
                                v = x.a;
                                kt = x.b;
                                is_hi = true;
                                strict = x.op == T_LT;
                            } else if tm.ref_at(x.a).op == T_INT {
                                v = x.b;
                                kt = x.a;
                                is_hi = false;
                                strict = x.op == T_LT;
                            }
                        } else if tm.ref_at(x.a).op == T_INT {
                            v = x.b;
                            kt = x.a;
                            is_hi = true;
                            strict = x.op == T_LE;
                        } else if tm.ref_at(x.b).op == T_INT {
                            v = x.a;
                            kt = x.b;
                            is_hi = false;
                            strict = x.op == T_LE;
                        }
                    }
                } else if sel == SEL_LT && pos0 {
                    let x = tm.at(t0);
                    if tm.ref_at(x.b).op == T_INT {
                        v = x.a;
                        kt = x.b;
                        is_hi = true;
                        strict = true;
                    } else if tm.ref_at(x.a).op == T_INT {
                        v = x.b;
                        kt = x.a;
                        is_hi = false;
                        strict = true;
                    }
                } else if sel == SEL_GT && pos0 {
                    let x = tm.at(t0);
                    if tm.ref_at(x.a).op == T_INT {
                        v = x.b;
                        kt = x.a;
                        is_hi = true;
                        strict = true;
                    } else if tm.ref_at(x.b).op == T_INT {
                        v = x.a;
                        kt = x.b;
                        is_hi = false;
                        strict = true;
                    }
                }
                if v == NONE {
                    continue;
                }
                let xv = tm.at(v);
                if !Blaster::is_leaf(xv.op) || exact_w(xv.w) || xv.w > 64 {
                    continue;
                }
                let kn = tm.num_at(kt);
                let mut bound_bits: u64 = 0;
                let mut ok_b = false;
                if !xv.sg {
                    let b_n = if is_hi {
                        if strict {
                            if kn.is_negative() || kn.is_zero() {
                                continue;
                            }
                            kn - Num::one()
                        } else {
                            kn
                        }
                    } else if strict {
                        kn + Num::one()
                    } else {
                        kn
                    };
                    if !b_n.is_negative() && !(u64_val(width_mask(xv.w)) < b_n) {
                        bound_bits = bits_of(b_n, 64);
                        ok_b = true;
                    }
                } else {
                    let (tlo, thi) = Terms::range(xv.w, true);
                    let b_n = if is_hi {
                        if strict {
                            kn - Num::one()
                        } else {
                            kn
                        }
                    } else if strict {
                        kn + Num::one()
                    } else {
                        kn
                    };
                    if !(b_n < tlo) && !(thi < b_n) && fits_i64(&b_n) {
                        bound_bits = b_n.to_i64() as u64;
                        ok_b = true;
                    }
                }
                if !ok_b {
                    continue;
                }
                let n = self.nat_of(tm, v);
                if !self.ok {
                    self.put_bd_scratch(
                        bd_lo,
                        bd_hi,
                        bd_m0,
                        bd_m1,
                        bd_mj_j,
                        bd_mj_v,
                        bd_hi_j,
                        bd_lo_j,
                        bd_has_hi,
                        bd_has_lo,
                        bd_v,
                    );
                    return false;
                }
                if self.vk.contains_key(&(v as u64 << 16 | n as u64)) {
                    continue;
                }
                let mut fi = NONE;
                for ui in 0..bd_v.len() {
                    if bd_v[ui] == v {
                        fi = ui as u32;
                        break;
                    }
                }
                if fi == NONE {
                    fi = bd_v.len() as u32;
                    bd_v.push(v);
                    bd_has_lo.push(0);
                    bd_has_hi.push(0);
                    bd_lo_j.push(NONE);
                    bd_hi_j.push(NONE);
                    bd_lo.push(0);
                    bd_hi.push(0);
                    bd_m0.push(0);
                    bd_m1.push(0);
                }
                let u = fi as usize;
                if is_hi {
                    let better = if bd_has_hi[u] == 0 {
                        true
                    } else if xv.sg {
                        bound_bits as i64 < bd_hi[u] as i64
                    } else {
                        bound_bits < bd_hi[u]
                    };
                    if better {
                        bd_has_hi.set(u, 1);
                        bd_hi.set(u, bound_bits);
                        bd_hi_j.set(u, j as u32);
                    }
                } else {
                    let better = if bd_has_lo[u] == 0 {
                        true
                    } else if xv.sg {
                        bound_bits as i64 > bd_lo[u] as i64
                    } else {
                        bound_bits > bd_lo[u]
                    };
                    if better {
                        bd_has_lo.set(u, 1);
                        bd_lo.set(u, bound_bits);
                        bd_lo_j.set(u, j as u32);
                    }
                }
            }
            // Phase 3: freeze known high/low bits on each bounded leaf and mark contributing literals `BLIT_FIXED`.
            for u in 0..bd_v.len() {
                let v = bd_v[u];
                let xv = tm.at(v);
                let w = xv.w as u32;
                let wm = width_mask(xv.w);
                let hlo = bd_has_lo[u] != 0;
                let hhi = bd_has_hi[u] != 0;
                let mut m0 = bd_m0[u];
                let mut m1 = bd_m1[u];
                let mut use_lo = false;
                let mut use_hi = false;
                if !xv.sg {
                    let lo_u = pick(hlo, bd_lo[u], 0u64);
                    let hi_u = pick(hhi, bd_hi[u], wm);
                    if hlo && hhi && lo_u > hi_u {
                        self.cnf.push_unit(L_FALSE);
                        self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                        self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                        self.put_bd_scratch(
                            bd_lo,
                            bd_hi,
                            bd_m0,
                            bd_m1,
                            bd_mj_j,
                            bd_mj_v,
                            bd_hi_j,
                            bd_lo_j,
                            bd_has_hi,
                            bd_has_lo,
                            bd_v,
                        );
                        return self.ok;
                    }
                    let diff = lo_u ^ hi_u;
                    let ab: u32 = if diff == 0 {
                        0u32
                    } else {
                        64u32 - diff.leading_zeros() as u32
                    };
                    if ab < w {
                        let hi_mask = wm & ~if ab == 0 {
                            0u64
                        } else {
                            (1u64 << ab as u64) - 1
                        };
                        m1 |= hi_mask & lo_u;
                        m0 |= hi_mask & ~lo_u;
                        if hlo && lo_u != 0 {
                            use_lo = true;
                        }
                        if hhi && hi_u != wm {
                            use_hi = true;
                        }
                    }
                } else {
                    let lo_s = bd_lo[u] as i64;
                    let hi_s = bd_hi[u] as i64;
                    if hlo && hhi && lo_s > hi_s {
                        self.cnf.push_unit(L_FALSE);
                        self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                        self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                        self.put_bd_scratch(
                            bd_lo,
                            bd_hi,
                            bd_m0,
                            bd_m1,
                            bd_mj_j,
                            bd_mj_v,
                            bd_hi_j,
                            bd_lo_j,
                            bd_has_hi,
                            bd_has_lo,
                            bd_v,
                        );
                        return self.ok;
                    }
                    let sbit = 1u64 << (w - 1) as u64;
                    if hlo && lo_s >= 0 {
                        m0 |= sbit;
                        use_lo = true;
                    }
                    if hhi && hi_s < 0 {
                        m1 |= sbit;
                        use_hi = true;
                    }
                    if hlo && hhi && lo_s >= 0 == hi_s >= 0 {
                        let diff = (bd_lo[u] ^ bd_hi[u]) & wm;
                        let ab: u32 = if diff == 0 {
                            0u32
                        } else {
                            64u32 - diff.leading_zeros() as u32
                        };
                        if ab < w {
                            let hi_mask = wm & ~if ab == 0 {
                                0u64
                            } else {
                                (1u64 << ab as u64) - 1
                            };
                            m1 |= hi_mask & bd_lo[u];
                            m0 |= hi_mask & ~bd_lo[u];
                            use_lo = true;
                            use_hi = true;
                        }
                    }
                }
                if (m0 & m1) != 0 {
                    self.cnf.push_unit(L_FALSE);
                    if use_lo {
                        self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                    }
                    if use_hi {
                        self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                    }
                    for mi in 0..bd_mj_v.len() {
                        if bd_mj_v[mi] as usize == u {
                            self.blit_span.set(bd_mj_j[mi] as usize, BLIT_FIXED);
                        }
                    }
                    self.put_bd_scratch(
                        bd_lo,
                        bd_hi,
                        bd_m0,
                        bd_m1,
                        bd_mj_j,
                        bd_mj_v,
                        bd_hi_j,
                        bd_lo_j,
                        bd_has_hi,
                        bd_has_lo,
                        bd_v,
                    );
                    return self.ok;
                }
                if (m0 | m1) == 0 {
                    continue;
                }
                let n = self.nat_of(tm, v);
                if !self.ok {
                    self.put_bd_scratch(
                        bd_lo,
                        bd_hi,
                        bd_m0,
                        bd_m1,
                        bd_mj_j,
                        bd_mj_v,
                        bd_hi_j,
                        bd_lo_j,
                        bd_has_hi,
                        bd_has_lo,
                        bd_v,
                    );
                    return false;
                }
                let mut rv = self.take_v();
                rv.reserve(n as usize);
                for bi in 0..w {
                    let mask_b = 1u64 << bi as u64;
                    if (m0 & mask_b) != 0 {
                        rv.push(L_FALSE);
                    } else if (m1 & mask_b) != 0 {
                        rv.push(L_TRUE);
                    } else {
                        rv.push(self.fresh());
                    }
                }
                for _bi in w..n {
                    rv.push(L_FALSE);
                }
                self.keep(v, &rv);
                self.put_v(rv);
                self.leaves.push(v);
                if use_lo {
                    self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                }
                if use_hi {
                    self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                }
                for mi in 0..bd_mj_v.len() {
                    if bd_mj_v[mi] as usize == u {
                        self.blit_span.set(bd_mj_j[mi] as usize, BLIT_FIXED);
                    }
                }
            }
            self.put_bd_scratch(
                bd_lo,
                bd_hi,
                bd_m0,
                bd_m1,
                bd_mj_j,
                bd_mj_v,
                bd_hi_j,
                bd_lo_j,
                bd_has_hi,
                bd_has_lo,
                bd_v,
            );
            // Phase 4: unify equated leaf-to-leaf pairs (`a == b`) before building expression circuits.
            for j in 0..lits.len() {
                let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                if a == NONE || !is_eq || a == b {
                    continue;
                }
                let xa = tm.at(a);
                let xb = tm.at(b);
                if !Blaster::is_leaf(xa.op) || !Blaster::is_leaf(xb.op) {
                    continue;
                }
                if exact_w(xa.w) || exact_w(xb.w) {
                    continue;
                }
                if xa.w == xb.w && xa.sg == xb.sg {
                    let n = self.nat_of(tm, a);
                    let _ = self.nat_of(tm, b);
                    if !self.ok {
                        return false;
                    }
                    let ka = a as u64 << 16 | n as u64;
                    let kb = b as u64 << 16 | n as u64;
                    let sa = switch self.vk.get(&ka) {
                        Some(v) => *v,
                        None => NONE,
                    };
                    let sb = switch self.vk.get(&kb) {
                        Some(v) => *v,
                        None => NONE,
                    };
                    if sa == NONE && sb == NONE {
                        let mut r = self.take_v();
                        self.fresh_of(xa.w, xa.sg, &mut r);
                        self.keep(a, &r);
                        self.keep(b, &r);
                        self.put_v(r);
                        self.leaves.push(a);
                        self.blit_span.set(j, BLIT_FIXED);
                    } else if sa != NONE && sb == NONE {
                        self.alias_leaf(b, sa, n);
                        self.blit_span.set(j, BLIT_FIXED);
                    } else if sa == NONE && sb != NONE {
                        self.alias_leaf(a, sb, n);
                        self.blit_span.set(j, BLIT_FIXED);
                    }
                    continue;
                }
                let (wide_t, nar_t) = if xb.w < xa.w && (!xb.sg || xa.sg) {
                    (a, b)
                } else if xa.w < xb.w && (!xa.sg || xb.sg) {
                    (b, a)
                } else {
                    continue;
                };
                let xn = tm.at(nar_t);
                let nw = self.nat_of(tm, wide_t);
                let nn = self.nat_of(tm, nar_t);
                if !self.ok {
                    return false;
                }
                let kw = wide_t as u64 << 16 | nw as u64;
                if self.vk.contains_key(&kw) {
                    continue;
                }
                let kn = nar_t as u64 << 16 | nn as u64;
                let s0 = switch self.vk.get(&kn) {
                    Some(v) => *v,
                    None => {
                        let start = self.vecs.len() as u32;
                        let mut rn = self.take_v();
                        self.fresh_of(xn.w, xn.sg, &mut rn);
                        self.keep(nar_t, &rn);
                        self.put_v(rn);
                        self.leaves.push(nar_t);
                        start
                    },
                };
                let mut rw = self.take_v();
                for i in 0..nw {
                    rw.push(self.vecs[(s0 + i.min(nn - 1)) as usize]);
                }
                self.keep(wide_t, &rw);
                self.put_v(rw);
                self.blit_span.set(j, BLIT_FIXED);
            }
            // Phase 5: acyclic leaf-to-expression aliasing; blasts RHS first and checks `!vk.contains_key(leaf)`
            // so cyclic equalities never create self-referential gate graphs.
            let mut cand_leaves = self.take_v();
            for j in 0..lits.len() {
                if self.blit_span[j] == BLIT_FIXED {
                    continue;
                }
                let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                if a == NONE || !is_eq || a == b {
                    continue;
                }
                let xa = tm.at(a);
                let xb = tm.at(b);
                if exact_w(xa.w) || exact_w(xb.w) || xa.w > 64 || xa.w != xb.w || xa.sg != xb.sg {
                    continue;
                }
                let la = Blaster::is_leaf(xa.op);
                let lb = Blaster::is_leaf(xb.op);
                if la != lb {
                    let leaf = pick(la, a, b);
                    let xe = if la {
                        xb
                    } else {
                        xa
                    };
                    if xe.op != T_INT {
                        cand_leaves.push(leaf);
                    }
                }
            }
            let ncand = cand_leaves.len();
            for ap in 0..2u32 {
                if ncand == 0 {
                    break;
                }
                for j in 0..lits.len() {
                    if self.blit_span[j] == BLIT_FIXED {
                        continue;
                    }
                    let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                    if a == NONE || !is_eq || a == b {
                        continue;
                    }
                    let xa = tm.at(a);
                    let xb = tm.at(b);
                    if exact_w(xa.w) || exact_w(xb.w) || xa.w > 64 || xa.w != xb.w || xa.sg != xb.sg {
                        continue;
                    }
                    let la = Blaster::is_leaf(xa.op);
                    let lb = Blaster::is_leaf(xb.op);
                    if la == lb {
                        continue;
                    }
                    let (leaf, expr, xl, xe) = if la {
                        (a, b, xa, xb)
                    } else {
                        (b, a, xb, xa)
                    };
                    if xe.op == T_INT {
                        continue;
                    }
                    let nl = self.nat_of(tm, leaf);
                    let ne = self.nat_of(tm, expr);
                    if !self.ok {
                        self.put_v(cand_leaves);
                        return false;
                    }
                    let kl = leaf as u64 << 16 | nl as u64;
                    if self.vk.contains_key(&kl) {
                        continue;
                    }
                    if ap == 0 && !pooled(xe.op) {
                        let dep_a = xe.a != NONE && cand_leaves.contains(&xe.a);
                        let dep_b = !unary_op(xe.op) && xe.b != NONE && cand_leaves.contains(&xe.b);
                        if dep_a || dep_b {
                            continue;
                        }
                    }
                    if !self.run(tm, expr as u64 << 16 | ne as u64) {
                        self.put_v(cand_leaves);
                        return false;
                    }
                    if self.vk.contains_key(&kl) {
                        continue;
                    }
                    if let Some(se_p) = self.vk.get(&(expr as u64 << 16 | ne as u64)) {
                        let se = *se_p;
                        if ne == nl && (xl.sg || self.vecs[(se + ne - 1) as usize] == L_FALSE) {
                            self.alias_leaf(leaf, se, nl);
                            self.blit_span.set(j, BLIT_FIXED);
                        } else {
                            let mut rw = self.take_v();
                            if xl.sg {
                                for i in 0..nl {
                                    rw.push(self.vecs[(se + i.min(ne - 1)) as usize]);
                                }
                            } else {
                                let top = (nl - 1).min(ne);
                                for i in 0..top {
                                    rw.push(self.vecs[(se + i) as usize]);
                                }
                                let sign_e = self.vecs[(se + ne - 1) as usize];
                                if ne < nl - 1 && sign_e == L_FALSE {
                                    for _i in top..nl {
                                        rw.push(L_FALSE);
                                    }
                                } else {
                                    if ne < nl && sign_e != L_FALSE {
                                        rw.truncate_copy((ne - 1) as usize);
                                    }
                                    while rw.len() < nl as usize {
                                        rw.push(L_FALSE);
                                    }
                                }
                            }
                            self.keep(leaf, &rw);
                            self.put_v(rw);
                            self.blit_span.set(j, BLIT_FIXED);
                        }
                    }
                }
            }
            self.put_v(cand_leaves);
        }
        // Phase 6: emit CNF clauses for every remaining theory literal and record its clause span for core extraction.
        for j in 0..lits.len() {
            let l = lits[j];
            if self.bits {
                let (a, b, is_eq) = Blaster::decode_int_eq(tm, l);
                if a != NONE {
                    let ok = if is_eq {
                        self.assert_eq_int(tm, a, b)
                    } else {
                        self.assert_ne_int(tm, a, b)
                    };
                    if !ok {
                        return false;
                    }
                    if self.blit_span[j] != BLIT_FIXED {
                        self.blit_span.set(j, self.last_c0 as u64 << 32 | self.last_c1 as u64);
                    }
                    continue;
                }
            }
            let x = self.lit_for(tm, l);
            if x == NONE {
                return false;
            }
            let c0 = self.cnf.ends_len as u32 + 1;
            self.cnf.push_unit(x);
            let c1 = self.cnf.ends_len as u32 + 1;
            if self.blit_span[j] != BLIT_FIXED {
                self.blit_span.set(j, c0 as u64 << 32 | c1 as u64);
            }
        }
        return self.ok;
    }

    const fn decode_int_eq(tm: &Terms, l: u64) (u32, u32, bool) {
        if (l >> 1 & 3) != SEL_ATOM {
            return NONE, NONE, false;
        }
        let (t, pos) = Blaster::peel_not(tm, (l >> 3) as u32, (l & 1) != 0);
        let x = tm.at(t);
        if !Blaster::is_cmp(tm, &x) || x.op != T_EQ && x.op != T_NE {
            return NONE, NONE, false;
        }
        return x.a, x.b, x.op == T_EQ && pos || x.op == T_NE && !pos;
    }

    fn alias_leaf(self: &mut Self, dst: u32, src_start: u32, n: u32) {
        let mut r = self.take_v();
        for i in 0..n {
            r.push(self.vecs[(src_start + i) as usize]);
        }
        self.keep(dst, &r);
        self.put_v(r);
    }

    const fn peel_not(tm: &Terms, t0: u32, pos0: bool) (u32, bool) {
        let mut t = t0;
        let mut pos = pos0;
        for _ in 0..WORK_MAX {
            let x = tm.at(t);
            if x.op != T_NOT {
                break;
            }
            t = x.a;
            pos = !pos;
        }
        return (t, pos);
    }

    const fn is_leaf(op: u8) bool {
        if op == T_INT || op == T_ADD || op == T_SUB || op == T_MUL || op == T_NEG {
            return false;
        }
        if op == T_DIV || op == T_REM || op == T_BAND || op == T_BOR || op == T_BXOR {
            return false;
        }
        if op == T_SHL || op == T_SHR || op == T_BNOT || op == T_CAST || op == T_ORD || op == T_CLZ || float_op(op) {
            return false;
        }
        return true;
    }

    fn const_bits(self: &mut Self, tm: &Terms, t: u32, out: &mut Vector<u32>) bool {
        let x = tm.at(t);
        if x.op == T_INT {
            let n = self.nat_of(tm, t);
            if !self.ok {
                return false;
            }
            out.clear_copy();
            for i in 0..n {
                out.push(pick(num_bit(tm.num(&x), i), L_TRUE, L_FALSE));
            }
            return true;
        }
        if exact_w(x.w) {
            return false;
        }
        if !Blaster::is_leaf(x.op) {
            return false;
        }
        if let Some(n0) = self.nat.get(&t) {
            let n = *n0;
            if let Some(s0) = self.vk.get(&(t as u64 << 16 | n as u64)) {
                let s = (*s0) as usize;
                let n_u = n as usize;
                let vp = self.vecs.as_slice();
                let mut i: usize = 0;
                while i + 4 <= n_u {
                    if simd::reduce_max(simd::load::<u32, 4>(vp, s + i)) > L_FALSE {
                        return false;
                    }
                    i += 4;
                }
                while i < n_u {
                    if vp[s + i] > L_FALSE {
                        return false;
                    }
                    i += 1;
                }
                vec_prep_u32(out, n_u);
                simd_copy_u32(out.as_mut_slice(), vp[s..s + n_u]);
                return true;
            }
        }
        return false;
    }

    fn fix_leaf(self: &mut Self, tm: &Terms, leaf: u32, kv: &Vector<u32>) u8 {
        let x = tm.at(leaf);
        if exact_w(x.w) {
            self.ok = false;
            return 3;
        }
        let nl = self.nat_of(tm, leaf);
        if !self.ok {
            return 3;
        }
        let nr = kv.len() as u32;
        let sbit = kv[(nr - 1) as usize];
        let mut fits = x.sg || sbit == L_FALSE;
        if fits && nr > nl {
            for i in nl - 1..nr {
                if kv[i as usize] != sbit {
                    fits = false;
                    break;
                }
            }
        }
        if !fits {
            self.cnf.push_unit(L_FALSE);
            return 2;
        }
        let key = leaf as u64 << 16 | nl as u64;
        if let Some(s0) = self.vk.get(&key) {
            let s = *s0;
            for i in 0..nl {
                if self.vecs[(s + i) as usize] != kv[i.min(nr - 1) as usize] {
                    self.cnf.push_unit(L_FALSE);
                    return 2;
                }
            }
            return 0;
        }
        let mut r = self.take_v();
        for i in 0..nl {
            r.push(kv[i.min(nr - 1) as usize]);
        }
        self.keep(leaf, &r);
        self.put_v(r);
        self.leaves.push(leaf);
        return 1;
    }

    fn assert_eq_int(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        let n = self.nat_of(tm, a).max(self.nat_of(tm, b));
        if !self.ok || !self.run(tm, a as u64 << 16 | n as u64) || !self.run(tm, b as u64 << 16 | n as u64) {
            return false;
        }
        let mut p = replace(&mut self.s_p, Vector::<u32>::new());
        let mut q = replace(&mut self.s_q, Vector::<u32>::new());
        self.get(tm, a, n, &mut p);
        self.get(tm, b, n, &mut q);
        self.last_c0 = self.cnf.ends_len as u32 + 1;
        let mut clash = false;
        let nu = n as usize;
        let pp = p.as_slice();
        let qp = q.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i < nu {
            if i + 4 <= nu {
                let vp = simd::load::<u32, 4>(pp, i);
                let vq = simd::load::<u32, 4>(qp, i);
                let diff = vp ^ vq;
                if simd::reduce_or(diff.bitcast::<u64, 2>()) == 0 {
                    i += 4;
                    continue;
                }
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let pi = vp[lane];
                    let qi = vq[lane];
                    if pi == (qi ^ 1) {
                        self.cnf.push_unit(L_FALSE);
                        clash = true;
                        break;
                    }
                    if qi == L_TRUE {
                        self.cnf.push_unit(pi);
                    } else if qi == L_FALSE {
                        self.cnf.push_unit(pi ^ 1);
                    } else if pi == L_TRUE {
                        self.cnf.push_unit(qi);
                    } else if pi == L_FALSE {
                        self.cnf.push_unit(qi ^ 1);
                    } else {
                        self.cnf.push_binary(pi ^ 1, qi);
                        self.cnf.push_binary(pi, qi ^ 1);
                    }
                }
                if clash {
                    break;
                }
                i += 4;
                continue;
            }
            let pi = p[i];
            let qi = q[i];
            i += 1;
            if pi == qi {
                continue;
            }
            if pi == (qi ^ 1) {
                self.cnf.push_unit(L_FALSE);
                clash = true;
                break;
            }
            if qi == L_TRUE {
                self.cnf.push_unit(pi);
            } else if qi == L_FALSE {
                self.cnf.push_unit(pi ^ 1);
            } else if pi == L_TRUE {
                self.cnf.push_unit(qi);
            } else if pi == L_FALSE {
                self.cnf.push_unit(qi ^ 1);
            } else {
                self.cnf.push_binary(pi ^ 1, qi);
                self.cnf.push_binary(pi, qi ^ 1);
            }
        }
        self.last_c1 = self.cnf.ends_len as u32 + 1;
        self.s_p = p;
        self.s_q = q;
        if !clash && self.cnf.lits_len > CNF_MAX {
            self.ok = false;
        }
        return self.ok;
    }

    fn assert_ne_int(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        let n = self.nat_of(tm, a).max(self.nat_of(tm, b));
        if !self.ok || !self.run(tm, a as u64 << 16 | n as u64) || !self.run(tm, b as u64 << 16 | n as u64) {
            return false;
        }
        let mut p = replace(&mut self.s_p, Vector::<u32>::new());
        let mut q = replace(&mut self.s_q, Vector::<u32>::new());
        let mut c = replace(&mut self.s_c, Vector::<u32>::new());
        self.get(tm, a, n, &mut p);
        self.get(tm, b, n, &mut q);
        c.clear_copy();
        let mut done = false;
        let mut res = false;
        let nu = n as usize;
        let pp = p.as_slice();
        let qp = q.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i < nu {
            if i + 4 <= nu {
                let vp = simd::load::<u32, 4>(pp, i);
                let vq = simd::load::<u32, 4>(qp, i);
                let diff = vp ^ vq;
                if simd::reduce_or(diff.bitcast::<u64, 2>()) == 0 {
                    i += 4;
                    continue;
                }
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let d = self.xor2(vp[lane], vq[lane]);
                    if !self.ok {
                        done = true;
                        res = false;
                        break;
                    }
                    if d == L_TRUE {
                        done = true;
                        res = true;
                        break;
                    }
                    if d != L_FALSE {
                        c.push(d);
                    }
                }
                if done {
                    break;
                }
                i += 4;
                continue;
            }
            let d = self.xor2(p[i], q[i]);
            i += 1;
            if !self.ok {
                done = true;
                res = false;
                break;
            }
            if d == L_TRUE {
                done = true;
                res = true;
                break;
            }
            if d != L_FALSE {
                c.push(d);
            }
        }
        self.last_c0 = 0;
        self.last_c1 = 0;
        if !done {
            self.last_c0 = self.cnf.ends_len as u32 + 1;
            if c.len() == 0 {
                self.cnf.push_unit(L_FALSE);
            } else {
                self.cnf.extend_clause(&c);
                if self.cnf.lits_len > CNF_MAX {
                    self.ok = false;
                }
            }
            self.last_c1 = self.cnf.ends_len as u32 + 1;
            res = self.ok;
        }
        self.s_p = p;
        self.s_q = q;
        self.s_c = c;
        return res;
    }

    pub(package) fn negation(self: &mut Self, tm: &Terms, lits: &Vector<u64>) bool {
        let mut c = replace(&mut self.s_c, Vector::<u32>::new());
        c.clear_copy();
        let mut ok = true;
        for j in 0..lits.len() {
            let x = self.lit_for(tm, lits[j]);
            if x == NONE {
                ok = false;
                break;
            }
            c.push(x ^ 1);
        }
        if ok {
            self.cnf.extend_clause(&c);
        }
        self.s_c = c;
        return ok;
    }

    pub(package) fn lit_for(self: &mut Self, tm: &Terms, l: u64) u32 {
        let t = (l >> 3) as u32;
        let sel = l >> 1 & 3;
        let neg = (l & 1) == 0;
        let x = if sel == SEL_ATOM {
            self.form(tm, t)
        } else if !self.bits {
            switch self.atoms.get(&(t as u64 << 2 | sel)) {
                Some(v) => *v << 1,
                None => NONE,
            }
        } else {
            let y = tm.at(t);
            if !(y.op == T_EQ || y.op == T_NE) || !tm.is_int(y.a) || !tm.is_int(y.b) {
                return NONE;
            }
            let (p, q) = pick(sel == SEL_LT, (y.a, y.b), (y.b, y.a));
            self.less(tm, p, q)
        };
        if x == NONE || !self.ok {
            return NONE;
        }
        return x ^ neg as u32;
    }

    fn form(self: &mut Self, tm: &Terms, t: u32) u32 {
        if !self.run(tm, t as u64 << 16 | KB as u64) {
            return NONE;
        }
        return *self.fm.get(&t).unwrap();
    }

    pub(module) fn less(self: &mut Self, tm: &Terms, p: u32, q: u32) u32 {
        let n = self.nat_of(tm, p).max(self.nat_of(tm, q));
        if !self.run(tm, p as u64 << 16 | n as u64) || !self.run(tm, q as u64 << 16 | n as u64) {
            return NONE;
        }
        let mut x = replace(&mut self.s_p, Vector::<u32>::new());
        let mut y = replace(&mut self.s_q, Vector::<u32>::new());
        self.get(tm, p, n, &mut x);
        self.get(tm, q, n, &mut y);
        let res = self.slt(&x, &y);
        self.s_p = x;
        self.s_q = y;
        return res;
    }

    pub(package) fn leaf_bits(self: &Self, t: u32, out: &mut Vector<u32>) {
        let n = (*self.nat.get(&t).unwrap()) as usize;
        let s = (*self.vk.get(&(t as u64 << 16 | n as u64)).unwrap()) as usize;
        vec_prep_u32(out, n);
        simd_copy_u32(out.as_mut_slice(), self.vecs.as_slice()[s..s + n]);
    }

    const fn verify_model(cnf: &Cnf, model: &Vector<bool>) bool {
        if model.len() < cnf.nv as usize || !model[0] {
            return false;
        }
        let ep = cnf.ends_slice();
        let lp = cnf.lits_slice();
        let mp = model.as_slice();
        let mut s: u32 = 0;
        for ci in 0..cnf.ends_len {
            let e = ep[ci];
            let mut ok = false;
            for j in s as usize..e as usize {
                let l = lp[j];
                if mp[(l >> 1) as usize] == ((l & 1) == 0) {
                    ok = true;
                    break;
                }
            }
            if !ok {
                return false;
            }
            s = e;
        }
        return true;
    }

    /// Deterministic 128-lane (`u64x2`) bit-parallel circuit simulation over `dag` in topological order;
    /// scalar-verifies every candidate against all CNF clauses before returning true.
    pub(package) fn simulate(self: &Self, val: &mut Vector<u64x2>, model: &mut Vector<bool>) bool {
        let nv = self.cnf.nv as usize;
        if !self.bits || nv == 0 || self.cnf.nv > SIM_MAX_VARS || self.cnf.lits_len > SIM_MAX_LITS {
            return false;
        }
        let ones = u64x2::splat(u64::MAX);
        let zeros = u64x2::splat(0u64);
        let two_batches = self.cnf.nv <= 8192;
        let dag_len = self.dag.len();
        let dp = self.dag.as_slice();
        let ep_all = self.cnf.ends_slice();
        let lp_all = self.cnf.lits_slice();
        let ends_len = self.cnf.ends_len.min(ep_all.len());
        let lits_len = self.cnf.lits_len.min(lp_all.len());
        let ep = ep_all[0..ends_len];
        let lp = lp_all[0..lits_len];
        let units_len = self.cnf.units.len();
        let up = self.cnf.units.as_slice();
        let bseed0 = (nv as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let pol: [u64x2; 2] = [zeros, ones];
        // Phase 1: dual-batch (256-pattern) SIMD fast path for compact circuits (`nv <= SIM_2X_VARS`).
        if two_batches {
            let need = nv * 2;
            val.assign_fill(need, zeros);
            let vp = val.index_range_mut(0..need);
            vp[0] = ones;
            vp[1] = ones;
            for gi in 0..dag_len {
                let oi = (dp[gi].out_op & 0x3FFFFFFFu32) as usize * 2;
                if likely(oi < need) {
                    vp[oi] = ones;
                }
            }
            let bseed1 = 0xD1B54A32D192ED03u64 ^ bseed0;
            for v in 1..nv {
                let vi = v * 2;
                if vp[vi][0] != 0 {
                    continue;
                }
                let vh = (v as u64).wrapping_mul(0xBF58476D1CE4E5B9u64);
                let s0 = smix64(bseed0 ^ vh);
                let s1 = smix64(s0);
                vp[vi] = u64x2::from_array([s0 & ~1u64 | (v & 1) as u64, s1]);
                let t0 = smix64(bseed1 ^ vh);
                let t1 = smix64(t0);
                vp[vi + 1] = u64x2::from_array([t0, t1]);
            }
            for j in 0..self.leaves.len() {
                let t = self.leaves[j];
                let n = *self.nat.get(&t).unwrap();
                let start = *self.vk.get(&(t as u64 << 16 | n as u64)).unwrap();
                if self.vecs[start as usize] <= L_FALSE {
                    continue;
                }
                let sg = self.vecs[(start + n - 1) as usize] > L_FALSE;
                let w = pick(sg, n, n - 1);
                let edges = sim_leaf_edges(j, w, sg);
                let lh = (j as u64 + 1).wrapping_mul(0x94D049BB133111EBu64);
                let lseed0 = bseed0 ^ lh;
                let lseed1 = bseed1 ^ lh;
                let mut sign4_0: u64 = 0;
                let mut sign8_0: u64 = 0;
                let mut sign12_0: u64 = 0;
                let mut sign4_1: u64 = 0;
                let mut sign12_1: u64 = 0;
                for b in 0..w {
                    let lit = self.vecs[(start + b) as usize];
                    let v = (lit >> 1) as usize;
                    if v == 0 {
                        continue;
                    }
                    let bh = (b as u64).wrapping_mul(0x517CC1B727220A95u64);
                    let r0 = smix64(lseed0 ^ bh);
                    let r1 = smix64(r0 ^ 0xA0761D6478BD642Fu64);
                    let lane0 = sim_leaf_lane0(&edges, j, b, w, sg, r0, &mut sign4_0, &mut sign8_0, &mut sign12_0);
                    let vi = v * 2;
                    vp[vi] = u64x2::from_array([lane0, r1]);
                    let q0 = smix64(lseed1 ^ bh);
                    let q1 = smix64(q0 ^ 0xA0761D6478BD642Fu64);
                    let ml = if w == 32 && !sg {
                        if b == 31 {
                            0u64
                        } else if b == 30 {
                            0x00000000FFFF0000u64
                        } else if b >= 26 && b <= 29 {
                            0x000000000000FFFFu64
                        } else {
                            q0 & 0x00000000FFFFFFFFu64
                        }
                    } else if w == 64 && !sg {
                        if b == 63 {
                            0u64
                        } else if b == 62 {
                            0x00000000FFFF0000u64
                        } else if b >= 55 && b <= 61 {
                            0x000000000000FFFFu64
                        } else {
                            q0 & 0x00000000FFFFFFFFu64
                        }
                    } else if b < 6 {
                        let bits = q0 & 0x00000000FFFFFFFFu64;
                        if b == 5 {
                            sign4_1 = bits;
                        }
                        bits
                    } else if sg {
                        sign4_1
                    } else {
                        0u64
                    };
                    let mh = if b < 12 {
                        let bits = q0 & 0xFFFFFFFF00000000u64;
                        if b == 11 {
                            sign12_1 = bits;
                        }
                        bits
                    } else if sg {
                        sign12_1
                    } else {
                        0u64
                    };
                    vp[vi + 1] = u64x2::from_array([ml | mh, q1]);
                }
            }
            for ui in 0..units_len {
                let l = up[ui] as u32;
                let vi = (l & ~1u32) as usize;
                if vi != 0 {
                    let uv = pick((l & 1) == 0, ones, zeros);
                    vp[vi] = uv;
                    vp[vi + 1] = uv;
                }
            }
            for gi in 0..dag_len {
                let g = dp[gi];
                let ai = (g.a & ~1u32) as usize;
                let bi = (g.b & ~1u32) as usize;
                let oi = ((g.out_op & 0x3FFFFFFFu32) << 1) as usize;
                if unlikely(ai.max(bi).max(oi) + 1 >= need) {
                    continue;
                }
                let ma = pol[(g.a & 1) as usize];
                let mb = pol[(g.b & 1) as usize];
                let va0 = vp[ai] ^ ma;
                let va1 = vp[ai + 1] ^ ma;
                let vb0 = vp[bi] ^ mb;
                let vb1 = vp[bi + 1] ^ mb;
                let op = (g.out_op >> 30) as u8;
                if op == GATE_AND {
                    vp[oi] = va0 & vb0;
                    vp[oi + 1] = va1 & vb1;
                } else if op == GATE_XOR {
                    vp[oi] = va0 ^ vb0;
                    vp[oi + 1] = va1 ^ vb1;
                } else {
                    let ci_ix = (g.c & ~1u32) as usize;
                    if unlikely(ci_ix + 1 >= need) {
                        continue;
                    }
                    let mc = pol[(g.c & 1) as usize];
                    let vc0 = vp[ci_ix] ^ mc;
                    let vc1 = vp[ci_ix + 1] ^ mc;
                    if op == GATE_MUX {
                        vp[oi] = vc0 ^ va0 & (vb0 ^ vc0);
                        vp[oi + 1] = vc1 ^ va1 & (vb1 ^ vc1);
                    } else {
                        vp[oi] = va0 & vb0 | vc0 & (va0 | vb0);
                        vp[oi + 1] = va1 & vb1 | vc1 & (va1 | vb1);
                    }
                }
            }
            let mut alive0 = ones;
            let mut alive1 = ones;
            let mut ci = ends_len;
            while ci > 0 {
                ci -= 1;
                let s = if ci == 0 {
                    0usize
                } else {
                    ep[ci - 1] as usize
                };
                let e = ep[ci] as usize;
                if unlikely(s > e || e > lits_len) {
                    continue;
                }
                let cl = lp[s..e];
                let clen = cl.len();
                if clen == 3 {
                    let l0 = cl[0];
                    let l1 = cl[1];
                    let l2 = cl[2];
                    let i0 = (l0 & ~1u32) as usize;
                    let i1 = (l1 & ~1u32) as usize;
                    let i2 = (l2 & ~1u32) as usize;
                    if likely(i0.max(i1).max(i2) + 1 < need) {
                        let m0 = pol[(l0 & 1) as usize];
                        let m1 = pol[(l1 & 1) as usize];
                        let m2 = pol[(l2 & 1) as usize];
                        alive0 = alive0 & (vp[i0] ^ m0 | vp[i1] ^ m1 | vp[i2] ^ m2);
                        alive1 = alive1 & (vp[i0 + 1] ^ m0 | vp[i1 + 1] ^ m1 | vp[i2 + 1] ^ m2);
                    }
                } else if clen == 2 {
                    let l0 = cl[0];
                    let l1 = cl[1];
                    let i0 = (l0 & ~1u32) as usize;
                    let i1 = (l1 & ~1u32) as usize;
                    if likely(i0.max(i1) + 1 < need) {
                        let m0 = pol[(l0 & 1) as usize];
                        let m1 = pol[(l1 & 1) as usize];
                        alive0 = alive0 & (vp[i0] ^ m0 | vp[i1] ^ m1);
                        alive1 = alive1 & (vp[i0 + 1] ^ m0 | vp[i1 + 1] ^ m1);
                    }
                } else {
                    let mut sat0 = zeros;
                    let mut sat1 = zeros;
                    for j in 0..clen {
                        let l = cl[j];
                        let li = (l & ~1u32) as usize;
                        if likely(li + 1 < need) {
                            let ml = pol[(l & 1) as usize];
                            sat0 = sat0 | vp[li] ^ ml;
                            sat1 = sat1 | vp[li + 1] ^ ml;
                        }
                    }
                    alive0 = alive0 & sat0;
                    alive1 = alive1 & sat1;
                }
                if simd::reduce_or(alive0 | alive1) == 0 {
                    break;
                }
            }
            if alive0[0] != 0 || alive0[1] != 0 {
                let word: usize = pick(alive0[0] != 0, 0, 1);
                let bit = alive0[word].trailing_zeros() as u64;
                model.clear_copy();
                model.reserve(nv);
                for v in 0..nv {
                    model.push((vp[v * 2][word] >> bit & 1) != 0);
                }
                if Blaster::verify_model(&self.cnf, model) {
                    return true;
                }
            }
            if alive1[0] != 0 || alive1[1] != 0 {
                let word: usize = pick(alive1[0] != 0, 0, 1);
                let bit = alive1[word].trailing_zeros() as u64;
                model.clear_copy();
                model.reserve(nv);
                for v in 0..nv {
                    model.push((vp[v * 2 + 1][word] >> bit & 1) != 0);
                }
                if Blaster::verify_model(&self.cnf, model) {
                    return true;
                }
            }
            return false;
        }
        val.assign_fill(nv, zeros);
        // Phase 2: single-batch (128-pattern) simulation: mark gate outputs, seed primary inputs
        // with boundary/random patterns, enforce unit literals, and forward-evaluate the topological DAG.
        let vp = val.index_range_mut(0..nv);
        vp[0] = ones;
        for gi in 0..dag_len {
            let oi = (dp[gi].out_op & 0x3FFFFFFFu32) as usize;
            if likely(oi < nv) {
                vp[oi] = ones;
            }
        }
        for v in 1..nv {
            if vp[v][0] != 0 {
                continue;
            }
            let s0 = smix64(bseed0 ^ (v as u64).wrapping_mul(0xBF58476D1CE4E5B9u64));
            let s1 = smix64(s0);
            vp[v] = u64x2::from_array([s0 & ~1u64 | (v & 1) as u64, s1]);
        }
        for j in 0..self.leaves.len() {
            let t = self.leaves[j];
            let n = *self.nat.get(&t).unwrap();
            let start = *self.vk.get(&(t as u64 << 16 | n as u64)).unwrap();
            if self.vecs[start as usize] <= L_FALSE {
                continue;
            }
            let sg = self.vecs[(start + n - 1) as usize] > L_FALSE;
            let w = pick(sg, n, n - 1);
            let edges = sim_leaf_edges(j, w, sg);
            let lseed = bseed0 ^ (j as u64 + 1).wrapping_mul(0x94D049BB133111EBu64);
            let mut sign4: u64 = 0;
            let mut sign8: u64 = 0;
            let mut sign12: u64 = 0;
            for b in 0..w {
                let lit = self.vecs[(start + b) as usize];
                let v = (lit >> 1) as usize;
                if v == 0 {
                    continue;
                }
                let r0 = smix64(lseed ^ (b as u64).wrapping_mul(0x517CC1B727220A95u64));
                let r1 = smix64(r0 ^ 0xA0761D6478BD642Fu64);
                let lane0 = sim_leaf_lane0(&edges, j, b, w, sg, r0, &mut sign4, &mut sign8, &mut sign12);
                vp[v] = u64x2::from_array([lane0, r1]);
            }
        }
        for ui in 0..units_len {
            let l = up[ui] as u32;
            let v = (l >> 1) as usize;
            if v != 0 {
                vp[v] = pick((l & 1) == 0, ones, zeros);
            }
        }
        for gi in 0..dag_len {
            let g = dp[gi];
            let ai = (g.a >> 1) as usize;
            let bi = (g.b >> 1) as usize;
            let oi = (g.out_op & 0x3FFFFFFFu32) as usize;
            if unlikely(ai.max(bi).max(oi) >= nv) {
                continue;
            }
            let va = vp[ai] ^ pol[(g.a & 1) as usize];
            let vb = vp[bi] ^ pol[(g.b & 1) as usize];
            let op = (g.out_op >> 30) as u8;
            let out = if op == GATE_AND {
                va & vb
            } else if op == GATE_XOR {
                va ^ vb
            } else {
                let ci_ix = (g.c >> 1) as usize;
                if unlikely(ci_ix >= nv) {
                    continue;
                }
                let vc = vp[ci_ix] ^ pol[(g.c & 1) as usize];
                if op == GATE_MUX {
                    vc ^ va & (vb ^ vc)
                } else {
                    va & vb | vc & (va | vb)
                }
            };
            vp[oi] = out;
        }
        // Phase 3: scan clauses in reverse (assertions sit at the end and fail fastest) to filter surviving lanes.
        let mut alive = ones;
        let mut ci = ends_len;
        while ci > 0 {
            ci -= 1;
            let s = if ci == 0 {
                0usize
            } else {
                ep[ci - 1] as usize
            };
            let e = ep[ci] as usize;
            if unlikely(s > e || e > lits_len) {
                continue;
            }
            let cl = lp[s..e];
            let clen = cl.len();
            if clen == 3 {
                let l0 = cl[0];
                let l1 = cl[1];
                let l2 = cl[2];
                let i0 = (l0 >> 1) as usize;
                let i1 = (l1 >> 1) as usize;
                let i2 = (l2 >> 1) as usize;
                if likely(i0.max(i1).max(i2) < nv) {
                    alive = alive & (vp[i0] ^ pol[(l0 & 1) as usize] | vp[i1] ^ pol[(l1 & 1) as usize] | vp[i2] ^ pol[(l2 & 1) as usize]);
                }
            } else if clen == 2 {
                let l0 = cl[0];
                let l1 = cl[1];
                let i0 = (l0 >> 1) as usize;
                let i1 = (l1 >> 1) as usize;
                if likely(i0.max(i1) < nv) {
                    alive = alive & (vp[i0] ^ pol[(l0 & 1) as usize] | vp[i1] ^ pol[(l1 & 1) as usize]);
                }
            } else {
                let mut sat = zeros;
                for j in 0..clen {
                    let l = cl[j];
                    let vi = (l >> 1) as usize;
                    if likely(vi < nv) {
                        let v = vp[vi] ^ pol[(l & 1) as usize];
                        sat = sat | v;
                    }
                }
                alive = alive & sat;
            }
            if simd::reduce_or(alive) == 0 {
                break;
            }
        }
        // Phase 4: extract the first surviving lane as a concrete SAT witness model.
        if alive[0] != 0 || alive[1] != 0 {
            let word: usize = pick(alive[0] != 0, 0, 1);
            let bit = alive[word].trailing_zeros() as u64;
            model.clear_copy();
            model.reserve(nv);
            for v in 0..nv {
                model.push((vp[v][word] >> bit & 1) != 0);
            }
            if Blaster::verify_model(&self.cnf, model) {
                return true;
            }
        }
        return false;
    }
}

lemma tlit_roundtrip(t: u32, sel: u64, pos: bool)
    requires sel <= 3
    ensures (tlit(t, sel, pos) >> 3) as u32 == t
    ensures (tlit(t, sel, pos) >> 1 & 3) == sel
    ensures (tlit(t, sel, pos) & 1) != 0 == pos
{}

lemma tlit_injective(t1: u32, s1: u64, p1: bool, t2: u32, s2: u64, p2: bool)
    requires s1 <= 3 && s2 <= 3
    requires tlit(t1, s1, p1) == tlit(t2, s2, p2)
    ensures t1 == t2 && s1 == s2 && p1 == p2
{
    tlit_roundtrip(t1, s1, p1);
    tlit_roundtrip(t2, s2, p2);
}

lemma blast_lit_polarity_involution(l: u32)
    ensures (l ^ 1 ^ 1) == l
    ensures (l ^ 1) != l
    ensures (L_TRUE ^ 1) == L_FALSE
    ensures (L_FALSE ^ 1) == L_TRUE
{}

lemma fmt_layout_and_fx_of(w: u32, fd: u64)
    requires w >= 3 && w <= 64
    requires (fd & 0xFFFF) as u32 + 2 <= w
    ensures Blaster::fx_of(w, fd) >= 16
    ensures Blaster::fx_of(w, fd) >= w - 1 - (fd & 0xFFFF) as u32 + 4
    ensures Blaster::fx_of(w, fd) <= 67
{}

lemma fmt_ieee_standard()
    ensures Blaster::fx_of(32, FD32) == 16
    ensures Blaster::fx_of(64, FD64) == 16
{}

lemma limb_congruence(x: &Int<NUM_NARROW>, a: usize, b: usize)
    requires a == b
    ensures x.limb(a) == x.limb(b)
{}

lemma num_bit_u64_exact(v: u64, x: Int<NUM_NARROW>, i: u32)
    requires x == u64_val_w::<NUM_NARROW>(v)
    ensures i < 64 ==> num_bit_w::<NUM_NARROW>(x, i) == ((v >> i as u64 & 1) != 0)
    ensures i >= 64 ==> !num_bit_w::<NUM_NARROW>(x, i)
{
    assert x.limb(0) == v && x.limb(1) == 0 && x.limb(2) == 0 && x.limb(3) == 0 by {};
    assert !x.is_negative() by {};
    if i < 64 {
        assert (i / 64) as usize == 0 && (i % 64) as u64 == i as u64 by {};
        limb_congruence(&x, (i / 64) as usize, 0);
    } else if i < 128 {
        assert (i / 64) as usize == 1 by {};
        limb_congruence(&x, (i / 64) as usize, 1);
    } else if i < 192 {
        assert (i / 64) as usize == 2 by {};
        limb_congruence(&x, (i / 64) as usize, 2);
    } else if i < 256 {
        assert (i / 64) as usize == 3 by {};
        limb_congruence(&x, (i / 64) as usize, 3);
    }
}

lemma kbits_bit_matches_twos_complement(v: i64, i: u32)
    requires i < 64
    ensures if i < 63 {
        (v >> i as i64 & 1) != 0
    } else {
        v < 0
    } == ((v as u64 >> i as u64 & 1) != 0)
{}

lemma min_bits_u64_bounds(v: u64)
    ensures min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) >= 1
    ensures min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) <= 65
    ensures v == 0 ==> min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) == 1
    ensures v == 1 ==> min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) == 2
{
    let x = u64_val_w::<NUM_NARROW>(v);
    assert !x.is_negative() && x.limb(0) == v && x.limb(1) == 0 && x.limb(2) == 0 && x.limb(3) == 0 by {};
    if v != 0 {
        assert v.leading_zeros() <= 63 by {};
    }
}

lemma smix64_deterministic(x: u64, y: u64)
    requires x == y
    ensures smix64(x) == smix64(y)
{}

lemma nat_of_width_no_overflow(a: u32, b: u32)
    requires a >= 1 && a <= NAT_MAX
    requires b >= 1 && b <= NAT_MAX
    ensures a.max(b) + 1 <= NAT_MAX + 1
    ensures a + b <= 2 * NAT_MAX
    ensures a.min(b) >= 1 && a.min(b) <= NAT_MAX
{}

lemma host_lt_irreflexive_asymmetric(a: u64, b: u64, w: u16)
    requires w == 32 || w == 64
    ensures !host_lt(a, a, w)
    ensures host_lt(a, b, w) ==> !host_lt(b, a, w)
    ensures host_nan(a, w) ==> !host_lt(a, b, w) && !host_lt(b, a, w)
{}

lemma host_nan_inf_disjoint(v: u64, w: u16)
    requires w == 32 || w == 64
    ensures !(host_nan(v, w) && host_inf(v, w))
{
    if w == 32 {
        assert !(f32::from_bits(v as u32).is_nan() && (v & 0x7FFFFFFFu64) == 0x7F800000u64) by {};
    } else {
        assert !(f64::from_bits(v).is_nan() && (v & 0x7FFFFFFFFFFFFFFFu64) == 0x7FF0000000000000u64) by {};
    }
}

lemma host_next_specials_fixed(v: u64, up: bool, w: u16)
    requires w == 32 || w == 64
    requires host_nan(v, w) || host_inf(v, w)
    ensures host_next(v, up, w) == v
{}

lemma host_next_finite_monotone_f32(v: u32, up: bool)
    requires !host_nan(v, 32) && !host_inf(v, 32)
    ensures !host_nan(host_next(v, up, 32), 32)
    ensures up ==> host_lt(v, host_next(v, true, 32), 32)
    ensures !up ==> host_lt(host_next(v, false, 32), v, 32)
{}

lemma host_next_finite_monotone_f64(v: u64, up: bool)
    requires !host_nan(v, 64) && !host_inf(v, 64)
    ensures !host_nan(host_next(v, up, 64), 64)
    ensures up ==> host_lt(v, host_next(v, true, 64), 64)
    ensures !up ==> host_lt(host_next(v, false, 64), v, 64)
{}

lemma blast_mul_nonneg(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    decreases a
{
    if a > 0 {
        blast_mul_nonneg(a - 1, b);
    }
}

lemma udiv_bounds_lemmas_sound(a: u64, b: u64)
    requires b >= 1
    ensures a / b <= a
    ensures a % b < b && a % b <= a
    ensures a < b ==> a / b == 0 && a % b == a
    ensures a >= b ==> a / b >= 1
    ensures b >= 2 && a >= 1 ==> a / b < a
    ensures b == 1 ==> a / b == a && a % b == 0
    ensures a == b ==> a / b == 1 && a % b == 0
{
    let qi: int = (a / b) as int;
    let ri: int = (a % b) as int;
    let ai: int = a as int;
    let bi: int = b as int;
    assert ai == qi * bi + ri by {};
    if b >= 2 && a >= 1 {
        if qi >= ai {
            blast_mul_nonneg(qi - ai, bi);
            blast_mul_nonneg(ai, bi - 2);
            assert qi * bi >= 2 * ai by {};
        }
    }
    if a == b {
        if qi >= 2 {
            blast_mul_nonneg(qi - 2, bi);
            assert qi * bi >= 2 * bi by {};
        }
    }
}

lemma ushr_var_lemmas_sound(a: u64, b: u64)
    requires b < 64
    ensures a >> b <= a
    ensures b >= 1 && a >= 1 ==> a >> b < a
{}

lemma float_identities_f64_sound(a: f64, b: f64)
    ensures !(a + b).is_nan() && a == 0.0 ==> a + b == b
    ensures !(a + b).is_nan() && b == 0.0 ==> a + b == a
    ensures !(a * b).is_nan() && a == 0.0 ==> a * b == 0.0
    ensures !(a * b).is_nan() && b == 0.0 ==> a * b == 0.0
    ensures !(a * b).is_nan() && a == 1.0 ==> a * b == b
    ensures !(a * b).is_nan() && b == 1.0 ==> a * b == a
    ensures !(a / b).is_nan() && a == 0.0 ==> a / b == 0.0
    ensures !(a / b).is_nan() && b == 1.0 ==> a / b == a
    ensures !a.is_nan() && a >= 0.0 ==> a.floor() >= 0.0
    ensures !a.is_nan() && a <= 0.0 ==> a.ceil() <= 0.0
    ensures a == 0.0 ==> a.sqrt() == 0.0
{}

lemma float_identities_f32_sound(a: f32, b: f32)
    ensures !(a + b).is_nan() && a == 0.0f32 ==> a + b == b
    ensures !(a + b).is_nan() && b == 0.0f32 ==> a + b == a
    ensures !(a * b).is_nan() && a == 0.0f32 ==> a * b == 0.0f32
    ensures !(a * b).is_nan() && b == 0.0f32 ==> a * b == 0.0f32
    ensures !(a * b).is_nan() && a == 1.0f32 ==> a * b == b
    ensures !(a * b).is_nan() && b == 1.0f32 ==> a * b == a
    ensures !(a / b).is_nan() && a == 0.0f32 ==> a / b == 0.0f32
    ensures !(a / b).is_nan() && b == 1.0f32 ==> a / b == a
    ensures !a.is_nan() && a >= 0.0f32 ==> a.floor() >= 0.0f32
    ensures !a.is_nan() && a <= 0.0f32 ==> a.ceil() <= 0.0f32
    ensures a == 0.0f32 ==> a.sqrt() == 0.0f32
{}
