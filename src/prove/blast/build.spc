// Bit-blaster demand-driven DAG builder, shifts/division, and IEEE-754 circuits.
import prove::blast::core as *;
import prove::terms as *;
import std::simd;

extend Blaster {
    pub(module) fn run(self: &mut Self, tm: &Terms, d0: u64) bool {
        self.work.clear_copy();
        self.work.push(d0);
        for _s in 0..WORK_MAX {
            if !self.ok {
                return false;
            }
            if self.work.len() == 0 {
                return true;
            }
            let d = self.work[self.work.len() - 1];
            if (d & 0xFFFF) as u32 != KB && exact_w(tm.at((d >> 16) as u32).w) {
                let _ = self.nat_of(tm, (d >> 16) as u32);
                if !self.ok {
                    return false;
                }
            }
            if self.done(tm, d) {
                let _ = self.work.pop();
                continue;
            }
            self.dep.clear_copy();
            self.deps(tm, d);
            let mut pushed = false;
            for j in 0..self.dep.len() {
                let e = self.dep[j];
                if !self.done(tm, e) {
                    self.work.push(e);
                    pushed = true;
                }
            }
            if pushed {
                continue;
            }
            let _ = self.work.pop();
            self.build(tm, d);
        }
        return false;
    }

    const fn cut(op: u8) bool {
        return op == T_ADD || op == T_SUB || op == T_NEG || op == T_MUL;
    }

    fn width(self: &mut Self, tm: &Terms, t: u32, k: u32) u32 {
        let n = self.nat_of(tm, t);
        return if Blaster::cut(tm.at(t).op) {
            n.min(k)
        } else {
            n
        };
    }

    pub(module) fn done(self: &mut Self, tm: &Terms, d: u64) bool {
        let t = (d >> 16) as u32;
        let k = (d & 0xFFFF) as u32;
        if k == KB {
            return self.fm.contains_key(&t);
        }
        let kk = self.width(tm, t, k);
        return self.vk.contains_key(&(t as u64 << 16 | kk as u64));
    }

    pub(module) fn need(self: &mut Self, t: u32, k: u32) {
        self.dep.push(t as u64 << 16 | k as u64);
    }

    pub(module) const fn is_cmp(tm: &Terms, x: &Term) bool {
        return (x.op == T_LT || x.op == T_LE || x.op == T_EQ || x.op == T_NE) && tm.is_int(x.a) && tm.is_int(x.b);
    }

    fn is_pow2_const(tm: &Terms, t: u32) bool {
        let x = tm.ref_at(t);
        if x.op != T_INT {
            return false;
        }
        let k = tm.num(x);
        if k.is_zero() {
            return true;
        }
        if !fits_i64(&k) {
            return false;
        }
        let v = k.to_i64();
        let av = if v < 0 {
            v.wrapping_neg() as u64
        } else {
            v as u64
        };
        return (av & av - 1) == 0;
    }

    const fn is_refined(self: &Self, t: u32, kk: u32) bool {
        for i in 0..self.abst.len() {
            let e = self.abst[i];
            if e.t == t && e.kk == kk {
                return e.refined;
            }
        }
        return false;
    }

    pub(module) fn put_bd_scratch(
        self: &mut Self,
        bd_lo: Vector<u64>,
        bd_hi: Vector<u64>,
        bd_m0: Vector<u64>,
        bd_m1: Vector<u64>,
        bd_mj_j: Vector<u32>,
        bd_mj_v: Vector<u32>,
        bd_hi_j: Vector<u32>,
        bd_lo_j: Vector<u32>,
        bd_has_hi: Vector<u32>,
        bd_has_lo: Vector<u32>,
        bd_v: Vector<u32>,
    ) {
        self.s_bd_lo = bd_lo;
        self.s_bd_hi = bd_hi;
        self.s_bd_m0 = bd_m0;
        self.s_bd_m1 = bd_m1;
        self.put_v(bd_mj_j);
        self.put_v(bd_mj_v);
        self.put_v(bd_hi_j);
        self.put_v(bd_lo_j);
        self.put_v(bd_has_hi);
        self.put_v(bd_has_lo);
        self.put_v(bd_v);
    }

    const fn unwrap_sym_pow2(tm: &Terms, t0: u32) u32 {
        let mut t = t0;
        for _ in 0..4 {
            let x = tm.ref_at(t);
            if x.op == T_CAST && !tm.is_bool(x.a) {
                let xa = tm.ref_at(x.a);
                if !xa.sg && !exact_w(xa.w) && (exact_w(x.w) || x.w > xa.w || !x.sg && x.w == xa.w) {
                    t = x.a;
                    continue;
                }
            }
            break;
        }
        let x = tm.ref_at(t);
        if x.op != T_SHL || x.sg || exact_w(x.w) {
            return NONE;
        }
        let base = tm.ref_at(x.a);
        return pick(base.op == T_INT && tm.num(base) == Num::one(), t, NONE);
    }

    const fn is_sym_pow2_term(tm: &Terms, t0: u32) bool {
        return Blaster::unwrap_sym_pow2(tm, t0) != NONE;
    }

    fn should_abstract(self: &Self, tm: &Terms, t: u32, x: &Term, kk: u32) bool {
        if !self.bits || !self.abst_on {
            return false;
        }
        if x.op == T_DIV || x.op == T_REM {
            return (x.w >= 12 || exact_w(x.w)) && !Blaster::is_pow2_const(tm, x.b) && !self.is_refined(t, kk);
        }
        if x.op == T_MUL {
            return kk >= 64 && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT && !Blaster::is_sym_pow2_term(
                tm,
                x.a,
            ) && !Blaster::is_sym_pow2_term(tm, x.b) && !self.is_refined(t, kk);
        }
        return false;
    }

    pub(package) const fn has_unrefined(self: &Self) bool {
        for i in 0..self.abst.len() {
            if !self.abst[i].refined {
                return true;
            }
        }
        return false;
    }

    pub(package) fn term_bits(self: &mut Self, tm: &Terms, t: u32, k: u32, out: &mut Vector<u32>) bool {
        out.clear_copy();
        let kk = self.width(tm, t, k);
        if let Some(s) = self.vk.get(&(t as u64 << 16 | kk as u64)) {
            let start = (*s) as usize;
            for i in 0..k {
                out.push(self.vecs[start + i.min(kk - 1) as usize]);
            }
            return true;
        }
        return false;
    }

    pub(package) fn refine_one(self: &mut Self, tm: &Terms, idx: usize) bool {
        if idx >= self.abst.len() || self.abst[idx].refined {
            return self.ok;
        }
        self.abst.index_mut(idx).refined = true;
        self.has_nonlin = true;
        let e = self.abst[idx];
        let x = tm.at(e.t);
        if x.op == T_MUL {
            if !self.run(tm, x.a as u64 << 16 | e.kk as u64) || !self.run(tm, x.b as u64 << 16 | e.kk as u64) {
                return false;
            }
        } else {
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            if !self.run(tm, x.a as u64 << 16 | n as u64) || !self.run(tm, x.b as u64 << 16 | n as u64) {
                return false;
            }
        }
        let mut exact_r = self.take_v();
        if x.op == T_MUL {
            let mut p = self.take_v();
            let mut q = self.take_v();
            self.get(tm, x.a, e.kk, &mut p);
            self.get(tm, x.b, e.kk, &mut q);
            self.mul(&p, &q, &mut exact_r);
            self.put_v(q);
            self.put_v(p);
        } else {
            self.divide(tm, &x, &mut exact_r);
        }
        if !self.ok || exact_r.len() < e.kk as usize {
            self.put_v(exact_r);
            return false;
        }
        let start = e.start as usize;
        for bi in 0..e.kk as usize {
            let a_lit = self.vecs[start + bi];
            let b_lit = exact_r[bi];
            if a_lit != b_lit {
                self.cnf.push_binary(a_lit ^ 1, b_lit);
                self.cnf.push_binary(a_lit, b_lit ^ 1);
            }
        }
        self.put_v(exact_r);
        if self.cnf.lits_len > CNF_MAX {
            self.ok = false;
        }
        return self.ok;
    }

    pub(package) fn refine_all_abst(self: &mut Self, tm: &Terms) bool {
        let prev = self.abst_on;
        self.abst_on = false;
        self.has_nonlin = false;
        let mut i: usize = 0;
        while i < self.abst.len() {
            if !self.abst[i].refined && !self.refine_one(tm, i) {
                self.abst_on = prev;
                return false;
            }
            i += 1;
        }
        self.abst_on = prev;
        return self.ok;
    }

    fn deps(self: &mut Self, tm: &Terms, d: u64) {
        let t = (d >> 16) as u32;
        let k = (d & 0xFFFF) as u32;
        let x = tm.at(t);
        if k == KB {
            if x.op == T_NOT {
                self.need(x.a, KB);
            } else if x.op == T_AND || x.op == T_OR || (x.op == T_EQ || x.op == T_NE) && tm.is_bool(x.a) && tm.is_bool(
                x.b,
            ) {
                self.need(x.a, KB);
                self.need(x.b, KB);
            } else if self.bits && Blaster::is_cmp(tm, &x) {
                let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
                self.need(x.a, n);
                self.need(x.b, n);
            } else if self.bits && float_op(x.op) {
                let wa = tm.at(x.a).w as u32;
                self.need(x.a, wa);
                self.need(x.b, wa);
            }
            return;
        }
        let w = x.w as u32;
        if x.op == T_ADD || x.op == T_SUB || x.op == T_MUL {
            let kk = self.width(tm, t, k);
            if x.op == T_MUL && self.should_abstract(tm, t, &x, kk) {
                return;
            }
            self.need(x.a, kk);
            self.need(x.b, kk);
        } else if x.op == T_NEG {
            let kk = self.width(tm, t, k);
            self.need(x.a, kk);
        } else if x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR {
            self.need(x.a, w);
            self.need(x.b, w);
        } else if x.op == T_CAST && tm.is_bool(x.a) {
            self.need(x.a, KB);
        } else if x.op == T_CAST && exact_w(x.w) {
            let kk = self.width(tm, t, k);
            self.need(x.a, kk);
        } else if x.op == T_BNOT || x.op == T_CAST {
            self.need(x.a, w);
        } else if x.op == T_SHL || x.op == T_SHR {
            self.need(x.a, w);
            let nb = self.nat_of(tm, x.b);
            self.need(x.b, nb);
            if x.op == T_SHR && x.sg {
                let na = self.nat_of(tm, x.a);
                self.need(x.a, na.max(w));
            }
        } else if x.op == T_DIV || x.op == T_REM || x.op == T_ORD {
            if (x.op == T_DIV || x.op == T_REM) && self.should_abstract(tm, t, &x, self.width(tm, t, k)) {
                return;
            }
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            self.need(x.a, n);
            self.need(x.b, n);
        } else if x.op == T_FFMA {
            for j in x.a..x.a + 3 {
                self.need(tm.args[j as usize], w);
            }
        } else if x.op == T_ITOF {
            let n = self.nat_of(tm, x.a);
            self.need(x.a, n);
        } else if x.op == T_CLZ {
            let wa = tm.at(x.a).w as u32;
            self.need(x.a, wa);
        } else if float_op(x.op) {
            let wa = tm.at(x.a).w as u32;
            self.need(x.a, wa);
            if !unary_op(x.op) {
                self.need(x.b, wa);
            }
        }
    }

    // Exact signed bit-width sufficient to hold every value `t0` can take; aborts encoding (`ok = false`)
    // if the required width exceeds `NAT_MAX` or an exact `int`/`nat` expression is unbounded.
    pub(module) fn nat_of(self: &mut Self, tm: &Terms, t0: u32) u32 {
        if let Some(n) = self.nat.get(&t0) {
            return *n;
        }
        self.nstack.clear_copy();
        self.nstack.push(t0);
        for _s in 0..WORK_MAX {
            if self.nstack.len() == 0 {
                break;
            }
            let t = self.nstack[self.nstack.len() - 1];
            if self.nat.contains_key(&t) {
                let _ = self.nstack.pop();
                continue;
            }
            let x = tm.at(t);
            let xdiv = x.op == T_DIV && exact_w(x.w);
            let xcast = x.op == T_CAST && exact_w(x.w) && !tm.is_bool(x.a);
            let two = x.op == T_ADD || x.op == T_SUB || x.op == T_MUL || x.op == T_REM || xdiv;
            let one = two || x.op == T_NEG || x.op == T_SHR && x.sg || xcast;
            let na = if one {
                self.nat.get(&x.a)
            } else {
                Option::<&u32>::None
            };
            let nb = if two {
                self.nat.get(&x.b)
            } else {
                Option::<&u32>::None
            };
            if one && na.is_none() || two && nb.is_none() {
                if one && na.is_none() {
                    self.nstack.push(x.a);
                }
                if two && nb.is_none() {
                    self.nstack.push(x.b);
                }
                continue;
            }
            let a = switch na {
                Some(v) => *v,
                None => 0,
            };
            let b = switch nb {
                Some(v) => *v,
                None => 0,
            };
            let w = x.w as u32;
            let mut n = if x.op == T_INT {
                min_bits(tm.num(&x))
            } else if x.op == T_ADD || x.op == T_SUB {
                a.max(b) + 1
            } else if x.op == T_NEG {
                a + 1
            } else if x.op == T_MUL {
                a + b
            } else if x.op == T_REM {
                a.min(b)
            } else if xdiv {
                a + 1
            } else if xcast {
                a
            } else if x.op == T_CAST && exact_w(x.w) {
                2
            } else if x.op == T_SHR && x.sg {
                a.max(w)
            } else if x.op == T_CLZ {
                let aw = tm.at(x.a).w as u32;
                let mut bw: u32 = 1;
                while bw < 16 && 1u32 << bw <= aw {
                    bw += 1;
                }
                bw + 1
            } else if x.op == T_ORD {
                2
            } else {
                w + (!x.sg) as u32
            };
            if n > NAT_MAX {
                self.ok = false;
                n = NAT_MAX;
            }
            self.nat.insert(t, n);
            let _ = self.nstack.pop();
        }
        return switch self.nat.get(&t0) {
            Some(n) => *n,
            None => {
                self.ok = false;
                1
            },
        };
    }

    pub(module) fn get(self: &mut Self, tm: &Terms, t: u32, k: u32, out: &mut Vector<u32>) {
        let kk = self.width(tm, t, k);
        let s = (*self.vk.get(&(t as u64 << 16 | kk as u64)).unwrap()) as usize;
        let ku = k as usize;
        let kku = kk as usize;
        vec_prep_u32(out, ku);
        let op = out.as_mut_slice();
        let vp = self.vecs.as_slice();
        let copy_n = ku.min(kku);
        simd_copy_u32(op[0..copy_n], vp[s..s + copy_n]);
        if ku > copy_n {
            let sign = vp[s + kku - 1];
            simd_fill_u32(op[copy_n..ku], sign);
        }
    }

    pub(module) fn keep(self: &mut Self, t: u32, v: &Vector<u32>) {
        self.vk.insert(t as u64 << 16 | v.len() as u64, self.vecs.len() as u32);
        self.vecs.extend_copy(v);
    }

    fn sym_pow2(self: &mut Self, tm: &Terms, t0: u32, lim: u32) (u32, u32) {
        let t = Blaster::unwrap_sym_pow2(tm, t0);
        if t == NONE {
            return NONE, 0;
        }
        let x = tm.at(t);
        let w_shl = x.w as u32;
        let nb = self.nat_of(tm, x.b);
        if !self.ok {
            return NONE, 0;
        }
        let s = switch self.vk.get(&(x.b as u64 << 16 | nb as u64)) {
            Some(v) => (*v) as usize,
            None => {
                return NONE, 0;
            },
        };
        if nb == 0 || self.vecs[s + (nb - 1) as usize] != L_FALSE {
            return NONE, 0;
        }
        let mut ab_k: u32 = 0;
        for i in 0..nb - 1 {
            if self.vecs[s + i as usize] != L_FALSE {
                ab_k = i + 1;
            }
        }
        if ab_k > 15 || 1u32 << ab_k > w_shl || 1u32 << ab_k > lim {
            return NONE, 0;
        }
        return x.b, nb;
    }

    const fn has_vk_bits(self: &mut Self, tm: &Terms, t: u32, kk: u32) bool {
        let x = tm.ref_at(t);
        if x.op == T_INT {
            return true;
        }
        let n = switch self.nat.get(&t) {
            Some(v) => *v,
            None => {
                return false;
            },
        };
        let need = if Blaster::cut(x.op) {
            n.min(kk)
        } else {
            n
        };
        return self.vk.contains_key(&(t as u64 << 16 | need as u64));
    }

    const fn const_u64(self: &Self, tm: &Terms, t: u32, w: u32) Option<u64> {
        let full_w: u64 = if w == 64 {
            ~0u64
        } else {
            (1u64 << w as u64) - 1
        };
        let x = tm.ref_at(t);
        if x.op == T_INT {
            return Some(bits_of(tm.num(x), 64) & full_w);
        }
        let n = switch self.nat.get(&t) {
            Some(v) => *v,
            None => {
                return None;
            },
        };
        let kk = if Blaster::cut(x.op) {
            n.min(w)
        } else {
            n
        };
        if kk == 0 {
            return None;
        }
        let s = switch self.vk.get(&(t as u64 << 16 | kk as u64)) {
            Some(v) => (*v) as usize,
            None => {
                return None;
            },
        };
        let vs = self.vecs.as_slice();
        let mut val: u64 = 0;
        let last = (kk - 1) as usize;
        for i in 0..w {
            let idx = (i as usize).min(last);
            let lit = vs[s + idx];
            if lit > L_FALSE {
                return None;
            }
            if lit == L_TRUE {
                val |= 1u64 << i as u64;
            }
        }
        return Some(val);
    }

    // Flattens modular linear ops (`+`, `-`, unary `-`, exact/widening casts, full masks, sign-bit XOR)
    // modulo `2^kk` (`kk <= 64`) into a canonical sorted sum so algebraic equivalents hash-cons identically.
    fn try_mod_lin(self: &mut Self, tm: &Terms, root: u32, kk: u32, out: &mut Vector<u32>, force: bool) bool {
        if kk == 0 || kk > 64 {
            return false;
        }
        let mask_kk: u64 = if kk == 64 {
            ~0u64
        } else {
            (1u64 << kk as u64) - 1
        };
        let sign_bit: u64 = 1u64 << (kk - 1) as u64;
        let mut stk_t: [u32; 24] = [0; 24];
        let mut stk_s: [i8; 24] = [0; 24];
        let mut sp: usize = 1;
        stk_t[0] = root;
        stk_s[0] = 1;
        let mut terms: [u32; 16] = [0; 16];
        let mut coefs: [i64; 16] = [0; 16];
        let mut nterms: usize = 0;
        let mut cst: u64 = 0;
        let mut raw_ops: usize = 0;
        // Phase 1: bounded DFS flattening of mod-`2^kk` additive/subtractive/cast subterms into `(term, coef)` pairs.
        let mut steps: usize = 0;
        while sp > 0 {
            steps += 1;
            if steps > 48 {
                return false;
            }
            sp -= 1;
            let mut cur = stk_t[sp];
            let sgn = stk_s[sp];
            for _p in 0..8 {
                let cx = tm.ref_at(cur);
                if cx.op == T_CAST && !tm.is_bool(cx.a) {
                    let xa = tm.ref_at(cx.a);
                    if (exact_w(cx.w) || cx.w as u32 >= kk) && (exact_w(xa.w) || xa.w as u32 >= kk) {
                        cur = cx.a;
                        continue;
                    }
                } else if cx.op == T_BAND && !exact_w(cx.w) && cx.w as u32 >= kk {
                    if let Some(kb) = self.const_u64(tm, cx.b, kk) {
                        if (kb & mask_kk) == mask_kk {
                            cur = cx.a;
                            continue;
                        }
                    }
                    if let Some(ka) = self.const_u64(tm, cx.a, kk) {
                        if (ka & mask_kk) == mask_kk {
                            cur = cx.b;
                            continue;
                        }
                    }
                }
                break;
            }
            let cx = tm.ref_at(cur);
            if let Some(kv) = self.const_u64(tm, cur, kk) {
                cst = if sgn > 0 {
                    cst.wrapping_add(kv)
                } else {
                    cst.wrapping_sub(kv)
                };
                continue;
            }
            if cx.op == T_ADD {
                if sp + 2 > 24 {
                    return false;
                }
                stk_t[sp] = cx.b;
                stk_s[sp] = sgn;
                stk_t[sp + 1] = cx.a;
                stk_s[sp + 1] = sgn;
                sp += 2;
                raw_ops += 1;
                continue;
            }
            if cx.op == T_SUB {
                if sp + 2 > 24 {
                    return false;
                }
                stk_t[sp] = cx.b;
                stk_s[sp] = -sgn;
                stk_t[sp + 1] = cx.a;
                stk_s[sp + 1] = sgn;
                sp += 2;
                raw_ops += 1;
                continue;
            }
            if cx.op == T_NEG {
                if sp + 1 > 24 {
                    return false;
                }
                stk_t[sp] = cx.a;
                stk_s[sp] = -sgn;
                sp += 1;
                raw_ops += 1;
                continue;
            }
            if cx.op == T_BXOR && !exact_w(cx.w) && cx.w as u32 >= kk {
                let mut other = NONE;
                if let Some(kb) = self.const_u64(tm, cx.b, kk) {
                    if (kb & mask_kk) == sign_bit {
                        other = cx.a;
                    }
                }
                if other == NONE {
                    if let Some(ka) = self.const_u64(tm, cx.a, kk) {
                        if (ka & mask_kk) == sign_bit {
                            other = cx.b;
                        }
                    }
                }
                if other != NONE {
                    if sp + 1 > 24 {
                        return false;
                    }
                    cst = cst.wrapping_add(sign_bit);
                    stk_t[sp] = other;
                    stk_s[sp] = sgn;
                    sp += 1;
                    raw_ops += 1;
                    continue;
                }
            }
            if !self.has_vk_bits(tm, cur, kk) {
                return false;
            }
            let mut fi = NONE;
            for i in 0..nterms {
                if terms[i] == cur {
                    fi = i as u32;
                    break;
                }
            }
            if fi != NONE {
                coefs[fi as usize] += sgn;
            } else {
                if nterms == 16 {
                    return false;
                }
                terms[nterms] = cur;
                coefs[nterms] = sgn;
                nterms += 1;
            }
        }
        // Phase 2: compact cancelled terms, require unit (+/-1) coefficients, and bail if no simplification occurred.
        let mut live: usize = 0;
        for i in 0..nterms {
            let c = coefs[i];
            if c == 0 {
                continue;
            }
            if c != 1 && c != -1 {
                return false;
            }
            terms[live] = terms[i];
            coefs[live] = c;
            live += 1;
        }
        cst &= mask_kk;
        if !force && raw_ops < 2 && live >= 2 && cst == 0 {
            return false;
        }
        for i in 1..live {
            let kt = terms[i];
            let kc = coefs[i];
            let mut j = i;
            while j > 0 && terms[j - 1] > kt {
                terms[j] = terms[j - 1];
                coefs[j] = coefs[j - 1];
                j -= 1;
            }
            terms[j] = kt;
            coefs[j] = kc;
        }
        if live == 0 {
            Blaster::kbits(cst as i64, kk, out);
            return true;
        }
        if live == 1 && cst == 0 && coefs[0] == 1 {
            self.get(tm, terms[0], kk, out);
            return true;
        }
        let mut acc = self.take_v();
        // Phase 3: synthesize the reduced sum (`+` terms, then `-` terms, then constant offset) at width `kk`.
        let mut tv = self.take_v();
        let mut nxt = self.take_v();
        let mut has_acc = false;
        for i in 0..live {
            if coefs[i] == 1 {
                self.get(tm, terms[i], kk, &mut tv);
                if !has_acc {
                    acc.clear_copy();
                    acc.extend_copy(&tv);
                    has_acc = true;
                } else {
                    self.add(&acc, &tv, L_FALSE, &mut nxt);
                    let tmp = acc;
                    acc = nxt;
                    nxt = tmp;
                }
            }
        }
        if !has_acc {
            vec_simd_fill_u32(&mut acc, kk as usize, L_FALSE);
        }
        for i in 0..live {
            if coefs[i] == -1 {
                self.get(tm, terms[i], kk, &mut tv);
                self.sub(&acc, &tv, &mut nxt);
                let tmp = acc;
                acc = nxt;
                nxt = tmp;
            }
        }
        if cst != 0 {
            Blaster::kbits(cst as i64, kk, &mut tv);
            self.add(&acc, &tv, L_FALSE, &mut nxt);
            let tmp = acc;
            acc = nxt;
            nxt = tmp;
        }
        out.clear_copy();
        out.extend_copy(&acc);
        self.put_v(nxt);
        self.put_v(tv);
        self.put_v(acc);
        return true;
    }

    // Lowers one `(term_id << 16 | width)` demand into Tseitin gates and caches the resulting
    // formula literal (`k == KB`) or bit-vector (`vecs`/`vmap`). Nonlinear ops may be CEGAR-abstracted
    // into `self.abst` when `abst_on` is enabled; runs in the untrusted bit-blaster (non-TCB).
    fn build(self: &mut Self, tm: &Terms, d: u64) {
        let t = (d >> 16) as u32;
        let k = (d & 0xFFFF) as u32;
        let x = tm.at(t);
        if k == KB {
            let l = self.formula(tm, t, &x);
            self.fm.insert(t, l);
            return;
        }
        let kk = self.width(tm, t, k);
        let w = x.w as u32;
        let mut r = replace(&mut self.s_r, Vector::<u32>::new());
        let mut p = replace(&mut self.s_p, Vector::<u32>::new());
        let mut q = replace(&mut self.s_q, Vector::<u32>::new());
        r.clear_copy();
        p.clear_copy();
        q.clear_copy();
        // Phase 1: integer constants and linear arithmetic (`T_INT`, `T_ADD`, `T_SUB`, `T_NEG`, `T_ITE`).
        if x.op == T_INT {
            let xv = tm.num(&x);
            if xv.is_inline() {
                Blaster::kbits(xv.to_i64_inline(), kk, &mut r);
            } else {
                for i in 0..kk {
                    r.push(pick(num_bit(xv, i), L_TRUE, L_FALSE));
                }
            }
        } else if x.op == T_ADD || x.op == T_SUB {
            let mut pow2_m1 = false;
            if x.op == T_SUB && !exact_w(x.w) && !x.sg && kk == w && w <= 64 && tm.ref_at(x.b).op == T_INT && tm.num_at(
                x.b,
            ) == Num::one() {
                let (ka, nba) = self.sym_pow2(tm, x.a, w);
                if ka != NONE {
                    let mut ones = self.take_v();
                    vec_simd_fill_u32(&mut ones, w as usize, L_TRUE);
                    self.get(tm, ka, nba, &mut q);
                    self.barrel(&ones, &q, true, false, &mut r);
                    self.put_v(ones);
                    let rs = r.as_mut_slice();
                    let wu = w as usize;
                    for i in 0..wu {
                        rs[i] = rs[i] ^ 1;
                    }
                    pow2_m1 = true;
                }
            }
            if !pow2_m1 && !self.try_mod_lin(tm, t, kk, &mut r, false) {
                self.get(tm, x.a, kk, &mut p);
                self.get(tm, x.b, kk, &mut q);
                if x.op == T_SUB {
                    let qp = q.as_mut_slice();
                    let kku = kk as usize;
                    let ones4 = Simd::<u32, 4>::splat(1);
                    let mut i: usize = 0;
                    while i + 4 <= kku {
                        let v = simd::load::<u32, 4>(qp.as_slice(), i);
                        simd::store::<u32, 4>(qp, i, v ^ ones4);
                        i += 4;
                    }
                    while i < kku {
                        qp[i] = qp[i] ^ 1;
                        i += 1;
                    }
                }
                self.add(&p, &q, pick(x.op == T_SUB, L_TRUE, L_FALSE), &mut r);
            }
        } else if x.op == T_NEG {
            if !self.try_mod_lin(tm, t, kk, &mut r, false) {
                self.get(tm, x.a, kk, &mut q);
                let kku = kk as usize;
                vec_simd_fill_u32(&mut p, kku, L_FALSE);
                let qp = q.as_mut_slice();
                let ones4 = Simd::<u32, 4>::splat(1);
                let mut i: usize = 0;
                while i + 4 <= kku {
                    let v = simd::load::<u32, 4>(qp.as_slice(), i);
                    simd::store::<u32, 4>(qp, i, v ^ ones4);
                    i += 4;
                }
                while i < kku {
                    qp[i] = qp[i] ^ 1;
                    i += 1;
                }
                self.add(&p, &q, L_TRUE, &mut r);
            }
            // Phase 2: multiplication (CEGAR abstraction, power-of-two shift shortcut, or Wallace-tree `mul`).
        } else if x.op == T_MUL {
            if self.should_abstract(tm, t, &x, kk) {
                for _i in 0..kk {
                    r.push(self.fresh());
                }
                self.abst.push(AbstEntry { t: t, kk: kk, start: self.vecs.len() as u32, refined: false });
            } else {
                let (ka, nba) = self.sym_pow2(tm, x.a, kk);
                if ka != NONE {
                    self.get(tm, x.b, kk, &mut p);
                    self.get(tm, ka, nba, &mut q);
                    self.barrel(&p, &q, true, false, &mut r);
                } else {
                    let (kb, nbb) = self.sym_pow2(tm, x.b, kk);
                    if kb != NONE {
                        self.get(tm, x.a, kk, &mut p);
                        self.get(tm, kb, nbb, &mut q);
                        self.barrel(&p, &q, true, false, &mut r);
                    } else {
                        if kk >= 32 && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
                            self.has_nonlin = true;
                        }
                        self.get(tm, x.a, kk, &mut p);
                        self.get(tm, x.b, kk, &mut q);
                        self.mul(&p, &q, &mut r);
                    }
                }
            }
        } else if x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR {
            let mut mod_done = false;
            if x.op == T_BAND && w <= 64 && !exact_w(x.w) {
                let full_w: u64 = if w == 64 {
                    ~0u64
                } else {
                    (1u64 << w as u64) - 1
                };
                let (other, mv) = if let Some(kb) = self.const_u64(tm, x.b, w) {
                    (x.a, kb)
                } else if let Some(ka) = self.const_u64(tm, x.a, w) {
                    (x.b, ka)
                } else {
                    (NONE, 0u64)
                };
                if other != NONE && mv != 0 && (mv & mv.wrapping_add(1)) == 0 {
                    let oop = tm.ref_at(other).op;
                    if oop == T_ADD || oop == T_SUB || oop == T_NEG || oop == T_CAST || oop == T_BAND || oop == T_BXOR {
                        let m = pick(mv == full_w, w, mv.trailing_ones() as u32);
                        if m != 0 && m <= w && self.try_mod_lin(tm, other, m, &mut r, true) {
                            let wu = w as usize;
                            let mu = m as usize;
                            if wu > mu {
                                r.reserve(wu - mu);
                                for _z in mu..wu {
                                    r.push(L_FALSE);
                                }
                            }
                            sign_of(&mut r, x.sg);
                            mod_done = true;
                        }
                    }
                }
            }
            // Phase 3: bitwise logic, casts, and sign/zero extension.
            if !mod_done {
                self.get(tm, x.a, w, &mut p);
                self.get(tm, x.b, w, &mut q);
                let wu = w as usize;
                vec_prep_u32(&mut r, wu);
                let pp = p.as_slice();
                let qp = q.as_slice();
                let ones4 = Simd::<u32, 4>::splat(1);
                let mut i: usize = 0;
                while i + 4 <= wu {
                    let vp = simd::load::<u32, 4>(pp, i);
                    let vq = simd::load::<u32, 4>(qp, i);
                    if simd::reduce_max(vp | vq) <= L_FALSE {
                        let res = if x.op == T_BAND {
                            vp | vq
                        } else if x.op == T_BOR {
                            vp & vq
                        } else {
                            vp ^ vq ^ ones4
                        };
                        simd::store::<u32, 4>(&mut r, i, res);
                    } else {
                        for lane in 0usize..4 {
                            let a = vp[lane];
                            let b = vq[lane];
                            r[i + lane] = if x.op == T_BAND {
                                self.and2(a, b)
                            } else if x.op == T_BOR {
                                self.and2(a ^ 1, b ^ 1) ^ 1
                            } else {
                                self.xor2(a, b)
                            };
                        }
                    }
                    i += 4;
                }
                while i < wu {
                    let a = p[i];
                    let b = q[i];
                    r[i] = if x.op == T_BAND {
                        self.and2(a, b)
                    } else if x.op == T_BOR {
                        self.and2(a ^ 1, b ^ 1) ^ 1
                    } else {
                        self.xor2(a, b)
                    };
                    i += 1;
                }
                sign_of(&mut r, x.sg);
            }
        } else if x.op == T_CAST && tm.is_bool(x.a) {
            let n = if exact_w(x.w) {
                kk
            } else {
                w
            } as usize;
            vec_prep_u32(&mut r, n);
            r[0] = *self.fm.get(&x.a).unwrap();
            if n > 1 {
                simd_fill_u32(r.as_mut_slice()[1..n], L_FALSE);
            }
            if !exact_w(x.w) {
                sign_of(&mut r, x.sg);
            }
        } else if x.op == T_CAST && exact_w(x.w) {
            self.get(tm, x.a, kk, &mut r);
        } else if x.op == T_BNOT || x.op == T_CAST {
            let mut cast_done = false;
            if x.op == T_CAST && w <= 64 {
                let xa = tm.ref_at(x.a);
                let aop = xa.op;
                if (exact_w(xa.w) || xa.w as u32 >= w) && (aop == T_ADD || aop == T_SUB || aop == T_NEG || aop == T_CAST || aop == T_BAND || aop == T_BXOR) {
                    if self.try_mod_lin(tm, x.a, w, &mut r, true) {
                        sign_of(&mut r, x.sg);
                        cast_done = true;
                    }
                }
            }
            if !cast_done {
                self.get(tm, x.a, w, &mut p);
                let wu = w as usize;
                vec_prep_u32(&mut r, wu);
                let rp = r.as_mut_slice();
                let pp = p.as_slice();
                if x.op == T_BNOT {
                    let ones4 = Simd::<u32, 4>::splat(1);
                    let mut i: usize = 0;
                    while i + 4 <= wu {
                        let v = simd::load::<u32, 4>(pp, i);
                        simd::store::<u32, 4>(rp, i, v ^ ones4);
                        i += 4;
                    }
                    while i < wu {
                        rp[i] = pp[i] ^ 1;
                        i += 1;
                    }
                } else {
                    simd_copy_u32(rp, pp[0..wu]);
                }
                sign_of(&mut r, x.sg);
            }
            // Phase 4: shifts, division/remainder (with optional CEGAR abstraction), and bit-count/float/leaf fallbacks.
        } else if x.op == T_SHL || x.op == T_SHR {
            self.shift(tm, &x, &mut r);
        } else if x.op == T_DIV || x.op == T_REM {
            if self.should_abstract(tm, t, &x, kk) {
                if x.op == T_DIV && !exact_w(x.w) {
                    self.fresh_of(w, x.sg, &mut r);
                } else {
                    for _i in 0..kk {
                        r.push(self.fresh());
                    }
                }
                self.abst.push(AbstEntry { t: t, kk: kk, start: self.vecs.len() as u32, refined: false });
            } else {
                if !Blaster::is_pow2_const(tm, x.b) {
                    self.has_nonlin = true;
                }
                self.divide(tm, &x, &mut r);
            }
        } else if x.op == T_CLZ {
            let aw = tm.at(x.a).w as usize;
            let mode = tm.num_ref(&x).to_i64();
            self.get(tm, x.a, aw as u32, &mut p);
            let mut bw: usize = 1;
            while bw < 16 && 1usize << bw <= aw {
                bw += 1;
            }
            let mut acc = self.take_v();
            Blaster::kbits(pick(mode == 1, 0i64, aw as i64), bw as u32, &mut acc);
            let mut kv = self.take_v();
            let mut nxt = self.take_v();
            if mode == 2 {
                let mut i = aw;
                while i > 0 {
                    i -= 1;
                    Blaster::kbits(i as i64, bw as u32, &mut kv);
                    self.mux_vec(p[i], &kv, &acc, &mut nxt);
                    acc.clear_copy();
                    acc.extend_copy(&nxt);
                }
            } else {
                for i in 0..aw {
                    let v = pick(mode == 1, i as i64 + 1, aw as i64 - 1 - i as i64);
                    Blaster::kbits(v, bw as u32, &mut kv);
                    self.mux_vec(p[i], &kv, &acc, &mut nxt);
                    acc.clear_copy();
                    acc.extend_copy(&nxt);
                }
            }
            for i in 0..bw {
                r.push(acc[i]);
            }
            self.put_v(acc);
            self.put_v(kv);
            self.put_v(nxt);
            r.push(L_FALSE);
        } else if float_op(x.op) {
            self.float_value(tm, &x, &mut r);
            self.keep(t, &r);
            self.s_r = r;
            self.s_p = p;
            self.s_q = q;
            self.float_lemmas(tm, t, &x);
            return;
        } else if x.op == T_ORD {
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            self.get(tm, x.a, n, &mut p);
            self.get(tm, x.b, n, &mut q);
            let lt = self.slt(&p, &q);
            let eq = self.eqv(&p, &q);
            r.push(eq ^ 1);
            r.push(lt);
        } else {
            self.fresh_of(w, x.sg, &mut r);
            self.leaves.push(t);
        }
        self.keep(t, &r);
        self.s_r = r;
        self.s_p = p;
        self.s_q = q;
    }

    fn formula(self: &mut Self, tm: &Terms, t: u32, x: &Term) u32 {
        if x.op == T_BOOL {
            return pick(x.k_ix == 0, L_FALSE, L_TRUE);
        }
        if x.op == T_NOT {
            return *self.fm.get(&x.a).unwrap() ^ 1;
        }
        if x.op == T_AND || x.op == T_OR || x.op == T_EQ || x.op == T_NE {
            if let Some(a0) = self.fm.get(&x.a) {
                let a = *a0;
                if let Some(b0) = self.fm.get(&x.b) {
                    let b = *b0;
                    if x.op == T_AND || x.op == T_OR {
                        let ne = (x.op == T_OR) as u32;
                        return self.and2(a ^ ne, b ^ ne) ^ ne;
                    }
                    if tm.is_bool(x.a) && tm.is_bool(x.b) {
                        return self.xor2(a, b) ^ (x.op == T_EQ) as u32;
                    }
                }
            }
        }
        if self.bits && Blaster::is_cmp(tm, x) {
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            let mut p = replace(&mut self.s_p, Vector::<u32>::new());
            let mut q = replace(&mut self.s_q, Vector::<u32>::new());
            self.get(tm, x.a, n, &mut p);
            self.get(tm, x.b, n, &mut q);
            let res = if x.op == T_LT {
                self.slt(&p, &q)
            } else if x.op == T_LE {
                self.slt(&q, &p) ^ 1
            } else {
                self.eqv(&p, &q) ^ (x.op == T_NE) as u32
            };
            self.s_p = p;
            self.s_q = q;
            return res;
        }
        if self.bits && float_op(x.op) {
            return self.float_cmp(tm, x);
        }
        let v = self.atom(t, SEL_ATOM);
        if !self.bits && Blaster::is_cmp(tm, x) && (x.op == T_EQ || x.op == T_NE) {
            let lt = self.atom(t, SEL_LT);
            let gt = self.atom(t, SEL_GT);
            self.cnf.push_clause(v ^ (x.op == T_NE) as u32, lt, gt);
        }
        return v;
    }

    fn atom(self: &mut Self, t: u32, sel: u64) u32 {
        if !self.bits && sel == SEL_ATOM {
            let ti = t as usize;
            if ti < self.sk_atom_stamp.len() {
                if self.sk_atom_stamp[ti] == self.sk_now {
                    return self.sk_atom_var[ti] << 1;
                }
            } else {
                vec_grow_zero_u16(&mut self.sk_atom_stamp, ti + 1);
                self.sk_atom_var.resize_default(ti + 1);
            }
            let l = self.fresh();
            self.sk_atom_stamp.set(ti, self.sk_now);
            self.sk_atom_var.set(ti, l >> 1);
            return l;
        }
        let key = t as u64 << 2 | sel;
        let (hit, sv) = self.atoms.probe_or_slot(key);
        if hit {
            return sv << 1;
        }
        let l = self.fresh();
        self.atoms.put_at(sv, key, l >> 1);
        return l;
    }

    // Bit-blasts `a << b` / `a >> b`. Out-of-range counts (`b < 0` or `b >= w`) leave standard shifts
    // unconstrained (any value of the type), while wide shifts (`k == 1`) yield `0` (or `-1` on signed `>>` of `< 0`).
    pub(module) fn shift(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let w = x.w as u32;
        let left = x.op == T_SHL;
        let arith = !left && x.sg;
        let mut xa = self.take_v();
        let mut cb = self.take_v();
        self.get(tm, x.a, w, &mut xa);
        let nb = self.nat_of(tm, x.b);
        self.get(tm, x.b, nb, &mut cb);
        let nw = nb.max(min_bits(wide(w)));
        let mut bw = self.take_v();
        let mut wv = self.take_v();
        for i in 0..nw {
            bw.push(cb[i.min(nb - 1) as usize]);
            wv.push(pick(i < 32 && (w >> i & 1) != 0, L_TRUE, L_FALSE));
        }
        let nonneg = cb[(nb - 1) as usize] ^ 1;
        let below = self.slt(&bw, &wv);
        self.put_v(wv);
        self.put_v(bw);
        let inr = self.and2(nonneg, below);
        let n = if arith {
            self.nat_of(tm, x.a).max(w)
        } else {
            w
        };
        let mut sh = self.take_v();
        let mut neg = L_FALSE;
        if arith && n == w {
            neg = xa[(w - 1) as usize];
            self.barrel(&xa, &cb, false, true, &mut sh);
            self.put_v(xa);
        } else if arith {
            let mut aa = self.take_v();
            self.get(tm, x.a, n, &mut aa);
            neg = aa[(n - 1) as usize];
            if neg == L_TRUE {
                self.put_v(xa);
                self.barrel(&aa, &cb, false, true, &mut sh);
                self.put_v(aa);
            } else {
                self.barrel(&xa, &cb, false, false, &mut sh);
                self.put_v(xa);
                sign_of(&mut sh, x.sg);
                for _i in w..n {
                    sh.push(sh[(w - 1) as usize]);
                }
                if neg == L_FALSE {
                    self.put_v(aa);
                } else {
                    let mut fl = self.take_v();
                    self.barrel(&aa, &cb, false, true, &mut fl);
                    self.put_v(aa);
                    let mut m = self.take_v();
                    self.mux_vec(neg, &fl, &sh, &mut m);
                    self.put_v(fl);
                    self.put_v(sh);
                    sh = m;
                }
            }
        } else {
            let mut pair_done = false;
            if w >= 8 && w <= 64 && (w & w - 1) == 0 {
                let mut inner_t = x.a;
                for _p in 0..4 {
                    let ix = tm.ref_at(inner_t);
                    if ix.op == T_CAST && !tm.is_bool(ix.a) && ix.w as u32 == w && tm.ref_at(ix.a).w as u32 == w {
                        inner_t = ix.a;
                    } else {
                        break;
                    }
                }
                let ix = tm.ref_at(inner_t);
                let match_op = if left {
                    ix.op == T_SHR && ix.w as u32 == w && (!ix.sg || self.nat_of(tm, ix.a) <= w)
                } else {
                    ix.op == T_SHL && ix.w as u32 == w
                };
                if match_op && self.has_vk_bits(tm, ix.a, w) {
                    let kb = ix.b;
                    let xb = x.b;
                    let kbx = tm.ref_at(kb);
                    let xbx = tm.ref_at(xb);
                    let same_k = kb == xb || kbx.op == T_CAST && kbx.a == xb && !tm.is_bool(xb) && (exact_w(kbx.w) || kbx.w as u32 >= w) || xbx.op == T_CAST && xbx.a == kb && !tm.is_bool(
                        kb,
                    ) && (exact_w(xbx.w) || xbx.w as u32 >= kbx.w as u32) && (exact_w(kbx.w) || kbx.w as u32 >= w);
                    if same_k {
                        let mut yv = self.take_v();
                        self.get(tm, ix.a, w, &mut yv);
                        let mut ones = self.take_v();
                        vec_simd_fill_u32(&mut ones, w as usize, L_TRUE);
                        let mut mask = self.take_v();
                        self.barrel(&ones, &cb, left, false, &mut mask);
                        self.put_v(ones);
                        let wu = w as usize;
                        vec_prep_u32(&mut sh, wu);
                        let shs = sh.as_mut_slice();
                        let yvs = yv.as_slice();
                        let ms = mask.as_slice();
                        for i in 0..wu {
                            shs[i] = self.and2(yvs[i], ms[i]);
                        }
                        self.put_v(mask);
                        self.put_v(yv);
                        sign_of(&mut sh, x.sg);
                        pair_done = true;
                    }
                }
            }
            if !pair_done {
                self.barrel(&xa, &cb, left, false, &mut sh);
                sign_of(&mut sh, x.sg);
            }
            self.put_v(xa);
        }
        self.put_v(cb);
        if inr == L_TRUE {
            r.extend_copy(&sh);
            self.put_v(sh);
            return;
        }
        let mut other = self.take_v();
        self.fresh_of(w, x.sg, &mut other);
        for _i in other.len() as u32..sh.len() as u32 {
            other.push(other[other.len() - 1]);
        }
        if x.k_ix != 0 {
            let big = self.and2(nonneg, below ^ 1);
            let mut past = self.take_v();
            for _i in 0..sh.len() {
                past.push(pick(arith, neg, L_FALSE));
            }
            let mut m = self.take_v();
            self.mux_vec(big, &past, &other, &mut m);
            self.put_v(past);
            self.put_v(other);
            other = m;
        }
        self.mux_vec(inr, &sh, &other, r);
        self.put_v(other);
        self.put_v(sh);
    }

    // Synthesizes a logarithmic barrel shifter (`v << c` or `v >> c`) of width `n = v.len()`.
    // When `fill` is true on a right shift, performs arithmetic sign-extension via `~((~v) >> c)`
    // (or direct `lshr` when sign is known) to avoid duplicating mux trees across sign cases.
    fn barrel(self: &mut Self, v: &Vector<u32>, c: &Vector<u32>, left: bool, fill: bool, out: &mut Vector<u32>) {
        let n = v.len();
        // Phase 1: arithmetic right shift reduction to logical shift on sign-constant or symbolic-count inputs.
        if !left && fill && n >= 2 {
            let sign = v[n - 1];
            if sign == L_FALSE {
                self.barrel(v, c, false, false, out);
                return;
            }
            if sign != L_TRUE {
                let mut has_sym_c = false;
                let mut si: usize = 0;
                for _s in 0..16 {
                    if 1usize << si >= n {
                        break;
                    }
                    let sb = c[si.min(c.len() - 1)];
                    if sb != L_FALSE && sb != L_TRUE {
                        has_sym_c = true;
                        break;
                    }
                    si += 1;
                }
                if has_sym_c {
                    let mut lshr_v = self.take_v();
                    self.barrel(v, c, false, false, &mut lshr_v);
                    let mut ones = self.take_v();
                    vec_simd_fill_u32(&mut ones, n, L_TRUE);
                    let mut mask = self.take_v();
                    self.barrel(&ones, c, false, false, &mut mask);
                    self.put_v(ones);
                    vec_prep_u32(out, n);
                    let os = out.as_mut_slice();
                    let ls = lshr_v.as_slice();
                    let ms = mask.as_slice();
                    for j in 0..n - 1 {
                        let fbit = self.and2(sign, ms[j] ^ 1);
                        os[j] = self.or2(ls[j], fbit);
                    }
                    os[n - 1] = sign;
                    self.put_v(mask);
                    self.put_v(lshr_v);
                    return;
                }
            }
        }
        // Phase 2: 128-bit split-half specialization (two 64-bit shifts merged by bit 6) to cut mux fanout.
        if n == 128 && !fill {
            let clen = c.len();
            let mut sym_lo = false;
            for i in 0..6usize {
                let sb = c[i.min(clen - 1)];
                if sb != L_FALSE && sb != L_TRUE {
                    sym_lo = true;
                    break;
                }
            }
            if sym_lo {
                let mut lo = self.take_v();
                let mut hi = self.take_v();
                vec_prep_u32(&mut lo, 64);
                vec_prep_u32(&mut hi, 64);
                simd_copy_u32(&mut lo, &v[0..64]);
                simd_copy_u32(&mut hi, &v[64..128]);
                let mut c6 = self.take_v();
                let mut inv_c6 = self.take_v();
                vec_prep_u32(&mut c6, 6);
                vec_prep_u32(&mut inv_c6, 6);
                for i in 0..6usize {
                    let sb = c[i.min(clen - 1)];
                    c6.set(i, sb);
                    inv_c6.set(i, sb ^ 1);
                }
                let s6 = c[6usize.min(clen - 1)];
                let mut lo_out = self.take_v();
                let mut hi_out = self.take_v();
                if !left {
                    let mut lo_lo = self.take_v();
                    self.barrel(&lo, &c6, false, false, &mut lo_lo);
                    self.barrel(&hi, &c6, false, false, &mut hi_out);
                    let mut hi_shl1 = self.take_v();
                    vec_prep_u32(&mut hi_shl1, 64);
                    hi_shl1.set(0, L_FALSE);
                    simd_copy_u32(hi_shl1.index_range_mut(1..64), &hi[0..63]);
                    let mut lo_hi = self.take_v();
                    self.barrel(&hi_shl1, &inv_c6, true, false, &mut lo_hi);
                    self.put_v(hi_shl1);
                    vec_prep_u32(&mut lo_out, 64);
                    for j in 0..64usize {
                        lo_out.set(j, self.or2(lo_lo[j], lo_hi[j]));
                    }
                    self.put_v(lo_hi);
                    self.put_v(lo_lo);
                    vec_prep_u32(out, 128);
                    if s6 == L_FALSE {
                        simd_copy_u32(out.index_range_mut(0..64), &lo_out[0..64]);
                        simd_copy_u32(out.index_range_mut(64..128), &hi_out[0..64]);
                    } else if s6 == L_TRUE {
                        simd_copy_u32(out.index_range_mut(0..64), &hi_out[0..64]);
                        simd_fill_u32(out.index_range_mut(64..128), L_FALSE);
                    } else {
                        let ns6 = s6 ^ 1;
                        for j in 0..64usize {
                            out.set(j, self.mux(s6, hi_out[j], lo_out[j]));
                            out.set(64 + j, self.and2(ns6, hi_out[j]));
                        }
                    }
                } else {
                    self.barrel(&lo, &c6, true, false, &mut lo_out);
                    let mut hi_hi = self.take_v();
                    self.barrel(&hi, &c6, true, false, &mut hi_hi);
                    let mut lo_shr1 = self.take_v();
                    vec_prep_u32(&mut lo_shr1, 64);
                    simd_copy_u32(lo_shr1.index_range_mut(0..63), &lo[1..64]);
                    lo_shr1.set(63, L_FALSE);
                    let mut hi_lo = self.take_v();
                    self.barrel(&lo_shr1, &inv_c6, false, false, &mut hi_lo);
                    self.put_v(lo_shr1);
                    vec_prep_u32(&mut hi_out, 64);
                    for j in 0..64usize {
                        hi_out.set(j, self.or2(hi_hi[j], hi_lo[j]));
                    }
                    self.put_v(hi_lo);
                    self.put_v(hi_hi);
                    vec_prep_u32(out, 128);
                    if s6 == L_FALSE {
                        simd_copy_u32(out.index_range_mut(0..64), &lo_out[0..64]);
                        simd_copy_u32(out.index_range_mut(64..128), &hi_out[0..64]);
                    } else if s6 == L_TRUE {
                        simd_fill_u32(out.index_range_mut(0..64), L_FALSE);
                        simd_copy_u32(out.index_range_mut(64..128), &lo_out[0..64]);
                    } else {
                        let ns6 = s6 ^ 1;
                        for j in 0..64usize {
                            out.set(j, self.and2(ns6, lo_out[j]));
                            out.set(64 + j, self.mux(s6, lo_out[j], hi_out[j]));
                        }
                    }
                }
                self.put_v(hi_out);
                self.put_v(lo_out);
                self.put_v(inv_c6);
                self.put_v(c6);
                self.put_v(hi);
                self.put_v(lo);
                return;
            }
        }
        let mut cur = replace(&mut self.s_pp, Vector::<u32>::new());
        let mut nxt = replace(&mut self.s_acc, Vector::<u32>::new());
        cur.clear_copy();
        // Phase 3: generic `log2(n)` staged mux network, skipping constant-zero shift bits.
        cur.extend_copy(v);
        let mut i: usize = 0;
        for _s in 0..16 {
            if 1usize << i >= n {
                break;
            }
            let s = c[i.min(c.len() - 1)];
            if s == L_FALSE {
                i += 1;
                continue;
            }
            let d = 1usize << i;
            if s == L_TRUE {
                vec_prep_u32(&mut nxt, n);
                let np = nxt.as_mut_slice();
                let cp = cur.as_slice();
                if left {
                    let z = d.min(n);
                    simd_fill_u32(np[0..z], L_FALSE);
                    if n > z {
                        simd_copy_u32(np[z..n], cp[0..n - z]);
                    }
                } else {
                    let keep = if n > d {
                        n - d
                    } else {
                        0
                    };
                    if keep > 0 {
                        simd_copy_u32(np[0..keep], cp[d..d + keep]);
                    }
                    let fv = pick(fill, cp[n - 1], L_FALSE);
                    if n > keep {
                        simd_fill_u32(np[keep..n], fv);
                    }
                }
                let tmp = cur;
                cur = nxt;
                nxt = tmp;
                i += 1;
                continue;
            }
            nxt.clear_copy();
            for j in 0..n {
                let moved = if left && j >= d {
                    cur[j - d]
                } else if left {
                    L_FALSE
                } else if j + d < n {
                    cur[j + d]
                } else {
                    pick(fill, cur[n - 1], L_FALSE)
                };
                nxt.push(self.mux(s, moved, cur[j]));
            }
            let tmp = cur;
            cur = nxt;
            nxt = tmp;
            i += 1;
        }
        out.clear_copy();
        out.extend_copy(&cur);
        self.s_pp = cur;
        self.s_acc = nxt;
    }

    // Truncated-toward-zero division/remainder (remainder takes dividend sign). Zero divisor or
    // fixed-width quotient overflow leaves the result unconstrained (any value of the type).
    fn divide(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let w = x.w as u32;
        let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
        let mut av = self.take_v();
        let mut bv = self.take_v();
        self.get(tm, x.a, n, &mut av);
        self.get(tm, x.b, n, &mut bv);
        let sa = av[(n - 1) as usize];
        let sb = bv[(n - 1) as usize];
        let mut ua = self.take_v();
        let mut ub = self.take_v();
        self.neg_if(sa, &av, &mut ua);
        self.neg_if(sb, &bv, &mut ub);
        self.put_v(av);
        let mut q0 = self.take_v();
        let mut rem = self.take_v();
        q0.reserve(n as usize);
        rem.reserve(n as usize);
        for _i in 0..n {
            q0.push(L_FALSE);
            rem.push(L_FALSE);
        }
        let mut a_bits: usize = 0;
        let mut b_bits: usize = 0;
        // Phase 1: measure effective bit-widths of `|a|` and `|b|` to prune leading-zero restoring steps.
        let mut b_const = true;
        let mut b_ones: usize = 0;
        let mut b_first_one: usize = 0;
        let mut b_hi_true: usize = n as usize;
        for j in 0..n as usize {
            if ua[j] != L_FALSE {
                a_bits = j + 1;
            }
            let bj = ub[j];
            if bj != L_FALSE {
                b_bits = j + 1;
                if bj == L_TRUE {
                    if b_ones == 0 {
                        b_first_one = j;
                    }
                    b_ones += 1;
                    b_hi_true = j;
                } else {
                    b_const = false;
                }
            }
        }
        // Phase 2: unsigned magnitude division (zero shortcut, power-of-two shift, or restoring long division).
        if b_bits == 0 || a_bits == 0 {
            self.put_v(ub);
            self.put_v(ua);
        } else if b_const && b_ones == 1 {
            let k = b_first_one;
            for j in 0..n as usize {
                if j + k < n as usize {
                    q0.set(j, ua[j + k]);
                }
            }
            for j in 0..k {
                rem.set(j, ua[j]);
            }
            self.put_v(ub);
            self.put_v(ua);
        } else {
            let (kb, nbb) = self.sym_pow2(tm, x.b, n);
            if kb != NONE {
                let mut cb = self.take_v();
                self.get(tm, kb, nbb, &mut cb);
                self.barrel(&ua, &cb, false, false, &mut q0);
                self.put_v(cb);
                if x.op == T_REM {
                    let mut kv = self.take_v();
                    let mut mask = self.take_v();
                    Blaster::kbits(1, n, &mut kv);
                    self.sub(&ub, &kv, &mut mask);
                    for j in 0..n as usize {
                        rem.set(j, self.and2(ua[j], mask[j]));
                    }
                    self.put_v(mask);
                    self.put_v(kv);
                }
                b_hi_true = 0;
                self.put_v(ub);
                self.put_v(ua);
            } else {
                let mut wide_r = self.take_v();
                let mut negb = self.take_v();
                let mut diff = self.take_v();
                for j in 0..b_bits {
                    negb.push(ub[j] ^ 1);
                }
                self.put_v(ub);
                negb.push(L_TRUE);
                negb.push(L_TRUE);
                for s in 0..a_bits {
                    if !self.ok {
                        self.put_v(diff);
                        self.put_v(negb);
                        self.put_v(wide_r);
                        self.put_v(rem);
                        self.put_v(q0);
                        self.put_v(ua);
                        self.put_v(bv);
                        return;
                    }
                    let i = a_bits - 1 - s;
                    if b_hi_true < n as usize && s < b_hi_true {
                        let mut j = s;
                        while j > 0 {
                            rem.set(j, rem[j - 1]);
                            j -= 1;
                        }
                        rem.set(0, ua[i]);
                        continue;
                    }
                    wide_r.clear_copy();
                    wide_r.push(ua[i]);
                    for j in 0..b_bits {
                        wide_r.push(rem[j]);
                    }
                    wide_r.push(L_FALSE);
                    self.add(&wide_r, &negb, L_TRUE, &mut diff);
                    let ge = diff[b_bits + 1] ^ 1;
                    q0.set(i, ge);
                    for j in 0..b_bits {
                        rem.set(j, self.mux(ge, diff[j], wide_r[j]));
                    }
                }
                self.put_v(diff);
                self.put_v(negb);
                self.put_v(wide_r);
                self.put_v(ua);
            }
        }
        let mut nz = if b_hi_true < n as usize {
            L_TRUE
        } else {
            L_FALSE
        };
        // Phase 3: restore signs (`q` gets `sa ^ sb`, `rem` gets `sa`) and guard definedness (`b != 0` and in-range).
        if nz == L_FALSE && b_bits != 0 {
            for j in 0..n as usize {
                nz = self.and2(nz ^ 1, bv[j] ^ 1) ^ 1;
            }
        }
        self.put_v(bv);
        let mut q = self.take_v();
        q0.push(L_FALSE);
        let sq = self.xor2(sa, sb);
        self.neg_if(sq, &q0, &mut q);
        self.put_v(q0);
        let mut val = self.take_v();
        let mut other = self.take_v();
        if exact_w(x.w) && x.op == T_DIV {
            let na = self.nat_of(tm, x.a) + 1;
            for i in 0..na {
                val.push(q[i.min(n) as usize]);
                other.push(self.fresh());
            }
            if nz == L_TRUE {
                r.extend_copy(&val);
            } else {
                self.mux_vec(nz, &val, &other, r);
            }
            self.put_v(other);
            self.put_v(val);
            self.put_v(q);
            self.put_v(rem);
            return;
        }
        if x.op == T_REM {
            let kk = self.nat_of(tm, x.a).min(self.nat_of(tm, x.b));
            rem.push(L_FALSE);
            let mut rs = self.take_v();
            self.neg_if(sa, &rem, &mut rs);
            for i in 0..kk {
                val.push(rs[i.min(n) as usize]);
                other.push(self.fresh());
            }
            self.put_v(rs);
            if exact_w(x.w) {
                if nz == L_TRUE {
                    r.extend_copy(&val);
                } else {
                    self.mux_vec(nz, &val, &other, r);
                }
                self.put_v(other);
                self.put_v(val);
                self.put_v(q);
                self.put_v(rem);
                return;
            }
        }
        self.put_v(rem);
        let (lo, hi) = Terms::range(x.w, x.sg);
        let m = (n + 1).max(w + 1);
        let mut qm = self.take_v();
        // Phase 4: fixed-width signed/unsigned quotient overflow check (`lo <= q <= hi`) and mux with unconstrained fallback.
        let mut lv = self.take_v();
        let mut hv = self.take_v();
        for i in 0..m {
            qm.push(q[i.min(n) as usize]);
            lv.push(pick(num_bit(lo, i), L_TRUE, L_FALSE));
            hv.push(pick(num_bit(hi, i), L_TRUE, L_FALSE));
        }
        self.put_v(q);
        let under = self.slt(&qm, &lv);
        let over = self.slt(&hv, &qm);
        self.put_v(hv);
        self.put_v(lv);
        let fits = self.and2(under ^ 1, over ^ 1);
        let def = self.and2(nz, fits);
        if x.op == T_DIV {
            let kk = w + (!x.sg) as u32;
            for i in 0..kk {
                val.push(qm[i.min(m - 1) as usize]);
            }
            self.fresh_of(w, x.sg, &mut other);
        }
        self.put_v(qm);
        if def == L_TRUE {
            r.extend_copy(&val);
        } else {
            self.mux_vec(def, &val, &other, r);
        }
        self.put_v(other);
        self.put_v(val);
    }

    const fn fmt(w: u32, fd: u64) (u32, u32, bool) {
        let m = (fd & 0xFFFF) as u32;
        return w - 1 - m, m, (fd & FD_FINITE) != 0;
    }

    pub(module) const fn fx_of(w: u32, fd: u64) u32 {
        let (e, _m, _fo) = Blaster::fmt(w, fd);
        return (e + 4).max(16);
    }

    fn unpack(self: &mut Self, x: &Vector<u32>, w: u32, fd: u64) Fp {
        let (e, m, fo) = Blaster::fmt(w, fd);
        let en = self.any(x, m as usize, (m + e) as usize);
        let eall = self.all(x, m as usize, (m + e) as usize);
        let fnz = self.any(x, 0, m as usize);
        let mut sig = Vector::<u32>::with_capacity((m + 1) as usize);
        for i in 0..m {
            sig.push(x[i as usize]);
        }
        sig.push(en);
        let mut ee = Vector::<u32>::with_capacity(self.fx as usize);
        for i in 0..self.fx {
            ee.push(
                if i == 0 {
                    self.or2(x[m as usize], en ^ 1)
                } else if i < e {
                    x[(m + i) as usize]
                } else {
                    L_FALSE
                },
            );
        }
        let (inf, nan) = if fo {
            let fall = self.all(x, 0, m as usize);
            (L_FALSE, self.and2(eall, fall))
        } else {
            (self.and2(eall, fnz ^ 1), self.and2(eall, fnz))
        };
        return Fp { s: x[(w - 1) as usize], zero: self.and2(en ^ 1, fnz ^ 1), inf: inf, nan: nan, sig: sig, ee: ee };
    }

    fn normalize(self: &mut Self, v: &Vector<u32>, out: &mut Vector<u32>, lz: &mut Vector<u32>) {
        let n = v.len();
        let mut cur = v.clone();
        let mut nxt = Vector::<u32>::with_capacity(n);
        lz.clear_copy();
        for _i in 0..self.fx {
            lz.push(L_FALSE);
        }
        let mut j: usize = 0;
        for _s in 0..16 {
            if 1usize << j + 1 >= n {
                break;
            }
            j += 1;
        }
        for s in 0..j + 1 {
            let jj = j - s;
            let k = 1usize << jj;
            if k >= n {
                continue;
            }
            let z = self.any(&cur, n - k, n) ^ 1;
            nxt.clear_copy();
            for i in 0..n {
                let moved = pick(i >= k, cur[i - pick(i >= k, k, 0)], L_FALSE);
                nxt.push(self.mux(z, moved, cur[i]));
            }
            cur.clear_copy();
            cur.extend_copy(&nxt);
            lz.set(jj, z);
        }
        out.clear_copy();
        out.extend_copy(&cur);
    }

    fn shr_sticky(self: &mut Self, v: &Vector<u32>, amt: &Vector<u32>, out: &mut Vector<u32>) {
        let n = v.len();
        let mut cur = v.clone();
        let mut nxt = Vector::<u32>::with_capacity(n);
        let mut i: usize = 0;
        for _s in 0..32 {
            if 1usize << i >= n || i >= amt.len() {
                break;
            }
            let s = amt[i];
            let d = 1usize << i;
            let st = self.any(&cur, 0, d);
            nxt.clear_copy();
            for j in 0..n {
                let moved = pick(j + d < n, cur[(j + d).min(n - 1)], L_FALSE);
                nxt.push(self.mux(s, moved, cur[j]));
            }
            let lsb = self.and2(s, st);
            nxt.set(0, self.or2(nxt[0], lsb));
            cur.clear_copy();
            cur.extend_copy(&nxt);
            i += 1;
        }
        let big = self.any(amt, i, amt.len());
        let all = self.any(v, 0, n);
        out.clear_copy();
        for j in 0..n {
            out.push(self.mux(big, pick(j == 0, all, L_FALSE), cur[j]));
        }
    }

    // Rounds `(-1)^s * x * 2^z` to IEEE format `(w, fd)` (nearest-even, or `tie_up` when `tie_on` holds).
    // `x` may carry a trailing sticky bit: sound whenever the rounding unit is at least 2 LSBs of `x`.
    fn round_pack(
        self: &mut Self,
        s: u32,
        x0: &Vector<u32>,
        z0: &Vector<u32>,
        zs: u32,
        w: u32,
        fd: u64,
        norm: bool,
        out: &mut Vector<u32>,
    ) {
        let (e, m, fo) = Blaster::fmt(w, fd);
        let fx = self.fx;
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut x = Vector::<u32>::new();
        let mut z = Vector::<u32>::new();
        let pad = (m + 3).max(x0.len() as u32) - x0.len() as u32;
        for _i in 0..pad {
            x.push(L_FALSE);
        }
        x.extend_copy(x0);
        self.sub_k(z0, pad, &mut z);
        let n = x.len() as u32;
        let nz = self.any(&x, 0, n as usize);
        let mut xn = Vector::<u32>::new();
        let mut lz = Vector::<u32>::new();
        if norm {
            self.normalize(&x, &mut xn, &mut lz);
        } else {
            xn.extend_copy(&x);
            Blaster::kbits(0, fx, &mut lz);
        }
        let mut t = Vector::<u32>::new();
        let mut be = Vector::<u32>::new();
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(n as i64 - 1 + bias, fx, &mut kv);
        self.add(&z, &kv, L_FALSE, &mut t);
        self.sub(&t, &lz, &mut be);
        Blaster::kbits(1, fx, &mut kv);
        let tiny = self.slt(&be, &kv);
        let mut d = Vector::<u32>::new();
        self.sub(&kv, &be, &mut d);
        let mut zero = Vector::<u32>::new();
        Blaster::kbits(0, fx, &mut zero);
        let mut sh = Vector::<u32>::new();
        self.mux_vec(tiny, &d, &zero, &mut sh);
        let mut y = Vector::<u32>::new();
        self.shr_sticky(&xn, &sh, &mut y);
        let top = (n - m - 1) as usize;
        let g = y[top - 1];
        let st = self.any(&y, 0, top - 1);
        let tie = if self.tie_on == L_FALSE {
            y[top]
        } else {
            self.mux(self.tie_on, self.tie_up, y[top])
        };
        let up0 = self.or2(st, tie);
        let up = self.and2(g, up0);
        let mut em = Vector::<u32>::new();
        let mut bm1 = Vector::<u32>::new();
        self.sub_k(&be, 1, &mut bm1);
        self.mux_vec(tiny, &zero, &bm1, &mut em);
        let mut pb = Vector::<u32>::new();
        let mut ps = Vector::<u32>::new();
        for i in 0..m + fx {
            pb.push(pick(i < m, L_FALSE, em[(i - pick(i < m, 0, m)).min(fx - 1) as usize]));
            ps.push(pick(i <= m, y[(top as u32 + i.min(m)) as usize], L_FALSE));
        }
        let mut p = Vector::<u32>::new();
        self.add(&pb, &ps, up, &mut p);
        let mut phi = Vector::<u32>::new();
        for i in m..m + fx {
            phi.push(p[i as usize]);
        }
        let ovf = if fo {
            Blaster::kbits(1i64 << e as i64, fx, &mut kv);
            let past = self.ult(&phi, &kv) ^ 1;
            Blaster::kbits((1i64 << e as i64) - 1, fx, &mut kv);
            let top_e = self.eqv(&phi, &kv);
            let fall = self.all(&p, 0, m as usize);
            let slot = self.and2(top_e, fall);
            self.or2(past, slot)
        } else {
            Blaster::kbits((1i64 << e as i64) - 1, fx, &mut kv);
            self.ult(&phi, &kv) ^ 1
        };
        out.clear_copy();
        for i in 0..e + m {
            let sat = pick(fo, pick(i == 0, L_FALSE, L_TRUE), pick(i >= m, L_TRUE, L_FALSE));
            let v = self.mux(ovf, sat, p[i as usize]);
            out.push(self.and2(nz, v));
        }
        out.push(self.mux(nz, s, zs));
    }

    fn fnan(self: &mut Self, w: u32, fd: u64, out: &mut Vector<u32>) {
        let (e, m, fo) = Blaster::fmt(w, fd);
        out.clear_copy();
        if fo {
            for _i in 0..m {
                out.push(L_TRUE);
            }
        } else {
            for _i in 0..m {
                out.push(self.fresh());
            }
            self.cnf.extend_clause(out);
        }
        for _i in 0..e {
            out.push(L_TRUE);
        }
        out.push(self.fresh());
    }

    fn fspecial(inf: bool, s: u32, w: u32, fd: u64, out: &mut Vector<u32>) {
        let (_e, m, fo) = Blaster::fmt(w, fd);
        out.clear_copy();
        for i in 0..w - 1 {
            out.push(pick(inf && (i >= m || fo && i > 0), L_TRUE, L_FALSE));
        }
        out.push(s);
    }

    fn take_if(self: &mut Self, c: u32, t: &Vector<u32>, v: &mut Vector<u32>) {
        if c == L_FALSE {
            return;
        }
        let mut r = Vector::<u32>::new();
        self.mux_vec(c, t, v, &mut r);
        v.clear_copy();
        v.extend_copy(&r);
    }

    fn nan_if(self: &mut Self, c: u32, w: u32, fd: u64, v: &mut Vector<u32>) {
        if c == L_FALSE {
            return;
        }
        self.nan_c = self.or2(self.nan_c, c);
        let mut nv = Vector::<u32>::new();
        self.fnan(w, fd, &mut nv);
        self.take_if(c, &nv, v);
    }

    fn exp_of(self: &mut Self, ee: &Vector<u32>, lz: &Vector<u32>, k: i64, out: &mut Vector<u32>) {
        let mut kv = Vector::<u32>::new();
        let mut t = Vector::<u32>::new();
        Blaster::kbits(k, self.fx, &mut kv);
        self.add(ee, &kv, L_FALSE, &mut t);
        if lz.len() == 0 {
            out.clear_copy();
            out.extend_copy(&t);
            return;
        }
        self.sub(&t, lz, out);
    }

    fn fsum(
        self: &mut Self,
        a: &Vector<u32>,
        ea: &Vector<u32>,
        b: &Vector<u32>,
        eb: &Vector<u32>,
        sub: u32,
        x: &mut Vector<u32>,
        z: &mut Vector<u32>,
    ) {
        let mut d = Vector::<u32>::new();
        self.sub(ea, eb, &mut d);
        let mut av = Vector::<u32>::new();
        let mut bv0 = Vector::<u32>::new();
        for _i in 0..FG {
            av.push(L_FALSE);
            bv0.push(L_FALSE);
        }
        av.extend_copy(a);
        bv0.extend_copy(b);
        av.push(L_FALSE);
        bv0.push(L_FALSE);
        let mut bv = Vector::<u32>::new();
        self.shr_sticky(&bv0, &d, &mut bv);
        for i in 0..bv.len() {
            bv.set(i, self.xor2(bv[i], sub));
        }
        self.add(&av, &bv, sub, x);
        self.sub_k(ea, FG, z);
    }

    // Bit-blasts IEEE-754 float operations over unsigned encoding bits (`M` fraction, `E` exponent, sign);
    // NaN outputs stay unconstrained across valid NaN payloads (`FD_FINITE` uses the single all-ones NaN).
    fn float_value(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let hi = tm.k0(x) >> 32;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        let mut v = Vector::<u32>::new();
        let mut sp = Vector::<u32>::new();
        let none = Vector::<u32>::new();
        self.nan_c = L_FALSE;
        if x.op == T_FTOI {
            self.float_to_int(tm, x, r);
            return;
        }
        self.fx = Blaster::fx_of(w, fd);
        if x.op == T_ITOF {
            let n = self.nat_of(tm, x.a);
            self.get(tm, x.a, n, &mut a);
            let s = a[(n - 1) as usize];
            self.neg_if(s, &a, &mut b);
            let mut z = Vector::<u32>::new();
            Blaster::kbits(0, self.fx, &mut z);
            self.round_pack(s, &b, &z, L_FALSE, w, fd, true, &mut v);
        } else if x.op == T_FCVT || x.op == T_FSQRT {
            let k = tm.at(x.a).w as u32;
            let sfd = pick(x.op == T_FCVT, hi, fd);
            self.fx = self.fx.max(Blaster::fx_of(k, sfd));
            self.get(tm, x.a, k, &mut a);
            let fa = self.unpack(&a, k, sfd);
            let (e, m, _fo) = Blaster::fmt(k, sfd);
            let (e2, m2, _fo2) = Blaster::fmt(w, fd);
            let bias = (1i64 << (e - 1) as i64) - 1;
            if x.op == T_FSQRT {
                self.fsqrt(&a, &fa, bias + m as i64, w, fd, &mut v);
            } else {
                let bias2 = (1i64 << (e2 - 1) as i64) - 1;
                if m2 >= m && bias2 >= bias + m as i64 {
                    let mut mn = Vector::<u32>::new();
                    let mut lz = Vector::<u32>::new();
                    self.normalize(&fa.sig, &mut mn, &mut lz);
                    let mut ex = Vector::<u32>::new();
                    self.exp_of(&fa.ee, &lz, (1i64 << (e2 - 1) as i64) - 1 - bias, &mut ex);
                    for i in 0..m2 {
                        v.push(pick(i >= m2 - m, mn[(i - pick(i >= m2 - m, m2 - m, 0)).min(m) as usize], L_FALSE));
                    }
                    for i in 0..e2 {
                        v.push(ex[i as usize]);
                    }
                    v.push(fa.s);
                } else {
                    let low = 1 - bias <= 1 - bias2 - m2 as i64 - 1;
                    let mut z = Vector::<u32>::new();
                    self.exp_of(&fa.ee, &none, -bias - m as i64, &mut z);
                    self.round_pack(fa.s, &fa.sig, &z, fa.s, w, fd, !low, &mut v);
                }
                Blaster::fspecial(false, fa.s, w, fd, &mut sp);
                self.take_if(fa.zero, &sp, &mut v);
                Blaster::fspecial(true, fa.s, w, fd, &mut sp);
                self.take_if(fa.inf, &sp, &mut v);
                self.nan_if(fa.nan, w, fd, &mut v);
            }
        } else if x.op == T_FRINT {
            self.frint(tm, x, &mut v);
        } else if x.op == T_FFMA {
            self.ffma(tm, x, &mut v);
        } else if x.op == T_FMID {
            self.fmid(tm, x, hi != 0, &mut v);
        } else if x.op == T_FREM {
            self.frem(tm, x, &mut v);
        } else if x.op == T_FKEY {
            self.get(tm, x.a, w, &mut a);
            let s = a[(w - 1) as usize];
            for i in 0..w - 1 {
                v.push(self.xor2(a[i as usize], s));
            }
            v.push(s ^ 1);
        } else {
            self.float_arith(tm, x, &mut v);
        }
        r.clear_copy();
        r.extend_copy(&v);
        sign_of(r, false);
    }

    fn float_arith(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        let mut sp = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        let fa = self.unpack(&a, w, fd);
        let fb = self.unpack(&b, w, fd);
        let (e, m, fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let s = self.xor2(fa.s, fb.s);
        if x.op == T_FADD {
            let mut ma = Vector::<u32>::new();
            let mut mb = Vector::<u32>::new();
            for i in 0..w - 1 {
                ma.push(a[i as usize]);
                mb.push(b[i as usize]);
            }
            let swap = self.ult(&ma, &mb);
            let sbig = self.mux(swap, fb.s, fa.s);
            let mut eb = Vector::<u32>::new();
            let mut es = Vector::<u32>::new();
            let mut gb = Vector::<u32>::new();
            let mut gs = Vector::<u32>::new();
            self.mux_vec(swap, &fb.ee, &fa.ee, &mut eb);
            self.mux_vec(swap, &fa.ee, &fb.ee, &mut es);
            self.mux_vec(swap, &fb.sig, &fa.sig, &mut gb);
            self.mux_vec(swap, &fa.sig, &fb.sig, &mut gs);
            let mut xv = Vector::<u32>::new();
            let mut z = Vector::<u32>::new();
            self.fsum(&gb, &eb, &gs, &es, s, &mut xv, &mut z);
            let mut z2 = Vector::<u32>::new();
            self.sub_k(&z, bias + m as i64, &mut z2);
            let zs = self.and2(s ^ 1, fa.s);
            self.round_pack(sbig, &xv, &z2, zs, w, fd, true, v);
            self.take_if(fb.inf, &b, v);
            self.take_if(fa.inf, &a, v);
            let both = self.and2(fa.inf, fb.inf);
            let opp = self.and2(both, s);
            let n0 = self.or2(fa.nan, fb.nan);
            let nan = self.or2(n0, opp);
            self.nan_if(nan, w, fd, v);
        } else if x.op == T_FMUL {
            let n = 2 * m + 2;
            let mut p = Vector::<u32>::new();
            let mut q = Vector::<u32>::new();
            for i in 0..n {
                p.push(pick(i <= m, fa.sig[i.min(m) as usize], L_FALSE));
                q.push(pick(i <= m, fb.sig[i.min(m) as usize], L_FALSE));
            }
            let mut xv = Vector::<u32>::new();
            self.mul(&p, &q, &mut xv);
            let mut z0 = Vector::<u32>::new();
            let mut z = Vector::<u32>::new();
            self.add(&fa.ee, &fb.ee, L_FALSE, &mut z0);
            self.sub_k(&z0, 2 * bias + 2 * m as i64, &mut z);
            self.round_pack(s, &xv, &z, s, w, fd, true, v);
            let inf = self.or2(fa.inf, fb.inf);
            Blaster::fspecial(true, s, w, fd, &mut sp);
            self.take_if(inf, &sp, v);
            let n0 = self.or2(fa.nan, fb.nan);
            let i0 = self.and2(fa.inf, fb.zero);
            let i1 = self.and2(fa.zero, fb.inf);
            let n1 = self.or2(i0, i1);
            let nan = self.or2(n0, n1);
            self.nan_if(nan, w, fd, v);
        } else {
            let k = m + 3;
            let mut an = Vector::<u32>::new();
            let mut bn = Vector::<u32>::new();
            let mut la = Vector::<u32>::new();
            let mut lb = Vector::<u32>::new();
            self.normalize(&fa.sig, &mut an, &mut la);
            self.normalize(&fb.sig, &mut bn, &mut lb);
            let mut num = Vector::<u32>::new();
            for _i in 0..k {
                num.push(L_FALSE);
            }
            num.extend_copy(&an);
            let mut q = Vector::<u32>::new();
            let rnz = self.udiv(&num, &bn, &mut q);
            let mut xv = Vector::<u32>::new();
            xv.push(rnz);
            for i in 0..k + 2 {
                xv.push(q[i as usize]);
            }
            let mut ea = Vector::<u32>::new();
            let mut eb = Vector::<u32>::new();
            let mut d = Vector::<u32>::new();
            let mut z = Vector::<u32>::new();
            self.exp_of(&fa.ee, &la, 0, &mut ea);
            self.exp_of(&fb.ee, &lb, 0, &mut eb);
            self.sub(&ea, &eb, &mut d);
            self.sub_k(&d, k as i64 + 1, &mut z);
            self.round_pack(s, &xv, &z, s, w, fd, true, v);
            let zero = self.or2(fa.zero, fb.inf);
            Blaster::fspecial(false, s, w, fd, &mut sp);
            self.take_if(zero, &sp, v);
            let inf = pick(fo, fa.inf, self.or2(fa.inf, fb.zero));
            Blaster::fspecial(true, s, w, fd, &mut sp);
            self.take_if(inf, &sp, v);
            let n0 = self.or2(fa.nan, fb.nan);
            let z2 = pick(fo, fb.zero, self.and2(fa.zero, fb.zero));
            let i2 = self.and2(fa.inf, fb.inf);
            let n1 = self.or2(z2, i2);
            let nan = self.or2(n0, n1);
            self.nan_if(nan, w, fd, v);
        }
    }

    // Bit-blasts `T_FMID`: `b` plus the upper/lower rounding boundary of `a` (in quarter-ULPs of `a`).
    // For odd `a`, the boundary itself rounds away from `a`, so `tie_on` redirects midpoint ties toward `a`.
    fn fmid(self: &mut Self, tm: &Terms, x: &Term, up: bool, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        let fa = self.unpack(&a, w, fd);
        let fb = self.unpack(&b, w, fd);
        let (_e, m, _fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (_e - 1) as i64) - 1;
        let mut sm1 = Vector::<u32>::new();
        self.sub_k(&fa.sig, 1, &mut sm1);
        let mut outer = Vector::<u32>::new();
        let mut inner = Vector::<u32>::new();
        let mut quarter = Vector::<u32>::new();
        outer.push(L_FALSE);
        outer.push(L_TRUE);
        outer.extend_copy(&fa.sig);
        inner.push(L_FALSE);
        inner.push(L_TRUE);
        inner.extend_copy(&sm1);
        quarter.push(L_TRUE);
        quarter.push(L_TRUE);
        quarter.extend_copy(&sm1);
        let mut k1 = Vector::<u32>::new();
        Blaster::kbits(1, self.fx, &mut k1);
        let low = self.any(&fa.sig, 0, m as usize);
        let p2 = self.and2(fa.sig[m as usize], low ^ 1);
        let e1 = self.eqv(&fa.ee, &k1);
        let pow2 = self.and2(p2, e1 ^ 1);
        let mut in2 = Vector::<u32>::new();
        self.mux_vec(pow2, &quarter, &inner, &mut in2);
        let mut zeros = Vector::<u32>::new();
        for _i in 0..m + 3 {
            zeros.push(L_FALSE);
        }
        let mut in3 = Vector::<u32>::new();
        self.mux_vec(fa.zero, &zeros, &in2, &mut in3);
        let away = pick(up, fa.s ^ 1, fa.s);
        let mut sa = Vector::<u32>::new();
        self.mux_vec(away, &outer, &in3, &mut sa);
        let mut sb = Vector::<u32>::new();
        sb.push(L_FALSE);
        sb.push(L_FALSE);
        sb.extend_copy(&fb.sig);
        let mut ka = sa.clone();
        ka.extend_copy(&fa.ee);
        let mut kb = sb.clone();
        kb.extend_copy(&fb.ee);
        let swap = self.ult(&ka, &kb);
        let sbig = self.mux(swap, fb.s, fa.s);
        let mut eb = Vector::<u32>::new();
        let mut es = Vector::<u32>::new();
        let mut gb = Vector::<u32>::new();
        let mut gs = Vector::<u32>::new();
        self.mux_vec(swap, &fb.ee, &fa.ee, &mut eb);
        self.mux_vec(swap, &fa.ee, &fb.ee, &mut es);
        self.mux_vec(swap, &sb, &sa, &mut gb);
        self.mux_vec(swap, &sa, &sb, &mut gs);
        let s = self.xor2(fa.s, fb.s);
        let mut xv = Vector::<u32>::new();
        let mut z = Vector::<u32>::new();
        self.fsum(&gb, &eb, &gs, &es, s, &mut xv, &mut z);
        let mut z2 = Vector::<u32>::new();
        self.sub_k(&z, bias + m as i64 + 2, &mut z2);
        let zs = self.and2(s ^ 1, fa.s);
        self.tie_on = fa.sig[0];
        self.tie_up = pick(up, sbig, sbig ^ 1);
        self.round_pack(sbig, &xv, &z2, zs, w, fd, true, v);
        self.tie_on = L_FALSE;
        self.take_if(fb.inf, &b, v);
        self.take_if(fa.inf, &a, v);
        let both = self.and2(fa.inf, fb.inf);
        let opp = self.and2(both, s);
        let n0 = self.or2(fa.nan, fb.nan);
        let nan = self.or2(n0, opp);
        self.nan_if(nan, w, fd, v);
    }

    // Bit-blasts C `fmod`: exact doubling-subtraction when `steps * bits <= FREM_CELLS` (`f32`),
    // otherwise sound over-approximation constrained only by `|v| < |b|`, `|v| <= |a|`, sign of `a`, and non-NaN.
    fn frem(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        let fa = self.unpack(&a, w, fd);
        let fb = self.unpack(&b, w, fd);
        let mut ma = Vector::<u32>::new();
        let mut mb = Vector::<u32>::new();
        for i in 0..w - 1 {
            ma.push(a[i as usize]);
            mb.push(b[i as usize]);
        }
        let less = self.ult(&ma, &mb);
        let keep0 = self.or2(fb.inf, fa.zero);
        let keep = self.or2(keep0, less);
        let n0 = self.or2(fa.nan, fb.nan);
        let n1 = self.or2(fa.inf, fb.zero);
        let nan = self.or2(n0, n1);
        let steps = (1u32 << e) + m;
        if steps as u64 * (m as u64 + 2) <= FREM_CELLS {
            let mut an = Vector::<u32>::new();
            let mut bn = Vector::<u32>::new();
            let mut la = Vector::<u32>::new();
            let mut lb = Vector::<u32>::new();
            self.normalize(&fa.sig, &mut an, &mut la);
            self.normalize(&fb.sig, &mut bn, &mut lb);
            let mut ea = Vector::<u32>::new();
            let mut eb = Vector::<u32>::new();
            let mut d = Vector::<u32>::new();
            self.exp_of(&fa.ee, &la, 0, &mut ea);
            self.exp_of(&fb.ee, &lb, 0, &mut eb);
            self.sub(&ea, &eb, &mut d);
            let n = (m + 2) as usize;
            let mut nb = Vector::<u32>::new();
            for i in 0..n + 1 {
                nb.push(pick(i <= m as usize, bn[i.min(m as usize)], L_FALSE) ^ 1);
            }
            let mut rr = Vector::<u32>::new();
            for i in 0..n + 1 {
                rr.push(pick(i <= m as usize, an[i.min(m as usize)], L_FALSE));
            }
            let mut diff = Vector::<u32>::new();
            let mut pk = Vector::<u32>::new();
            self.add(&rr, &nb, L_TRUE, &mut diff);
            let ge0 = diff[n] ^ 1;
            self.mux_vec(ge0, &diff, &rr, &mut pk);
            rr.clear_copy();
            rr.extend_copy(&pk);
            let mut kv = Vector::<u32>::new();
            let mut sh = Vector::<u32>::new();
            for i in 1..steps as i64 + 1 {
                if !self.ok {
                    return;
                }
                Blaster::kbits(i, self.fx, &mut kv);
                let on = self.slt(&d, &kv) ^ 1;
                sh.clear_copy();
                sh.push(L_FALSE);
                for j in 0..n {
                    sh.push(rr[j]);
                }
                self.add(&sh, &nb, L_TRUE, &mut diff);
                let ge = self.and2(diff[n] ^ 1, on);
                self.mux_vec(ge, &diff, &sh, &mut pk);
                for j in 0..n + 1 {
                    rr.set(j, self.mux(on, pk[j], rr[j]));
                }
            }
            let mut z = Vector::<u32>::new();
            self.sub_k(&eb, bias + m as i64, &mut z);
            let mut xr = Vector::<u32>::new();
            for i in 0..m + 1 {
                xr.push(rr[i as usize]);
            }
            self.round_pack(fa.s, &xr, &z, fa.s, w, fd, true, v);
        } else {
            let mut mv = Vector::<u32>::new();
            for _i in 0..w - 1 {
                mv.push(self.fresh());
            }
            let mut vw = mv.clone();
            vw.push(fa.s);
            let fv = self.unpack(&vw, w, fd);
            v.clear_copy();
            v.extend_copy(&vw);
            let c0 = self.ult(&mv, &mb);
            let c1 = self.ult(&ma, &mv) ^ 1;
            let c2 = self.and2(c0, c1);
            let c3 = self.and2(c2, fv.nan ^ 1);
            self.cnf.push_clause(keep, nan, c3);
        }
        self.take_if(keep, &a, v);
        self.nan_if(nan, w, fd, v);
    }

    fn udiv(self: &mut Self, num: &Vector<u32>, den: &Vector<u32>, q: &mut Vector<u32>) u32 {
        let n = num.len();
        let m = den.len();
        let mut rem = Vector::<u32>::new();
        let mut nd = Vector::<u32>::new();
        for i in 0..m + 3 {
            nd.push(pick(i < m, den[i.min(m - 1)], L_FALSE) ^ 1);
            if i < m + 1 {
                rem.push(L_FALSE);
            }
        }
        q.clear_copy();
        for _i in 0..n {
            q.push(L_FALSE);
        }
        let mut sh = Vector::<u32>::new();
        let mut diff = Vector::<u32>::new();
        let mut pk = Vector::<u32>::new();
        for s in 0..n {
            if !self.ok {
                return L_FALSE;
            }
            let i = n - 1 - s;
            sh.clear_copy();
            sh.push(num[i]);
            sh.extend_copy(&rem);
            sh.push(L_FALSE);
            self.add(&sh, &nd, L_TRUE, &mut diff);
            let ge = diff[m + 2] ^ 1;
            q.set(i, ge);
            self.mux_vec(ge, &diff, &sh, &mut pk);
            for j in 0..m + 1 {
                rem.set(j, pk[j]);
            }
        }
        return self.any(&rem, 0, m + 1);
    }

    fn isqrt(self: &mut Self, rad: &Vector<u32>, root: &mut Vector<u32>) u32 {
        let n = rad.len() / 2;
        let mut rem = Vector::<u32>::new();
        for _i in 0..n + 2 {
            rem.push(L_FALSE);
        }
        root.clear_copy();
        for _i in 0..n {
            root.push(L_FALSE);
        }
        let mut sh = Vector::<u32>::new();
        let mut tr = Vector::<u32>::new();
        let mut diff = Vector::<u32>::new();
        let mut pk = Vector::<u32>::new();
        for s in 0..n {
            if !self.ok {
                return L_FALSE;
            }
            let i = n - 1 - s;
            sh.clear_copy();
            sh.push(rad[2 * i]);
            sh.push(rad[2 * i + 1]);
            for j in 0..n + 1 {
                sh.push(pick(j < n, rem[j.min(n - 1)], L_FALSE));
            }
            tr.clear_copy();
            tr.push(L_FALSE);
            tr.push(L_TRUE);
            for j in 0..n + 1 {
                tr.push(pick(j < n, root[j.min(n - 1)], L_FALSE) ^ 1);
            }
            self.add(&sh, &tr, L_TRUE, &mut diff);
            let ge = diff[n + 2] ^ 1;
            for j in 0..n - 1 {
                root.set(n - 1 - j, root[n - 2 - j]);
            }
            root.set(0, ge);
            self.mux_vec(ge, &diff, &sh, &mut pk);
            for j in 0..n + 2 {
                rem.set(j, pk[j]);
            }
        }
        return self.any(&rem, 0, n + 2);
    }

    fn fsqrt(self: &mut Self, a: &Vector<u32>, fa: &Fp, sb: i64, w: u32, fd: u64, v: &mut Vector<u32>) {
        let (_e, m, _fo) = Blaster::fmt(w, fd);
        let fx = self.fx;
        let mut mn = Vector::<u32>::new();
        let mut lz = Vector::<u32>::new();
        self.normalize(&fa.sig, &mut mn, &mut lz);
        let mut ex = Vector::<u32>::new();
        self.exp_of(&fa.ee, &lz, -sb, &mut ex);
        let odd = ex[0];
        let k = (m + 5) / 2;
        let mut rad = Vector::<u32>::new();
        for _i in 0..2 * k {
            rad.push(L_FALSE);
        }
        for i in 0..m + 2 {
            let lo = pick(i >= 1, mn[(i - pick(i >= 1, 1, 0)).min(m) as usize], L_FALSE);
            let hi = pick(i <= m, mn[i.min(m) as usize], L_FALSE);
            rad.push(self.mux(odd, lo, hi));
        }
        if rad.len() % 2 != 0 {
            rad.push(L_FALSE);
        }
        let mut root = Vector::<u32>::new();
        let rnz = self.isqrt(&rad, &mut root);
        let mut xv = Vector::<u32>::new();
        xv.push(rnz);
        xv.extend_copy(&root);
        let mut e2 = Vector::<u32>::new();
        ex.set(0, L_FALSE);
        for i in 0..fx {
            e2.push(ex[(i + 1).min(fx - 1) as usize]);
        }
        let mut z = Vector::<u32>::new();
        self.sub_k(&e2, k as i64 + 1, &mut z);
        self.round_pack(L_FALSE, &xv, &z, L_FALSE, w, fd, true, v);
        let pinf = self.and2(fa.inf, fa.s ^ 1);
        let keep = self.or2(fa.zero, pinf);
        self.take_if(keep, a, v);
        let neg = self.and2(fa.s, fa.zero ^ 1);
        let nan = self.or2(fa.nan, neg);
        self.nan_if(nan, w, fd, v);
    }

    // Bit-blasts integral float rounding (`FR_ROUND`..`FR_EVEN`) directly on the magnitude encoding:
    // carries into the next binade leave zeros below the new mask, yielding the exact binade boundary.
    fn frint(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let md = (tm.k0(x) >> 32) as u16;
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let fx = self.fx;
        let bias = (1i64 << (e - 1) as i64) - 1;
        let n = e + m;
        let mut a = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        let fa = self.unpack(&a, w, fd);
        let mut mag = Vector::<u32>::new();
        for i in 0..n {
            mag.push(a[i as usize]);
        }
        let mut u = Vector::<u32>::new();
        self.sub_k(&fa.ee, bias, &mut u);
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(m, fx, &mut kv);
        let big = self.slt(&u, &kv) ^ 1;
        let small = u[(fx - 1) as usize];
        let mut fb = Vector::<u32>::new();
        self.sub(&kv, &u, &mut fb);
        let mut fb1 = Vector::<u32>::new();
        self.sub_k(&fb, 1, &mut fb1);
        let mut ones = Vector::<u32>::new();
        let mut one = Vector::<u32>::new();
        for i in 0..n {
            ones.push(L_TRUE);
            one.push(pick(i == 0, L_TRUE, L_FALSE));
        }
        let mut nm = Vector::<u32>::new();
        let mut half = Vector::<u32>::new();
        self.barrel(&ones, &fb, true, false, &mut nm);
        self.barrel(&one, &fb1, true, false, &mut half);
        let mut mask = Vector::<u32>::new();
        for i in 0..n {
            mask.push(nm[i as usize] ^ 1);
        }
        let up_all = if md == FR_CEIL {
            fa.s ^ 1
        } else if md == FR_FLOOR {
            fa.s
        } else {
            L_FALSE
        };
        let mut addend = Vector::<u32>::new();
        let mut cin = L_FALSE;
        if md == FR_ROUND {
            addend.extend_copy(&half);
        } else if md == FR_EVEN {
            let mut odd = L_FALSE;
            for i in 0..n {
                addend.push(pick(i + 1 < n, mask[(i + 1).min(n - 1) as usize], L_FALSE));
                if i >= 1 {
                    let at = self.and2(half[(i - 1) as usize], mag[i as usize]);
                    odd = self.or2(odd, at);
                }
            }
            cin = odd;
        } else {
            for i in 0..n {
                addend.push(self.and2(up_all, mask[i as usize]));
            }
        }
        let mut sum = Vector::<u32>::new();
        self.add(&mag, &addend, cin, &mut sum);
        let mut r = Vector::<u32>::new();
        for i in 0..n {
            r.push(self.and2(sum[i as usize], nm[i as usize]));
        }
        let mut onev = Vector::<u32>::new();
        Blaster::kbits(bias << m as i64, n, &mut onev);
        Blaster::kbits(-1, fx, &mut kv);
        let to_one = if md == FR_ROUND {
            self.eqv(&u, &kv)
        } else if md == FR_EVEN {
            let h = self.eqv(&u, &kv);
            let fnz = self.any(&a, 0, m as usize);
            self.and2(h, fnz)
        } else if md == FR_TRUNC {
            L_FALSE
        } else {
            self.and2(up_all, fa.zero ^ 1)
        };
        let mut sv = Vector::<u32>::new();
        for i in 0..n {
            sv.push(self.and2(to_one, onev[i as usize]));
        }
        let mut res = Vector::<u32>::new();
        let mut t = Vector::<u32>::new();
        self.mux_vec(small, &sv, &r, &mut t);
        self.mux_vec(big, &mag, &t, &mut res);
        v.clear_copy();
        v.extend_copy(&res);
        v.push(fa.s);
        self.nan_if(fa.nan, w, fd, v);
    }

    fn ffma(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut xa = Vector::<u32>::new();
        let mut ya = Vector::<u32>::new();
        let mut za = Vector::<u32>::new();
        self.get(tm, tm.args[x.a as usize], w, &mut xa);
        self.get(tm, tm.args[(x.a + 1) as usize], w, &mut ya);
        self.get(tm, tm.args[(x.a + 2) as usize], w, &mut za);
        let fx = self.unpack(&xa, w, fd);
        let fy = self.unpack(&ya, w, fd);
        let fz = self.unpack(&za, w, fd);
        let sp = self.xor2(fx.s, fy.s);
        let n = 2 * m + 2;
        let mut p0 = Vector::<u32>::new();
        let mut q0 = Vector::<u32>::new();
        for i in 0..n {
            p0.push(pick(i <= m, fx.sig[i.min(m) as usize], L_FALSE));
            q0.push(pick(i <= m, fy.sig[i.min(m) as usize], L_FALSE));
        }
        let mut pr = Vector::<u32>::new();
        self.mul(&p0, &q0, &mut pr);
        let mut ep0 = Vector::<u32>::new();
        let mut ep = Vector::<u32>::new();
        self.add(&fx.ee, &fy.ee, L_FALSE, &mut ep0);
        self.sub_k(&ep0, 2 * bias + 2 * m as i64, &mut ep);
        let mut pn = Vector::<u32>::new();
        let mut lp = Vector::<u32>::new();
        self.normalize(&pr, &mut pn, &mut lp);
        let mut epn = Vector::<u32>::new();
        self.sub(&ep, &lp, &mut epn);
        let mut zv = Vector::<u32>::new();
        for i in 0..n {
            zv.push(pick(i > m, fz.sig[(i - pick(i > m, m + 1, 0)).min(m) as usize], L_FALSE));
        }
        let mut zn = Vector::<u32>::new();
        let mut lzz = Vector::<u32>::new();
        self.normalize(&zv, &mut zn, &mut lzz);
        let mut ezn = Vector::<u32>::new();
        self.exp_of(&fz.ee, &lzz, -bias - 2 * m as i64 - 1, &mut ezn);
        let elt = self.slt(&epn, &ezn);
        let eeq = self.eqv(&epn, &ezn);
        let slt0 = self.ult(&pn, &zn);
        let sl = self.and2(eeq, slt0);
        let zbig = self.or2(elt, sl);
        let mut gb = Vector::<u32>::new();
        let mut gs = Vector::<u32>::new();
        let mut eb = Vector::<u32>::new();
        let mut es = Vector::<u32>::new();
        self.mux_vec(zbig, &zn, &pn, &mut gb);
        self.mux_vec(zbig, &pn, &zn, &mut gs);
        self.mux_vec(zbig, &ezn, &epn, &mut eb);
        self.mux_vec(zbig, &epn, &ezn, &mut es);
        let sbig = self.mux(zbig, fz.s, sp);
        let sub = self.xor2(sp, fz.s);
        let mut xs = Vector::<u32>::new();
        let mut zs = Vector::<u32>::new();
        self.fsum(&gb, &eb, &gs, &es, sub, &mut xs, &mut zs);
        self.round_pack(sbig, &xs, &zs, L_FALSE, w, fd, true, v);
        let pz = self.or2(fx.zero, fy.zero);
        let mut alt = Vector::<u32>::new();
        self.round_pack(sp, &pr, &ep, sp, w, fd, true, &mut alt);
        self.take_if(fz.zero, &alt, v);
        let zz = self.and2(sp, fz.s);
        let mut sp0 = Vector::<u32>::new();
        Blaster::fspecial(false, zz, w, fd, &mut sp0);
        let mut pzv = za.clone();
        self.take_if(fz.zero, &sp0, &mut pzv);
        self.take_if(pz, &pzv, v);
        self.take_if(fz.inf, &za, v);
        let pinf = self.or2(fx.inf, fy.inf);
        Blaster::fspecial(true, sp, w, fd, &mut sp0);
        self.take_if(pinf, &sp0, v);
        let n0 = self.or2(fx.nan, fy.nan);
        let n1 = self.or2(n0, fz.nan);
        let i0 = self.and2(fx.inf, fy.zero);
        let i1 = self.and2(fx.zero, fy.inf);
        let i2 = self.or2(i0, i1);
        let pi = self.and2(pinf, fz.inf);
        let opp = self.and2(pi, sub);
        let n2 = self.or2(n1, i2);
        let nan = self.or2(n2, opp);
        self.nan_if(nan, w, fd, v);
    }

    fn float_to_int(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let k = tm.at(x.a).w as u32;
        let sfd = tm.k0(x) & 0xFFFFFFFF;
        self.fx = Blaster::fx_of(k, sfd);
        let fxw = self.fx;
        let (e, m, _fo) = Blaster::fmt(k, sfd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut a = Vector::<u32>::new();
        self.get(tm, x.a, k, &mut a);
        let fa = self.unpack(&a, k, sfd);
        let mut u = Vector::<u32>::new();
        self.sub_k(&fa.ee, bias, &mut u);
        let below = u[(fxw - 1) as usize];
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(67, fxw, &mut kv);
        let big = self.slt(&u, &kv) ^ 1;
        let wt = m + 1 + 67;
        let mut mw = Vector::<u32>::new();
        for i in 0..wt {
            mw.push(pick(i <= m, fa.sig[i.min(m) as usize], L_FALSE));
        }
        let mut amt = Vector::<u32>::new();
        for i in 0..7 {
            amt.push(u[i as usize]);
        }
        let mut sh = Vector::<u32>::new();
        self.barrel(&mw, &amt, true, false, &mut sh);
        let nb: u32 = 70;
        let mut mag = Vector::<u32>::new();
        for i in 0..nb {
            let t = pick(i < 68, sh[(m + i.min(67)) as usize], L_FALSE);
            let s0 = self.mux(big, pick(i < 68, L_TRUE, L_FALSE), t);
            mag.push(self.and2(below ^ 1, s0));
        }
        let mut sv = Vector::<u32>::new();
        self.neg_if(fa.s, &mag, &mut sv);
        let (lo, hi) = Terms::range(x.w, x.sg);
        let mut lv = Vector::<u32>::new();
        let mut hv = Vector::<u32>::new();
        for i in 0..nb {
            lv.push(pick(num_bit(lo, i), L_TRUE, L_FALSE));
            hv.push(pick(num_bit(hi, i), L_TRUE, L_FALSE));
        }
        let under = self.slt(&sv, &lv);
        let over = self.slt(&hv, &sv);
        let mut c1 = Vector::<u32>::new();
        let mut c2 = Vector::<u32>::new();
        self.mux_vec(under, &lv, &sv, &mut c1);
        self.mux_vec(over, &hv, &c1, &mut c2);
        let kk = x.w as u32 + (!x.sg) as u32;
        r.clear_copy();
        for i in 0..kk {
            r.push(self.and2(fa.nan ^ 1, c2[i as usize]));
        }
    }

    fn float_cmp(self: &mut Self, tm: &Terms, x: &Term) u32 {
        let w = tm.at(x.a).w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        self.fx = Blaster::fx_of(w, fd);
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        return self.fcmp_bits(x.op, &a, &b, w, fd);
    }

    fn imply(self: &mut Self, c: &Vector<u32>, r: u32) {
        for j in 0..c.len() {
            if c[j] == L_FALSE {
                return;
            }
        }
        for j in 0..c.len() {
            if c[j] != L_TRUE {
                self.cnf.push_lit(c[j] ^ 1);
            }
        }
        self.cnf.push_lit(r);
        self.cnf.end();
    }

    fn fbits(self: &mut Self, tm: &Terms, t: u32, w: u32) Vector<u32> {
        let mut v = Vector::<u32>::new();
        self.get(tm, t, w, &mut v);
        return v;
    }

    fn fconst(w: u32, fd: u64, one: bool) Vector<u32> {
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let mut v = Vector::<u32>::new();
        for i in 0..w {
            v.push(pick(one && i >= m && i < m + e - 1, L_TRUE, L_FALSE));
        }
        return v;
    }

    // Emits sound monotonicity and sign/bounds clauses implied by IEEE-754 nearest-even rounding
    // for float op `t` so SAT avoids rediscovering them through raw multiplier/divider circuits.
    fn float_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let nc = self.nan_c;
        self.nan_of.insert(t, nc);
        let mut c = Vector::<u32>::new();
        // Phase 1: tie result NaN flag into `nan_c` and handle midpoint (`T_FMID`) and FMA (`T_FFMA`) bounding axioms.
        if x.op != T_FTOI && x.op != T_FKEY {
            self.fx = Blaster::fx_of(w, fd);
            let r = self.fbits(tm, t, w);
            let fr = self.unpack(&r, w, fd);
            c.push(fr.nan);
            self.imply(&c, nc);
        }
        if x.op == T_FMID {
            self.fx = Blaster::fx_of(w, fd);
            let r = self.fbits(tm, t, w);
            let p = self.fbits(tm, x.a, w);
            let o = self.fbits(tm, x.b, w);
            let zero = Blaster::fconst(w, fd, false);
            let o0 = self.fcmp_bits(T_FLE, &zero, &o, w, fd);
            let o1 = self.fcmp_bits(T_FLE, &o, &zero, w, fd);
            let rp = self.fcmp_bits(T_FLE, &p, &r, w, fd);
            let pr = self.fcmp_bits(T_FLE, &r, &p, w, fd);
            let ro = self.fcmp_bits(T_FLE, &o, &r, w, fd);
            let or0 = self.fcmp_bits(T_FLE, &r, &o, w, fd);
            let ps = p[(w - 1) as usize];
            for (cond, l) in [(o0, rp), (o1, pr), (ps ^ 1, ro), (ps, or0)] {
                c.clear_copy();
                c.push(nc ^ 1);
                c.push(cond);
                self.imply(&c, l);
            }
            self.box_lemmas(tm, t, x, nc);
            return;
        }
        if x.op == T_FFMA {
            self.fx = Blaster::fx_of(w, fd);
            let r = self.fbits(tm, t, w);
            let a = self.fbits(tm, tm.args[x.a as usize], w);
            let b = self.fbits(tm, tm.args[x.a as usize + 1], w);
            let cc = self.fbits(tm, tm.args[x.a as usize + 2], w);
            let zero = Blaster::fconst(w, fd, false);
            let a0 = self.fcmp_bits(T_FLE, &zero, &a, w, fd);
            let a1 = self.fcmp_bits(T_FLE, &a, &zero, w, fd);
            let b0 = self.fcmp_bits(T_FLE, &zero, &b, w, fd);
            let b1 = self.fcmp_bits(T_FLE, &b, &zero, w, fd);
            let pp = self.and2(a0, b0);
            let nn = self.and2(a1, b1);
            let pn = self.and2(a0, b1);
            let np = self.and2(a1, b0);
            let up = self.or2(pp, nn);
            let dn = self.or2(pn, np);
            let rc = self.fcmp_bits(T_FLE, &cc, &r, w, fd);
            let cr = self.fcmp_bits(T_FLE, &r, &cc, w, fd);
            for (cond, l) in [(up, rc), (dn, cr)] {
                c.clear_copy();
                c.push(nc ^ 1);
                c.push(cond);
                self.imply(&c, l);
            }
            self.box_lemmas(tm, t, x, nc);
            return;
        }
        // Phase 2: conversion and total-order key ops delegate directly to box/pairwise monotonicity lemmas.
        if x.op == T_ITOF || x.op == T_FTOI || x.op == T_FKEY || x.op == T_FCVT {
            if x.op == T_FCVT {
                self.box_lemmas(tm, t, x, nc);
            }
            self.pair_lemmas(tm, t, x);
            return;
        }
        self.fx = Blaster::fx_of(w, fd);
        let r = self.fbits(tm, t, w);
        let a = self.fbits(tm, x.a, w);
        let zero = Blaster::fconst(w, fd, false);
        let one = Blaster::fconst(w, fd, true);
        let ok = nc ^ 1;
        let a0 = self.fcmp_bits(T_FLE, &zero, &a, w, fd);
        let a1 = self.fcmp_bits(T_FLE, &a, &zero, w, fd);
        // Phase 3: binary arithmetic (`+`, `*`, `/`, `%`) sign-preservation and operand-ordering lemmas.
        let ra = self.fcmp_bits(T_FLE, &a, &r, w, fd);
        let ar = self.fcmp_bits(T_FLE, &r, &a, w, fd);
        if x.op == T_FADD || x.op == T_FMUL || x.op == T_FDIV || x.op == T_FREM {
            let b = self.fbits(tm, x.b, w);
            let b0 = self.fcmp_bits(T_FLE, &zero, &b, w, fd);
            let b1 = self.fcmp_bits(T_FLE, &b, &zero, w, fd);
            if x.op == T_FADD {
                let rb = self.fcmp_bits(T_FLE, &b, &r, w, fd);
                let br = self.fcmp_bits(T_FLE, &r, &b, w, fd);
                for (p, q, up, dn) in [(b0, b1, ra, ar), (a0, a1, rb, br)] {
                    c.clear_copy();
                    c.push(ok);
                    c.push(p);
                    self.imply(&c, up);
                    c.set(1, q);
                    self.imply(&c, dn);
                }
            } else if x.op == T_FMUL || x.op == T_FDIV {
                for i in 0..pick(x.op == T_FMUL, 2u32, 1) {
                    let (p, q) = if i == 0 {
                        (&a, &b)
                    } else {
                        (&b, &a)
                    };
                    let p0 = self.fcmp_bits(T_FLE, &zero, p, w, fd);
                    let p1 = self.fcmp_bits(T_FLE, p, &zero, w, fd);
                    let rp = self.fcmp_bits(T_FLE, p, &r, w, fd);
                    let pr = self.fcmp_bits(T_FLE, &r, p, w, fd);
                    let q_big = self.fcmp_bits(T_FLE, &one, q, w, fd);
                    let q_lo = self.fcmp_bits(pick(x.op == T_FMUL, T_FLE, T_FLT), &zero, q, w, fd);
                    let q_hi = self.fcmp_bits(T_FLE, q, &one, w, fd);
                    let small = self.and2(q_lo, q_hi);
                    let (grow, shrink) = if x.op == T_FMUL {
                        (q_big, small)
                    } else {
                        (small, q_big)
                    };
                    for (cond, away) in [(grow, true), (shrink, false)] {
                        c.clear_copy();
                        c.push(ok);
                        c.push(cond);
                        c.push(p0);
                        self.imply(&c, pick(away, rp, pr));
                        c.set(2, p1);
                        self.imply(&c, pick(away, pr, rp));
                    }
                }
                let sx = self.xor2(a[(w - 1) as usize], b[(w - 1) as usize]);
                let s_ok = self.xor2(r[(w - 1) as usize], sx) ^ 1;
                c.clear_copy();
                c.push(ok);
                self.imply(&c, s_ok);
                if x.a == x.b {
                    if x.op == T_FMUL {
                        let r0 = self.fcmp_bits(T_FLE, &zero, &r, w, fd);
                        self.imply(&c, r0);
                    } else {
                        let fa = self.unpack(&a, w, fd);
                        c.clear_copy();
                        c.push(fa.nan ^ 1);
                        c.push(fa.inf ^ 1);
                        c.push(fa.zero ^ 1);
                        let is_one = self.eqv(&r, &one);
                        self.imply(&c, is_one);
                    }
                }
            } else {
                let mut ma = Vector::<u32>::new();
                let mut mb = Vector::<u32>::new();
                let mut mr = Vector::<u32>::new();
                for i in 0..w - 1 {
                    ma.push(a[i as usize]);
                    mb.push(b[i as usize]);
                    mr.push(r[i as usize]);
                }
                c.clear_copy();
                c.push(ok);
                let le_a = self.ult(&ma, &mr) ^ 1;
                self.imply(&c, le_a);
                let lt_b = self.ult(&mr, &mb);
                self.imply(&c, lt_b);
                let same = self.xor2(r[(w - 1) as usize], a[(w - 1) as usize]) ^ 1;
                self.imply(&c, same);
                return;
            }
        } else if x.op == T_FSQRT {
            let a_big = self.fcmp_bits(T_FLE, &one, &a, w, fd);
            let a_hi = self.fcmp_bits(T_FLE, &a, &one, w, fd);
            let r_big = self.fcmp_bits(T_FLE, &one, &r, w, fd);
            let r_hi = self.fcmp_bits(T_FLE, &r, &one, w, fd);
            c.clear_copy();
            c.push(a_big);
            self.imply(&c, r_big);
            self.imply(&c, ar);
            c.clear_copy();
            c.push(a0);
            c.push(a_hi);
            self.imply(&c, ra);
            self.imply(&c, r_hi);
            let (e, m, fo) = Blaster::fmt(w, fd);
            if !fo && e >= 2 && m >= 1 {
                let fa = self.unpack(&a, w, fd);
                let fr = self.unpack(&r, w, fd);
                let mut a_norm = self.and2(fa.sig[m as usize], fa.s ^ 1);
                a_norm = self.and2(a_norm, fa.inf ^ 1);
                a_norm = self.and2(a_norm, fa.nan ^ 1);
                c.clear_copy();
                c.push(a_norm);
                self.imply(&c, fr.sig[m as usize]);
                self.imply(&c, fr.s ^ 1);
                self.imply(&c, fr.inf ^ 1);
                self.imply(&c, fr.nan ^ 1);
                let bias = (1i64 << (e - 1) as i64) - 1;
                let mut ea = Vector::<u32>::with_capacity((e + 1) as usize);
                let mut er = Vector::<u32>::with_capacity(e as usize);
                for i in 0..e {
                    ea.push(a[(m + i) as usize]);
                    er.push(r[(m + i) as usize]);
                }
                ea.push(L_FALSE);
                let mut bv = Vector::<u32>::new();
                Blaster::kbits(bias, e + 1, &mut bv);
                let mut sum = Vector::<u32>::new();
                self.add(&ea, &bv, L_FALSE, &mut sum);
                let mut h = Vector::<u32>::with_capacity(e as usize);
                for i in 0..e {
                    h.push(sum[(i + 1) as usize]);
                }
                let mut h1 = Vector::<u32>::new();
                let mut zv = Vector::<u32>::new();
                Blaster::kbits(0, e, &mut zv);
                self.add(&h, &zv, L_TRUE, &mut h1);
                let eq_h = self.eqv(&er, &h);
                let eq_h1 = self.eqv(&er, &h1);
                let eq_either = self.or2(eq_h, eq_h1);
                self.imply(&c, eq_either);
                c.push(ea[0]);
                self.imply(&c, eq_h);
            }
        } else if x.op == T_FRINT {
            let md = (tm.k0(x) >> 32) as u16;
            let r0 = self.fcmp_bits(T_FLE, &zero, &r, w, fd);
            let r1 = self.fcmp_bits(T_FLE, &r, &zero, w, fd);
            c.clear_copy();
            c.push(ok);
            if md == FR_FLOOR {
                self.imply(&c, ar);
            } else if md == FR_CEIL {
                self.imply(&c, ra);
            } else {
                c.push(a0);
                self.imply(&c, r0);
                if md == FR_TRUNC {
                    self.imply(&c, ar);
                }
                c.set(1, a1);
                self.imply(&c, r1);
                if md == FR_TRUNC {
                    self.imply(&c, ra);
                }
            }
        }
        self.box_lemmas(tm, t, x, nc);
        self.pair_lemmas(tm, t, x);
    }

    fn pair_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term) {
        let mut seen: u32 = 0;
        let mut j = self.fterms.len();
        for _k in 0..self.fterms.len() {
            if seen >= FPAIR_MAX || !self.ok {
                break;
            }
            j -= 1;
            let u = self.fterms[j];
            let y = tm.at(u);
            if y.op != x.op || y.k_ix != x.k_ix && *tm.num_ref(&y) != *tm.num_ref(x) || y.w != x.w || y.sg != x.sg || tm.at(
                y.a,
            ).w != tm.at(x.a).w || tm.at(y.a).sg != tm.at(x.a).sg {
                continue;
            }
            seen += 1;
            self.pair(tm, t, x, u, &y);
        }
        self.cross_float_lemmas(tm, t, x);
        self.fterms.push(t);
    }

    fn fits_signed(self: &mut Self, v: &Vector<u32>, k: u32) u32 {
        let n = v.len() as u32;
        if n <= k {
            return L_TRUE;
        }
        let s = v[(k - 1) as usize];
        let mut ok = L_TRUE;
        for i in k..n {
            let same = self.xor2(v[i as usize], s) ^ 1;
            ok = self.and2(ok, same);
        }
        return ok;
    }

    fn fits_int_ty(self: &mut Self, v: &Vector<u32>, w: u32, sg: bool) u32 {
        if sg {
            return self.fits_signed(v, w);
        }
        let n = v.len() as u32;
        let mut ok = v[(n - 1) as usize] ^ 1;
        for i in w..n {
            ok = self.and2(ok, v[i as usize] ^ 1);
        }
        return ok;
    }

    fn int_eq_term(self: &mut Self, tm: &Terms, a: u32, b: u32) u32 {
        if a == b {
            return L_TRUE;
        }
        let n = self.nat_of(tm, a).max(self.nat_of(tm, b));
        let mut va = Vector::<u32>::new();
        let mut vb = Vector::<u32>::new();
        self.get(tm, a, n, &mut va);
        self.get(tm, b, n, &mut vb);
        return self.eqv(&va, &vb);
    }

    fn sqrt_mul_pair(self: &mut Self, tm: &Terms, sq_t: u32, mul_t: u32) {
        let sx = tm.at(sq_t);
        let mx = tm.at(mul_t);
        let w = sx.w as u32;
        let fd = tm.k0(&sx) & 0xFFFFFFFF;
        if mx.w as u32 != w || (tm.k0(&mx) & 0xFFFFFFFF) != fd || mx.a != mx.b {
            return;
        }
        let (_e, m, _fo) = Blaster::fmt(w, fd);
        if m < 3 {
            return;
        }
        self.fx = Blaster::fx_of(w, fd);
        let r = self.fbits(tm, sq_t, w);
        let b = self.fbits(tm, sx.a, w);
        let p = self.fbits(tm, mul_t, w);
        let a = self.fbits(tm, mx.a, w);
        let fa = self.unpack(&a, w, fd);
        let fp = self.unpack(&p, w, fd);
        let fr = self.unpack(&r, w, fd);
        let mut ma = a.clone();
        ma.set((w - 1) as usize, L_FALSE);
        let mut p_norm = self.and2(fp.sig[m as usize], fp.inf ^ 1);
        p_norm = self.and2(p_norm, fp.nan ^ 1);
        let p_ok = self.or2(p_norm, fa.zero);
        let mut ok = self.and2(fr.nan ^ 1, fp.nan ^ 1);
        ok = self.and2(ok, fa.nan ^ 1);
        ok = self.and2(ok, p_ok);
        let zero = Blaster::fconst(w, fd, false);
        let p_le_b = self.fcmp_bits(T_FLE, &p, &b, w, fd);
        let b_le_p = self.fcmp_bits(T_FLE, &b, &p, w, fd);
        let b_nn = self.fcmp_bits(T_FLE, &zero, &b, w, fd);
        let a_le_r = self.fcmp_bits(T_FLE, &ma, &r, w, fd);
        let r_le_a = self.fcmp_bits(T_FLE, &r, &ma, w, fd);
        let mut c = Vector::<u32>::new();
        c.push(ok);
        c.push(p_le_b);
        self.imply(&c, a_le_r);
        c.clear_copy();
        c.push(ok);
        c.push(b_nn);
        c.push(b_le_p);
        self.imply(&c, r_le_a);
    }

    fn itof_ftoi_pair(self: &mut Self, tm: &Terms, itof_t: u32, ftoi_t: u32) {
        let ix = tm.at(itof_t);
        let fx = tm.at(ftoi_t);
        let fw = ix.w as u32;
        let fd = tm.k0(&ix) & 0xFFFFFFFF;
        if tm.at(fx.a).w as u32 != fw || (tm.k0(&fx) & 0xFFFFFFFF) != fd {
            return;
        }
        let (e, m, fo) = Blaster::fmt(fw, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        if fo || bias < m as i64 + 1 {
            return;
        }
        self.fx = Blaster::fx_of(fw, fd);
        let u = self.fbits(tm, itof_t, fw);
        let y = self.fbits(tm, fx.a, fw);
        let nn = self.nat_of(tm, ix.a);
        let vn = self.nat_of(tm, ftoi_t);
        let k = nn.max(vn);
        let mut nb = Vector::<u32>::new();
        let mut vb = Vector::<u32>::new();
        self.get(tm, ix.a, k, &mut nb);
        self.get(tm, ftoi_t, k, &mut vb);
        let n_exact = self.fits_signed(&nb, m + 2);
        let n_fits = self.fits_int_ty(&nb, fx.w, fx.sg);
        let base = self.and2(n_exact, n_fits);
        let zero = Blaster::fconst(fw, fd, false);
        let n_nn = nb[(k - 1) as usize] ^ 1;
        let u_le_y = self.fcmp_bits(T_FLE, &u, &y, fw, fd);
        let y_lt_u = self.fcmp_bits(T_FLT, &y, &u, fw, fd);
        let y_nn = self.fcmp_bits(T_FLE, &zero, &y, fw, fd);
        let v_lt_n = self.slt(&vb, &nb);
        let mut c = Vector::<u32>::new();
        c.push(base);
        c.push(n_nn);
        c.push(u_le_y);
        self.imply(&c, v_lt_n ^ 1);
        c.clear_copy();
        c.push(base);
        c.push(n_nn);
        c.push(y_nn);
        c.push(y_lt_u);
        self.imply(&c, v_lt_n);
        if fx.sg {
            let mut iz = Vector::<u32>::new();
            Blaster::kbits(0, k, &mut iz);
            let n_np = self.slt(&iz, &nb) ^ 1;
            let y_le_u = self.fcmp_bits(T_FLE, &y, &u, fw, fd);
            let u_lt_y = self.fcmp_bits(T_FLT, &u, &y, fw, fd);
            let y_np = self.fcmp_bits(T_FLE, &y, &zero, fw, fd);
            let n_lt_v = self.slt(&nb, &vb);
            c.clear_copy();
            c.push(base);
            c.push(n_np);
            c.push(y_le_u);
            self.imply(&c, n_lt_v ^ 1);
            c.clear_copy();
            c.push(base);
            c.push(n_np);
            c.push(y_np);
            c.push(u_lt_y);
            self.imply(&c, n_lt_v);
        }
    }

    fn itof_arith_pair(self: &mut Self, tm: &Terms, op_t: u32, itof_t: u32) {
        let ox = tm.at(op_t);
        let ix = tm.at(itof_t);
        let fw = ox.w as u32;
        let fd = tm.k0(&ox) & 0xFFFFFFFF;
        if ix.w as u32 != fw || (tm.k0(&ix) & 0xFFFFFFFF) != fd {
            return;
        }
        let (_e, m, fo) = Blaster::fmt(fw, fd);
        if fo {
            return;
        }
        let fa_t = tm.at(ox.a);
        let fb_t = tm.at(ox.b);
        if fa_t.op != T_ITOF || fb_t.op != T_ITOF {
            return;
        }
        let want_op = pick(ox.op == T_FMUL, T_MUL, T_ADD);
        let mut p = ix.a;
        let mut cast_ty = false;
        let mut cw: u32 = 0;
        let mut csg = false;
        let px0 = tm.at(p);
        if px0.op == T_CAST && !exact_w(px0.w) && !tm.is_bool(px0.a) {
            cast_ty = true;
            cw = px0.w;
            csg = px0.sg;
            p = px0.a;
        }
        let px = tm.at(p);
        if px.op != want_op {
            return;
        }
        let a = fa_t.a;
        let b = fb_t.a;
        let e1a = self.int_eq_term(tm, a, px.a);
        let e1b = self.int_eq_term(tm, b, px.b);
        let match1 = self.and2(e1a, e1b);
        let eq_args = if a == b && px.a == px.b {
            match1
        } else {
            let e2a = self.int_eq_term(tm, a, px.b);
            let e2b = self.int_eq_term(tm, b, px.a);
            let match2 = self.and2(e2a, e2b);
            self.or2(match1, match2)
        };
        if eq_args == L_FALSE {
            return;
        }
        let na = self.nat_of(tm, a);
        let nb = self.nat_of(tm, b);
        let mut va = Vector::<u32>::new();
        let mut vb = Vector::<u32>::new();
        self.get(tm, a, na, &mut va);
        self.get(tm, b, nb, &mut vb);
        let a_ex = self.fits_signed(&va, m + 2);
        let b_ex = self.fits_signed(&vb, m + 2);
        let mut cond = self.and2(eq_args, self.and2(a_ex, b_ex));
        if cast_ty {
            let np = self.nat_of(tm, p);
            let mut vp = Vector::<u32>::new();
            self.get(tm, p, np, &mut vp);
            let no_wrap = self.fits_int_ty(&vp, cw, csg);
            cond = self.and2(cond, no_wrap);
        }
        self.fx = Blaster::fx_of(fw, fd);
        let fr = self.fbits(tm, op_t, fw);
        let fi = self.fbits(tm, itof_t, fw);
        let eq_f = self.fcmp_bits(T_FEQ, &fr, &fi, fw, fd);
        let mut c = Vector::<u32>::new();
        c.push(cond);
        self.imply(&c, eq_f);
    }

    // Emits cross-op IEEE-754 identities: 1-ULP `sqrt(b)^2` bound, `sqrt(b)` vs `a^2` duality,
    // exact-integer `itof`/`ftoi` truncation bridge, and exact-factor `itof` arithmetic preservation.
    fn cross_float_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term) {
        if x.op == T_FMUL && x.a == x.b {
            let rx = tm.at(x.a);
            let w = x.w as u32;
            let fd = tm.k0(x) & 0xFFFFFFFF;
            let (_e, m, fo) = Blaster::fmt(w, fd);
            if rx.op == T_FSQRT && rx.w as u32 == w && (tm.k0(&rx) & 0xFFFFFFFF) == fd && !fo && m >= 3 {
                self.fx = Blaster::fx_of(w, fd);
                let b = self.fbits(tm, rx.a, w);
                let q = self.fbits(tm, t, w);
                let fb = self.unpack(&b, w, fd);
                let fq = self.unpack(&q, w, fd);
                let mut b_norm = self.and2(fb.sig[m as usize], fb.s ^ 1);
                b_norm = self.and2(b_norm, fb.inf ^ 1);
                b_norm = self.and2(b_norm, fb.nan ^ 1);
                b_norm = self.and2(b_norm, fq.nan ^ 1);
                let mw = w - 1;
                let mut bm = Vector::<u32>::with_capacity(mw as usize);
                let mut qm = Vector::<u32>::with_capacity(mw as usize);
                for i in 0..mw {
                    bm.push(b[i as usize]);
                    qm.push(q[i as usize]);
                }
                let mut one_m = Vector::<u32>::new();
                Blaster::kbits(1, mw, &mut one_m);
                let mut bm_lo = Vector::<u32>::new();
                let mut bm_hi = Vector::<u32>::new();
                self.sub(&bm, &one_m, &mut bm_lo);
                self.add(&bm, &one_m, L_FALSE, &mut bm_hi);
                let ge_lo = self.ult(&qm, &bm_lo) ^ 1;
                let le_hi = self.ult(&bm_hi, &qm) ^ 1;
                let mut c = Vector::<u32>::new();
                c.push(b_norm);
                self.imply(&c, fq.s ^ 1);
                self.imply(&c, ge_lo);
                self.imply(&c, le_hi);
            }
        }
        let mut seen_sm: u32 = 0;
        let mut seen_if: u32 = 0;
        let mut seen_ia: u32 = 0;
        let mut j = self.fterms.len();
        for _k in 0..self.fterms.len() {
            if !self.ok {
                break;
            }
            j -= 1;
            let u = self.fterms[j];
            let y = tm.at(u);
            if x.op == T_FSQRT && y.op == T_FMUL && y.a == y.b && seen_sm < FPAIR_MAX {
                seen_sm += 1;
                self.sqrt_mul_pair(tm, t, u);
            } else if x.op == T_FMUL && x.a == x.b && y.op == T_FSQRT && seen_sm < FPAIR_MAX {
                seen_sm += 1;
                self.sqrt_mul_pair(tm, u, t);
            }
            if x.op == T_ITOF && y.op == T_FTOI && seen_if < FPAIR_MAX {
                seen_if += 1;
                self.itof_ftoi_pair(tm, t, u);
            } else if x.op == T_FTOI && y.op == T_ITOF && seen_if < FPAIR_MAX {
                seen_if += 1;
                self.itof_ftoi_pair(tm, u, t);
            }
            if (x.op == T_FMUL || x.op == T_FADD) && y.op == T_ITOF && seen_ia < FPAIR_MAX {
                seen_ia += 1;
                self.itof_arith_pair(tm, t, u);
            } else if x.op == T_ITOF && (y.op == T_FMUL || y.op == T_FADD) && seen_ia < FPAIR_MAX {
                seen_ia += 1;
                self.itof_arith_pair(tm, u, t);
            }
        }
    }

    // Emits sound pairwise monotonicity clauses between two same-opcode float terms `t` and `u`
    // (conversions, total-order keys, unary ops, and commutative/shared-operand binary ops) guarded
    // by `nan_c` so IEEE-754 rounding preserves operand order without unfolding full FP circuits.
    fn pair(self: &mut Self, tm: &Terms, t: u32, x: &Term, u: u32, y: &Term) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let mut c = Vector::<u32>::new();
        // Phase 1: float-to-int / int-to-float conversion monotonicity and equality propagation.
        if x.op == T_FTOI || x.op == T_ITOF {
            let (n, fl) = if x.op == T_FTOI {
                (w + (!x.sg) as u32, false)
            } else {
                (self.nat_of(tm, x.a).max(self.nat_of(tm, y.a)), true)
            };
            let sw = tm.at(x.a).w as u32;
            let sfd = tm.k0(x) & 0xFFFFFFFF;
            let (ta, ua) = if fl {
                let mut p = Vector::<u32>::new();
                let mut q = Vector::<u32>::new();
                self.get(tm, x.a, n, &mut p);
                self.get(tm, y.a, n, &mut q);
                (p, q)
            } else {
                self.fx = Blaster::fx_of(sw, sfd);
                (self.fbits(tm, x.a, sw), self.fbits(tm, y.a, sw))
            };
            let (tr, ur) = if fl {
                self.fx = Blaster::fx_of(w, sfd);
                (self.fbits(tm, t, w), self.fbits(tm, u, w))
            } else {
                let mut p = Vector::<u32>::new();
                let mut q = Vector::<u32>::new();
                self.get(tm, t, n, &mut p);
                self.get(tm, u, n, &mut q);
                (p, q)
            };
            for d in 0..2 {
                let (p, q, pr, qr) = pick(d == 0, (&ta, &ua, &tr, &ur), (&ua, &ta, &ur, &tr));
                let le = if fl {
                    self.slt(q, p) ^ 1
                } else {
                    self.fcmp_bits(T_FLE, p, q, sw, sfd)
                };
                let res = if fl {
                    self.fcmp_bits(T_FLE, pr, qr, w, sfd)
                } else {
                    self.slt(qr, pr) ^ 1
                };
                c.clear_copy();
                c.push(le);
                self.imply(&c, res);
            }
            return;
        }
        // Phase 2: IEEE-754 total-order key (`T_FKEY`) bi-directional order equivalence.
        if x.op == T_FKEY {
            self.fx = Blaster::fx_of(w, fd);
            let xa = self.fbits(tm, x.a, w);
            let ya = self.fbits(tm, y.a, w);
            let kx = self.fbits(tm, t, w);
            let ky = self.fbits(tm, u, w);
            let fa = self.unpack(&xa, w, fd);
            let fb = self.unpack(&ya, w, fd);
            let ok = self.and2(fa.nan ^ 1, fb.nan ^ 1);
            for d in 0..2 {
                let (p, q, kp, kq) = if d == 0 {
                    (&xa, &ya, &kx, &ky)
                } else {
                    (&ya, &xa, &ky, &kx)
                };
                let lt = self.fcmp_bits(T_FLT, p, q, w, fd);
                let le = self.fcmp_bits(T_FLE, p, q, w, fd);
                let klt = self.ult(kp, kq);
                let kle = self.ult(kq, kp) ^ 1;
                c.clear_copy();
                c.push(ok);
                c.push(lt);
                self.imply(&c, klt);
                c.set(1, kle);
                self.imply(&c, le);
            }
            return;
        }
        let sw = tm.at(x.a).w as u32;
        let sfd = pick(x.op == T_FCVT, tm.k0(x) >> 32, fd);
        self.fx = Blaster::fx_of(w, fd).max(Blaster::fx_of(sw, sfd));
        let tr = self.fbits(tm, t, w);
        let ur = self.fbits(tm, u, w);
        let nt = *self.nan_of.get(&t).unwrap();
        let nu = *self.nan_of.get(&u).unwrap();
        let ok = self.and2(nt ^ 1, nu ^ 1);
        let t_le = self.fcmp_bits(T_FLE, &tr, &ur, w, fd);
        let u_le = self.fcmp_bits(T_FLE, &ur, &tr, w, fd);
        let xa = self.fbits(tm, x.a, sw);
        let ya = self.fbits(tm, y.a, sw);
        // Phase 3: unary float ops and two-operand commutative (`T_FADD`/`T_FMUL`) dominance rules.
        let le_a = self.fcmp_bits(T_FLE, &xa, &ya, sw, sfd);
        let ge_a = self.fcmp_bits(T_FLE, &ya, &xa, sw, sfd);
        if unary_op(x.op) {
            c.push(ok);
            c.push(le_a);
            self.imply(&c, t_le);
            c.set(1, ge_a);
            self.imply(&c, u_le);
            return;
        }
        let xb = self.fbits(tm, x.b, w);
        let yb = self.fbits(tm, y.b, w);
        let le_b = self.fcmp_bits(T_FLE, &xb, &yb, w, fd);
        let ge_b = self.fcmp_bits(T_FLE, &yb, &xb, w, fd);
        let zero = Blaster::fconst(w, fd, false);
        if x.op == T_FADD || x.op == T_FMUL {
            let le_ab = self.fcmp_bits(T_FLE, &xa, &yb, w, fd);
            let ge_ab = self.fcmp_bits(T_FLE, &yb, &xa, w, fd);
            let le_ba = self.fcmp_bits(T_FLE, &xb, &ya, w, fd);
            let ge_ba = self.fcmp_bits(T_FLE, &ya, &xb, w, fd);
            let mut pos = L_TRUE;
            if x.op == T_FMUL {
                for v in [&xa, &xb, &ya, &yb] {
                    let nn = self.fcmp_bits(T_FLE, &zero, v, w, fd);
                    pos = self.and2(pos, nn);
                }
            }
            for (p, q, side) in [(le_a, le_b, true), (le_ab, le_ba, true), (ge_a, ge_b, false), (ge_ab, ge_ba, false)] {
                c.clear_copy();
                c.push(ok);
                c.push(pos);
                c.push(p);
                c.push(q);
                self.imply(&c, pick(side, t_le, u_le));
            }
            if x.op == T_FADD {
                return;
            }
        }
        // Phase 4: shared-operand binary monotonicity (`a` or `b` syntactically identical across `t` and `u`).
        for s in 0..4 {
            let (sx, sy, ox, oy) = if s == 0 {
                (x.a, y.a, &xb, &yb)
            } else if s == 1 {
                (x.b, y.b, &xa, &ya)
            } else if s == 2 {
                (x.a, y.b, &xb, &ya)
            } else {
                (x.b, y.a, &xa, &yb)
            };
            if sx != sy || x.op == T_FDIV && s >= 2 {
                continue;
            }
            let sv = self.fbits(tm, sx, w);
            let o_le = self.fcmp_bits(T_FLE, ox, oy, w, fd);
            let o_ge = self.fcmp_bits(T_FLE, oy, ox, w, fd);
            let (pos, neg) = if x.op == T_FDIV && s == 1 {
                (self.fcmp_bits(T_FLT, &zero, &sv, w, fd), self.fcmp_bits(T_FLT, &sv, &zero, w, fd))
            } else {
                (self.fcmp_bits(T_FLE, &zero, &sv, w, fd), self.fcmp_bits(T_FLE, &sv, &zero, w, fd))
            };
            if x.op == T_FDIV && s == 0 {
                let bx = self.fcmp_bits(T_FLT, &zero, ox, w, fd);
                let by = self.fcmp_bits(T_FLT, &zero, oy, w, fd);
                let both = self.and2(bx, by);
                for (o, side) in [(o_le, false), (o_ge, true)] {
                    c.clear_copy();
                    c.push(ok);
                    c.push(both);
                    c.push(o);
                    c.push(pos);
                    self.imply(&c, pick(side, t_le, u_le));
                    c.set(3, neg);
                    self.imply(&c, pick(side, u_le, t_le));
                }
                continue;
            }
            for (o, side) in [(o_le, true), (o_ge, false)] {
                c.clear_copy();
                c.push(ok);
                c.push(o);
                c.push(pos);
                self.imply(&c, pick(side, t_le, u_le));
                c.set(2, neg);
                self.imply(&c, pick(side, u_le, t_le));
            }
        }
    }

    fn cands_of(self: &mut Self, tm: &Terms, t: u32) Vector<u64> {
        if !self.cands_made {
            self.cands_made = true;
            for u in 0..tm.ts.len() {
                let x = tm.at(u as u32);
                if x.op != T_FLT && x.op != T_FLE && x.op != T_FEQ {
                    continue;
                }
                let (y, z) = (tm.at(x.a), tm.at(x.b));
                let (v, kv) = if y.op == T_INT && z.op != T_INT {
                    (x.b, tm.k0(&y))
                } else if z.op == T_INT && y.op != T_INT {
                    (x.a, tm.k0(&z))
                } else {
                    continue;
                };
                let vw = tm.at(v).w;
                if (vw == 32 || vw == 64) && host_nan(kv, vw) {
                    continue;
                }
                let cs = self.cands.entry(v).or_insert_with(|| Vector::<u64>::new());
                if !cs.contains(&kv) && cs.len() < BOX_CANDS {
                    cs.push(kv);
                }
            }
        }
        return switch self.cands.get(&t) {
            Some(c) => c.clone(),
            None => Vector::<u64>::new(),
        };
    }

    fn bounds_of(self: &mut Self, tm: &Terms, t: u32, w: u16) Vector<u64> {
        let x = tm.at(t);
        let mut out = Vector::<u64>::new();
        let (sb, mg) = (fsign(w), fsign(w) - 1);
        let inf = pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64);
        if x.op == T_INT {
            out.push(tm.k0(&x));
            out.push(tm.k0(&x));
            return out;
        }
        if (x.op == T_BXOR || x.op == T_BAND) && tm.at(x.b).op == T_INT && tm.k0_at(x.b) == pick(x.op == T_BXOR, sb, mg) {
            let inner = self.bounds_of(tm, x.a, w);
            for j in 0..inner.len() / 2 {
                let (lo, hi) = (inner[2 * j], inner[2 * j + 1]);
                if x.op == T_BXOR {
                    out.push(hi ^ sb);
                    out.push(lo ^ sb);
                } else if !host_lt(lo, 0, w) {
                    out.push(lo);
                    out.push(hi);
                } else if !host_lt(0, hi, w) {
                    out.push(hi & mg);
                    out.push(lo & mg);
                } else {
                    out.push(0);
                    out.push(pick(host_lt(lo & mg, hi, w), hi, lo & mg));
                }
            }
            return out;
        }
        if let Some(bx) = self.boxes.get(&t) {
            out.extend_copy(bx);
        }
        let cs = self.cands_of(tm, t);
        for i in 0..cs.len() {
            for j in 0..cs.len() {
                if out.len() >= 2 * BOX_MAX {
                    return out;
                }
                if i != j && host_lt(cs[i], cs[j], w) {
                    out.push(cs[i]);
                    out.push(cs[j]);
                }
            }
        }
        for i in 0..cs.len() {
            if out.len() >= 2 * BOX_MAX {
                break;
            }
            out.push(inf | sb);
            out.push(cs[i]);
            out.push(cs[i]);
            out.push(inf);
        }
        return out;
    }

    const fn kvec(self: &Self, k: u64, w: u32) Vector<u32> {
        let mut kv = Vector::<u32>::with_capacity(w as usize);
        for i in 0..w {
            kv.push(pick((k >> i as u64 & 1) != 0, L_TRUE, L_FALSE));
        }
        return kv;
    }

    fn kcmp(self: &mut Self, v: &Vector<u32>, k: u64, w: u32, fd: u64, le: bool) u32 {
        let kv = self.kvec(k, w);
        return if le {
            self.fcmp_bits(T_FLE, &kv, v, w, fd)
        } else {
            self.fcmp_bits(T_FLE, v, &kv, w, fd)
        };
    }

    // Emits interval-hull clauses for host-format (`f32`/`f64`) float ops from operand corner evaluations;
    // sound because IEEE rounding to nearest is monotone and `match_hull` rejects boxes that may contain NaN.
    fn box_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term, nc: u32) {
        let w = x.w;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let unary = x.op == T_FSQRT || x.op == T_FRINT || x.op == T_FCVT;
        let fma = x.op == T_FFMA;
        if !(x.op == T_FADD || x.op == T_FMUL || x.op == T_FDIV || x.op == T_FMID || unary || fma) || host_fw(w, fd) == 0 {
            return;
        }
        let (oa, ob, oc) = if fma {
            (tm.args[x.a as usize], tm.args[x.a as usize + 1], tm.args[x.a as usize + 2])
        } else {
            (x.a, x.b, x.b)
        };
        let sw = tm.at(oa).w;
        let sfd = pick(x.op == T_FCVT, tm.k0(x) >> 32, fd);
        if host_fw(sw, sfd) == 0 {
            return;
        }
        let mut none = Vector::<u64>::new();
        none.push(0);
        none.push(0);
        let ba = self.bounds_of(tm, oa, sw);
        let bb = if unary {
            none.clone()
        } else {
            self.bounds_of(tm, ob, w)
        };
        let bc = if fma {
            self.bounds_of(tm, oc, w)
        } else {
            none
        };
        if ba.len() == 0 || bb.len() == 0 || bc.len() == 0 {
            return;
        }
        let r = self.fbits(tm, t, w);
        let a = self.fbits(tm, oa, sw);
        let b = if unary {
            Vector::<u32>::new()
        } else {
            self.fbits(tm, ob, w)
        };
        let cv = if fma {
            self.fbits(tm, oc, w)
        } else {
            Vector::<u32>::new()
        };
        let cs = self.cands_of(tm, t);
        let mut hulls = Vector::<u64>::new();
        let mut c = Vector::<u32>::new();
        for ijl in 0..ba.len() / 2 * (bb.len() / 2) * (bc.len() / 2) {
            let i = ijl % (ba.len() / 2);
            let j = ijl / (ba.len() / 2) % (bb.len() / 2);
            let l = ijl / (ba.len() / 2) / (bb.len() / 2);
            {
                if hulls.len() >= 2 * BOX_MAX {
                    break;
                }
                let (la, ha, lb, hb) = (ba[2 * i], ba[2 * i + 1], bb[2 * j], bb[2 * j + 1]);
                let (lc, hc) = (bc[2 * l], bc[2 * l + 1]);
                let (lo, hi) = match_hull(tm, x, la, ha, lb, hb, lc, hc, sw);
                if lo == NONE64 {
                    continue;
                }
                c.clear_copy();
                c.push(nc ^ 1);
                c.push(self.kcmp(&a, la, sw, sfd, true));
                c.push(self.kcmp(&a, ha, sw, sfd, false));
                if !unary {
                    c.push(self.kcmp(&b, lb, w, fd, true));
                    c.push(self.kcmp(&b, hb, w, fd, false));
                }
                if fma {
                    c.push(self.kcmp(&cv, lc, w, fd, true));
                    c.push(self.kcmp(&cv, hc, w, fd, false));
                }
                let rl = self.kcmp(&r, lo, w, fd, true);
                let rh = self.kcmp(&r, hi, w, fd, false);
                self.imply(&c, rl);
                self.imply(&c, rh);
                for k in 0..cs.len() {
                    let kv = self.kvec(cs[k], w);
                    if !host_lt(cs[k], hi, w) {
                        let rk = self.fcmp_bits(pick(host_lt(hi, cs[k], w), T_FLT, T_FLE), &r, &kv, w, fd);
                        self.imply(&c, rk);
                        if host_lt(hi, cs[k], w) {
                            let rk2 = self.fcmp_bits(T_FLE, &r, &kv, w, fd);
                            self.imply(&c, rk2);
                        }
                    }
                    if !host_lt(lo, cs[k], w) {
                        let rk = self.fcmp_bits(pick(host_lt(cs[k], lo, w), T_FLT, T_FLE), &kv, &r, w, fd);
                        self.imply(&c, rk);
                        if host_lt(cs[k], lo, w) {
                            let rk2 = self.fcmp_bits(T_FLE, &kv, &r, w, fd);
                            self.imply(&c, rk2);
                        }
                    }
                }
                hulls.push(lo);
                hulls.push(hi);
            }
        }
        if hulls.len() != 0 {
            self.boxes.insert(t, hulls);
        }
    }

    fn fcmp_bits(self: &mut Self, op: u8, a: &Vector<u32>, b: &Vector<u32>, w: u32, fd: u64) u32 {
        let fa = self.unpack(a, w, fd);
        let fb = self.unpack(b, w, fd);
        let n0 = self.or2(fa.nan, fb.nan);
        let both = self.and2(fa.zero, fb.zero);
        let same = self.eqv(a, b);
        let e0 = self.or2(same, both);
        let eq = self.and2(n0 ^ 1, e0);
        if op == T_FEQ {
            return eq;
        }
        let mut ma = Vector::<u32>::new();
        let mut mb = Vector::<u32>::new();
        for i in 0..w - 1 {
            ma.push(a[i as usize]);
            mb.push(b[i as usize]);
        }
        let lt_m = self.ult(&ma, &mb);
        let gt_m = self.ult(&mb, &ma);
        let neg = self.mux(fb.s, gt_m, L_TRUE);
        let pos = self.mux(fb.s, L_FALSE, lt_m);
        let ord = self.mux(fa.s, neg, pos);
        let ok = self.and2(n0 ^ 1, both ^ 1);
        let lt = self.and2(ok, ord);
        if op == T_FLT {
            return lt;
        }
        return self.or2(lt, eq);
    }
}
