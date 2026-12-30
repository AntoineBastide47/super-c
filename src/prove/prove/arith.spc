// Bitwise and nonlinear bounds deduction (`op_bounds`, `const_facts`, `widened`),
// bounded `Z[vars]` polynomial normalization (`CalcPoly`), and `calc` step proving.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import std::collections::heap as hp;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::calls as *;

const CALC_POLY_MAX_TERMS: usize = 64;
const CALC_POLY_MAX_DEG: usize = 8;

// Single monomial `coeff * prod(vars[0..deg])` (sorted term IDs, `deg <= CALC_POLY_MAX_DEG`)
// used by the algebraic `calc` / polynomial normalizer in `prove.spc`.
struct CalcMono {
    coeff: i128,
    deg: u8,
    vars: [u32; 8],
}

// Fixed-capacity canonical sum-of-monomials polynomial (`len <= 64`) for fast ring-identity cancellation.
struct CalcPoly {
    len: u8,
    ms: [CalcMono; 64],
}

fn calc_num_i128(n: &Num) Option<i128> {
    if n.is_inline() {
        return Some(n.to_i64_inline());
    }
    let neg = n.is_negative();
    let ext: u64 = pick(neg, u64::MAX, 0u64);
    let b = n.to_big();
    for i in 2..NUM_LIMBS {
        if b.limb(i) != ext {
            return None;
        }
    }
    let l1 = b.limb(1);
    if l1 >> 63 != 0 != neg {
        return None;
    }
    let u = b.limb(0) as u128 | l1 as u128 << 64;
    return Some(u as i128);
}

const fn calc_mono_zero() CalcMono {
    return CalcMono { coeff: 0, deg: 0, vars: [0; 8] };
}

const fn calc_poly_zero() CalcPoly {
    return CalcPoly { len: 0, ms: [calc_mono_zero(); 64] };
}

const fn calc_mono_cmp(a: &CalcMono, b: &CalcMono) i32 {
    if a.deg != b.deg {
        return pick(a.deg < b.deg, -1, 1);
    }
    for i in 0..a.deg as usize {
        if a.vars[i] != b.vars[i] {
            return pick(a.vars[i] < b.vars[i], -1, 1);
        }
    }
    return 0;
}

fn calc_poly_insert(out: &mut CalcPoly, m: CalcMono) bool {
    if m.coeff == 0 {
        return true;
    }
    let n = out.len as usize;
    let mut pos: usize = n;
    for i in 0..n {
        let c = calc_mono_cmp(&out.ms[i], &m);
        if c == 0 {
            let sum = switch out.ms[i].coeff.checked_add(&m.coeff) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            if sum == 0 {
                for j in i + 1..n {
                    out.ms[j - 1] = out.ms[j];
                }
                out.len -= 1;
            } else {
                out.ms[i].coeff = sum;
            }
            return true;
        }
        if c > 0 {
            pos = i;
            break;
        }
    }
    if n >= CALC_POLY_MAX_TERMS {
        return false;
    }
    let mut j = n;
    while j > pos {
        out.ms[j] = out.ms[j - 1];
        j -= 1;
    }
    out.ms[pos] = m;
    out.len += 1;
    return true;
}

fn calc_poly_neg(p: &mut CalcPoly) bool {
    let z: i128 = 0;
    for i in 0..p.len as usize {
        p.ms[i].coeff = (switch z.checked_sub(&p.ms[i].coeff) {
            Some(v) => v,
            None => {
                return false;
            },
        });
    }
    return true;
}

fn calc_poly_add_into(dst: &mut CalcPoly, src: &CalcPoly, sign: i128) bool {
    for i in 0..src.len as usize {
        let mut m = src.ms[i];
        m.coeff = (switch m.coeff.checked_mul(&sign) {
            Some(v) => v,
            None => {
                return false;
            },
        });
        if !calc_poly_insert(dst, m) {
            return false;
        }
    }
    return true;
}

fn calc_poly_mul(a: &CalcPoly, b: &CalcPoly, out: &mut CalcPoly) bool {
    out.len = 0;
    for i in 0..a.len as usize {
        let ma = &a.ms[i];
        for j in 0..b.len as usize {
            let mb = &b.ms[j];
            let da = ma.deg as usize;
            let db = mb.deg as usize;
            let d = da + db;
            if d > CALC_POLY_MAX_DEG {
                return false;
            }
            let c = switch ma.coeff.checked_mul(&mb.coeff) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            let mut m = calc_mono_zero();
            m.coeff = c;
            m.deg = d as u8;
            let mut ia: usize = 0;
            let mut ib: usize = 0;
            let mut k: usize = 0;
            while ia < da && ib < db {
                if ma.vars[ia] <= mb.vars[ib] {
                    m.vars[k] = ma.vars[ia];
                    ia += 1;
                } else {
                    m.vars[k] = mb.vars[ib];
                    ib += 1;
                }
                k += 1;
            }
            while ia < da {
                m.vars[k] = ma.vars[ia];
                ia += 1;
                k += 1;
            }
            while ib < db {
                m.vars[k] = mb.vars[ib];
                ib += 1;
                k += 1;
            }
            if !calc_poly_insert(out, m) {
                return false;
            }
        }
    }
    return true;
}

extend Prover {
    pub(module) fn zeros(self: &mut Self, pc: &mut Vector<u32>, lead: bool, x: u32, w: u16, sg: bool) u32 {
        let xt = self.tm.at(x);
        let xw = xt.w;
        let u = if xt.sg {
            self.tm.unary(T_CAST, x, xw, false)
        } else {
            x
        };
        if xw > W_BOOL && xw <= 64 {
            let (kz, ko) = self.known_bits(u, 0);
            let maybe = ~kz & width_mask(xw);
            let n = if maybe == 0 {
                xw as i64
            } else if lead && (ko >> (63 - maybe.leading_zeros()) as u64 & 1) != 0 {
                (maybe.leading_zeros() - (64 - xw as usize)) as i64
            } else if !lead && (ko >> maybe.trailing_zeros() as u64 & 1) != 0 {
                maybe.trailing_zeros() as i64
            } else {
                -1
            };
            if n >= 0 {
                return self.tm.int(wide(n), w, sg);
            }
        }
        let r = if xw <= 32 || self.soft_check_k != 0 {
            self.tm.clz(u, pick(lead, 0i64, 2), w, sg)
        } else {
            let mut xs = Vector::<u32>::with_capacity(1);
            xs.push(u);
            self.tm.call_k(count_key(pick(lead, 1i64, 2)), &xs, w, sg)
        };
        let z = self.tm.int(Num::zero(), xw, false);
        let one = self.tm.int(Num::one(), xw, false);
        let wv = self.tm.int(wide(xw), w, sg);
        let is0 = self.tm.cmp(T_EQ, u, z);
        let rw = self.tm.cmp(T_EQ, r, wv);
        let at0 = self.tm.and(is0, rw);
        let n0 = self.tm.not(is0);
        let below = self.tm.cmp(T_LT, r, wv);
        let mut set = self.tm.and(n0, below);
        if lead {
            let top = self.tm.int(wide(xw as i64 - 1), w, sg);
            let cnt = self.tm.arith(T_SUB, top, r, w, sg);
            let sh = self.tm.arith(T_SHR, u, cnt, xw, false);
            let e = self.tm.cmp(T_EQ, sh, one);
            set = self.tm.and(set, e);
        } else {
            let sh = self.tm.arith(T_SHR, u, r, xw, false);
            let bit = self.tm.arith(T_BAND, sh, one, xw, false);
            let e = self.tm.cmp(T_EQ, bit, one);
            let p = self.tm.arith(T_SHL, one, r, xw, false);
            let mask = self.tm.arith(T_SUB, p, one, xw, false);
            let low = self.tm.arith(T_BAND, u, mask, xw, false);
            let e2 = self.tm.cmp(T_EQ, low, z);
            set = self.tm.and(set, e);
            set = self.tm.and(set, e2);
        }
        let f = self.tm.or(at0, set);
        self.derive(pc, f, r);
        return r;
    }

    fn known_bits(self: &Self, t: u32, depth: u32) (u64, u64) {
        let x = self.tm.at(t);
        if x.w <= W_BOOL || x.w > 64 {
            return 0, 0;
        }
        let full = width_mask(x.w);
        if x.op == T_INT {
            let b = bits_of(self.tm.num(&x), x.w);
            return ~b & full, b;
        }
        if depth >= KNOWN_DEPTH {
            return 0, 0;
        }
        if x.op == T_BNOT {
            let (z, o) = self.known_bits(x.a, depth + 1);
            return o, z;
        }
        if x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR {
            let (za, oa) = self.known_bits(x.a, depth + 1);
            let (zb, ob) = self.known_bits(x.b, depth + 1);
            return if x.op == T_BAND {
                (za | zb, oa & ob)
            } else if x.op == T_BOR {
                (za & zb, oa | ob)
            } else {
                (za & zb | oa & ob, za & ob | oa & zb)
            };
        }
        if (x.op == T_SHL || x.op == T_SHR && !x.sg) && self.tm.at(x.b).op == T_INT {
            let c = self.tm.num_at(x.b);
            if c.is_negative() || wide(x.w) <= c {
                return 0, 0;
            }
            let n = c.to_i64() as u64;
            let (z, o) = self.known_bits(x.a, depth + 1);
            let low = (1u64 << n) - 1;
            return if x.op == T_SHL {
                ((z << n | low) & full, o << n & full)
            } else {
                (z >> n | full & ~(full >> n), o >> n)
            };
        }
        if x.op == T_CAST {
            let a = self.tm.at(x.a);
            if a.w <= W_BOOL || a.w > 64 {
                return 0, 0;
            }
            let (z, o) = self.known_bits(x.a, depth + 1);
            if a.w >= x.w {
                return z & full, o & full;
            }
            if !a.sg {
                return z | full & ~width_mask(a.w), o;
            }
        }
        return 0, 0;
    }

    pub(module) fn ones(self: &mut Self, pc: &mut Vector<u32>, x: u32, w: u16, sg: bool) u32 {
        let xt = self.tm.at(x);
        let xw = xt.w;
        let u = if xt.sg {
            self.tm.unary(T_CAST, x, xw, false)
        } else {
            x
        };
        if xw > W_BOOL && xw <= 64 {
            let (kz, ko) = self.known_bits(u, 0);
            if (kz | ko) == width_mask(xw) {
                return self.tm.int(wide(ko.count_ones() as i64), w, sg);
            }
        }
        let mut xs = Vector::<u32>::with_capacity(1);
        xs.push(u);
        let r = self.tm.call_k(count_key(3), &xs, w, sg);
        let ut = self.tm.at(u);
        if ut.op == T_BNOT && ut.w == xw && !ut.sg {
            let c = self.ones(pc, ut.a, w, sg);
            let wv = self.tm.int(wide(xw), w, sg);
            let d = self.tm.arith(T_SUB, wv, c, w, sg);
            let f = self.tm.cmp(T_EQ, r, d);
            self.derive(pc, f, r);
            return r;
        }
        let one = self.tm.int(Num::one(), xw, false);
        let mut sum = self.tm.int(Num::zero(), 8, false);
        for i in 0..xw as i64 {
            let c = self.tm.int(wide(i), xw, false);
            let sh = self.tm.arith(T_SHR, u, c, xw, false);
            let bit = self.tm.arith(T_BAND, sh, one, xw, false);
            let b8 = self.tm.unary(T_CAST, bit, 8, false);
            sum = self.tm.arith(T_ADD, sum, b8, 8, false);
        }
        let wide_sum = self.widened(sum, w, sg);
        let v = pick(wide_sum != NONE, wide_sum, self.tm.unary(T_CAST, sum, w, sg));
        let f = self.tm.cmp(T_EQ, r, v);
        self.derive(pc, f, r);
        return r;
    }

    pub(module) fn rotated(self: &mut Self, left: bool, x: u32, n: u32, w: u16, sg: bool) u32 {
        let u = if sg {
            self.tm.unary(T_CAST, x, w, false)
        } else {
            x
        };
        let nt = self.tm.at(n);
        let mask = self.tm.int(wide(w as i64 - 1), nt.w, nt.sg);
        let wv = wide(w);
        let width = self.tm.int(wv, nt.w, nt.sg);
        let k = if nt.op == T_INT {
            self.tm.int(self.tm.num(&nt).rem_euclid(&wv), nt.w, nt.sg)
        } else {
            self.tm.arith(T_BAND, n, mask, nt.w, nt.sg)
        };
        let back = self.tm.arith(T_SUB, width, k, nt.w, nt.sg);
        let kt = self.tm.at(back);
        let j = if kt.op == T_INT {
            self.tm.int(self.tm.num(&kt).rem_euclid(&wv), nt.w, nt.sg)
        } else {
            self.tm.arith(T_BAND, back, mask, nt.w, nt.sg)
        };
        let p = self.tm.arith(pick(left, T_SHL, T_SHR), u, k, w, false);
        let q = self.tm.arith(pick(left, T_SHR, T_SHL), u, j, w, false);
        let r = self.tm.arith(T_BOR, p, q, w, false);
        return if sg {
            self.tm.unary(T_CAST, r, w, true)
        } else {
            r
        };
    }

    pub(module) fn divided(self: &mut Self, pc: &mut Vector<u32>, div: bool, x: u32, y: u32, w: u16, sg: bool) u32 {
        let r = self.tm.arith(pick(div, T_DIV, T_REM), x, y, w, sg);
        if self.exact_body && !exact_w(w) && self.tm.is_int(x) && self.tm.is_int(y) {
            let e = self.tm.arith(pick(div, T_DIV, T_REM), x, y, W_INT, true);
            let yx = self.tm.at(y);
            let z = self.tm.int(Num::zero(), yx.w, yx.sg);
            let mut undef = self.tm.cmp(T_EQ, y, z);
            if sg {
                let (lo, _hi) = Terms::range(w, sg);
                let xx = self.tm.at(x);
                let mn = self.tm.int(lo, xx.w, xx.sg);
                let m1 = self.tm.int(wide(-1), yx.w, yx.sg);
                let a = self.tm.cmp(T_EQ, x, mn);
                let b = self.tm.cmp(T_EQ, y, m1);
                let ov = self.tm.and(a, b);
                undef = self.tm.or(undef, ov);
            }
            let eq = self.tm.cmp(T_EQ, r, e);
            let f = self.tm.or(undef, eq);
            self.derive(pc, f, r);
        }
        let yt = self.tm.at(y);
        if !self.tm.is_int(x) || !self.tm.is_int(y) || yt.op == T_INT && yt.k_ix == 0 {
            return r;
        }
        let q = if div {
            r
        } else {
            self.tm.arith(T_DIV, x, y, w, sg)
        };
        if yt.op == T_INT && Num::zero() < self.tm.num(&yt) {
            self.quotient(pc, x, q, self.tm.num(&yt), w, sg, false);
        } else {
            self.quotient_by(pc, x, q, y, w, sg);
        }
        if !div {
            let cq = self.tm.arith(T_MUL, q, y, w, sg);
            let d = self.tm.arith(T_SUB, x, cq, w, sg);
            let f = self.tm.cmp(T_EQ, r, d);
            self.derive(pc, f, r);
        }
        return r;
    }

    fn quotient(self: &mut Self, pc: &mut Vector<u32>, x: u32, q: u32, c: Num, w: u16, sg: bool, floor: bool) {
        let cv = self.tm.int(c, w, sg);
        let cq = self.tm.arith(T_MUL, q, cv, w, sg);
        let d = self.tm.arith(T_SUB, x, cq, w, sg);
        let zero = self.tm.int(Num::zero(), w, sg);
        let top = self.tm.int(c - Num::one(), w, sg);
        let bot = self.tm.int(Num::one() - c, w, sg);
        let d0 = self.tm.cmp(T_LE, zero, d);
        let dt = self.tm.cmp(T_LE, d, top);
        let pos = self.tm.and(d0, dt);
        if floor || !self.tm.at(x).sg {
            self.derive(pc, pos, q);
            return;
        }
        let db = self.tm.cmp(T_LE, bot, d);
        let d1 = self.tm.cmp(T_LE, d, zero);
        let neg = self.tm.and(db, d1);
        let xneg = self.tm.cmp(T_LT, x, zero);
        let xpos = self.tm.not(xneg);
        let f1 = self.tm.or(xneg, pos);
        let f2 = self.tm.or(xpos, neg);
        let f = self.tm.and(f1, f2);
        self.derive(pc, f, q);
    }

    fn quotient_by(self: &mut Self, pc: &mut Vector<u32>, x: u32, q: u32, y: u32, w: u16, sg: bool) {
        let yx = self.tm.at(y);
        let one = self.tm.int(Num::one(), yx.w, yx.sg);
        let qy = self.tm.arith(T_MUL, q, y, w, sg);
        let d = self.tm.arith(T_SUB, x, qy, w, sg);
        let yz = self.tm.int(Num::zero(), yx.w, yx.sg);
        let top = self.tm.arith(T_SUB, y, one, yx.w, yx.sg);
        let ny = self.tm.neg(y, yx.w, true);
        let bot = self.tm.arith(T_ADD, ny, one, yx.w, true);
        let f = self.remainder_bounds(x, d, top, bot, w, sg);
        let ypos = self.tm.cmp(T_LT, yz, y);
        let nyp = self.tm.not(ypos);
        let g = self.tm.or(nyp, f);
        self.derive(pc, g, q);
        if !yx.sg {
            return;
        }
        let ntop = self.tm.arith(T_SUB, ny, one, yx.w, true);
        let nbot = self.tm.arith(T_ADD, y, one, yx.w, true);
        let nf = self.remainder_bounds(x, d, ntop, nbot, w, sg);
        let yneg = self.tm.cmp(T_LT, y, yz);
        let nyn = self.tm.not(yneg);
        let ng = self.tm.or(nyn, nf);
        self.derive_late(pc, ng, q);
    }

    fn remainder_bounds(self: &mut Self, x: u32, d: u32, top: u32, bot: u32, w: u16, sg: bool) u32 {
        let zero = self.tm.int(Num::zero(), w, sg);
        let d0 = self.tm.cmp(T_LE, zero, d);
        let dt = self.tm.cmp(T_LE, d, top);
        let pos = self.tm.and(d0, dt);
        let db = self.tm.cmp(T_LE, bot, d);
        let d1 = self.tm.cmp(T_LE, d, zero);
        let neg = self.tm.and(db, d1);
        let z = self.tm.int(Num::zero(), self.tm.at(x).w, self.tm.at(x).sg);
        let xneg = self.tm.cmp(T_LT, x, z);
        let xpos = self.tm.not(xneg);
        let f1 = self.tm.or(xneg, pos);
        let f2 = self.tm.or(xpos, neg);
        return self.tm.and(f1, f2);
    }

    pub(module) fn derive(self: &mut Self, pc: &mut Vector<u32>, f: u32, anchor: u32) {
        if self.late_on && self.chain_depth != 0 {
            return;
        }
        if !self.late_on {
            self.tflag_clear(f, TF_LATE);
        } else if !self.tflag(f, TF_DERIVED) {
            self.tflag_set(f, TF_LATE);
        }
        self.tflag_set(f, TF_DERIVED);
        if self.chain_depth == 0 {
            push_uniq(pc, f);
            return;
        }
        self.anchor(anchor, f);
    }

    fn derive_late(self: &mut Self, pc: &mut Vector<u32>, f: u32, anchor: u32) {
        let o = replace(&mut self.late_on, true);
        self.derive(pc, f, anchor);
        self.late_on = o;
    }

    pub(module) fn anchor(self: &mut Self, r: u32, f: u32) {
        self.pure_body = false;
        if let Some(i) = self.def_of.get(&r) {
            let j = (*i) as usize;
            let g = self.tm.and(self.defs[j], f);
            if self.tflag(self.defs[j], TF_DERIVED) && self.tflag(f, TF_DERIVED) {
                self.tflag_set(g, TF_DERIVED);
            }
            self.defs.set(j, g);
            return;
        }
        self.def_of.insert(r, self.defs.len() as u32);
        self.tflag_set(r, TF_HAS_DEF);
        self.defs.push(f);
    }

    // Discovers nonlinear/bitwise subterms (`T_CAST`, `T_DIV`, `T_REM`, `T_SHR`, `T_SHL`, `T_BAND`, `T_BOR`,
    // `T_BXOR`) reachable from `goal` (and `hyps` unless `goal_only`) and emits sound linear over-approximations
    // (`op_bounds` + monotonicity axioms) into `hyps` so LIA Simplex often discharges goals without bit-blasting.
    pub(module) fn op_facts(self: &mut Self, goal: u32, hyps: &mut Vector<u32>, goal_only: bool, deep: bool) {
        // Phase 1: collect bit/div/cast subterms reachable from `goal` (and optionally `hyps`) using `bitty` flags.
        let bp = self.tm.bitty.as_ptr();
        let mut found = self.take_u32();
        let w = self.tw1.get_mut();
        w.reset_epoch(self.tm.ts.len());
        // Safety: every term ID (`goal`, `hyps[i]`, subterms) is `< self.tm.ts.len() == self.tm.bitty.len()`.
        if (unsafe bp[goal as usize] & 4) != 0 {
            w.stack.push(goal);
        }
        if !goal_only {
            let hs = hyps.as_slice();
            for j in 0..hs.len() {
                let h = hs[j];
                if (unsafe bp[h as usize] & 4) != 0 {
                    w.stack.push(h);
                }
            }
        }
        let mut left = (LIN_MAX * 16) as usize;
        for _k in 0..LIN_MAX * 16 {
            if found.len() >= OP_TERMS {
                break;
            }
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            if (unsafe bp[t as usize] & 4) == 0 {
                continue;
            }
            let x = self.tm.ref_at(t);
            let exact_ok = x.op == T_MUL || x.op == T_DIV || x.op == T_REM || !exact_w(x.w) && x.w <= 64;
            if self.tm.is_int(t) && exact_ok && (x.op >= T_DIV && x.op <= T_SHR || x.op == T_CAST || x.op == T_MUL && self.tm.ref_at(
                x.a,
            ).op != T_INT && self.tm.ref_at(x.b).op != T_INT) {
                found.push(t);
            }
            w.push_ops(&self.tm, t);
        }
        if found.len() == 0 {
            self.put_u32(found);
            return;
        }
        self.op_cbound.clear();
        self.op_cupper_ix.clear();
        self.op_cupper_vals.clear_copy();
        self.op_ceq_ix.clear();
        self.op_ceq_vals.clear_copy();
        // Phase 2: index stated equality/order peers in `hyps` to enable pairwise monotonicity lemmas.
        let mut cstack = self.take_u32();
        for j in 0..hyps.len() {
            cstack.push(hyps[j]);
        }
        for _s in 0..LIN_MAX {
            if cstack.len() == 0 {
                break;
            }
            let h = cstack.pop().unwrap();
            let x = self.tm.ref_at(h);
            if x.op == T_AND || x.op == T_OR {
                cstack.push(x.a);
                cstack.push(x.b);
            } else if x.op == T_NOT {
                cstack.push(x.a);
            } else if (x.op == T_LE || x.op == T_LT || x.op == T_EQ) && self.tm.is_int(x.a) && self.tm.is_int(x.b) && self.tm.ref_at(
                x.a,
            ).op == T_INT != (self.tm.ref_at(x.b).op == T_INT) {
                let v = pick(self.tm.ref_at(x.a).op == T_INT, x.b, x.a);
                if x.op == T_EQ {
                    if let Some(base) = self.op_ceq_ix.get(&v) {
                        let b = (*base) as usize;
                        let n = self.op_ceq_vals[b] as usize;
                        if n < CONST_EQS {
                            let mut dup = false;
                            for ci in 0..n {
                                if self.op_ceq_vals[b + 1 + ci] == h {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                self.op_ceq_vals.set(b + 1 + n, h);
                                self.op_ceq_vals.set(b, (n + 1) as u32);
                            }
                        }
                    } else {
                        let b = self.op_ceq_vals.len();
                        self.op_ceq_vals.push(1);
                        self.op_ceq_vals.push(h);
                        for _ in 1..CONST_EQS {
                            self.op_ceq_vals.push(0);
                        }
                        self.op_ceq_ix.insert(v, b as u32);
                    }
                } else {
                    if !self.op_cbound.contains_key(&v) {
                        self.op_cbound.insert(v, h);
                    }
                    if v == x.a {
                        let one = Num::one();
                        let kt = self.tm.num_at(x.b);
                        let k = pick(x.op == T_LT, ck(kt.checked_sub(&one)), Some(kt));
                        if let Some(k) = k {
                            if let Some(ix) = self.op_cupper_ix.get(&v) {
                                let p = (*ix) as usize;
                                if k < self.op_cupper_vals[p] {
                                    self.op_cupper_vals.set(p, k);
                                }
                            } else {
                                let p = self.op_cupper_vals.len() as u32;
                                self.op_cupper_vals.push(k);
                                self.op_cupper_ix.insert(v, p);
                            }
                        }
                    }
                }
            }
        }
        self.op_peers_ix.clear();
        self.op_peers_vals.clear_copy();
        // Phase 3: emit per-op linear bounds (`op_bounds`) and monotonicity pairs (capped at `2 * OP_TERMS`).
        let mut f: usize = 0;
        while f < found.len() && f < 2 * OP_TERMS {
            let r = found[f];
            f += 1;
            self.op_bounds(r, hyps, deep);
            let t = self.tm.at(r);
            if !(t.op == T_SHR || t.op == T_SHL || t.op == T_DIV || t.op == T_MUL) {
                continue;
            }
            let key = if t.op == T_MUL {
                hmix(T_MUL, 0)
            } else {
                hmix(hmix(t.op as u64 << 32 | t.w as u64 << 1 | t.sg as u64, self.tm.k0(&t)), t.b)
            };
            let (pbase, nlist) = switch self.op_peers_ix.get(&key) {
                Some(b) => ((*b) as usize, self.op_peers_vals[(*b) as usize] as usize),
                None => (0usize, 0usize),
            };
            let lim = if t.op == T_SHL {
                let (_lo, hi) = Terms::range(t.w, t.sg);
                let mx = self.tm.int(hi, t.w, t.sg);
                let l = self.tm.arith(T_SHR, mx, t.b, t.w, t.sg);
                if !found.contains(&l) {
                    found.push(l);
                }
                l
            } else {
                NONE
            };
            let pb = self.at_least(t.b, 1);
            for j in 0..nlist {
                let q = self.op_peers_vals[pbase + 1 + j];
                for dir in 0..2u32 {
                    let (u, v) = pick(dir == 0, (r, q), (q, r));
                    let (ut, vt) = (self.tm.at(u), self.tm.at(v));
                    let mut cond = self.tm.cmp(T_LE, ut.a, vt.a);
                    if t.op == T_DIV {
                        cond = self.tm.and(cond, pb);
                    } else if t.op == T_SHL {
                        let n0 = self.at_least(ut.a, 0);
                        let fit = self.tm.cmp(T_LE, vt.a, lim);
                        let both = self.tm.and(n0, fit);
                        cond = self.tm.and(cond, both);
                    } else if t.op == T_MUL {
                        let n1 = self.at_least(ut.a, 0);
                        let n2 = self.at_least(ut.b, 0);
                        let n0 = self.tm.and(n1, n2);
                        let b1 = self.tm.cmp(T_LE, ut.b, vt.b);
                        let s1 = self.tm.and(cond, b1);
                        let c1 = self.tm.cmp(T_LE, ut.a, vt.b);
                        let c2 = self.tm.cmp(T_LE, ut.b, vt.a);
                        let s2 = self.tm.and(c1, c2);
                        let either = self.tm.or(s1, s2);
                        cond = self.tm.and(n0, either);
                    }
                    let le = self.tm.cmp(T_LE, u, v);
                    let g = self.imp(cond, le);
                    push_uniq(hyps, g);
                    if deep && t.op == T_MUL {
                        let n1 = self.at_least(ut.a, 0);
                        let n2 = self.at_least(ut.b, 0);
                        let n0 = self.tm.and(n1, n2);
                        let lt = self.tm.cmp(T_LT, ut.a, vt.a);
                        let b1 = self.tm.cmp(T_LE, ut.b, vt.b);
                        let c3 = self.tm.and(n0, self.tm.and(lt, b1));
                        let ub = self.tm.arith(T_ADD, u, ut.b, W_INT, true);
                        let f3 = self.tm.cmp(T_LE, ub, v);
                        let g3 = self.imp(c3, f3);
                        push_uniq(hyps, g3);
                    }
                }
            }
            if let Some(b) = self.op_peers_ix.get(&key) {
                let pb0 = (*b) as usize;
                let pn = self.op_peers_vals[pb0] as usize;
                if pn < PEERS_MAX {
                    self.op_peers_vals.set(pb0 + 1 + pn, r);
                    self.op_peers_vals.set(pb0, (pn + 1) as u32);
                }
            } else {
                let pb0 = self.op_peers_vals.len();
                self.op_peers_vals.push(1);
                self.op_peers_vals.push(r);
                for _ in 1..PEERS_MAX {
                    self.op_peers_vals.push(0);
                }
                self.op_peers_ix.insert(key, pb0 as u32);
            }
        }
        self.put_u32(cstack);
        self.put_u32(found);
    }

    // Emits sound linear arithmetic range/identity lemmas for one bitwise/cast/div/rem/shift term `r`
    // (wrapping cast equivalence in-range, `&`/`|`/`^` non-negativity and mask upper bounds, `a / b` and
    // `a % b` Euclidean/truncated bounds, and `deep` power-of-two shift bounds) into `hyps`.
    fn op_bounds(self: &mut Self, r: u32, hyps: &mut Vector<u32>, deep: bool) {
        // Phase 1: narrowing/widening `T_CAST`, bitwise `&`/`|`/`^`, and division `T_DIV` linear bounds.
        let t = self.tm.at(r);
        let mut fs = self.take_u32();
        if t.op == T_CAST {
            let e = t.a;
            let et = self.tm.at(e);
            if !self.tm.is_int(e) || et.op == T_INT {
                self.put_u32(fs);
                return;
            }
            let (lo, hi) = Terms::range(t.w, t.sg);
            let l = self.tm.int(lo, et.w, et.sg);
            let h = self.tm.int(hi, et.w, et.sg);
            let c1 = self.tm.cmp(T_LE, l, e);
            let c2 = self.tm.cmp(T_LE, e, h);
            let inr = self.tm.and(c1, c2);
            let eq = self.tm.cmp(T_EQ, r, e);
            fs.push(self.imp(inr, eq));
        } else if t.op == T_MUL {
            let (a, b) = (t.a, t.b);
            let na = self.at_least(a, 0);
            let nb = self.at_least(b, 0);
            let both = self.tm.and(na, nb);
            let z = self.tm.int(Num::zero(), t.w, t.sg);
            let p0 = self.tm.cmp(T_LE, z, r);
            fs.push(self.imp(both, p0));
            for side in 0..2u32 {
                let (u, v) = pick(side == 0, (a, b), (b, a));
                let za = self.tm.int(Num::zero(), self.tm.at(u).w, self.tm.at(u).sg);
                let up = self.tm.cmp(T_LE, u, za);
                let nv = self.at_least(v, 0);
                let c = self.tm.and(up, nv);
                let le0 = self.tm.cmp(T_LE, r, z);
                fs.push(self.imp(c, le0));
            }
            for side in 0..2u32 {
                let (u, v) = pick(side == 0, (a, b), (b, a));
                let u1 = self.at_least(u, 1);
                let nv = self.at_least(v, 0);
                let c = self.tm.and(u1, nv);
                let ge = self.tm.cmp(T_LE, v, r);
                fs.push(self.imp(c, ge));
                if let Some(hp) = self.op_cbound.get(&u) {
                    let h = *hp;
                    let hx = self.tm.at(h);
                    let upper = self.tm.at(hx.b).op == T_INT;
                    let kt = self.tm.at(pick(upper, hx.b, hx.a));
                    let one = Num::one();
                    let k = if hx.op != T_LT {
                        Some(self.tm.num(&kt))
                    } else if upper {
                        ck(self.tm.num(&kt).checked_sub(&one))
                    } else {
                        ck(self.tm.num(&kt).checked_add(&one))
                    }.unwrap_or(wide(-1));
                    if !k.is_negative() {
                        let kv = self.tm.int(k, t.w, t.sg);
                        let kp = self.tm.arith(T_MUL, kv, v, t.w, t.sg);
                        let ord = pick(upper, self.tm.cmp(T_LE, r, kp), self.tm.cmp(T_LE, kp, r));
                        let cond = self.tm.and(both, h);
                        fs.push(self.imp(cond, ord));
                    }
                }
            }
        } else if t.op == T_SHL {
            let at = self.tm.at(t.a);
            if let Some(ix) = self.op_cupper_ix.get(&t.b) {
                let k = self.op_cupper_vals[(*ix) as usize];
                let (_lo, hi) = Terms::range(t.w, t.sg);
                if at.op == T_INT && !self.tm.num(&at).is_negative() && !k.is_negative() && k < wide(t.w) && self.tm.num(
                    &at,
                ) <= hi.shr(k.limb(0) as usize) {
                    let kv = self.tm.int(k, self.tm.at(t.b).w, self.tm.at(t.b).sg);
                    let within = self.tm.cmp(T_LE, t.b, kv);
                    let bge0 = self.at_least(t.b, 0);
                    let lim = self.tm.int(self.tm.num(&at).shl(k.limb(0) as usize), t.w, t.sg);
                    let le = self.tm.cmp(T_LE, r, lim);
                    let ge = self.tm.cmp(T_LE, t.a, r);
                    let cond = self.tm.and(bge0, within);
                    fs.push(self.imp(cond, le));
                    fs.push(self.imp(cond, ge));
                }
            }
        } else {
            let (a, b) = (t.a, t.b);
            let na = self.at_least(a, 0);
            let nb = self.at_least(b, 0);
            let pb = self.at_least(b, 1);
            let le_a = self.tm.cmp(T_LE, r, a);
            if t.op == T_BAND {
                fs.push(self.imp(na, le_a));
                let le_b = self.tm.cmp(T_LE, r, b);
                fs.push(self.imp(nb, le_b));
                for side in 0..2u32 {
                    let (m, v) = pick(side == 0, (b, a), (a, b));
                    let mt = self.tm.at(m);
                    if mt.op == T_INT && !self.tm.num(&mt).is_negative() && low_mask(self.tm.num(&mt)) {
                        let nv = self.at_least(v, 0);
                        let within = self.tm.cmp(T_LE, v, m);
                        let cond = self.tm.and(nv, within);
                        let eq = self.tm.cmp(T_EQ, r, v);
                        fs.push(self.imp(cond, eq));
                    }
                }
            } else if t.op == T_BOR || t.op == T_BXOR {
                let both = self.tm.and(na, nb);
                let sum = self.tm.arith(T_ADD, a, b, W_INT, true);
                let mut f = self.tm.cmp(T_LE, r, sum);
                if t.op == T_BOR {
                    let ga = self.tm.cmp(T_LE, a, r);
                    let gb = self.tm.cmp(T_LE, b, r);
                    let g2 = self.tm.and(ga, gb);
                    f = self.tm.and(f, g2);
                } else {
                    let z = self.tm.int(Num::zero(), t.w, t.sg);
                    let g0 = self.tm.cmp(T_LE, z, r);
                    f = self.tm.and(f, g0);
                }
                fs.push(self.imp(both, f));
            } else {
                let cond = if t.op == T_SHR {
                    na
                } else {
                    self.tm.and(na, pb)
                };
                fs.push(self.imp(cond, le_a));
                if t.op != T_SHR {
                    let z = self.tm.int(Num::zero(), t.w, t.sg);
                    let ge0 = self.tm.cmp(T_LE, z, r);
                    fs.push(self.imp(cond, ge0));
                }
                if t.op == T_SHR {
                    let a1 = self.at_least(a, 1);
                    let lt = self.tm.cmp(T_LT, r, a);
                    let c = self.tm.and(a1, pb);
                    fs.push(self.imp(c, lt));
                }
            }
        }
        // Phase 2: remainder (`T_REM`) sign/magnitude bounds and `deep` symbolic shift (`<<`/`>>`) power-of-two bounds.
        if t.op == T_REM && self.tm.at(t.b).op != T_INT && self.tm.is_int(t.b) {
            let (a, b) = (t.a, t.b);
            let z = self.tm.int(Num::zero(), t.w, t.sg);
            let zi = self.tm.int(Num::zero(), W_INT, true);
            let nbx = self.tm.arith(T_SUB, zi, b, W_INT, true);
            let bpos = self.tm.cmp(T_LT, z, b);
            let below = self.tm.cmp(T_LT, r, b);
            let above = self.tm.cmp(T_LT, nbx, r);
            let within = self.tm.and(above, below);
            fs.push(self.imp(bpos, within));
            let ab = self.tm.cmp(T_LT, a, b);
            let lo_a = if t.sg {
                self.tm.cmp(T_LT, nbx, a)
            } else {
                self.tm.boolean(true)
            };
            let small = self.tm.and(bpos, self.tm.and(lo_a, ab));
            let same = self.tm.cmp(T_EQ, r, a);
            fs.push(self.imp(small, same));
            let amb = self.tm.arith(T_SUB, a, b, W_INT, true);
            let ge_b = self.tm.cmp(T_LE, b, a);
            let lt2 = self.tm.cmp(T_LT, amb, b);
            let once = self.tm.and(bpos, self.tm.and(ge_b, lt2));
            let less = self.tm.cmp(T_EQ, r, amb);
            fs.push(self.imp(once, less));
            if t.sg {
                let na = self.at_least(a, 0);
                let ge0 = self.tm.cmp(T_LE, z, r);
                fs.push(self.imp(na, ge0));
                let np = self.tm.cmp(T_LE, a, z);
                let le0 = self.tm.cmp(T_LE, r, z);
                fs.push(self.imp(np, le0));
                let bneg = self.tm.cmp(T_LT, b, z);
                let over = self.tm.cmp(T_LT, b, r);
                let under = self.tm.cmp(T_LT, r, nbx);
                let within2 = self.tm.and(over, under);
                fs.push(self.imp(bneg, within2));
            }
        }
        if deep && (t.op == T_SHR || t.op == T_SHL) && !t.sg && self.tm.at(t.b).op != T_INT && self.tm.is_int(t.b) {
            let one = self.tm.int(Num::one(), t.w, false);
            let p = self.tm.arith(T_SHL, one, t.b, t.w, false);
            let p1 = self.tm.cmp(T_LE, one, p);
            fs.push(p1);
            if t.op == T_SHR {
                let tp = self.tm.arith(T_MUL, r, p, W_INT, true);
                let lo = self.tm.cmp(T_LE, tp, t.a);
                let top = self.tm.arith(T_ADD, tp, p, W_INT, true);
                let hi = self.tm.cmp(T_LT, t.a, top);
                fs.push(self.tm.and(lo, hi));
            } else {
                let (_l, h) = Terms::range(t.w, false);
                let mx = self.tm.int(h, t.w, false);
                let lim = self.tm.arith(T_SHR, mx, t.b, t.w, false);
                let fit = self.tm.cmp(T_LE, t.a, lim);
                let ap = self.tm.arith(T_MUL, t.a, p, W_INT, true);
                let eq = self.tm.cmp(T_EQ, r, ap);
                fs.push(self.imp(fit, eq));
            }
        }
        if deep {
            self.const_facts(r, &mut fs);
        }
        for j in 0..fs.len() {
            if !self.tm.is_true(fs[j]) && !hyps.contains(&fs[j]) {
                hyps.push(fs[j]);
            }
        }
        self.put_u32(fs);
    }

    fn const_facts(self: &mut Self, r: u32, fs: &mut Vector<u32>) {
        let t = self.tm.at(r);
        if !(t.op == T_BAND || t.op == T_DIV || t.op == T_REM || t.op == T_SHR || t.op == T_SHL) || self.op_ceq_ix.len() == 0 {
            return;
        }
        let mut cases = self.take_const();
        for side in 0..pick(t.op == T_BAND, 2u32, 1u32) {
            let (y, x) = pick(side == 0, (t.b, t.a), (t.a, t.b));
            if self.tm.at(y).op == T_INT {
                continue;
            }
            cases.clear_copy();
            self.const_of(y, 3, &mut cases);
            for ci in 0..cases.len() {
                let (c, cond0) = cases[ci];
                self.const_fact(r, t, x, y, c, cond0, fs);
            }
        }
        self.put_const(cases);
    }

    fn const_fact(self: &mut Self, r: u32, t: Term, x: u32, y: u32, c: Num, cond0: u32, fs: &mut Vector<u32>) {
        let nx = self.at_least(x, 0);
        let cond = self.tm.and(cond0, nx);
        if t.op == T_BAND {
            if c.is_negative() || !low_mask(c) {
                return;
            }
            let within = self.tm.cmp(T_LE, x, y);
            let g = self.tm.and(cond, within);
            let eq = self.tm.cmp(T_EQ, r, x);
            fs.push(self.imp(g, eq));
            return;
        }
        let w = t.w;
        let shift = t.op == T_SHR || t.op == T_SHL;
        if shift && (exact_w(w) || c.is_negative() || !(c < wide(w))) || !shift && !(Num::zero() < c) {
            return;
        }
        let d = pick(shift, Num::one().shl(c.to_i64() as usize), c);
        let dv = self.tm.int(d, W_INT, true);
        if t.op == T_SHL {
            if t.sg {
                return;
            }
            let lim = self.tm.int(Num::one().shl(w as usize - c.to_i64() as usize), self.tm.at(x).w, self.tm.at(x).sg);
            let fit = self.tm.cmp(T_LT, x, lim);
            let g = self.tm.and(cond0, fit);
            let m = self.tm.arith(T_MUL, x, dv, W_INT, true);
            let eq = self.tm.cmp(T_EQ, r, m);
            fs.push(self.imp(g, eq));
            return;
        }
        let q = if t.op == T_REM {
            self.tm.arith(T_DIV, t.a, t.b, w, t.sg)
        } else {
            r
        };
        let dq = self.tm.arith(T_MUL, dv, q, W_INT, true);
        let rest = self.tm.arith(T_SUB, x, dq, W_INT, true);
        let zero = self.tm.int(Num::zero(), W_INT, true);
        let top = self.tm.int(d - Num::one(), W_INT, true);
        let lo = self.tm.cmp(T_LE, zero, rest);
        let hi = self.tm.cmp(T_LE, rest, top);
        let mut f = self.tm.and(lo, hi);
        if t.op == T_REM {
            let eq = self.tm.cmp(T_EQ, r, rest);
            f = self.tm.and(f, eq);
        }
        fs.push(self.imp(pick(t.op == T_SHR, cond0, cond), f));
    }

    fn const_of(self: &mut Self, t: u32, depth: u32, out: &mut Vector<(Num, u32)>) {
        let x = self.tm.at(t);
        if x.op == T_INT {
            out.push((self.tm.num(&x), self.tm.boolean(true)));
            return;
        }
        if let Some(base) = self.op_ceq_ix.get(&t) {
            let b = (*base) as usize;
            let n = self.op_ceq_vals[b] as usize;
            for j in 0..n {
                let h = self.op_ceq_vals[b + 1 + j];
                let hx = self.tm.at(h);
                let k = pick(self.tm.at(hx.a).op == T_INT, self.tm.num_at(hx.a), self.tm.num_at(hx.b));
                out.push((k, h));
            }
            return;
        }
        if depth == 0 || x.op != T_ADD && x.op != T_SUB {
            return;
        }
        let mut av = self.take_const();
        self.const_of(x.a, depth - 1, &mut av);
        if av.len() == 0 {
            self.put_const(av);
            return;
        }
        let mut bv = self.take_const();
        self.const_of(x.b, depth - 1, &mut bv);
        for i in 0..av.len() {
            for j in 0..bv.len() {
                if out.len() < CONST_EQS {
                    let v = if x.op == T_ADD {
                        ck(av[i].0.checked_add(&bv[j].0))
                    } else {
                        ck(av[i].0.checked_sub(&bv[j].0))
                    };
                    if let Some(v) = v {
                        out.push((v, self.tm.and(av[i].1, bv[j].1)));
                    }
                }
            }
        }
        self.put_const(bv);
        self.put_const(av);
    }

    pub(module) fn imp(self: &mut Self, c: u32, f: u32) u32 {
        if self.tm.is_true(c) {
            return f;
        }
        let nc = self.tm.not(c);
        return self.tm.or(nc, f);
    }

    fn at_least(self: &mut Self, x: u32, k: i64) u32 {
        let xt = self.tm.at(x);
        if k == 0 && (xt.w == W_NAT && (xt.op == T_VAR || xt.op == T_LOAD || xt.op == T_SEL || xt.op == T_CALL) || !xt.sg && bounded_atom(
            &xt,
        )) || xt.op == T_INT && !(self.tm.num(&xt) < wide(k)) {
            return self.tm.boolean(true);
        }
        let c = self.tm.int(wide(k), xt.w, xt.sg);
        return self.tm.cmp(T_LE, c, x);
    }

    pub(module) fn shifted(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let t = self.tm.at(r);
        self.shift_chain(pc, r);
        self.spread_facts(pc, r);
        let ct = self.tm.at(t.b);
        if ct.op != T_INT || self.tm.num(&ct).is_negative() || !(self.tm.num(&ct) < wide(t.w)) || !self.tm.is_int(t.a) {
            return;
        }
        let c = self.tm.num(&ct).to_i64() as usize;
        let p = Num::one().shl(c);
        if t.op == T_SHR {
            self.quotient(pc, t.a, r, p, t.w, t.sg, true);
            return;
        }
        if t.op != T_SHL || self.tm.at(t.a).sg {
            return;
        }
        let lim = self.tm.int(Num::one().shl(t.w as usize - c), t.w, false);
        let big = self.tm.cmp(T_LE, lim, t.a);
        let pv = self.tm.int(p, t.w, false);
        let m = self.tm.arith(T_MUL, t.a, pv, t.w, false);
        let eq = self.tm.cmp(T_EQ, r, m);
        let f = self.tm.or(big, eq);
        self.derive(pc, f, r);
        if c != 0 && !exact_w(t.w) && self.tm.at(t.a).op != T_INT {
            let lo = self.split_of(pc, t.a, t.w as usize - c, t.w);
            if lo != NONE {
                let pi = self.tm.int(p, W_INT, true);
                let lp = self.tm.arith(T_MUL, lo, pi, W_INT, true);
                let e = self.tm.cmp(T_EQ, r, lp);
                self.derive_late(pc, e, r);
            }
        }
    }

    fn spread_facts(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let t = self.tm.at(r);
        if t.op != T_SHL && t.op != T_SHR || t.w <= 64 || exact_w(t.w) || self.tm.at(t.b).op == T_INT {
            return;
        }
        let x = self.tm.at(t.a);
        if x.op != T_BAND && x.op != T_BOR && x.op != T_BXOR || x.w != t.w || x.sg != t.sg {
            return;
        }
        let l = self.tm.make_kix(t.op, x.a, t.b, t.w, t.sg, t.k_ix);
        self.shifted(pc, l);
        let h = self.tm.make_kix(t.op, x.b, t.b, t.w, t.sg, t.k_ix);
        self.shifted(pc, h);
        let s = self.tm.arith(x.op, l, h, t.w, t.sg);
        let e = self.tm.cmp(T_EQ, r, s);
        self.derive(pc, e, r);
    }

    fn shift_chain(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let t = self.tm.at(r);
        if t.op != T_SHL && t.op != T_SHR || exact_w(t.w) || t.w <= W_BOOL {
            return;
        }
        let i = self.tm.at(t.a);
        if i.op != t.op || self.tm.num(&i) != self.tm.num(&t) || i.w != t.w || i.sg != t.sg || !self.tm.is_int(i.b) || !self.tm.is_int(
            t.b,
        ) {
            return;
        }
        let ct = self.tm.at(t.b);
        let fits = !exact_w(ct.w) && (ct.w >= 32 || ct.w >= 8 && 1u64 << (ct.w - ct.sg as u16) as u64 > 2 * t.w as u64);
        let (cw, csg) = pick(ct.op == T_INT || !fits, (64u16, false), (ct.w, ct.sg));
        let sum = self.tm.arith(T_ADD, i.b, t.b, cw, csg);
        let wv = self.tm.int(wide(t.w), cw, csg);
        let mut lt = self.tm.cmp(T_LT, sum, wv);
        if t.k_ix != 0 {
            let wa = self.tm.int(wide(t.w), self.tm.at(i.b).w, self.tm.at(i.b).sg);
            let wb = self.tm.int(wide(t.w), ct.w, ct.sg);
            let la = self.tm.cmp(T_LT, i.b, wa);
            let lb = self.tm.cmp(T_LT, t.b, wb);
            let both = self.tm.and(la, lb);
            lt = self.tm.and(both, lt);
        }
        let one = self.tm.make_kix(t.op, i.a, sum, t.w, t.sg, t.k_ix);
        let e1 = self.tm.cmp(T_EQ, r, one);
        let nlt = self.tm.not(lt);
        let f1 = self.tm.or(nlt, e1);
        self.derive(pc, f1, r);
        let past = if t.op == T_SHR && t.sg {
            let top = self.tm.int(wide(t.w as i64 - 1), 64, false);
            self.tm.arith(T_SHR, i.a, top, t.w, t.sg)
        } else {
            self.tm.int(Num::zero(), t.w, t.sg)
        };
        let e2 = self.tm.cmp(T_EQ, r, past);
        let f2 = self.tm.or(lt, e2);
        self.derive(pc, f2, r);
    }

    fn split_of(self: &mut Self, pc: &mut Vector<u32>, x: u32, c: usize, w: u16) u32 {
        let xt = self.tm.at(x);
        if c == 0 || c >= w as usize || c >= xt.w as usize || xt.sg || exact_w(xt.w) || xt.op == T_INT || !self.tm.is_int(
            x,
        ) {
            return NONE;
        }
        let p = Num::one().shl(c);
        let cv = self.tm.int(wide(c as i64), 64, false);
        let hi = self.tm.arith(T_SHR, x, cv, xt.w, false);
        let mv = self.tm.int(p - Num::one(), xt.w, false);
        let lo = self.tm.arith(T_BAND, x, mv, xt.w, false);
        let o = replace(&mut self.late_on, true);
        self.shifted(pc, hi);
        self.late_on = o;
        let pi = self.tm.int(p, W_INT, true);
        let hp = self.tm.arith(T_MUL, hi, pi, W_INT, true);
        let sum = self.tm.arith(T_ADD, hp, lo, W_INT, true);
        let e = self.tm.cmp(T_EQ, x, sum);
        self.derive_late(pc, e, lo);
        if !self.splits.contains_key(&x) {
            self.splits.insert(x, self.split_parts.len() as u32);
            self.split_parts.push(c as u32);
            self.split_parts.push(hi);
            self.split_parts.push(lo);
        }
        return lo;
    }

    pub(module) fn bit_facts(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let t = self.tm.at(r);
        if t.sg || exact_w(t.w) || !self.tm.is_int(r) {
            return;
        }
        if t.op == T_BAND {
            for side in 0..2u32 {
                let (m, x) = pick(side == 0, (t.b, t.a), (t.a, t.b));
                let mt = self.tm.at(m);
                if mt.op == T_INT && self.tm.at(x).op != T_INT {
                    let c = mask_bits(self.tm.num(&mt));
                    if c > 0 && c < t.w as i64 {
                        let _ = self.split_of(pc, x, c as usize, t.w);
                    }
                    return;
                }
            }
            return;
        }
        if t.op != T_BOR && t.op != T_BXOR {
            return;
        }
        for side in 0..2u32 {
            let (q, x) = pick(side == 0, (t.b, t.a), (t.a, t.b));
            let qt = self.tm.at(q);
            if qt.op != T_SHL || self.tm.at(qt.b).op != T_INT {
                continue;
            }
            let d = self.tm.num_at(qt.b);
            if d.is_negative() || !(d < wide(t.w)) {
                continue;
            }
            if let Some(u) = self.sup(x, 0) {
                if u < Num::one().shl(d.to_i64() as usize) {
                    let sum = self.tm.arith(T_ADD, x, q, W_INT, true);
                    let e = self.tm.cmp(T_EQ, r, sum);
                    self.derive_late(pc, e, r);
                    return;
                }
            }
        }
    }

    pub(module) fn sup(self: &Self, t: u32, depth: u32) Option<Num> {
        let x = self.tm.at(t);
        if x.op == T_INT {
            return pick(self.tm.num(&x).is_negative(), Option::<Num>::None, Some(self.tm.num(&x)));
        }
        if !self.tm.is_int(t) || x.sg && x.op != T_CAST || depth > 6 {
            return None;
        }
        let ty = if exact_w(x.w) || x.sg {
            Option::<Num>::None
        } else {
            Some(Terms::range(x.w, false).1)
        };
        let own = if x.op == T_BAND {
            let a = self.sup(x.a, depth + 1);
            let b = self.sup(x.b, depth + 1);
            switch (a, b) {
                (Some(u), Some(v)) => Some(pick(u < v, u, v)),
                (Some(u), None) => Some(u),
                (None, Some(v)) => Some(v),
                _ => Option::<Num>::None,
            }
        } else if x.op == T_SHR && self.tm.at(x.b).op == T_INT && !self.tm.num_at(x.b).is_negative() && !x.sg {
            switch self.sup(x.a, depth + 1) {
                Some(u) => Some(u.shr(self.tm.num_at(x.b).to_i64() as usize)),
                None => Option::<Num>::None,
            }
        } else if x.op == T_ADD || x.op == T_MUL {
            switch (self.sup(x.a, depth + 1), self.sup(x.b, depth + 1)) {
                (Some(u), Some(v)) => ck(pick(x.op == T_ADD, u.checked_add(&v), u.checked_mul(&v))),
                _ => Option::<Num>::None,
            }
        } else if x.op == T_CAST && !self.tm.at(x.a).sg {
            self.sup(x.a, depth + 1)
        } else {
            Option::<Num>::None
        };
        return switch (own, ty) {
            (Some(u), Some(v)) => Some(pick(u < v, u, v)),
            (Some(u), None) => Some(u),
            (None, Some(v)) => Some(v),
            _ => None,
        };
    }

    pub(module) fn product_facts(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let t = self.tm.at(r);
        if t.op != T_MUL || self.tm.at(t.a).op == T_INT || self.tm.at(t.b).op == T_INT {
            return;
        }
        let na = self.at_least(t.a, 0);
        let nb = self.at_least(t.b, 0);
        if self.tm.is_true(na) && self.tm.is_true(nb) {
            if let (Some(ua), Some(ub)) = (self.sup(t.a, 0), self.sup(t.b, 0)) {
                if let Some(p) = ck(ua.checked_mul(&ub)) {
                    let k = self.tm.int(p, W_INT, true);
                    let le = self.tm.cmp(T_LE, r, k);
                    self.derive_late(pc, le, r);
                }
            }
        }
        let key = t.a as u64 << 32 | t.b as u64;
        let mut list = switch self.prods.get(&key) {
            Some(v) => v.clone(),
            None => Vector::<u32>::new(),
        };
        for j in 0..list.len() {
            if list[j] != r {
                let e = self.tm.cmp(T_EQ, r, list[j]);
                self.derive_late(pc, e, r);
            }
        }
        if !list.contains(&r) {
            list.push(r);
            self.prods.insert(key, list);
        }
        let xa = self.split_view(pc, t.a);
        let xb = self.split_view(pc, t.b);
        if xa == t.a && xb == t.b {
            return;
        }
        let e = self.tm.arith(T_MUL, xa, xb, W_INT, true);
        let eq = self.tm.cmp(T_EQ, r, e);
        self.derive_late(pc, eq, r);
        let lin = unsafe &mut *self.s_lin.get();
        let st = unsafe &mut *self.s_lin_st.get();
        lin.clear_copy();
        let mut k0 = Num::zero();
        if !lin_form(&self.tm, e, Num::one(), &mut k0, lin, st) {
            return;
        }
        let mut ms = self.take_u32();
        for j in 0..lin.len() {
            let m = lin[j].atom;
            let mt = self.tm.at(m);
            if mt.op == T_MUL && self.tm.at(mt.a).op != T_INT && self.tm.at(mt.b).op != T_INT {
                ms.push(m);
            }
        }
        for j in 0..ms.len() {
            self.product_facts(pc, ms[j]);
        }
        self.put_u32(ms);
    }

    pub(module) fn wide_cast(self: &mut Self, pc: &mut Vector<u32>, x: u32, w: u16, sg: bool) u32 {
        let v = self.widened(x, w, sg);
        if v != NONE {
            return v;
        }
        let r = self.tm.unary(T_CAST, x, w, sg);
        let _ = self.wrap_facts(pc, r);
        return r;
    }

    pub(module) fn wrap_facts(self: &mut Self, pc: &mut Vector<u32>, r: u32) u32 {
        let t = self.tm.at(r);
        if t.op != T_CAST || !self.tm.is_int(t.a) || exact_w(t.w) || t.w as usize * 2 > NUM_BITS || t.w <= W_BOOL {
            return NONE;
        }
        let e = t.a;
        if self.tm.at(e).op == T_INT {
            return NONE;
        }
        let p = Num::one().shl(t.w as usize);
        let h = pick(t.sg, Num::one().shl(t.w as usize - 1), Num::zero());
        let (elo, ehi) = switch self.lin_bounds(e) {
            Some(b) => b,
            None => {
                return NONE;
            },
        };
        let (lo, hi) = switch (ck(elo.checked_add(&h)), ck(ehi.checked_add(&h))) {
            (Some(x), Some(y)) => (x, y),
            _ => {
                return NONE;
            },
        };
        let k = pick(lo.is_negative(), (Num::zero() - lo + p - Num::one()).div_euclid(&p), Num::zero());
        let base = switch ck(k.checked_mul(&p)) {
            Some(x) => x,
            None => {
                return NONE;
            },
        };
        let top = switch ck(hi.checked_add(&base)) {
            Some(x) => x,
            None => {
                return NONE;
            },
        };
        let o = self.late_on;
        self.late_on = true;
        let off = self.tm.int(h + base, W_INT, true);
        let num = self.tm.arith(T_ADD, e, off, W_INT, true);
        let pv = self.tm.int(p, W_INT, true);
        let q0 = self.tm.arith(T_DIV, num, pv, W_INT, true);
        self.quotient(pc, num, q0, p, W_INT, true, true);
        let ql = self.tm.int((lo + base).div_euclid(&p), W_INT, true);
        let qh = self.tm.int(top.div_euclid(&p), W_INT, true);
        let fl = self.tm.cmp(T_LE, ql, q0);
        let fh = self.tm.cmp(T_LE, q0, qh);
        let fb = self.tm.and(fl, fh);
        self.derive(pc, fb, q0);
        let kv = self.tm.int(k, W_INT, true);
        let q = self.tm.arith(T_SUB, q0, kv, W_INT, true);
        let qp = self.tm.arith(T_MUL, q, pv, W_INT, true);
        let d = self.tm.arith(T_SUB, e, qp, W_INT, true);
        let eq = self.tm.cmp(T_EQ, r, d);
        self.derive(pc, eq, r);
        self.late_on = o;
        return q;
    }

    fn atom_bounds(self: &Self, t: u32, depth: u32) Option<(Num, Num)> {
        if depth > 6 {
            return None;
        }
        if let Some(cb) = self.call_bounds.get(&t) {
            return Some(*cb);
        }
        let x = self.tm.at(t);
        if x.w <= W_BOOL {
            return None;
        }
        if x.op == T_INT {
            return Some((self.tm.num(&x), self.tm.num(&x)));
        }
        if x.op == T_ADD || x.op == T_SUB {
            if let (Some((al, ah)), Some((bl, bh))) = (
                self.atom_bounds(x.a, depth + 1),
                self.atom_bounds(x.b, depth + 1)
            ) {
                let (lo, hi) = if x.op == T_ADD {
                    (ck(al.checked_add(&bl)), ck(ah.checked_add(&bh)))
                } else {
                    (ck(al.checked_sub(&bh)), ck(ah.checked_sub(&bl)))
                };
                if let (Some(l), Some(h)) = (lo, hi) {
                    return Some((l, h));
                }
            }
            return None;
        }
        if x.op == T_NEG {
            if let Some((al, ah)) = self.atom_bounds(x.a, depth + 1) {
                if let (Some(l), Some(h)) = (ck(Num::zero().checked_sub(&ah)), ck(Num::zero().checked_sub(&al))) {
                    return Some((l, h));
                }
            }
            return None;
        }
        if x.op == T_MUL {
            if let (Some((al, ah)), Some((bl, bh))) = (
                self.atom_bounds(x.a, depth + 1),
                self.atom_bounds(x.b, depth + 1)
            ) {
                if !al.is_negative() && !bl.is_negative() {
                    if let (Some(l), Some(h)) = (ck(al.checked_mul(&bl)), ck(ah.checked_mul(&bh))) {
                        return Some((l, h));
                    }
                } else if let (Some(p0), Some(p1), Some(p2), Some(p3)) = (
                    ck(al.checked_mul(&bl)),
                    ck(al.checked_mul(&bh)),
                    ck(ah.checked_mul(&bl)),
                    ck(ah.checked_mul(&bh))
                ) {
                    let lo0 = pick(p0 < p1, p0, p1);
                    let lo1 = pick(p2 < p3, p2, p3);
                    let hi0 = pick(p0 < p1, p1, p0);
                    let hi1 = pick(p2 < p3, p3, p2);
                    return Some((pick(lo0 < lo1, lo0, lo1), pick(hi0 < hi1, hi1, hi0)));
                }
            }
            return self.tm.bounds(t);
        }
        if x.op == T_BAND && !x.sg && !exact_w(x.w) {
            let p = self.tm.at(x.a);
            let q = self.tm.at(x.b);
            let mut hi = Num::zero();
            let mut has = false;
            if p.op == T_INT && !self.tm.num(&p).is_negative() {
                hi = self.tm.num(&p);
                has = true;
            }
            if q.op == T_INT && !self.tm.num(&q).is_negative() && (!has || self.tm.num(&q) < hi) {
                hi = self.tm.num(&q);
                has = true;
            }
            if has {
                return Some((Num::zero(), hi));
            }
        }
        if x.op == T_CAST && !exact_w(x.w) {
            let p = self.tm.at(x.a);
            if p.w > W_BOOL && !exact_w(p.w) {
                if let Some((lo, hi)) = self.atom_bounds(x.a, depth + 1) {
                    let (rlo, rhi) = Terms::range(x.w, x.sg);
                    if rlo <= lo && hi <= rhi {
                        return Some((lo, hi));
                    }
                }
            }
            return Some(Terms::range(x.w, x.sg));
        }
        if x.op == T_SHR && !x.sg && !exact_w(x.w) {
            let q = self.tm.at(x.b);
            if q.op == T_INT && !self.tm.num(&q).is_negative() {
                if let Some((lo, hi)) = self.atom_bounds(x.a, depth + 1) {
                    if !lo.is_negative() {
                        let sh = self.tm.num(&q).to_i64();
                        if sh >= x.w as i64 {
                            return Some((Num::zero(), Num::zero()));
                        }
                        return Some((lo.shr(sh as usize), hi.shr(sh as usize)));
                    }
                }
            }
        }
        if x.op == T_CLZ {
            let aw = self.tm.at(x.a).w;
            if aw > W_BOOL && !exact_w(aw) {
                let mut hi = aw as i64;
                if self.tm.num(&x) == Num::one() {
                    if let Some((lo, ah)) = self.atom_bounds(x.a, depth + 1) {
                        if !lo.is_negative() {
                            let mut top: i64 = 0;
                            for i in 0..aw as usize {
                                if ah.bit(i) {
                                    top = i as i64 + 1;
                                }
                            }
                            if top < hi {
                                hi = top;
                            }
                        }
                    }
                }
                return Some((Num::zero(), wide(hi)));
            }
            return None;
        }
        return self.tm.bounds(t);
    }

    pub(module) fn lin_bounds(self: &Self, t: u32) Option<(Num, Num)> {
        let lin = unsafe &mut *self.s_lin.get();
        let stack = unsafe &mut *self.s_lin_st.get();
        lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(&self.tm, t, Num::one(), &mut k, lin, stack) {
            return None;
        }
        let (mut lo, mut hi) = (k, k);
        for j in 0..lin.len() {
            let (l, h) = switch self.atom_bounds(lin[j].atom, 0) {
                Some(b) => b,
                None => {
                    return None;
                },
            };
            let c = lin[j].c;
            let (cl, ch) = switch (ck(c.checked_mul(&l)), ck(c.checked_mul(&h))) {
                (Some(x), Some(y)) => pick(c.is_negative(), (y, x), (x, y)),
                _ => {
                    return None;
                },
            };
            switch (ck(lo.checked_add(&cl)), ck(hi.checked_add(&ch))) {
                (Some(x), Some(y)) => {
                    lo = x;
                    hi = y;
                },
                _ => {
                    return None;
                },
            }
        }
        return Some((lo, hi));
    }

    pub(module) fn multiple_facts(self: &mut Self, pc: &mut Vector<u32>, r: u32) {
        let t = self.tm.at(r);
        let ct = self.tm.at(t.b);
        if t.op != T_REM || ct.op != T_INT || !(Num::zero() < self.tm.num(&ct)) || !self.tm.is_int(t.a) {
            return;
        }
        let c = self.tm.num(&ct);
        let mut e = t.a;
        let mut lin = replace(self.s_lin.get_mut(), Vector::<LinTerm>::new());
        let mut st = replace(self.s_lin_st.get_mut(), Vector::<LinTerm>::new());
        for _round in 0..MULTIPLE_ROUNDS {
            lin.clear_copy();
            let mut k = Num::zero();
            if !lin_form(&self.tm, e, Num::one(), &mut k, &mut lin, &mut st) {
                break;
            }
            let n = switch merge_terms(&mut lin, 0, lin.len()) {
                Some(v) => v,
                None => {
                    break;
                },
            };
            lin.truncate_copy(n);
            let mut all = !(k.rem_euclid(&c) != Num::zero());
            let mut changed = false;
            let mut next = self.tm.int(k, W_INT, true);
            for j in 0..lin.len() {
                let a = lin[j].atom;
                let at = self.tm.at(a);
                let v = if at.op == T_MUL && self.tm.at(at.a).op != T_INT && self.tm.at(at.b).op != T_INT {
                    let va = self.split_view(pc, at.a);
                    let vb = self.split_view(pc, at.b);
                    pick(va == at.a && vb == at.b, a, self.tm.arith(T_MUL, va, vb, W_INT, true))
                } else {
                    self.split_view(pc, a)
                };
                changed = changed || v != a;
                all = all && lin[j].c.rem_euclid(&c) == Num::zero();
                let cv = self.tm.int(lin[j].c, W_INT, true);
                let term = self.tm.arith(T_MUL, cv, v, W_INT, true);
                next = self.tm.arith(T_ADD, next, term, W_INT, true);
            }
            if all {
                let z = self.tm.int(Num::zero(), t.w, t.sg);
                let f = self.tm.cmp(T_EQ, r, z);
                self.derive_late(pc, f, r);
                break;
            }
            if !changed {
                break;
            }
            e = next;
        }
        *self.s_lin.get_mut() = lin;
        *self.s_lin_st.get_mut() = st;
    }

    fn split_view(self: &mut Self, pc: &mut Vector<u32>, x0: u32) u32 {
        let mut x = x0;
        for _k in 0..4 {
            let t = self.tm.at(x);
            if t.op != T_CAST || self.tm.at(t.a).sg || !self.tm.is_int(t.a) || !(exact_w(t.w) || t.w > self.tm.at(t.a).w) {
                break;
            }
            x = t.a;
        }
        let xt = self.tm.at(x);
        if xt.op == T_CAST && self.tm.is_int(xt.a) && !exact_w(xt.w) && xt.w <= 64 && self.tm.at(xt.a).op != T_INT {
            let q = self.wrap_facts(pc, x);
            if q != NONE {
                let pv = self.tm.int(Num::one().shl(xt.w as usize), W_INT, true);
                let qp = self.tm.arith(T_MUL, q, pv, W_INT, true);
                return self.tm.arith(T_SUB, xt.a, qp, W_INT, true);
            }
        }
        let i = switch self.splits.get(&x) {
            Some(v) => (*v) as usize,
            None => {
                return x0;
            },
        };
        let c = self.split_parts[i] as usize;
        let pi = self.tm.int(Num::one().shl(c), W_INT, true);
        let hp = self.tm.arith(T_MUL, self.split_parts[i + 1], pi, W_INT, true);
        return self.tm.arith(T_ADD, hp, self.split_parts[i + 2], W_INT, true);
    }

    pub(module) const fn widened(self: &mut Self, x: u32, w: u16, sg: bool) u32 {
        let xt = self.tm.at(x);
        if w <= W_BOOL || xt.w <= W_BOOL {
            return NONE;
        }
        if w == W_INT && !exact_w(xt.w) {
            let (base, c) = self.tm.off_split(x, xt.w, xt.sg);
            if base != x && base != NONE {
                let neg = c.is_negative();
                let k = self.tm.int(pick(neg, Num::zero() - c, c), W_INT, true);
                return self.tm.arith(pick(neg, T_SUB, T_ADD), base, k, W_INT, true);
            }
        }
        if exact_w(w) && !exact_w(xt.w) && xt.op == T_INT && (w == W_INT || !self.tm.num(&xt).is_negative()) {
            return self.tm.int(self.tm.num(&xt), w, sg);
        }
        if exact_w(w) || exact_w(xt.w) {
            return pick(w == W_INT || w == W_NAT && (xt.w == W_NAT || !exact_w(xt.w) && !xt.sg), x, NONE);
        }
        let (lo0, hi0) = Terms::range(xt.w, xt.sg);
        let (lo1, hi1) = Terms::range(w, sg);
        return pick(lo1 <= lo0 && hi0 <= hi1, x, NONE);
    }

    fn calc_unfold_term(self: &mut Self, t: u32, target: DefId, depth: u32) u32 {
        if t == NONE || depth >= 8 {
            return t;
        }
        let x = self.tm.at(t);
        if x.op == T_CALL {
            let mut hit = false;
            let kn = self.tm.num(&x);
            if kn.is_inline() && !kn.is_negative() {
                let ck = kn.limb(0);
                if let Some(d) = self.key_to_def.get(&ck) {
                    hit = d.module == target.module && d.node == target.node;
                }
            }
            if !hit {
                if let Some(li) = self.lazy_spec.get(&t) {
                    let ls = self.lazy_specs[(*li) as usize];
                    hit = ls.callee.module == target.module && ls.callee.node == target.node;
                }
            }
            if hit {
                let w = self.wnf_one(t);
                if w != NONE {
                    return w;
                }
            }
            if x.b != 0 && kn.is_inline() && !kn.is_negative() {
                let mut changed = false;
                let mut nargs = Vector::<u32>::with_capacity(x.b as usize);
                for j in 0..x.b {
                    let a = self.tm.args[(x.a + j) as usize];
                    let na = self.calc_unfold_term(a, target, depth + 1);
                    if na != a {
                        changed = true;
                    }
                    nargs.push(na);
                }
                if changed {
                    return self.tm.call(kn.limb(0), &nargs, x.w, x.sg);
                }
            }
            return t;
        }
        if x.op == T_ADD || x.op == T_SUB || x.op == T_MUL {
            let na = self.calc_unfold_term(x.a, target, depth + 1);
            let nb = self.calc_unfold_term(x.b, target, depth + 1);
            if na != x.a || nb != x.b {
                return self.tm.arith(x.op, na, nb, x.w, x.sg);
            }
        } else if x.op == T_NEG {
            let na = self.calc_unfold_term(x.a, target, depth + 1);
            if na != x.a {
                return self.tm.neg(na, x.w, x.sg);
            }
        }
        return t;
    }

    const fn calc_strip_wint(self: &Self, mut t: u32) u32 {
        for _k in 0..4 {
            let x = self.tm.ref_at(t);
            if x.op == T_CAST && x.w == W_INT && self.tm.is_int(x.a) {
                t = x.a;
            } else {
                break;
            }
        }
        return t;
    }

    fn calc_poly_expand(
        self: &mut Self,
        t: u32,
        expand_eq: bool,
        depth: u32,
        seen: &mut [u32; 12],
        seen_len: &mut usize,
        out: &mut CalcPoly,
    ) bool {
        if depth > 12 {
            return false;
        }
        let x = self.tm.at(t);
        if x.op == T_INT {
            let c = switch calc_num_i128(self.tm.num_ref(&x)) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            out.len = 0;
            if c != 0 {
                let mut m = calc_mono_zero();
                m.coeff = c;
                out.ms[0] = m;
                out.len = 1;
            }
            return true;
        }
        if x.op == T_CAST && x.w == W_INT && self.tm.is_int(x.a) {
            return self.calc_poly_expand(x.a, expand_eq, depth + 1, seen, seen_len, out);
        }
        if x.op == T_NEG {
            if !self.calc_poly_expand(x.a, expand_eq, depth + 1, seen, seen_len, out) {
                return false;
            }
            return calc_poly_neg(out);
        }
        if x.op == T_ADD || x.op == T_SUB {
            if !self.calc_poly_expand(x.a, expand_eq, depth + 1, seen, seen_len, out) {
                return false;
            }
            let mut rhs = calc_poly_zero();
            if !self.calc_poly_expand(x.b, expand_eq, depth + 1, seen, seen_len, &mut rhs) {
                return false;
            }
            return calc_poly_add_into(out, &rhs, pick(x.op == T_ADD, 1i128, -1i128));
        }
        if x.op == T_MUL {
            let mut lhs = calc_poly_zero();
            let mut rhs = calc_poly_zero();
            if !self.calc_poly_expand(x.a, expand_eq, depth + 1, seen, seen_len, &mut lhs) {
                return false;
            }
            if !self.calc_poly_expand(x.b, expand_eq, depth + 1, seen, seen_len, &mut rhs) {
                return false;
            }
            return calc_poly_mul(&lhs, &rhs, out);
        }
        let r = self.pf.find(t);
        let mut cur = r;
        let mut compound = NONE;
        for _k in 0..16 {
            let xm = self.tm.ref_at(cur);
            if xm.op == T_INT {
                if let Some(c) = calc_num_i128(self.tm.num_ref(xm)) {
                    out.len = 0;
                    if c != 0 {
                        let mut m = calc_mono_zero();
                        m.coeff = c;
                        out.ms[0] = m;
                        out.len = 1;
                    }
                    return true;
                }
            }
            if expand_eq && compound == NONE && cur != t && self.tm.is_int(cur) {
                let is_ring = xm.op == T_ADD || xm.op == T_SUB || xm.op == T_MUL || xm.op == T_NEG || xm.op == T_CAST && xm.w == W_INT && self.tm.is_int(
                    xm.a,
                );
                if is_ring {
                    compound = cur;
                }
            }
            let nxt = self.pf.class_next(cur);
            if nxt == r || nxt == cur {
                break;
            }
            cur = nxt;
        }
        if expand_eq && compound != NONE && *seen_len < 12 {
            let mut in_seen = false;
            for i in 0..*seen_len {
                if seen[i] == r {
                    in_seen = true;
                    break;
                }
            }
            if !in_seen {
                let sl = *seen_len;
                seen[sl] = r;
                *seen_len = sl + 1;
                let ok = self.calc_poly_expand(compound, true, depth + 1, seen, seen_len, out);
                *seen_len = sl;
                if ok {
                    return true;
                }
            }
        }
        out.len = 1;
        let mut m = calc_mono_zero();
        m.coeff = 1;
        m.deg = 1;
        m.vars[0] = r;
        out.ms[0] = m;
        return true;
    }

    fn calc_poly_check_pass(self: &mut Self, op: u8, a: u32, b: u32, expand_eq: bool) bool {
        let mut pa = calc_poly_zero();
        let mut pb = calc_poly_zero();
        let mut seen: [u32; 12] = [NONE; 12];
        let mut seen_len: usize = 0;
        if !self.calc_poly_expand(a, expand_eq, 0, &mut seen, &mut seen_len, &mut pa) {
            return false;
        }
        seen_len = 0;
        if !self.calc_poly_expand(b, expand_eq, 0, &mut seen, &mut seen_len, &mut pb) {
            return false;
        }
        if !calc_poly_add_into(&mut pa, &pb, -1) {
            return false;
        }
        if op == T_EQ {
            return pa.len == 0;
        }
        let mut upper: i128 = 0;
        for i in 0..pa.len as usize {
            let m = &pa.ms[i];
            if m.deg == 0 {
                upper = (switch upper.checked_add(&m.coeff) {
                    Some(v) => v,
                    None => {
                        return false;
                    },
                });
            } else {
                if m.coeff > 0 {
                    return false;
                }
                let mut all_ge1 = true;
                for j in 0..m.deg as usize {
                    let v = m.vars[j];
                    if !self.pf.entails_ge_const(&self.tm, v, 0) {
                        return false;
                    }
                    if all_ge1 && !self.pf.entails_ge_const(&self.tm, v, 1) {
                        all_ge1 = false;
                    }
                }
                if all_ge1 {
                    upper = (switch upper.checked_add(&m.coeff) {
                        Some(v) => v,
                        None => {
                            return false;
                        },
                    });
                }
            }
        }
        return if op == T_LE {
            upper <= 0
        } else {
            upper < 0
        };
    }

    fn calc_poly_check(self: &mut Self, op: u8, a: u32, b: u32) bool {
        if self.calc_poly_check_pass(op, a, b, false) {
            return true;
        }
        return self.calc_poly_check_pass(op, a, b, true);
    }

    fn calc_bv_shift_comp(self: &mut Self, nested: u32, single: u32) bool {
        let xn = self.tm.at(nested);
        let xs = self.tm.at(single);
        if xs.op != T_SHL && xs.op != T_SHR {
            return false;
        }
        if xn.op != xs.op || xn.w != xs.w || xn.sg != xs.sg || xs.w <= W_BOOL || exact_w(xs.w) || xs.w > 128 {
            return false;
        }
        let s2 = xn.b;
        let s3 = xs.b;
        if !self.tm.is_int(s2) || !self.tm.is_int(s3) {
            return false;
        }
        let w_t = self.tm.int(Num::from_i64(xs.w), W_INT, true);
        if !self.pf.entails_ge_const(&self.tm, s2, 0) || !self.pf.entails_le(&self.tm, s3, w_t, 1) {
            return false;
        }
        let mut cur = xn.a;
        for _k in 0..8 {
            let xi = self.tm.at(cur);
            if xi.op == xs.op && xi.w == xs.w && xi.sg == xs.sg && self.pf.same(xi.a, xs.a) {
                let s1 = xi.b;
                if self.tm.is_int(s1) && self.pf.entails_ge_const(&self.tm, s1, 0) {
                    let sum = self.tm.arith(T_ADD, s1, s2, W_INT, true);
                    if self.pf.entails_lin_eq(&self.tm, sum, s3) {
                        return true;
                    }
                }
            }
            let nxt = self.pf.class_next(cur);
            if nxt == xn.a || nxt == cur {
                break;
            }
            cur = nxt;
        }
        return false;
    }

    fn calc_bv_unit_shift(self: &mut Self, sh: u32, one: u32) bool {
        let x = self.tm.at(sh);
        if x.op != T_SHR || x.sg || x.w <= W_BOOL || exact_w(x.w) || x.w > 128 {
            return false;
        }
        let one_t = self.tm.int(Num::one(), x.w, false);
        if !self.pf.entails_lin_eq(&self.tm, one, one_t) {
            return false;
        }
        let k2 = x.b;
        if !self.tm.is_int(k2) {
            return false;
        }
        let w_t = self.tm.int(Num::from_i64(x.w), W_INT, true);
        if !self.pf.entails_ge_const(&self.tm, k2, 0) || !self.pf.entails_le(&self.tm, k2, w_t, 1) {
            return false;
        }
        let mut cur = x.a;
        for _k in 0..8 {
            let xi = self.tm.at(cur);
            if xi.op == T_SHL && xi.w == x.w && !xi.sg && self.tm.is_int(xi.b) {
                if self.pf.entails_lin_eq(&self.tm, xi.a, one_t) && self.pf.entails_lin_eq(&self.tm, xi.b, k2) {
                    return true;
                }
            }
            let nxt = self.pf.class_next(cur);
            if nxt == x.a || nxt == cur {
                break;
            }
            cur = nxt;
        }
        return false;
    }

    fn calc_bv_disjoint_or(self: &mut Self, bor_t: u32, add_t: u32) bool {
        let bt = self.calc_strip_wint(bor_t);
        let at = self.calc_strip_wint(add_t);
        let xb = self.tm.at(bt);
        let xa = self.tm.at(at);
        if xb.op != T_BOR || xb.sg || xb.w <= W_BOOL || exact_w(xb.w) || xb.w > 128 {
            return false;
        }
        if xa.op != T_ADD {
            return false;
        }
        let au = self.calc_strip_wint(xa.a);
        let av = self.calc_strip_wint(xa.b);
        let matched = self.pf.same(xb.a, au) && self.pf.same(xb.b, av) || self.pf.same(xb.a, av) && self.pf.same(
            xb.b,
            au,
        );
        if !matched {
            return false;
        }
        let band = self.tm.arith(T_BAND, xb.a, xb.b, xb.w, false);
        let zero = self.tm.int(Num::zero(), xb.w, false);
        return self.pf.entails_eq(&self.tm, band, zero, 0);
    }

    fn calc_bv_shift_dist(self: &mut Self, sh_t: u32, bit_t: u32, depth: u32) bool {
        let xs = self.tm.at(sh_t);
        let xb = self.tm.at(bit_t);
        if xs.op != T_SHL && xs.op != T_SHR {
            return false;
        }
        if xb.op != T_BOR && xb.op != T_BAND && xb.op != T_BXOR {
            return false;
        }
        if xs.w != xb.w || xs.sg != xb.sg || xs.w <= W_BOOL || exact_w(xs.w) || xs.w > 128 {
            return false;
        }
        let k = xs.b;
        if !self.tm.is_int(k) {
            return false;
        }
        let w_t = self.tm.int(Num::from_i64(xs.w), W_INT, true);
        if !self.pf.entails_ge_const(&self.tm, k, 0) || !self.pf.entails_le(&self.tm, k, w_t, 1) {
            return false;
        }
        let mut cur = xs.a;
        for _k in 0..8 {
            let xi = self.tm.at(cur);
            if xi.op == xb.op && xi.w == xs.w && xi.sg == xs.sg {
                let s1 = self.tm.arith(xs.op, xi.a, k, xs.w, xs.sg);
                let s2 = self.tm.arith(xs.op, xi.b, k, xs.w, xs.sg);
                let m11 = self.pf.same(s1, xb.a) || depth == 0 && self.calc_bv_eq(s1, xb.a, 1);
                let m22 = m11 && (self.pf.same(s2, xb.b) || depth == 0 && self.calc_bv_eq(s2, xb.b, 1));
                if m22 {
                    return true;
                }
                let m12 = self.pf.same(s1, xb.b) || depth == 0 && self.calc_bv_eq(s1, xb.b, 1);
                let m21 = m12 && (self.pf.same(s2, xb.a) || depth == 0 && self.calc_bv_eq(s2, xb.a, 1));
                if m21 {
                    return true;
                }
            }
            let nxt = self.pf.class_next(cur);
            if nxt == xs.a || nxt == cur {
                break;
            }
            cur = nxt;
        }
        return false;
    }

    fn calc_bv_eq(self: &mut Self, a: u32, b: u32, depth: u32) bool {
        if self.calc_bv_shift_comp(a, b) || self.calc_bv_shift_comp(b, a) {
            return true;
        }
        if self.calc_bv_unit_shift(a, b) || self.calc_bv_unit_shift(b, a) {
            return true;
        }
        if self.calc_bv_disjoint_or(a, b) || self.calc_bv_disjoint_or(b, a) {
            return true;
        }
        if self.calc_bv_shift_dist(a, b, depth) || self.calc_bv_shift_dist(b, a, depth) {
            return true;
        }
        return false;
    }

    pub(module) fn prove_calc_step(
        self: &mut Self,
        pc: &Vector<u32>,
        c: u32,
        unfold_def: DefId,
        span: tok::Span,
        me: u32,
    ) {
        if self.over || self.quiet || self.in_static && self.chain_depth == 0 {
            self.oblige_str(pc, c, OB_GHOST << 56 | me as u64, span, "cannot prove this 'calc' step", "");
            return;
        }
        self.pf.sync(&self.tm, pc);
        self.steps = self.steps.saturating_add(1 + self.pf.last_work);
        if self.steps + self.sv.steps <= self.budget {
            if self.pf.unsat || self.tm.is_true(c) {
                self.ob_count = self.ob_count.wrapping_add(1);
                self.ob_proved = true;
                return;
            }
            let mut goal = c;
            let mut xc = self.tm.at(c);
            if unfold_def.node != NODE_NONE && (xc.op == T_EQ || xc.op == T_LT || xc.op == T_LE) {
                let uk = unfold_def.module as u64 << 32 | unfold_def.node as u64;
                let hidden = self.ast_of(unfold_def.module).attr_of(unfold_def.node, AttrKind::ATTR_OPAQUE) != null && !self.reveal.contains(
                    &uk,
                );
                if !hidden {
                    let na = self.calc_unfold_term(xc.a, unfold_def, 0);
                    let nb = self.calc_unfold_term(xc.b, unfold_def, 0);
                    if na != xc.a || nb != xc.b {
                        goal = self.tm.cmp(xc.op, na, nb);
                        xc = self.tm.at(goal);
                    }
                }
            }
            if self.tm.is_true(goal) || self.pf.entails(&self.tm, goal) {
                self.ob_count = self.ob_count.wrapping_add(1);
                self.ob_proved = true;
                return;
            }
            if xc.op == T_EQ && self.conv_eq(xc.a, xc.b, 0, 0) {
                self.ob_count = self.ob_count.wrapping_add(1);
                self.ob_proved = true;
                return;
            }
            if (xc.op == T_EQ || xc.op == T_LE || xc.op == T_LT) && self.tm.is_int(xc.a) && self.tm.is_int(xc.b) {
                if self.calc_poly_check(xc.op, xc.a, xc.b) {
                    self.ob_count = self.ob_count.wrapping_add(1);
                    self.ob_proved = true;
                    return;
                }
                if xc.op == T_EQ && self.calc_bv_eq(xc.a, xc.b, 0) {
                    self.ob_count = self.ob_count.wrapping_add(1);
                    self.ob_proved = true;
                    return;
                }
            }
            self.oblige_str(pc, goal, OB_GHOST << 56 | me as u64, span, "cannot prove this 'calc' step", "");
            return;
        }
        self.oblige_str(pc, c, OB_GHOST << 56 | me as u64, span, "cannot prove this 'calc' step", "");
    }
}

pub(module) fn mask_bits(c: Num) i64 {
    if c.is_negative() {
        return -1;
    }
    if c.is_inline() {
        let v = c.to_i64_inline() as u64;
        let n = v + 1;
        if (n & n - 1) == 0 {
            return n.trailing_zeros() as i64;
        }
        return -1;
    }
    let n = c + Num::one();
    let mut p = Num::one();
    for j in 0..NUM_BITS {
        if p == n {
            return j as i64;
        }
        if n.lt(p) {
            return -1;
        }
        p = p.shl(1);
    }
    return -1;
}

fn low_mask(c: Num) bool {
    return mask_bits(c) >= 0;
}
