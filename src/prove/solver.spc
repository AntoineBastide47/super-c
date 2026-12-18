// The solvers of the contract prover. `implies` is a conflict-driven search (lazy DPLL(T)): the SAT
// solver finds a model of the boolean skeleton of the hypotheses and the negated goal, and the theory
// literals the model needs (a branch) are refuted by two theory solvers that exchange equalities:
//
// - congruence closure merges the terms the branch states equal, and every two applications of one
//   operation over equal operands (each operation is an uninterpreted function to it);
// - linear integer arithmetic over the branch's rows and the closure's integer equalities: a simplex
//   over exact rationals in the bounded-variable form (Bland's rule), then branch and bound on an
//   atom with a fractional value;
// - when the arithmetic has an integer model, two applications of one operation whose operands
//   differ only in integers equal in the model ask the arithmetic whether it implies each such
//   equality; an implied one merges, and the round repeats.
//
// With bits (`implies(.., bits)`), a branch whose literals hold a bit operation is first refuted on the
// bits of the literals that share unknowns with the goal's (`blast.spc`) by the SAT solver (`sat.spc`),
// then by the theories.
//
// The solvers are not trusted: each refutation writes a proof (`kernel::Proof`, or LRAT for SAT), a
// branch counts as refuted (a lemma) only when the kernel accepts it, and the search counts only when
// the kernel accepts an LRAT proof that the skeleton and the lemmas have no model. Every search has a
// fixed bound; past one, the answer is "not proved".
import ast::ast as *;
import prove::terms as *;
import prove::kernel as *;
import prove::blast as *;
import prove::sat as *;
import sc_runtime;
import std::parallel::sync;
import std::simd;

pub(package) struct BitsSlot {
    pub(package) bl: Blaster,
    pub(package) sat: Sat,
    pub(package) lr: Lrat,
}

// Two-tier bounded pool of bit-blasting `(Blaster, Sat, Lrat)` contexts shared across parallel prover
// workers: a tiny heavy tier for float blasts and lazy CEGAR nonlinear refinements (which can grow
// >64 MiB) and a wider light tier for ordinary bitwise/shift/cast and abstracted CEGAR blasts.
@no_const
pub(package) struct BitsPool {
    heavy_sem: sync::Semaphore,
    heavy_lock: UnsafeCell<i32>,
    heavy_slots: UnsafeCell<Vector<Box<BitsSlot>>>,
    light_sem: sync::Semaphore,
    light_lock: UnsafeCell<i32>,
    light_slots: UnsafeCell<Vector<Box<BitsSlot>>>,
}

extend BitsPool {
    pub(package) fn new(heavy_cap: usize, light_cap: usize) BitsPool {
        return BitsPool {
            heavy_sem: sync::Semaphore::new(heavy_cap.max(1) as i64),
            heavy_lock: UnsafeCell::<i32>::new(0),
            heavy_slots: UnsafeCell::<Vector<Box<BitsSlot>>>::new(Vector::<Box<BitsSlot>>::new()),
            light_sem: sync::Semaphore::new(light_cap.max(1) as i64),
            light_lock: UnsafeCell::<i32>::new(0),
            light_slots: UnsafeCell::<Vector<Box<BitsSlot>>>::new(Vector::<Box<BitsSlot>>::new()),
        };
    }

    pub(package) fn acquire_heavy_permit(self: &Self) {
        self.heavy_sem.acquire_masked();
    }

    pub(package) fn release_heavy_permit(self: &Self) {
        self.heavy_sem.release();
    }

    pub(package) fn take(self: &Self, heavy: bool) Box<BitsSlot> {
        let (sem, lock, slots_cell) = if heavy {
            (&self.heavy_sem, &self.heavy_lock, &self.heavy_slots)
        } else {
            (&self.light_sem, &self.light_lock, &self.light_slots)
        };
        sem.acquire_masked();
        unsafe sc_runtime::sc_rt_spin_lock(lock.get());
        let slots = unsafe &mut *slots_cell.get();
        let n = slots.len();
        let got: Option<Box<BitsSlot>> = if n == 0 {
            None
        } else {
            let mut best: usize = n - 1;
            let mut best_sz = slots.at(best).bl.footprint() + slots.at(best).sat.footprint();
            for i in 0..n - 1 {
                let sz = slots.at(i).bl.footprint() + slots.at(i).sat.footprint();
                if sz > best_sz {
                    best = i;
                    best_sz = sz;
                }
            }
            if best + 1 != n {
                slots.swap(best, n - 1);
            }
            slots.pop()
        };
        unsafe sc_runtime::sc_rt_spin_unlock(lock.get());
        return switch got {
            Some(s) => s,
            None => Box::new(BitsSlot { bl: Blaster::new(), sat: Sat::new(), lr: Lrat::new() }),
        };
    }

    pub(package) fn give(self: &Self, mut s: Box<BitsSlot>, heavy: bool, force_shrink: bool) {
        let need = if heavy {
            force_shrink || s.bl.needs_shrink() || s.sat.needs_shrink() || s.lr.needs_shrink()
        } else {
            force_shrink || s.bl.needs_shrink_light() || s.sat.needs_shrink_light() || s.lr.needs_shrink_light()
        };
        if need {
            let tight = !heavy || force_shrink;
            s.bl.shrink(tight);
            s.sat.shrink(tight);
            s.lr.shrink(tight);
        }
        let (sem, lock, slots_cell) = if heavy {
            (&self.heavy_sem, &self.heavy_lock, &self.heavy_slots)
        } else {
            (&self.light_sem, &self.light_lock, &self.light_slots)
        };
        unsafe sc_runtime::sc_rt_spin_lock(lock.get());
        unsafe (*slots_cell.get()).push(s);
        unsafe sc_runtime::sc_rt_spin_unlock(lock.get());
        sem.release();
    }
}

// The blocks, chain blocks and solver steps one body may spend, unless build.toml's `prove-steps` sets
// another number (`Package.prove_steps`).
pub(package) const STEP_BUDGET: u32 = 4000000;
// The steps between two stop polls (`Solver::tick`): a poll reads the language server's input queue.
const POLL_STEPS: u32 = 4096;

// The stop poll of a solver without one (`Solver::set_poll`).
const fn no_poll(_ctx: *mut void, _between: bool) bool {
    return false;
}
// The SAT models of one refutation.
const SPLITS_MAX: u32 = 256;
// The choices `Solver::minimize` tries to drop from a lemma.
const MIN_TRIES: u32 = 8;
// The levels of `and`, `or` and `not` that `refuted` reads.
const REFUTE_DEPTH: u32 = 8;
// The steps of one SAT run (watched clauses visited), and how many make one step of the budget.
const SAT_STEPS: u32 = 4000000;
// The SAT steps of an attempt before a split (`lemma_with`).
const SAT_EARLY_STEPS: u32 = 250000;
const SAT_STEP_COST: u32 = 64;
// The full size (rows times variables) of one simplex tableau, and the nodes of one branch-and-bound tree.
const LP_CELLS_MAX: usize = 65536;
// The product rows (`RW_PROD`) of one set of simplex rows (`nla_rows`).
const NLA_ROWS: u32 = 24;
// The product rows of operand bounds one branch and bound adds at integer models (`tangent`).
const TANGENTS_MAX: u32 = 32;
const NODES_MAX: usize = 256;
// The terms of one congruence closure, its facts, and the nesting of one explanation.
const CC_MAX: usize = 4096;
// The steps of a theory check of the literals near a goal's (`ring`) past CC_MAX or LP_CELLS_MAX.
const RING_STEPS: u32 = 16384;
// The closures again after member selection merges (`sel_merges`), at most.
const SEL_ROUNDS: u32 = 8;
const FACTS_MAX: usize = 4096;
const DEPTH_MAX: u32 = 64;
// The rows and the equalities one elimination reads.
const ELIM_ROWS_MAX: usize = 128;
const ELIM_EQS_MAX: usize = 32;
// The combination rounds of one branch, the equalities it may test, and the applications it pairs.
const ROUNDS_MAX: u32 = 8;
const TESTS_MAX: u32 = 32;
const APPS_MAX: usize = 512;
// The products one branch and bound may make linear (`fix`).
const FIXES_MAX: usize = 4;
// The rounds of Gomory cuts at the root of one branch and bound, and the cuts of one round (`gomory`).
// The cells of a tableau's full size that one step of the budget pays for in a pivot.
const PIVOT_CELLS: usize = 16;
const GOMORY_ROUNDS: u32 = 8;
const GOMORY_CUTS: u32 = 4;

// ---- exact rationals -----------------------------------------------------------------------------

// Whether `a + b` is 0.
@always_inline
fn opposite(a: Num, b: Num) bool {
    return a.is_opposite(&b);
}

// `n / d`, reduced, `d > 0`. An operation whose result leaves B bits sets the overflow flag and
// gives 0: the caller then answers "not proved".
struct Q {
    n: Num,
    d: Num,
}

const fn q_int(v: Num) Q {
    return Q { n: v, d: Num::one() };
}

// Whether `x` is an `i64`: each limb past the first is the first's sign. The rational operations take
// the machine's arithmetic for such operands, whose results are the same.
@always_inline
const fn fits64(x: &Num) bool {
    return x.in_i64();
}

@noinline
@cold
fn num_from_i128_big(lo: u64, hi: u64) Num {
    let mut r = BigInt::zero();
    r.set_limb(0, lo);
    r.set_limb(1, hi);
    if hi >> 63 != 0 {
        for i in 2..9usize {
            r.set_limb(i, u64::MAX);
        }
    }
    return Num::from_big(r);
}

@always_inline
fn num_from_i128(v: i128) Num {
    let u = v as u128;
    let lo = u as u64;
    let hi = (u >> 64) as u64;
    if hi == (lo as i64 >> 63) as u64 {
        return wide(lo as i64);
    }
    return num_from_i128_big(lo, hi);
}

// `n / d` reduced, `d > 0`, for `i64` operands; None where a step leaves `i64`.
fn q_make64(n: i64, d: i64) Option<Q> {
    if n == 0 {
        return Some(Q { n: Num::zero(), d: Num::one() });
    }
    if n == i64::MIN || d == i64::MIN {
        return None;
    }
    let ua = pick(n < 0, 0 - n, n) as u64;
    let ub = pick(d < 0, 0 - d, d) as u64;
    let a = gcd_u64(ua, ub) as i64;
    if a == 0 {
        return None;
    }
    let (nn, dd) = if a == 1 {
        (n, d)
    } else {
        (n / a, d / a)
    };
    if dd < 0 {
        return Some(Q { n: wide(0 - nn), d: wide(0 - dd) });
    }
    return Some(Q { n: wide(nn), d: wide(dd) });
}

@inline
const fn is_one_w(x: &BigInt) bool {
    return x.limb(0) == 1 && (x.limb(1) | x.limb(2) | x.limb(3) | x.limb(4) | x.limb(5) | x.limb(6) | x.limb(7) | x.limb(
        8,
    )) == 0;
}

@inline
const fn pow2_big(shift: usize) BigInt {
    let mut r = BigInt::zero();
    r.set_limb(shift >> 6, 1u64 << (shift & 63) as u64);
    return r;
}

// Remainder of non-negative `a` divided by single-limb `d > 0`.
@inline
fn big_rem_u64(a: &BigInt, d: u64) u64 {
    let mut top: usize = 8;
    while top > 0 && a.limb(top) == 0 {
        top -= 1;
    }
    let ub = u128::from_u64(d);
    let mut rem: u64 = 0;
    let mut i = top + 1;
    while i > 0 {
        i -= 1;
        let lo = a.limb(i);
        if rem == 0 {
            rem = lo % d;
        } else {
            let mut ua = u128::zero();
            ua.set_limb(0, lo);
            ua.set_limb(1, rem);
            let mut ur = u128::zero();
            let _ = ua.divmod(&ub, &mut ur);
            rem = ur.limb(0);
        }
    }
    return rem;
}

// Exact quotient of non-negative `a` divided by single-limb `d > 0`.
@inline
fn big_div_u64_nn(a: &BigInt, d: u64) BigInt {
    let mut top: usize = 8;
    while top > 0 && a.limb(top) == 0 {
        top -= 1;
    }
    let ub = u128::from_u64(d);
    let mut q = BigInt::zero();
    let mut rem: u64 = 0;
    let mut i = top + 1;
    while i > 0 {
        i -= 1;
        let lo = a.limb(i);
        if rem == 0 {
            q.set_limb(i, lo / d);
            rem = lo % d;
        } else {
            let mut ua = u128::zero();
            ua.set_limb(0, lo);
            ua.set_limb(1, rem);
            let mut ur = u128::zero();
            let uq = ua.divmod(&ub, &mut ur);
            q.set_limb(i, uq.limb(0));
            rem = ur.limb(0);
        }
    }
    return q;
}

// Hensel modular-inverse exact division `a / g` for non-negative `BigInt` `a` and odd exact
// divisor `g` (`g | a`, `g > 0`, `g.limb(0) & 1 == 1`).
fn big_divexact_odd_nn(a0: &BigInt, g0: &BigInt) BigInt {
    let pa = (a0 as *const BigInt) as *const u64;
    let pg = (g0 as *const BigInt) as *const u64;
    let mut rem: [u64; 9] = [0; 9];
    let mut g: [u64; 9] = [0; 9];
    let mut na: usize = 0;
    let mut ng: usize = 0;
    for i in 0..9usize {
        let va = unsafe pa[i];
        let vg = unsafe pg[i];
        rem[i] = va;
        g[i] = vg;
        if va != 0 {
            na = i + 1;
        }
        if vg != 0 {
            ng = i + 1;
        }
    }
    if na == 0 || ng == 0 || ng > na {
        return BigInt::zero();
    }
    if na == 1 {
        return u64_val_w::<NUM_BITS>(rem[0] / g[0]);
    }
    let nq = na - ng + 1;
    let gl0 = g[0];
    let mut inv = gl0;
    inv = inv.wrapping_mul(2u64.wrapping_sub(gl0.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(gl0.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(gl0.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(gl0.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(gl0.wrapping_mul(inv)));
    let mut out = BigInt::zero();
    let po = ((&mut out) as *mut BigInt) as *mut u64;
    for i in 0..nq {
        let qi = rem[i].wrapping_mul(inv);
        unsafe po[i] = qi;
        if qi == 0 || i + 1 == nq {
            continue;
        }
        let mut carry: u128 = 0;
        let q128 = qi as u128;
        let lim = pick(i + ng < nq, ng, nq - i);
        for j in 0..lim {
            let prod = q128 * g[j] + carry;
            let sub_lo = prod as u64;
            let r_old = rem[i + j];
            rem[i + j] = r_old.wrapping_sub(sub_lo);
            carry = (prod >> 64) + (r_old < sub_lo) as u64;
        }
        let mut k = i + lim;
        while carry != 0 && k < nq {
            let lo = carry as u64;
            let hi = carry >> 64;
            let r_old = rem[k];
            rem[k] = r_old.wrapping_sub(lo);
            carry = hi + (r_old < lo) as u64;
            k += 1;
        }
    }
    return out;
}

@inline
fn big_shr_nn(a: &BigInt, sh: usize) BigInt {
    if sh == 0 {
        return *a;
    }
    let pa = (a as *const BigInt) as *const u64;
    let w = sh >> 6;
    let b = (sh & 63) as u64;
    let mut out = BigInt::zero();
    let po = ((&mut out) as *mut BigInt) as *mut u64;
    if w >= 9 {
        return out;
    }
    let n = 9 - w;
    if b == 0 {
        for i in 0..n {
            unsafe po[i] = unsafe pa[i + w];
        }
    } else {
        let rb = 64u64 - b;
        for i in 0..n - 1 {
            unsafe po[i] = unsafe pa[i + w] >> b | unsafe pa[i + w + 1] << rb;
        }
        unsafe po[n - 1] = unsafe pa[8] >> b;
    }
    return out;
}

@inline
const fn big_is_pow2_with_tz_nn(a: &BigInt, tz: usize) bool {
    if tz >= 576 {
        return false;
    }
    let pa = (a as *const BigInt) as *const u64;
    let wl = tz >> 6;
    let bl = (tz & 63) as u64;
    if unsafe pa[wl] != 1u64 << bl {
        return false;
    }
    let mut hi: u64 = 0;
    for i in wl + 1..9usize {
        hi |= unsafe pa[i];
    }
    return hi == 0;
}

fn gcd_big(a0: &BigInt, b0: &BigInt) BigInt {
    if b0.is_zero() {
        return *a0;
    }
    if a0.is_zero() || *a0 == *b0 {
        return *b0;
    }
    let za = if (a0.limb(0) & 1) != 0 {
        0usize
    } else {
        a0.trailing_zeros()
    };
    let zb = if (b0.limb(0) & 1) != 0 {
        0usize
    } else {
        b0.trailing_zeros()
    };
    let shift = pick(za < zb, za, zb);
    let mut a = if za != 0 {
        big_shr_nn(a0, za)
    } else {
        *a0
    };
    if is_one_w(&a) {
        return pow2_big(shift);
    }
    let mut b = if zb != 0 {
        big_shr_nn(b0, zb)
    } else {
        *b0
    };
    if is_one_w(&b) {
        return pow2_big(shift);
    }
    if fits_u64_w(&a) && fits_u64_w(&b) {
        let g = u64_val_w::<NUM_BITS>(gcd_u64(a.limb(0), b.limb(0)));
        return if shift != 0 {
            g.shl(shift)
        } else {
            g
        };
    }
    if fits_u64_w(&b) {
        let b0u = b.limb(0);
        let g = u64_val_w::<NUM_BITS>(gcd_u64(big_rem_u64(&a, b0u), b0u));
        return if shift != 0 {
            g.shl(shift)
        } else {
            g
        };
    }
    if fits_u64_w(&a) {
        let a0u = a.limb(0);
        let g = u64_val_w::<NUM_BITS>(gcd_u64(big_rem_u64(&b, a0u), a0u));
        return if shift != 0 {
            g.shl(shift)
        } else {
            g
        };
    }
    if fits_u128_w(&a) && fits_u128_w(&b) {
        let (g0, g1) = gcd_u128(a.limb(0), a.limb(1), b.limb(0), b.limb(1));
        let g = u128_to_big(g0, g1);
        return if shift != 0 {
            g.shl(shift)
        } else {
            g
        };
    }
    if a < b {
        let t = a;
        a = b;
        b = t;
    }
    for _s in 0..900u32 {
        if b.is_zero() {
            return if shift != 0 {
                a.shl(shift)
            } else {
                a
            };
        }
        if is_one_w(&a) || is_one_w(&b) {
            return pow2_big(shift);
        }
        if fits_u64_w(&b) {
            let b0u = b.limb(0);
            let g = u64_val_w::<NUM_BITS>(gcd_u64(big_rem_u64(&a, b0u), b0u));
            return if shift != 0 {
                g.shl(shift)
            } else {
                g
            };
        }
        if fits_u128_w(&a) && fits_u128_w(&b) {
            let (g0, g1) = gcd_u128(a.limb(0), a.limb(1), b.limb(0), b.limb(1));
            let g = u128_to_big(g0, g1);
            return if shift != 0 {
                g.shl(shift)
            } else {
                g
            };
        }
        let mut r = a.rem_euclid(&b);
        if !r.is_zero() && (r.limb(0) & 1) == 0 {
            r = big_shr_nn(&r, r.trailing_zeros());
        }
        a = b;
        b = r;
    }
    return BigInt::one();
}

@derive(Copy)
struct LpOvf {
    hit: bool,
    wide: bool,
}

@inline
const fn fits256_w(x: &BigInt) bool {
    let neg = x.is_negative();
    let ext: u64 = pick(neg, u64::MAX, 0u64);
    let l3 = x.limb(3);
    if l3 >> 63 != pick(neg, 1u64, 0u64) {
        return false;
    }
    if x.limb(4) != ext || x.limb(5) != ext || x.limb(6) != ext || x.limb(7) != ext || x.limb(8) != ext {
        return false;
    }
    return !(neg && l3 == 0x8000000000000000u64 && x.limb(2) == 0 && x.limb(1) == 0 && x.limb(0) == 0);
}

// Trimmed-limb signed 576-bit checked multiply (`BigInt` = `Int<576>`, 9 little-endian `u64` limbs):
// multiplies only the active magnitude limbs (`na * nb` instead of full 9*9 = 81 schoolbook products).
fn big_mul_checked(a: &BigInt, b: &BigInt) Option<BigInt> {
    let pa = (a as *const BigInt) as *const u64;
    let pb = (b as *const BigInt) as *const u64;
    let a_ext = ((unsafe pa[8]) as i64 >> 63) as u64;
    let b_ext = ((unsafe pb[8]) as i64 >> 63) as u64;
    let a_hi2 = unsafe pa[2] ^ a_ext | unsafe pa[3] ^ a_ext | unsafe pa[4] ^ a_ext | unsafe pa[5] ^ a_ext | unsafe pa[6] ^ a_ext | unsafe pa[7] ^ a_ext | unsafe pa[8] ^ a_ext;
    let b_hi2 = unsafe pb[2] ^ b_ext | unsafe pb[3] ^ b_ext | unsafe pb[4] ^ b_ext | unsafe pb[5] ^ b_ext | unsafe pb[6] ^ b_ext | unsafe pb[7] ^ b_ext | unsafe pb[8] ^ b_ext;
    let a_hi = a_hi2 | unsafe pa[1] ^ a_ext;
    let b_hi = b_hi2 | unsafe pb[1] ^ b_ext;
    let a0_raw = unsafe pa[0];
    let b0_raw = unsafe pb[0];
    if a_hi == 0 && a_ext == 0 {
        if a0_raw == 0 {
            return Some(BigInt::zero());
        }
        if a0_raw == 1 {
            return Some(*b);
        }
        if b_hi == 0 && b_ext == 0 {
            if b0_raw == 0 {
                return Some(BigInt::zero());
            }
            let (p0, p1) = mul64_wide(a0_raw, b0_raw);
            let mut out = BigInt::zero();
            let pr = ((&mut out) as *mut BigInt) as *mut u64;
            unsafe pr[0] = p0;
            unsafe pr[1] = p1;
            return Some(out);
        }
    } else if b_hi == 0 && b_ext == 0 {
        if b0_raw == 0 {
            return Some(BigInt::zero());
        }
        if b0_raw == 1 {
            return Some(*a);
        }
    }
    if a_hi == 0 && b_hi == 0 {
        let as0 = (a0_raw as i64 >> 63) as u64;
        let bs0 = (b0_raw as i64 >> 63) as u64;
        if as0 == a_ext && bs0 == b_ext {
            let ma = if a_ext != 0 {
                0u64.wrapping_sub(a0_raw)
            } else {
                a0_raw
            };
            let mb = if b_ext != 0 {
                0u64.wrapping_sub(b0_raw)
            } else {
                b0_raw
            };
            let (u0, u1) = mul64_wide(ma, mb);
            let neg = a_ext != b_ext && (u0 | u1) != 0;
            let r0 = if neg {
                0u64.wrapping_sub(u0)
            } else {
                u0
            };
            let r1 = if neg {
                0u64.wrapping_sub(u1).wrapping_sub((u0 != 0) as u64)
            } else {
                u1
            };
            let mut out = BigInt::zero();
            let pr = ((&mut out) as *mut BigInt) as *mut u64;
            unsafe pr[0] = r0;
            unsafe pr[1] = r1;
            if neg {
                unsafe pr[2] = u64::MAX;
                unsafe pr[3] = u64::MAX;
                unsafe pr[4] = u64::MAX;
                unsafe pr[5] = u64::MAX;
                unsafe pr[6] = u64::MAX;
                unsafe pr[7] = u64::MAX;
                unsafe pr[8] = u64::MAX;
            }
            return Some(out);
        }
    }
    let a1_raw = unsafe pa[1];
    let b1_raw = unsafe pb[1];
    if a_hi2 == 0 && b_hi2 == 0 && (a_ext == 0 || (a0_raw | a1_raw) != 0) && (b_ext == 0 || (b0_raw | b1_raw) != 0) {
        if a_ext == 0 && (a0_raw | a1_raw) == 0 || b_ext == 0 && (b0_raw | b1_raw) == 0 {
            return Some(BigInt::zero());
        }
        let ma0 = if a_ext != 0 {
            0u64.wrapping_sub(a0_raw)
        } else {
            a0_raw
        };
        let ma1 = if a_ext != 0 {
            0u64.wrapping_sub(a1_raw).wrapping_sub((a0_raw != 0) as u64)
        } else {
            a1_raw
        };
        let mb0 = if b_ext != 0 {
            0u64.wrapping_sub(b0_raw)
        } else {
            b0_raw
        };
        let mb1 = if b_ext != 0 {
            0u64.wrapping_sub(b1_raw).wrapping_sub((b0_raw != 0) as u64)
        } else {
            b1_raw
        };
        let (r0, p00h) = mul64_wide(ma0, mb0);
        let (p01l, p01h) = mul64_wide(ma0, mb1);
        let (p10l, p10h) = mul64_wide(ma1, mb0);
        let (p11l, p11h) = mul64_wide(ma1, mb1);
        let s1a = p00h.wrapping_add(p01l);
        let c1a = (s1a < p00h) as u64;
        let r1 = s1a.wrapping_add(p10l);
        let c1 = c1a.wrapping_add((r1 < s1a) as u64);
        let s2a = p01h.wrapping_add(p10h);
        let c2a = (s2a < p01h) as u64;
        let s2b = s2a.wrapping_add(p11l);
        let c2b = (s2b < s2a) as u64;
        let r2 = s2b.wrapping_add(c1);
        let c2 = c2a.wrapping_add(c2b).wrapping_add((r2 < s2b) as u64);
        let r3 = p11h.wrapping_add(c2);
        let mut out = BigInt::zero();
        let pr = ((&mut out) as *mut BigInt) as *mut u64;
        if a_ext != b_ext {
            let mut borrow: u64 = 0;
            let n0 = 0u64.wrapping_sub(r0);
            borrow = (r0 != 0) as u64;
            let n1 = 0u64.wrapping_sub(r1).wrapping_sub(borrow);
            borrow = (r1 != 0 || borrow != 0) as u64;
            let n2 = 0u64.wrapping_sub(r2).wrapping_sub(borrow);
            borrow = (r2 != 0 || borrow != 0) as u64;
            let n3 = 0u64.wrapping_sub(r3).wrapping_sub(borrow);
            borrow = (r3 != 0 || borrow != 0) as u64;
            let ext = 0u64.wrapping_sub(borrow);
            unsafe pr[0] = n0;
            unsafe pr[1] = n1;
            unsafe pr[2] = n2;
            unsafe pr[3] = n3;
            unsafe pr[4] = ext;
            unsafe pr[5] = ext;
            unsafe pr[6] = ext;
            unsafe pr[7] = ext;
            unsafe pr[8] = ext;
        } else {
            unsafe pr[0] = r0;
            unsafe pr[1] = r1;
            unsafe pr[2] = r2;
            unsafe pr[3] = r3;
        }
        return Some(out);
    }
    return big_mul_checked_wide(a, b, a_ext, b_ext);
}

@noinline
@cold
fn big_mul_checked_wide(a: &BigInt, b: &BigInt, a_ext: u64, b_ext: u64) Option<BigInt> {
    let pa = (a as *const BigInt) as *const u64;
    let pb = (b as *const BigInt) as *const u64;
    let aneg = a_ext != 0;
    let bneg = b_ext != 0;
    let neg = aneg != bneg;
    let mut ma: [u64; 9] = [0; 9];
    let mut na: usize = 0;
    if aneg {
        let mut borrow: u64 = 0;
        for i in 0..9usize {
            let x = unsafe pa[i];
            let s = 0u64.wrapping_sub(x).wrapping_sub(borrow);
            borrow = (x != 0 || borrow != 0) as u64;
            ma[i] = s;
            if s != 0 {
                na = i + 1;
            }
        }
    } else {
        for i in 0..9usize {
            let x = unsafe pa[i];
            ma[i] = x;
            if x != 0 {
                na = i + 1;
            }
        }
    }
    if na == 0 {
        return Some(BigInt::zero());
    }
    let mut mb: [u64; 9] = [0; 9];
    let mut nb: usize = 0;
    if bneg {
        let mut borrow: u64 = 0;
        for i in 0..9usize {
            let x = unsafe pb[i];
            let s = 0u64.wrapping_sub(x).wrapping_sub(borrow);
            borrow = (x != 0 || borrow != 0) as u64;
            mb[i] = s;
            if s != 0 {
                nb = i + 1;
            }
        }
    } else {
        for i in 0..9usize {
            let x = unsafe pb[i];
            mb[i] = x;
            if x != 0 {
                nb = i + 1;
            }
        }
    }
    if nb == 0 {
        return Some(BigInt::zero());
    }
    let mut out = BigInt::zero();
    let pr = ((&mut out) as *mut BigInt) as *mut u64;
    if na <= 2 && nb <= 2 {
        // <= 128-bit x <= 128-bit -> <= 256-bit: 4 widening products, cannot overflow 576 bits.
        let (r0, p00h) = mul64_wide(ma[0], mb[0]);
        let (p01l, p01h) = mul64_wide(ma[0], mb[1]);
        let (p10l, p10h) = mul64_wide(ma[1], mb[0]);
        let (p11l, p11h) = mul64_wide(ma[1], mb[1]);
        let s1a = p00h.wrapping_add(p01l);
        let c1a = (s1a < p00h) as u64;
        let r1 = s1a.wrapping_add(p10l);
        let c1 = c1a.wrapping_add((r1 < s1a) as u64);
        let s2a = p01h.wrapping_add(p10h);
        let c2a = (s2a < p01h) as u64;
        let s2b = s2a.wrapping_add(p11l);
        let c2b = (s2b < s2a) as u64;
        let r2 = s2b.wrapping_add(c1);
        let c2 = c2a.wrapping_add(c2b).wrapping_add((r2 < s2b) as u64);
        let r3 = p11h.wrapping_add(c2);
        if neg {
            let mut borrow: u64 = 0;
            let n0 = 0u64.wrapping_sub(r0);
            borrow = (r0 != 0) as u64;
            let n1 = 0u64.wrapping_sub(r1).wrapping_sub(borrow);
            borrow = (r1 != 0 || borrow != 0) as u64;
            let n2 = 0u64.wrapping_sub(r2).wrapping_sub(borrow);
            borrow = (r2 != 0 || borrow != 0) as u64;
            let n3 = 0u64.wrapping_sub(r3).wrapping_sub(borrow);
            borrow = (r3 != 0 || borrow != 0) as u64;
            let ext = 0u64.wrapping_sub(borrow);
            unsafe pr[0] = n0;
            unsafe pr[1] = n1;
            unsafe pr[2] = n2;
            unsafe pr[3] = n3;
            unsafe pr[4] = ext;
            unsafe pr[5] = ext;
            unsafe pr[6] = ext;
            unsafe pr[7] = ext;
            unsafe pr[8] = ext;
        } else {
            unsafe pr[0] = r0;
            unsafe pr[1] = r1;
            unsafe pr[2] = r2;
            unsafe pr[3] = r3;
        }
        return Some(out);
    }
    if na + nb > 10 {
        return None;
    }
    let mut r: [u64; 9] = [0; 9];
    for i in 0..na {
        let ai = ma[i];
        if ai == 0 {
            continue;
        }
        let mut carry: u64 = 0;
        for j in 0..nb {
            let k = i + j;
            let bj = mb[j];
            if k >= 9 {
                if bj != 0 {
                    return None;
                }
                continue;
            }
            let (plo, phi) = mul64_wide(ai, bj);
            let s1 = r[k].wrapping_add(plo);
            let c1 = (s1 < r[k]) as u64;
            let s2 = s1.wrapping_add(carry);
            let c2 = (s2 < s1) as u64;
            r[k] = s2;
            carry = phi.wrapping_add(c1).wrapping_add(c2);
        }
        if carry != 0 {
            let mut k2 = i + nb;
            let mut c2 = carry;
            while c2 != 0 {
                if k2 >= 9 {
                    return None;
                }
                let s2 = r[k2].wrapping_add(c2);
                c2 = (s2 < r[k2]) as u64;
                r[k2] = s2;
                k2 += 1;
            }
        }
    }
    if r[8] >> 63 != 0 {
        if !neg {
            return None;
        }
        let lo_or = r[0] | r[1] | r[2] | r[3] | r[4] | r[5] | r[6] | r[7];
        if r[8] != 1u64 << 63 || lo_or != 0 {
            return None;
        }
    }
    if neg {
        let mut borrow: u64 = 0;
        for i in 0..9usize {
            let x = r[i];
            let s = 0u64.wrapping_sub(x).wrapping_sub(borrow);
            borrow = (x != 0 || borrow != 0) as u64;
            unsafe pr[i] = s;
        }
    } else {
        for i in 0..9usize {
            unsafe pr[i] = r[i];
        }
    }
    return Some(out);
}

fn q_make_big(n0: BigInt, d0: BigInt, ovf: &mut LpOvf) Q {
    if n0.is_zero() {
        return q_int(Num::zero());
    }
    if !ovf.wide && (!fits256_w(&n0) || !fits256_w(&d0)) {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    if is_one_w(&d0) {
        return q_int(Num::from_big(n0));
    }
    let an = if n0.is_negative() {
        ck_w(BigInt::zero().checked_sub(&n0))
    } else {
        Some(n0)
    };
    let ad = if d0.is_negative() {
        ck_w(BigInt::zero().checked_sub(&d0))
    } else {
        Some(d0)
    };
    if an.is_none() || ad.is_none() {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    let anv = an.unwrap();
    let adv = ad.unwrap();
    let n_neg = n0.is_negative();
    let d_neg = d0.is_negative();
    let zb = if (adv.limb(0) & 1) != 0 {
        0usize
    } else {
        adv.trailing_zeros()
    };
    let mut nn = anv;
    let mut dd = adv;
    if zb != 0 {
        let za = if (anv.limb(0) & 1) != 0 {
            0usize
        } else {
            anv.trailing_zeros()
        };
        let sh = pick(za < zb, za, zb);
        if big_is_pow2_with_tz_nn(&adv, zb) {
            if sh != 0 {
                nn = big_shr_nn(&anv, sh);
                dd = big_shr_nn(&adv, sh);
            }
            if n_neg != d_neg {
                let neg = ck_w(BigInt::zero().checked_sub(&nn));
                if neg.is_none() {
                    ovf.hit = true;
                    return q_int(Num::zero());
                }
                nn = neg.unwrap();
            }
            return Q { n: Num::from_big(nn), d: Num::from_big(dd) };
        }
        if sh != 0 {
            nn = big_shr_nn(&anv, sh);
            dd = big_shr_nn(&adv, sh);
        }
    }
    // At least one of `nn`, `dd` is now odd, so `g` is guaranteed odd.
    let g = gcd_big(&nn, &dd);
    if !is_one_w(&g) {
        if fits_u64_w(&g) {
            let gd = g.limb(0);
            nn = big_div_u64_nn(&nn, gd);
            dd = big_div_u64_nn(&dd, gd);
        } else {
            nn = big_divexact_odd_nn(&nn, &g);
            dd = big_divexact_odd_nn(&dd, &g);
        }
    }
    if n_neg != d_neg {
        let a = ck_w(BigInt::zero().checked_sub(&nn));
        if a.is_none() {
            ovf.hit = true;
            return q_int(Num::zero());
        }
        nn = a.unwrap();
    }
    return Q { n: Num::from_big(nn), d: Num::from_big(dd) };
}

@always_inline
fn mul64_wide(a: u64, b: u64) (u64, u64) {
    let au = a as u128;
    let bu = b as u128;
    let p = au.wrapping_mul(&bu);
    return (p as u64, (p >> 64) as u64);
}

@always_inline
const fn i128_min() i128 {
    return (1u128 << 127) as i128;
}

@always_inline
const fn i128_add_ok(a: i128, b: i128) Option<i128> {
    let au = a as u128;
    let bu = b as u128;
    let alo = au as u64;
    let ahi = (au >> 64) as u64;
    let blo = bu as u64;
    let bhi = (bu >> 64) as u64;
    let lo = alo.wrapping_add(blo);
    let cy = (lo < alo) as u64;
    let hi = ahi.wrapping_add(bhi).wrapping_add(cy);
    if (~(ahi ^ bhi) & (ahi ^ hi)) >> 63 != 0 {
        return None;
    }
    return Some((lo as u128 | hi as u128 << 64) as i128);
}

@inline
fn i128_mul_ok(a: i128, b: i128) Option<i128> {
    let au = a as u128;
    let bu = b as u128;
    let alo = au as u64;
    let ahi = (au >> 64) as u64;
    let blo = bu as u64;
    let bhi = (bu >> 64) as u64;
    if (alo | ahi) == 0 || (blo | bhi) == 0 {
        return Some(0);
    }
    let aneg = ahi >> 63 != 0;
    let bneg = bhi >> 63 != 0;
    let neg = aneg != bneg;
    let (alo_a, ahi_a) = if aneg {
        (0u64.wrapping_sub(alo), 0u64.wrapping_sub(ahi).wrapping_sub((alo != 0) as u64))
    } else {
        (alo, ahi)
    };
    let (blo_a, bhi_a) = if bneg {
        (0u64.wrapping_sub(blo), 0u64.wrapping_sub(bhi).wrapping_sub((blo != 0) as u64))
    } else {
        (blo, bhi)
    };
    if ahi_a != 0 && bhi_a != 0 {
        return None;
    }
    let (plo, phi) = if ahi_a == 0 && bhi_a == 0 {
        mul64_wide(alo_a, blo_a)
    } else {
        let (hi_l, lo_l, s_l) = if ahi_a != 0 {
            (ahi_a, alo_a, blo_a)
        } else {
            (bhi_a, blo_a, alo_a)
        };
        let (lo_0, lo_1) = mul64_wide(lo_l, s_l);
        let (hi_w, hi_ov) = mul64_wide(hi_l, s_l);
        if hi_ov != 0 {
            return None;
        }
        let top = hi_w.wrapping_add(lo_1);
        if top < hi_w {
            return None;
        }
        (lo_0, top)
    };
    if phi >> 63 != 0 && !(neg && phi == 0x8000000000000000u64 && plo == 0) {
        return None;
    }
    let (rlo, rhi) = if neg {
        (0u64.wrapping_sub(plo), 0u64.wrapping_sub(phi).wrapping_sub((plo != 0) as u64))
    } else {
        (plo, phi)
    };
    return Some((rlo as u128 | rhi as u128 << 64) as i128);
}

fn q_make(n: Num, d: Num, ovf: &mut LpOvf) Q {
    if n.is_zero() {
        return q_int(Num::zero());
    }
    if d == Num::one() {
        return q_int(n);
    }
    if d == wide(-1) {
        switch ck(Num::zero().checked_sub(&n)) {
            Some(v) => {
                return q_int(v);
            },
            None => {
                ovf.hit = true;
                return q_int(Num::zero());
            },
        }
    }
    if fits64(&n) && fits64(&d) {
        if let Some(q) = q_make64(n.to_i64(), d.to_i64()) {
            return q;
        }
    }
    if fits64(&d) {
        let dv = d.to_i64();
        if dv > 0 {
            if let Some(nv) = n.to_i128_opt() {
                if nv != i128_min() {
                    let an = if nv < 0 {
                        0i128 - nv
                    } else {
                        nv
                    } as u128;
                    let du = dv as u64;
                    let g = gcd_u64((an % du) as u64, du);
                    if g == 1 {
                        return Q { n: n, d: d };
                    }
                    return Q { n: num_from_i128(nv / g as i64), d: wide(dv / g as i64) };
                }
            }
        }
    }
    return q_make_big(n.to_big(), d.to_big(), ovf);
}

fn q_bin_i(a: Num, b: Num, ovf: &mut LpOvf, mul: bool) Num {
    if fits64(&a) && fits64(&b) {
        let ai = a.to_i64();
        let bi = b.to_i64();
        let r = if mul {
            ai.checked_mul(bi)
        } else {
            ai.checked_add(bi)
        };
        if let Some(v) = r {
            return wide(v);
        }
        let v128 = if mul {
            ai as i128 * bi
        } else {
            ai as i128 + bi
        };
        return num_from_i128(v128);
    }
    if let Some(ai) = a.to_i128_opt() {
        if let Some(bi) = b.to_i128_opt() {
            let r = if mul {
                i128_mul_ok(ai, bi)
            } else {
                i128_add_ok(ai, bi)
            };
            if let Some(v) = r {
                return num_from_i128(v);
            }
        }
    }
    let r = if mul {
        a.checked_mul(&b)
    } else {
        a.checked_add(&b)
    };
    switch ck(r) {
        Some(v) => {
            if !ovf.wide && !v.is_inline() {
                let vb = v.to_big();
                if !fits256_w(&vb) {
                    ovf.hit = true;
                    return Num::zero();
                }
            }
            return v;
        },
        None => {
            ovf.hit = true;
            return Num::zero();
        },
    }
}

fn q_mul_i(a: Num, b: Num, ovf: &mut LpOvf) Num {
    return q_bin_i(a, b, ovf, true);
}

fn q_add_i(a: Num, b: Num, ovf: &mut LpOvf) Num {
    return q_bin_i(a, b, ovf, false);
}

fn q_add(x: Q, y: Q, ovf: &mut LpOvf) Q {
    if x.n.is_zero() {
        return y;
    }
    if y.n.is_zero() {
        return x;
    }
    if x.d == y.d {
        if x.d == Num::one() {
            let n = q_add_i(x.n, y.n, ovf);
            if ovf.hit {
                return q_int(Num::zero());
            }
            return q_int(n);
        }
        if fits64(&x.d) {
            let dv = x.d.to_i64();
            if dv > 0 {
                if let (Some(xn), Some(yn)) = (x.n.to_i128_opt(), y.n.to_i128_opt()) {
                    if let Some(nn) = i128_add_ok(xn, yn) {
                        if nn == 0 {
                            return q_int(Num::zero());
                        }
                        if nn != i128_min() {
                            let ann = if nn < 0 {
                                0i128 - nn
                            } else {
                                nn
                            } as u128;
                            let du = dv as u64;
                            let g = gcd_u64((ann % du) as u64, du);
                            if g == 1 {
                                return Q { n: num_from_i128(nn), d: x.d };
                            }
                            return Q { n: num_from_i128(nn / g as i64), d: wide(dv / g as i64) };
                        }
                    }
                }
            }
        }
        let n = q_add_i(x.n, y.n, ovf);
        if ovf.hit {
            return q_int(Num::zero());
        }
        return q_make(n, x.d, ovf);
    }
    if fits64(&x.n) && fits64(&x.d) && fits64(&y.n) && fits64(&y.d) {
        let (xn, xd, yn, yd) = (x.n.to_i64(), x.d.to_i64(), y.n.to_i64(), y.d.to_i64());
        if let Some(p1) = xn.checked_mul(yd) {
            if let Some(p2) = yn.checked_mul(xd) {
                if let Some(nn) = p1.checked_add(p2) {
                    if let Some(dd) = xd.checked_mul(yd) {
                        if let Some(q) = q_make64(nn, dd) {
                            return q;
                        }
                    }
                }
            }
        }
        if xd > 0 && yd > 0 {
            let g = gcd_u64(xd as u64, yd as u64);
            let (xd1, yd1) = if g == 1 {
                (xd, yd)
            } else {
                (xd / g as i64, yd / g as i64)
            };
            let mut nn = xn as i128 * yd1 + yn as i128 * xd1;
            if nn == 0 {
                return q_int(Num::zero());
            }
            let mut dd = xd as i128 * yd1;
            if g > 1 {
                let ann = if nn < 0 {
                    (0i128 - nn) as u128
                } else {
                    nn as u128
                };
                let g2 = gcd_u64((ann % g) as u64, g);
                if g2 > 1 {
                    let g2i = (g2 as i64) as i128;
                    nn = nn / g2i;
                    dd = dd / g2i;
                }
            }
            return Q { n: num_from_i128(nn), d: num_from_i128(dd) };
        }
    }
    if fits64(&x.d) && fits64(&y.d) {
        let xd = x.d.to_i64();
        let yd = y.d.to_i64();
        if xd > 0 && yd > 0 {
            if let Some(xn) = x.n.to_i128_opt() {
                if let Some(yn) = y.n.to_i128_opt() {
                    let g = gcd_u64(xd as u64, yd as u64);
                    let (xd1, yd1) = if g == 1 {
                        (xd, yd)
                    } else {
                        (xd / g as i64, yd / g as i64)
                    };
                    if let Some(p1) = i128_mul_ok(xn, yd1) {
                        if let Some(p2) = i128_mul_ok(yn, xd1) {
                            if let Some(mut nn) = i128_add_ok(p1, p2) {
                                if nn == 0 {
                                    return q_int(Num::zero());
                                }
                                if nn != i128_min() {
                                    let mut dd = xd as i128 * yd1;
                                    if g > 1 {
                                        let ann = if nn < 0 {
                                            0i128 - nn
                                        } else {
                                            nn
                                        } as u128;
                                        let g2 = gcd_u64((ann % g) as u64, g);
                                        if g2 > 1 {
                                            let g2i: i128 = g2 as i64;
                                            nn = nn / g2i;
                                            dd = dd / g2i;
                                        }
                                    }
                                    return Q { n: num_from_i128(nn), d: num_from_i128(dd) };
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let (xn, xd, yn, yd) = (x.n.to_big(), x.d.to_big(), y.n.to_big(), y.d.to_big());
    let p1 = ck_w(big_mul_checked(&xn, &yd));
    let p2 = ck_w(big_mul_checked(&yn, &xd));
    let dd = ck_w(big_mul_checked(&xd, &yd));
    if p1.is_none() || p2.is_none() || dd.is_none() {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    let p1v = p1.unwrap();
    let p2v = p2.unwrap();
    let ddv = dd.unwrap();
    if !ovf.wide && (!fits256_w(&p1v) || !fits256_w(&p2v) || !fits256_w(&ddv)) {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    let nn = ck_w(p1v.checked_add(&p2v));
    if nn.is_none() {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    return q_make_big(nn.unwrap(), ddv, ovf);
}

fn q_neg(x: Q, ovf: &mut LpOvf) Q {
    switch ck(Num::zero().checked_sub(&x.n)) {
        Some(v) => {
            return Q { n: v, d: x.d };
        },
        None => {
            ovf.hit = true;
            return q_int(Num::zero());
        },
    }
}

fn q_inv(x: Q, ovf: &mut LpOvf) Q {
    if !x.n.is_negative() {
        return Q { n: x.d, d: x.n };
    }
    let nn = ck(Num::zero().checked_sub(&x.d));
    let dd = ck(Num::zero().checked_sub(&x.n));
    if nn.is_none() || dd.is_none() {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    return Q { n: nn.unwrap(), d: dd.unwrap() };
}

fn q_sub(x: Q, y: Q, ovf: &mut LpOvf) Q {
    return q_add(x, q_neg(y, ovf), ovf);
}

fn q_mul(x: Q, y: Q, ovf: &mut LpOvf) Q {
    if x.n.is_zero() || y.n.is_zero() {
        return q_int(Num::zero());
    }
    if x.d == Num::one() && y.d == Num::one() {
        return q_int(q_mul_i(x.n, y.n, ovf));
    }
    if fits64(&x.n) && fits64(&x.d) && fits64(&y.n) && fits64(&y.d) {
        let (xn, xd, yn, yd) = (x.n.to_i64(), x.d.to_i64(), y.n.to_i64(), y.d.to_i64());
        if let Some(nn) = xn.checked_mul(yn) {
            if let Some(dd) = xd.checked_mul(yd) {
                if let Some(q) = q_make64(nn, dd) {
                    return q;
                }
            }
        }
        if xn != i64::MIN && yn != i64::MIN && xd > 0 && yd > 0 {
            let axn = pick(xn < 0, 0 - xn, xn) as u64;
            let ayn = pick(yn < 0, 0 - yn, yn) as u64;
            let g1 = gcd_u64(axn, yd as u64);
            let g2 = gcd_u64(ayn, xd as u64);
            let xn1 = if g1 == 1 {
                xn
            } else {
                xn / g1 as i64
            };
            let yd1 = if g1 == 1 {
                yd
            } else {
                yd / g1 as i64
            };
            let yn1 = if g2 == 1 {
                yn
            } else {
                yn / g2 as i64
            };
            let xd1 = if g2 == 1 {
                xd
            } else {
                xd / g2 as i64
            };
            return Q { n: num_from_i128(xn1 as i128 * yn1), d: num_from_i128(xd1 as i128 * yd1) };
        }
    }
    if fits64(&x.d) && fits64(&y.d) {
        let xd = x.d.to_i64();
        let yd = y.d.to_i64();
        if xd > 0 && yd > 0 {
            if let Some(xn) = x.n.to_i128_opt() {
                if let Some(yn) = y.n.to_i128_opt() {
                    if xn != i128_min() && yn != i128_min() {
                        let axn = if xn < 0 {
                            0i128 - xn
                        } else {
                            xn
                        } as u128;
                        let ayn = if yn < 0 {
                            0i128 - yn
                        } else {
                            yn
                        } as u128;
                        let ydu = yd as u64;
                        let xdu = xd as u64;
                        let g1 = gcd_u64((axn % ydu) as u64, ydu);
                        let g2 = gcd_u64((ayn % xdu) as u64, xdu);
                        let xn1 = if g1 == 1 {
                            xn
                        } else {
                            xn / g1 as i64
                        };
                        let yd1 = if g1 == 1 {
                            yd
                        } else {
                            yd / g1 as i64
                        };
                        let yn1 = if g2 == 1 {
                            yn
                        } else {
                            yn / g2 as i64
                        };
                        let xd1 = if g2 == 1 {
                            xd
                        } else {
                            xd / g2 as i64
                        };
                        if let Some(nn) = i128_mul_ok(xn1, yn1) {
                            return Q { n: num_from_i128(nn), d: num_from_i128(xd1 as i128 * yd1) };
                        }
                    }
                }
            }
        }
    }
    let (xn, xd, yn, yd) = (x.n.to_big(), x.d.to_big(), y.n.to_big(), y.d.to_big());
    let nn = ck_w(big_mul_checked(&xn, &yn));
    let dd = ck_w(big_mul_checked(&xd, &yd));
    if nn.is_none() || dd.is_none() {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    return q_make_big(nn.unwrap(), dd.unwrap(), ovf);
}

@inline
fn q_from_ann64(nn_neg: bool, a64: u64, dv: i64, d_orig: Num) Q {
    let du = dv as u64;
    let g = gcd_u64(a64, du);
    let q64 = if g == 1 {
        a64
    } else {
        a64 / g
    };
    let qn = if q64 <= i64::MAX as u64 {
        wide(pick(nn_neg, -(q64 as i64), q64 as i64))
    } else {
        let mut qi = i128::zero();
        qi.set_limb(0, q64);
        num_from_i128(
            if nn_neg {
                0i128 - qi
            } else {
                qi
            },
        )
    };
    let qd = if g == 1 {
        d_orig
    } else {
        wide(dv / g as i64)
    };
    return Q { n: qn, d: qd };
}

// Fused `acc + x * y` avoiding intermediate `big_intern` and `gcd_big` in `Lp::pivot_to`.
fn q_fma(acc: Q, x: Q, y: Q, ovf: &mut LpOvf) Q {
    if x.n.is_zero() || y.n.is_zero() {
        return acc;
    }
    if acc.n.is_zero() {
        return q_mul(x, y, ovf);
    }
    if x.d.raw == 2 {
        if x.n.raw == 2 {
            return q_add(acc, y, ovf);
        }
        if x.n.raw == 0xFFFFFFFFFFFFFFFEu64 {
            return q_sub(acc, y, ovf);
        }
    }
    if y.d.raw == 2 {
        if y.n.raw == 2 {
            return q_add(acc, x, ovf);
        }
        if y.n.raw == 0xFFFFFFFFFFFFFFFEu64 {
            return q_sub(acc, x, ovf);
        }
    }
    // All-integer fast path (`d == 1`).
    if acc.d.raw == 2 && x.d.raw == 2 && y.d.raw == 2 {
        if let (Some(an), Some(xn), Some(yn)) = (acc.n.to_i128_opt(), x.n.to_i128_opt(), y.n.to_i128_opt()) {
            if let Some(p) = i128_mul_ok(xn, yn) {
                if let Some(s) = i128_add_ok(an, p) {
                    return q_int(num_from_i128(s));
                }
            }
        }
        let xn = x.n.to_big();
        let yn = y.n.to_big();
        let p = ck_w(big_mul_checked(&xn, &yn));
        if p.is_none() {
            ovf.hit = true;
            return q_int(Num::zero());
        }
        let pv = p.unwrap();
        if !ovf.wide && !fits256_w(&pv) {
            ovf.hit = true;
            return q_int(Num::zero());
        }
        let an = acc.n.to_big();
        let s = ck_w(an.checked_add(&pv));
        if s.is_none() {
            ovf.hit = true;
            return q_int(Num::zero());
        }
        let sv = s.unwrap();
        if !ovf.wide && !fits256_w(&sv) {
            ovf.hit = true;
            return q_int(Num::zero());
        }
        return q_int(Num::from_big(sv));
    }
    // Equal-denominator fast path when one factor is integer (`acc.d == x.d * y.d`): avoids
    // squaring `acc.d` and reduces directly against `acc.d` with 1 multiply instead of 4.
    if x.d.raw == 2 && acc.d.raw == y.d.raw || y.d.raw == 2 && acc.d.raw == x.d.raw {
        if fits64(&acc.d) {
            let dv = acc.d.to_i64();
            if dv > 0 {
                if let (Some(an), Some(xn), Some(yn)) = (acc.n.to_i128_opt(), x.n.to_i128_opt(), y.n.to_i128_opt()) {
                    if let Some(p) = i128_mul_ok(xn, yn) {
                        if let Some(nn) = i128_add_ok(an, p) {
                            if nn == 0 {
                                return q_int(Num::zero());
                            }
                            if nn != i128_min() {
                                let ann = if nn < 0 {
                                    0i128 - nn
                                } else {
                                    nn
                                } as u128;
                                let du = dv as u64;
                                if ann.limb(1) == 0 {
                                    return q_from_ann64(nn < 0, ann.limb(0), dv, acc.d);
                                }
                                let g = gcd_u64((ann % du) as u64, du);
                                if g == 1 {
                                    return Q { n: num_from_i128(nn), d: acc.d };
                                }
                                return Q { n: num_from_i128(nn / g as i64), d: wide(dv / g as i64) };
                            }
                        }
                    }
                }
            }
        }
        let (xn, yn) = (x.n.to_big(), y.n.to_big());
        if let Some(pn) = ck_w(big_mul_checked(&xn, &yn)) {
            let an = acc.n.to_big();
            if let Some(nn) = ck_w(an.checked_add(&pn)) {
                let ad = acc.d.to_big();
                if ovf.wide || fits256_w(&nn) && fits256_w(&ad) {
                    return q_make_big(nn, ad, ovf);
                }
            }
        }
    }
    // Small-denominator fast path: fuse when `x * y` fits `i64`/`i128` without interning.
    if fits64(&acc.d) && fits64(&x.d) && fits64(&y.d) {
        let ad = acc.d.to_i64();
        let xd = x.d.to_i64();
        let yd = y.d.to_i64();
        if ad > 0 && xd > 0 && yd > 0 {
            if let (Some(an), Some(xn), Some(yn)) = (acc.n.to_i128_opt(), x.n.to_i128_opt(), y.n.to_i128_opt()) {
                if let Some(p) = i128_mul_ok(xn, yn) {
                    if let Some(pd64) = xd.checked_mul(yd) {
                        if ad == 1 || ad == pd64 {
                            let nn_opt: Option<i128> = if ad == 1 {
                                if let Some(t1) = i128_mul_ok(an, pd64) {
                                    i128_add_ok(t1, p)
                                } else {
                                    None
                                }
                            } else {
                                i128_add_ok(an, p)
                            };
                            if let Some(nn) = nn_opt {
                                if nn == 0 {
                                    return q_int(Num::zero());
                                }
                                if nn != i128_min() {
                                    let ann = if nn < 0 {
                                        0i128 - nn
                                    } else {
                                        nn
                                    } as u128;
                                    let pdu = pd64 as u64;
                                    if ann.limb(1) == 0 {
                                        return q_from_ann64(nn < 0, ann.limb(0), pd64, wide(pd64));
                                    }
                                    let g = gcd_u64((ann % pdu) as u64, pdu);
                                    if g == 1 {
                                        return Q { n: num_from_i128(nn), d: wide(pd64) };
                                    }
                                    return Q { n: num_from_i128(nn / g as i64), d: wide(pd64 / g as i64) };
                                }
                            }
                        } else if let Some(dd64) = ad.checked_mul(pd64) {
                            if let Some(t1) = i128_mul_ok(an, pd64) {
                                if let Some(t2) = i128_mul_ok(p, ad) {
                                    if let Some(nn) = i128_add_ok(t1, t2) {
                                        if nn == 0 {
                                            return q_int(Num::zero());
                                        }
                                        if nn != i128_min() {
                                            let ann = if nn < 0 {
                                                0i128 - nn
                                            } else {
                                                nn
                                            } as u128;
                                            let ddu = dd64 as u64;
                                            if ann.limb(1) == 0 {
                                                return q_from_ann64(nn < 0, ann.limb(0), dd64, wide(dd64));
                                            }
                                            let g = gcd_u64((ann % ddu) as u64, ddu);
                                            if g == 1 {
                                                return Q { n: num_from_i128(nn), d: wide(dd64) };
                                            }
                                            return Q { n: num_from_i128(nn / g as i64), d: wide(dd64 / g as i64) };
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Unreduced BigInt fusion (zero intermediate `big_intern`/`gcd_big`); fall back if unreduced product overflows.
    let (xn, yn) = (x.n.to_big(), y.n.to_big());
    let pd_opt = if x.d.raw == 2 {
        Some(y.d.to_big())
    } else if y.d.raw == 2 {
        Some(x.d.to_big())
    } else {
        let (xd, yd) = (x.d.to_big(), y.d.to_big());
        ck_w(big_mul_checked(&xd, &yd))
    };
    if let (Some(pn), Some(pd)) = (ck_w(big_mul_checked(&xn, &yn)), pd_opt) {
        let an = acc.n.to_big();
        if acc.d.raw == 2 {
            if let Some(t1) = ck_w(big_mul_checked(&an, &pd)) {
                if let Some(nn) = ck_w(t1.checked_add(&pn)) {
                    if ovf.wide || fits256_w(&nn) && fits256_w(&pd) {
                        return q_make_big(nn, pd, ovf);
                    }
                }
            }
        } else {
            let ad = acc.d.to_big();
            if ad == pd {
                if let Some(nn) = ck_w(an.checked_add(&pn)) {
                    if ovf.wide || fits256_w(&nn) && fits256_w(&pd) {
                        return q_make_big(nn, pd, ovf);
                    }
                }
            } else if let (Some(t1), Some(t2), Some(dd)) = (
                ck_w(big_mul_checked(&an, &pd)),
                ck_w(big_mul_checked(&pn, &ad)),
                ck_w(big_mul_checked(&ad, &pd))
            ) {
                if let Some(nn) = ck_w(t1.checked_add(&t2)) {
                    if ovf.wide || fits256_w(&nn) && fits256_w(&dd) {
                        return q_make_big(nn, dd, ovf);
                    }
                }
            }
        }
    }
    return q_add(acc, q_mul(x, y, ovf), ovf);
}

// `x / y`, `y` not 0.
fn q_div(x: Q, y: Q, ovf: &mut LpOvf) Q {
    if x.n.is_zero() {
        return q_int(Num::zero());
    }
    if fits64(&x.n) && fits64(&x.d) && fits64(&y.n) && fits64(&y.d) {
        let (xn, xd, yn, yd) = (x.n.to_i64(), x.d.to_i64(), y.n.to_i64(), y.d.to_i64());
        if let Some(nn) = xn.checked_mul(yd) {
            if let Some(dd) = xd.checked_mul(yn) {
                if let Some(q) = q_make64(nn, dd) {
                    return q;
                }
            }
        }
        if xn != i64::MIN && yn != i64::MIN && xd > 0 && yd > 0 && yn != 0 {
            let axn = pick(xn < 0, 0 - xn, xn) as u64;
            let ayn = pick(yn < 0, 0 - yn, yn) as u64;
            let g1 = gcd_u64(axn, ayn);
            let g2 = gcd_u64(yd as u64, xd as u64);
            let xn1 = if g1 == 1 {
                xn
            } else {
                xn / g1 as i64
            };
            let ayn1 = if g1 == 1 {
                ayn
            } else {
                ayn / g1
            };
            let yd1 = if g2 == 1 {
                yd
            } else {
                yd / g2 as i64
            };
            let xd1 = if g2 == 1 {
                xd
            } else {
                xd / g2 as i64
            };
            let mut nn = xn1 as i128 * yd1;
            if yn < 0 {
                nn = 0i128 - nn;
            }
            let dd = xd1 as i128 * ayn1 as i64;
            return Q { n: num_from_i128(nn), d: num_from_i128(dd) };
        }
    }
    if fits64(&x.d) && fits64(&y.d) && fits64(&y.n) {
        let xd = x.d.to_i64();
        let yd = y.d.to_i64();
        let yn = y.n.to_i64();
        if xd > 0 && yd > 0 && yn != 0 && yn != i64::MIN {
            if let Some(xn) = x.n.to_i128_opt() {
                if xn != i128_min() {
                    let axn = if xn < 0 {
                        0i128 - xn
                    } else {
                        xn
                    } as u128;
                    let ayn = pick(yn < 0, 0 - yn, yn) as u64;
                    let g1 = gcd_u64((axn % ayn) as u64, ayn);
                    let g2 = gcd_u64(yd as u64, xd as u64);
                    let xn1 = if g1 == 1 {
                        xn
                    } else {
                        xn / g1 as i64
                    };
                    let ayn1 = if g1 == 1 {
                        ayn
                    } else {
                        ayn / g1
                    };
                    let yd1 = if g2 == 1 {
                        yd
                    } else {
                        yd / g2 as i64
                    };
                    let xd1 = if g2 == 1 {
                        xd
                    } else {
                        xd / g2 as i64
                    };
                    if let Some(nn0) = i128_mul_ok(xn1, yd1) {
                        if nn0 != i128_min() {
                            let nn = if yn < 0 {
                                0i128 - nn0
                            } else {
                                nn0
                            };
                            let dd = xd1 as i128 * ayn1 as i64;
                            return Q { n: num_from_i128(nn), d: num_from_i128(dd) };
                        }
                    }
                }
            }
        }
    }
    let (xn, xd, yn, yd) = (x.n.to_big(), x.d.to_big(), y.n.to_big(), y.d.to_big());
    let nn = ck_w(big_mul_checked(&xn, &yd));
    let dd = ck_w(big_mul_checked(&xd, &yn));
    if nn.is_none() || dd.is_none() {
        ovf.hit = true;
        return q_int(Num::zero());
    }
    return q_make_big(nn.unwrap(), dd.unwrap(), ovf);
}

fn q_lt(x: Q, y: Q, ovf: &mut LpOvf) bool {
    if x.d == y.d {
        return x.n.lt(y.n);
    }
    if fits64(&x.n) && fits64(&x.d) && fits64(&y.n) && fits64(&y.d) {
        return x.n.to_i64() as i128 * y.d.to_i64() < y.n.to_i64() as i128 * x.d.to_i64();
    }
    if fits64(&x.d) && fits64(&y.d) {
        if let Some(xn) = x.n.to_i128_opt() {
            if let Some(yn) = y.n.to_i128_opt() {
                if let Some(p1) = i128_mul_ok(xn, y.d.to_i64()) {
                    if let Some(p2) = i128_mul_ok(yn, x.d.to_i64()) {
                        return p1 < p2;
                    }
                }
            }
        }
    }
    let (xn, xd, yn, yd) = (x.n.to_big(), x.d.to_big(), y.n.to_big(), y.d.to_big());
    let p1 = ck_w(xn.checked_mul(&yd));
    let p2 = ck_w(yn.checked_mul(&xd));
    if p1.is_none() || p2.is_none() {
        ovf.hit = true;
        return false;
    }
    let p1v = p1.unwrap();
    let p2v = p2.unwrap();
    if !ovf.wide && (!fits256_w(&p1v) || !fits256_w(&p2v)) {
        ovf.hit = true;
        return false;
    }
    return p1v < p2v;
}

fn q_lt_int(x: Q, k: Num, ovf: &mut LpOvf) bool {
    if x.d == Num::one() {
        return x.n.lt(k);
    }
    if fits64(&x.n) && fits64(&x.d) && fits64(&k) {
        return x.n.to_i64() as i128 < k.to_i64() as i128 * x.d.to_i64();
    }
    if fits64(&x.d) {
        if let Some(xn) = x.n.to_i128_opt() {
            if let Some(kv) = k.to_i128_opt() {
                if let Some(p) = i128_mul_ok(kv, x.d.to_i64()) {
                    return xn < p;
                }
            }
        }
    }
    let kb = k.to_big();
    let xd = x.d.to_big();
    let p = ck_w(big_mul_checked(&kb, &xd));
    if p.is_none() {
        ovf.hit = true;
        return false;
    }
    let pv = p.unwrap();
    if !ovf.wide && !fits256_w(&pv) {
        ovf.hit = true;
        return false;
    }
    return x.n.to_big() < pv;
}

fn int_lt_q(k: Num, x: Q, ovf: &mut LpOvf) bool {
    if x.d == Num::one() {
        return k.lt(x.n);
    }
    if fits64(&x.n) && fits64(&x.d) && fits64(&k) {
        return k.to_i64() as i128 * x.d.to_i64() < x.n.to_i64();
    }
    if fits64(&x.d) {
        if let Some(xn) = x.n.to_i128_opt() {
            if let Some(kv) = k.to_i128_opt() {
                if let Some(p) = i128_mul_ok(kv, x.d.to_i64()) {
                    return p < xn;
                }
            }
        }
    }
    let kb = k.to_big();
    let xd = x.d.to_big();
    let p = ck_w(big_mul_checked(&kb, &xd));
    if p.is_none() {
        ovf.hit = true;
        return false;
    }
    let pv = p.unwrap();
    if !ovf.wide && !fits256_w(&pv) {
        ovf.hit = true;
        return false;
    }
    return pv < x.n.to_big();
}

// ---- the simplex ---------------------------------------------------------------------------------

// A row of the simplex: `sum(c * atom) + k <= 0` (terms [start, start + len) of `Solver.lpool`), and
// the row of the proof it stands for.
struct LRow {
    k: Num,
    start: u32,
    len: u32,
    r: RowRef,
}

// An equality of the elimination: `sum(c * atom) + k == 0` (terms [start, start + len) of
// `Solver.epool`), as the two rows `pos` (`... <= 0`) and `neg` (its negation `<= 0`).
struct ERow {
    k: Num,
    start: u32,
    len: u32,
    pos: RowRef,
    neg: RowRef,
}

// A multiplier of a row in a conflict, before it is made an integer.
struct QMult {
    q: Q,
    r: RowRef,
}

// The outcomes of `Lp::check` and of a branch and bound.
const L_FEAS: u8 = 0;
const L_CONFLICT: u8 = 1;
const L_ABORT: u8 = 2;

// A simplex in the bounded-variable form. The variables are the atoms [0, na) and one slack per row
// [na, nv), the slack the row's linear form, bounded above by the row's constant. Each tableau row
// expresses its basic variable as a sum over the nonbasic ones; a nonbasic variable sits within its
// bounds, a basic one may not, and `check` pivots until each one does or a row proves that it cannot.
struct Lp {
    na: usize,
    nv: usize,
    nr: usize,
    atom: Vector<u32>,
    ix: HybridU32Map, // atom term -> variable
    lo: Vector<Num>,
    hi: Vector<Num>,
    has_lo: Vector<bool>,
    has_hi: Vector<bool>,
    lo_r: Vector<RowRef>,
    hi_r: Vector<RowRef>,
    val: Vector<Q>,
    row_of: Vector<u32>, // a variable's tableau row, NONE when it is nonbasic
    var_of: Vector<u32>, // a tableau row's basic variable
    rows: Vector<Vector<Cell>>, // each tableau row's nonzero cells, by variable; [nr, len) spare
    scratch: Vector<Cell>, // the row a pivot builds
    acc: Vector<Q>, // reusable accumulator for `add_row`
    col_bits: Vector<u64>, // column-major row-occurrence bitmatrix: `col_stride` words per var
    col_stride: usize,
    expl: Vector<QMult>, // the last conflict
    diff_head: Vector<u32>,
    diff_edges: Vector<DiffEdge>,
    diff_dist: Vector<i64>,
    diff_pred_v: Vector<u32>,
    diff_pred_e: Vector<u32>,
    diff_cnt: Vector<u32>,
    diff_inq: Vector<u8>,
    diff_q: Vector<u32>,
    diff_skip_lo: Vector<u32>,
    diff_skip_hi: Vector<u32>,
    diff_has_lo: Vector<u8>,
    diff_has_hi: Vector<u8>,
    diff_lo: Vector<i64>,
    diff_hi: Vector<i64>,
    diff_lo_r: Vector<RowRef>,
    diff_hi_r: Vector<RowRef>,
    ovf: LpOvf,
    ovf_seen: bool, // a load since `Solver::implies` began ran out of bits
    big: bool, // a load or a row since `Solver::lemma_found` began was over the tableau's bound
    pivots: u32,
}

const NO_ROW: RowRef = RowRef { i: NONE, kind: RW_IN };

// Directed edge `u -> to` of weight `w` encoding `x_to - x_u <= w` in the `i64` difference-logic fast path.
@derive(Copy)
struct DiffEdge {
    to: u32,
    next: u32,
    w: i64,
    r: RowRef,
}

// A nonzero cell of a tableau row: its variable and coefficient.
struct Cell {
    j: u32,
    q: Q,
}

extend Lp {
    const fn new() Lp {
        return Lp { ix: HybridU32Map::new() };
    }

    fn shrink(self: &mut Self) {
        const KEEP: usize = 16384;
        const VA_CAP: usize = 8 * 1024 * 1024;
        self.na = 0;
        self.nv = 0;
        self.nr = 0;
        self.col_stride = 0;
        self.ix.clear_keeping(4096);
        if self.rows.len() > 512 {
            self.rows.truncate(512);
        }
        for r in 0..self.rows.len() {
            if self.rows.at(r).capacity() > 512 {
                *self.rows.index_mut(r) = Vector::<Cell>::new();
            } else {
                self.rows.index_mut(r).clear_copy();
            }
        }
        vec_decommit_keep(&mut self.atom, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.has_lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.has_hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lo_r, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.hi_r, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.val, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.row_of, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.var_of, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.scratch, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.acc, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.col_bits, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.expl, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_head, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_edges, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_dist, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_pred_v, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_pred_e, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_cnt, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_inq, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_q, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_skip_lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_skip_hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_has_lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_has_hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_lo, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_hi, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_lo_r, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.diff_hi_r, KEEP, VA_CAP);
    }

    @always_inline
    fn diff_add_edge(self: &mut Self, from: u32, to: u32, w: i64, r: RowRef) {
        let ei = self.diff_edges.len() as u32;
        let next = self.diff_head[from as usize];
        self.diff_edges.push(DiffEdge { to: to, next: next, w: w, r: r });
        self.diff_head.set(from as usize, ei);
    }

    // Pure-`i64` difference-logic fast path (FIFO SPFA with immediate 1-var bound conflict check
    // and predecessor-chain cycle detection) for systems where every row has
    // 0, 1, or 2 terms with unit opposite coefficients (`x - y <= k`, `x <= k`, `-x <= k`) and
    // inline `i64` constants. Returns:
    // - `L_CONFLICT` with an exact `Q = 1` Farkas cycle certificate in `self.expl`,
    // - `L_FEAS` with an exact integer model in `self.val[0..self.na]` satisfying all bounds, or
    // - `L_ABORT` when any row is non-difference or any intermediate value overflows `i64`
    //   (caller then escalates cleanly to full `Num`/`Q` Simplex).
    pub(package) fn try_diff_i64(
        self: &mut Self,
        tm: &Terms,
        rows: &Vector<LRow>,
        pool: &Vector<LinTerm>,
        warm: &Map<u32, Num>,
        from_warm: bool,
    ) u8 {
        const RAW_ONE: u64 = 2u64;
        const RAW_NEG_ONE: u64 = (-2i64) as u64;
        let nr = rows.len();
        if nr > 4096 {
            return L_ABORT;
        }
        // Fast structural check before touching any map or graph buffers.
        for r in 0..nr {
            let x = rows[r];
            if x.len > 2 || (x.k.raw & 1) != 0 {
                return L_ABORT;
            }
            if x.len == 1 {
                let c0 = pool[x.start as usize].c.raw;
                if c0 != RAW_ONE && c0 != RAW_NEG_ONE {
                    return L_ABORT;
                }
            } else if x.len == 2 {
                let c0 = pool[x.start as usize].c.raw;
                let c1 = pool[x.start as usize + 1].c.raw;
                if !(c0 == RAW_ONE && c1 == RAW_NEG_ONE || c0 == RAW_NEG_ONE && c1 == RAW_ONE) {
                    return L_ABORT;
                }
            }
        }
        self.atom.clear_copy();
        self.ix.clear();
        for j in 0..pool.len() {
            let t = pool[j].atom;
            let (_, added) = self.ix.get_or_insert(t, self.atom.len() as u32);
            if added {
                self.atom.push(t);
                if self.atom.len() > 2048 {
                    return L_ABORT;
                }
            }
        }
        let na = self.atom.len();
        let z = na as u32;
        let nv = na + 1;
        vec_simd_fill_u32(&mut self.diff_head, nv, NONE);
        self.diff_edges.clear_copy();
        self.diff_skip_lo.clear_copy();
        self.diff_skip_hi.clear_copy();
        if self.diff_dist.len() < nv {
            self.diff_dist.resize_default(nv);
        }
        self.diff_dist.set(na, 0);
        vec_simd_fill_u8(&mut self.diff_has_lo, na, 0);
        vec_simd_fill_u8(&mut self.diff_has_hi, na, 0);
        if self.diff_lo.len() < na {
            self.diff_lo.resize_default(na);
            self.diff_hi.resize_default(na);
            let empty_r = RowRef { i: 0, kind: 0 };
            self.diff_lo_r.reserve(na - self.diff_lo_r.len());
            self.diff_hi_r.reserve(na - self.diff_hi_r.len());
            while self.diff_lo_r.len() < na {
                self.diff_lo_r.push(empty_r);
                self.diff_hi_r.push(empty_r);
            }
        }
        let q1 = q_int(Num::one());
        // Add atom type bounds (`RW_LO`: `0 - x <= -lo`, `RW_HI`: `x - 0 <= hi`) in negated-potential
        // form `y = -x` (`u -> v` with weight `w` encodes `x_u - x_v <= w`, i.e. `y_v - y_u <= w`),
        // tracking tightest 1-variable bounds for immediate 2-row conflict certification.
        for j in 0..na {
            let t = self.atom[j];
            let (lo, hi) = tm.atom_bounds(t);
            let mut has_l = false;
            let mut li: i64 = 0;
            if let Some(l) = lo {
                if (l.raw & 1) == 0 {
                    has_l = true;
                    li = l.to_i64_inline();
                    let lr = RowRef { i: t, kind: RW_LO };
                    self.diff_has_lo.set(j, 1);
                    self.diff_lo.set(j, li);
                    self.diff_lo_r.set(j, lr);
                    self.diff_add_edge(z, j as u32, -li, lr);
                } else {
                    self.diff_skip_lo.push(j as u32);
                }
            }
            let mut has_h = false;
            let mut hi_i: i64 = 0;
            if let Some(h) = hi {
                if (h.raw & 1) == 0 {
                    has_h = true;
                    hi_i = h.to_i64_inline();
                    let hr = RowRef { i: t, kind: RW_HI };
                    self.diff_has_hi.set(j, 1);
                    self.diff_hi.set(j, hi_i);
                    self.diff_hi_r.set(j, hr);
                    self.diff_add_edge(j as u32, z, hi_i, hr);
                } else {
                    self.diff_skip_hi.push(j as u32);
                }
            }
            if has_l && has_h && li > hi_i {
                self.na = na;
                self.nr = 0;
                self.nv = na;
                self.expl.clear_copy();
                self.expl.push(QMult { r: self.diff_lo_r[j], q: q1 });
                self.expl.push(QMult { r: self.diff_hi_r[j], q: q1 });
                self.ovf_seen = self.ovf_seen || self.ovf.hit;
                self.ovf.hit = false;
                self.pivots = 0;
                return L_CONFLICT;
            }
            let mut w0: i64 = 0;
            if from_warm {
                if let Some(wx) = warm.get(&t) {
                    if (wx.raw & 1) == 0 {
                        w0 = wx.to_i64_inline();
                    } else {
                        return L_ABORT;
                    }
                }
            }
            if has_l && w0 < li {
                w0 = li;
            }
            if has_h && w0 > hi_i {
                w0 = hi_i;
            }
            self.diff_dist.set(j, -w0);
        }
        // Add difference rows (`sum c_i * x_i + k <= 0` => `sum c_i * x_i <= -k`).
        // Check 0-term and 1-term bound contradictions immediately in row order so minimal
        // 1- or 2-row cores are always found before any multi-hop SPFA cycle.
        for r in 0..nr {
            let x = rows[r];
            let w = -x.k.to_i64_inline();
            if x.len == 0 {
                if w < 0 {
                    self.na = na;
                    self.nr = 0;
                    self.nv = na;
                    self.expl.clear_copy();
                    self.expl.push(QMult { r: x.r, q: q1 });
                    self.ovf_seen = self.ovf_seen || self.ovf.hit;
                    self.ovf.hit = false;
                    self.pivots = 0;
                    return L_CONFLICT;
                }
                continue;
            }
            if x.len == 1 {
                let e0 = pool[x.start as usize];
                let va = *self.ix.get(&e0.atom).unwrap();
                let vi = va as usize;
                if e0.c.raw == RAW_ONE {
                    // x_a <= w
                    if self.diff_has_lo[vi] != 0 && self.diff_lo[vi] > w {
                        self.na = na;
                        self.nr = 0;
                        self.nv = na;
                        self.expl.clear_copy();
                        self.expl.push(QMult { r: self.diff_lo_r[vi], q: q1 });
                        self.expl.push(QMult { r: x.r, q: q1 });
                        self.ovf_seen = self.ovf_seen || self.ovf.hit;
                        self.ovf.hit = false;
                        self.pivots = 0;
                        return L_CONFLICT;
                    }
                    if self.diff_has_hi[vi] == 0 || w < self.diff_hi[vi] {
                        self.diff_has_hi.set(vi, 1);
                        self.diff_hi.set(vi, w);
                        self.diff_hi_r.set(vi, x.r);
                    }
                    self.diff_add_edge(va, z, w, x.r);
                    if w != i64::MIN && -w > self.diff_dist[vi] {
                        self.diff_dist.set(vi, -w);
                    }
                } else {
                    // -x_a <= w  =>  x_a >= -w
                    let lb = -w;
                    if self.diff_has_hi[vi] != 0 && lb > self.diff_hi[vi] {
                        self.na = na;
                        self.nr = 0;
                        self.nv = na;
                        self.expl.clear_copy();
                        self.expl.push(QMult { r: x.r, q: q1 });
                        self.expl.push(QMult { r: self.diff_hi_r[vi], q: q1 });
                        self.ovf_seen = self.ovf_seen || self.ovf.hit;
                        self.ovf.hit = false;
                        self.pivots = 0;
                        return L_CONFLICT;
                    }
                    if self.diff_has_lo[vi] == 0 || lb > self.diff_lo[vi] {
                        self.diff_has_lo.set(vi, 1);
                        self.diff_lo.set(vi, lb);
                        self.diff_lo_r.set(vi, x.r);
                    }
                    self.diff_add_edge(z, va, w, x.r);
                    if w < self.diff_dist[vi] {
                        self.diff_dist.set(vi, w);
                    }
                }
                continue;
            }
            let e0 = pool[x.start as usize];
            let e1 = pool[x.start as usize + 1];
            let va = *self.ix.get(&e0.atom).unwrap();
            let vb = *self.ix.get(&e1.atom).unwrap();
            if va == vb {
                if w < 0 {
                    self.na = na;
                    self.nr = 0;
                    self.nv = na;
                    self.expl.clear_copy();
                    self.expl.push(QMult { r: x.r, q: q1 });
                    self.ovf_seen = self.ovf_seen || self.ovf.hit;
                    self.ovf.hit = false;
                    self.pivots = 0;
                    return L_CONFLICT;
                }
                continue;
            }
            if e0.c.raw == RAW_ONE {
                // x_a - x_b <= w  =>  edge a -> b of weight w
                self.diff_add_edge(va, vb, w, x.r);
            } else {
                // x_b - x_a <= w  =>  edge b -> a of weight w
                self.diff_add_edge(vb, va, w, x.r);
            }
        }
        // FIFO SPFA with immediate predecessor-chain cycle check so shortest-hop contradictions
        // are certified on first wrap-around (avoiding value-biased SLF cycles and multi-round overflow).
        let qcap = nv + 1;
        vec_simd_fill_u32(&mut self.diff_pred_v, nv, NONE);
        vec_simd_fill_u32(&mut self.diff_pred_e, nv, NONE);
        vec_simd_fill_u32(&mut self.diff_cnt, nv, 0);
        vec_simd_fill_u8(&mut self.diff_inq, nv, 0);
        if self.diff_q.len() < qcap {
            vec_grow_zero_u32(&mut self.diff_q, qcap);
        }
        let mut qh: usize = 0;
        let mut qt: usize = 0;
        for u in 0..nv {
            if self.diff_head[u] != NONE {
                self.diff_inq.set(u, 1);
                self.diff_q.set(qt, u as u32);
                qt += 1;
            }
        }
        let max_pops = (nv * 16).max(256).min(16384);
        let max_edges = self.diff_edges.len();
        for _step in 0..max_pops {
            if qh == qt {
                break;
            }
            let u = self.diff_q[qh] as usize;
            qh = pick(qh + 1 == qcap, 0usize, qh + 1);
            self.diff_inq.set(u, 0);
            let du = self.diff_dist[u];
            let mut ei = self.diff_head[u];
            for _e in 0..max_edges {
                if ei == NONE {
                    break;
                }
                let ed = self.diff_edges[ei as usize];
                let v = ed.to as usize;
                let cand = switch du.checked_add(ed.w) {
                    Some(val) => val,
                    None => {
                        return L_ABORT;
                    },
                };
                if cand < self.diff_dist[v] {
                    self.diff_dist.set(v, cand);
                    self.diff_pred_v.set(v, u as u32);
                    self.diff_pred_e.set(v, ei);
                    let cv = self.diff_cnt[v] + 1;
                    self.diff_cnt.set(v, cv);
                    // Detect a cycle immediately by checking if `v` appears on `u`'s predecessor chain
                    // (bounded walk up to `nv` when `cv >= 2` or `u == v`).
                    let mut hit_cycle = u == v || cv >= nv as u32;
                    if !hit_cycle && cv >= 2 {
                        let mut walk = u;
                        let max_walk = nv.min(16);
                        for _w in 0..max_walk {
                            let pv = self.diff_pred_v[walk];
                            if pv == NONE {
                                break;
                            }
                            if pv as usize == v {
                                hit_cycle = true;
                                break;
                            }
                            walk = pv as usize;
                        }
                    }
                    if hit_cycle {
                        let mut cur = v;
                        if cv >= nv as u32 {
                            for _b in 0..nv {
                                let pv = self.diff_pred_v[cur];
                                if pv == NONE {
                                    return L_ABORT;
                                }
                                cur = pv as usize;
                            }
                        }
                        let start = cur;
                        self.expl.clear_copy();
                        let mut cyc_sum: i128 = 0;
                        let mut cyc_ok = false;
                        for _c in 0..nv + 1 {
                            let pe = self.diff_pred_e[cur];
                            let pv = self.diff_pred_v[cur];
                            if pe == NONE || pv == NONE {
                                break;
                            }
                            let ced = self.diff_edges[pe as usize];
                            cyc_sum += ced.w;
                            self.expl.push(QMult { r: ced.r, q: q1 });
                            cur = pv as usize;
                            if cur == start {
                                cyc_ok = true;
                                break;
                            }
                        }
                        if !cyc_ok || cyc_sum >= 0 {
                            return L_ABORT;
                        }
                        self.na = na;
                        self.nr = 0;
                        self.nv = na;
                        self.ovf_seen = self.ovf_seen || self.ovf.hit;
                        self.ovf.hit = false;
                        self.pivots = 0;
                        return L_CONFLICT;
                    }
                    if self.diff_inq[v] == 0 {
                        self.diff_inq.set(v, 1);
                        self.diff_q.set(qt, v as u32);
                        qt = pick(qt + 1 == qcap, 0usize, qt + 1);
                    }
                }
                ei = ed.next;
            }
        }
        if qh != qt {
            return L_ABORT;
        }
        // Feasible: shift by virtual zero node `z` (`x_j = y_z - y_j`) to extract an exact integer model.
        let dz = self.diff_dist[na];
        self.val.clear_copy();
        for j in 0..na {
            let vj = switch dz.checked_sub(self.diff_dist[j]) {
                Some(val) => val,
                None => {
                    return L_ABORT;
                },
            };
            self.val.push(q_int(Num::from_i64(vj)));
        }
        // Verify any skipped non-inline atom bounds (`u64::MAX`, `i64::MIN`, etc.).
        for k in 0..self.diff_skip_lo.len() {
            let idx = self.diff_skip_lo[k] as usize;
            if let Some(lb) = tm.low(self.atom[idx]) {
                if self.val[idx].n < lb {
                    return L_ABORT;
                }
            }
        }
        for k in 0..self.diff_skip_hi.len() {
            let idx = self.diff_skip_hi[k] as usize;
            if let Some(hb) = tm.high(self.atom[idx]) {
                if hb < self.val[idx].n {
                    return L_ABORT;
                }
            }
        }
        self.na = na;
        self.nr = 0;
        self.nv = na;
        self.ovf_seen = self.ovf_seen || self.ovf.hit;
        self.ovf.hit = false;
        self.pivots = 0;
        return L_FEAS;
    }

    // Set up the rows `rows` (terms in `pool`), each atom as near 0 as its bounds allow, or with
    // `from_warm` at its value in `warm` within them (an earlier integer model: the rows it held hold
    // again, and only the others take pivots). False when the tableau is over its bound.
    fn load(
        self: &mut Self,
        tm: &Terms,
        rows: &Vector<LRow>,
        pool: &Vector<LinTerm>,
        warm: &Map<u32, Num>,
        from_warm: bool,
    ) bool {
        self.atom.clear_copy();
        self.ix.clear();
        let plen = pool.len();
        if self.diff_cnt.len() < plen {
            self.diff_cnt.resize_default(plen);
        }
        self.ix.ensure_fast(tm.ts.len());
        let flen = self.ix.fast_len();
        let fptr = self.ix.fast_mut_ptr();
        let fnow = self.ix.stamp_now();
        let poolp = pool.as_ptr();
        let vidp = self.diff_cnt.as_mut_ptr();
        for j in 0..plen {
            let t = unsafe poolp[j].atom;
            let tu = t as usize;
            let vid = if likely(tu < flen) {
                let sl = unsafe (fptr + tu);
                if unsafe (*sl).stamp == fnow {
                    unsafe (*sl).val
                } else {
                    let id = self.atom.len() as u32;
                    unsafe (*sl).stamp = fnow;
                    unsafe (*sl).val = id;
                    self.atom.push(t);
                    id
                }
            } else {
                let (id, added) = self.ix.get_or_insert_ovf(t, self.atom.len() as u32);
                if added {
                    self.atom.push(t);
                }
                id
            };
            unsafe vidp[j] = vid;
        }
        self.na = self.atom.len();
        self.ix.set_len(self.na);
        self.nr = rows.len();
        self.nv = self.na + self.nr;
        if unlikely(self.nr * self.nv > LP_CELLS_MAX) {
            self.big = true;
            return false;
        }
        self.ovf_seen = self.ovf_seen || self.ovf.hit;
        self.ovf.hit = false;
        self.pivots = 0;
        let nv = self.nv;
        let nr = self.nr;
        let na = self.na;
        let z = Num::zero();
        let qz = q_int(z);
        if self.lo.len() < nv {
            self.lo.resize_default(nv);
        } else {
            self.lo.truncate_copy(nv);
        }
        if self.hi.len() < nv {
            self.hi.resize_default(nv);
        } else {
            self.hi.truncate_copy(nv);
        }
        if self.has_lo.len() < nv {
            self.has_lo.resize_default(nv);
        }
        if self.has_hi.len() < nv {
            self.has_hi.resize_default(nv);
        }
        if self.lo_r.len() < nv {
            self.lo_r.assign_fill(nv, NO_ROW);
        } else {
            self.lo_r.truncate_copy(nv);
        }
        if self.hi_r.len() < nv {
            self.hi_r.assign_fill(nv, NO_ROW);
        } else {
            self.hi_r.truncate_copy(nv);
        }
        if self.val.len() < nv {
            self.val.assign_fill(nv, qz);
        } else {
            self.val.truncate_copy(nv);
        }
        if self.row_of.len() < nv {
            self.row_of.resize_default(nv);
        }
        if self.var_of.len() < nr {
            self.var_of.resize_default(nr);
        }
        self.col_stride = (nr + 63) / 64;
        if self.col_stride == 0 {
            self.col_stride = 1;
        }
        vec_simd_fill_u64(&mut self.col_bits, nv * self.col_stride, 0);
        let lop = self.lo.as_mut_ptr();
        let hip = self.hi.as_mut_ptr();
        let hlop = self.has_lo.as_mut_ptr();
        let hhip = self.has_hi.as_mut_ptr();
        let lorp = self.lo_r.as_mut_ptr();
        let hirp = self.hi_r.as_mut_ptr();
        let valp = self.val.as_mut_ptr();
        let rofp = self.row_of.as_mut_ptr();
        let vofp = self.var_of.as_mut_ptr();
        let atomp = self.atom.as_ptr();
        let use_warm = from_warm && warm.len() != 0;
        for j in 0..na {
            let t = unsafe atomp[j];
            let (lo, hi) = tm.atom_bounds(t);
            let l = lo.unwrap_or(z);
            let h = hi.unwrap_or(z);
            unsafe lop[j] = l;
            unsafe hip[j] = h;
            unsafe hlop[j] = lo.is_some();
            unsafe hhip[j] = hi.is_some();
            let mut w = z;
            if use_warm {
                if let Some(x) = warm.get(&t) {
                    w = *x;
                }
            }
            let v = if lo.is_some() && w < l {
                l
            } else if hi.is_some() && h < w {
                h
            } else {
                w
            };
            unsafe valp[j] = q_int(v);
            unsafe lorp[j] = RowRef { i: t, kind: RW_LO };
            unsafe hirp[j] = RowRef { i: t, kind: RW_HI };
            unsafe rofp[j] = NONE;
        }
        let vid_rd = self.diff_cnt.as_ptr();
        let rowp = rows.as_ptr();
        let cbp = self.col_bits.as_mut_ptr();
        let stride = self.col_stride;
        for r in 0..nr {
            let x = unsafe rowp[r];
            let ri = na + r;
            unsafe lop[ri] = z;
            unsafe hip[ri] = if (x.k.raw & 1) == 0 && x.k.raw != 0x8000000000000000u64 {
                Num { raw: 0u64.wrapping_sub(x.k.raw) }
            } else {
                z - x.k
            };
            unsafe hlop[ri] = false;
            unsafe hhip[ri] = true;
            unsafe lorp[ri] = NO_ROW;
            unsafe hirp[ri] = x.r;
            unsafe rofp[ri] = r as u32;
            unsafe vofp[r] = ri as u32;
            self.spare_row(r);
            let rlen = x.len as usize;
            let row = self.rows.index_mut(r);
            if row.capacity() < rlen {
                row.reserve(rlen);
            }
            let r_word = r >> 6;
            let r_mask = 1u64 << (r & 63) as u64;
            let mut s = z;
            let j_start = x.start as usize;
            let j_end = j_start + rlen;
            for j in j_start..j_end {
                let e = unsafe poolp[j];
                let v = (unsafe vid_rd[j]) as usize;
                let cell = Cell { j: v as u32, q: q_int(e.c) };
                let rn = row.len();
                let rp = row.as_mut_ptr();
                if likely(rn == 0 || (unsafe rp[rn - 1].j) as usize < v) {
                    row.push(cell);
                } else {
                    let mut k = rn;
                    while k > 0 && (unsafe rp[k - 1].j) as usize >= v {
                        k -= 1;
                    }
                    if k < rn && (unsafe rp[k].j) as usize == v {
                        unsafe rp[k] = cell;
                    } else {
                        row.push(cell);
                        let rp2 = row.as_mut_ptr();
                        let mut m = rn;
                        while m > k {
                            unsafe rp2[m] = unsafe rp2[m - 1];
                            m -= 1;
                        }
                        unsafe rp2[k] = cell;
                    }
                }
                unsafe cbp[v * stride + r_word] |= r_mask;
                let vv = unsafe valp[v].n;
                if vv.raw != 0 {
                    let mut fast_s = false;
                    if (e.c.raw & 1) == 0 && (vv.raw & 1) == 0 && (s.raw & 1) == 0 {
                        if let Some(prod) = (e.c.raw as i64).checked_mul(vv.to_i64_inline()) {
                            if let Some(sum) = (s.raw as i64).checked_add(prod) {
                                s = Num { raw: sum as u64 };
                                fast_s = true;
                            }
                        }
                    }
                    if !fast_s {
                        s = q_add_i(s, q_mul_i(e.c, vv, &mut self.ovf), &mut self.ovf);
                    }
                }
            }
            unsafe valp[ri] = q_int(s);
        }
        return !self.ovf.hit;
    }

    @always_inline
    const fn col_set(self: &mut Self, r: usize, j: usize) {
        let idx = j * self.col_stride + (r >> 6);
        unsafe self.col_bits.as_mut_ptr()[idx] |= 1u64 << (r & 63) as u64;
    }

    @always_inline
    const fn col_clear(self: &mut Self, r: usize, j: usize) {
        let idx = j * self.col_stride + (r >> 6);
        unsafe self.col_bits.as_mut_ptr()[idx] &= ~(1u64 << (r & 63) as u64);
    }

    @noinline
    fn grow_col_stride(self: &mut Self, new_stride: usize) {
        let old_stride = self.col_stride;
        let mut nb = Vector::<u64>::new();
        vec_simd_fill_u64(&mut nb, self.nv * new_stride, 0);
        for j in 0..self.nv {
            for w in 0..old_stride {
                nb.set(j * new_stride + w, self.col_bits[j * old_stride + w]);
            }
        }
        self.col_bits = nb;
        self.col_stride = new_stride;
    }

    // Row `r` empty, from the spare rows when one is left.
    fn spare_row(self: &mut Self, r: usize) {
        if r < self.rows.len() {
            self.rows.index_mut(r).clear_copy();
        } else {
            self.rows.push(Vector::<Cell>::new());
        }
    }

    // The coefficient of variable `j` in row `r`: 0 where the row has no cell for it.
    const fn at(self: &Self, r: usize, j: usize) Q {
        let row = self.rows.at(r);
        let (mut lo, mut hi) = (0usize, row.len());
        while lo < hi {
            let mid = (lo + hi) / 2;
            let c = row.at(mid);
            if c.j as usize < j {
                lo = mid + 1;
            } else if c.j as usize > j {
                hi = mid;
            } else {
                return c.q;
            }
        }
        return q_int(Num::zero());
    }

    fn below(self: &mut Self, j: usize) bool {
        return self.has_lo[j] && q_lt_int(self.val[j], self.lo[j], &mut self.ovf);
    }

    fn above(self: &mut Self, j: usize) bool {
        return self.has_hi[j] && int_lt_q(self.hi[j], self.val[j], &mut self.ovf);
    }

    // Bland's rule scan: find the smallest basic variable out of its bounds.
    @noinline
    fn find_violated(self: &mut Self) (u32, bool) {
        let mut b = NONE;
        let mut low = false;
        let nr = self.nr.min(self.var_of.len());
        let nv = self.val.len().min(self.lo.len()).min(self.hi.len()).min(self.has_lo.len()).min(self.has_hi.len());
        let vop = self.var_of.index_range(0..nr);
        let val_p = self.val.index_range(0..nv);
        let lo_p = self.lo.index_range(0..nv);
        let hi_p = self.hi.index_range(0..nv);
        let hlo_p = self.has_lo.index_range(0..nv);
        let hhi_p = self.has_hi.index_range(0..nv);
        for ri in 0..nr {
            let v = vop[ri];
            if v < b {
                let vi = v as usize;
                if unlikely(vi >= nv) {
                    continue;
                }
                let q = val_p[vi];
                let lo = lo_p[vi];
                let hi = hi_p[vi];
                if likely(q.d.raw == 2 && ((q.n.raw | lo.raw | hi.raw) & 1) == 0) {
                    let vn = q.n.raw as i64;
                    if vn < lo.raw as i64 && hlo_p[vi] {
                        b = v;
                        low = true;
                    } else if vn > hi.raw as i64 && hhi_p[vi] {
                        b = v;
                        low = false;
                    }
                } else if hlo_p[vi] && q_lt_int(q, lo, &mut self.ovf) {
                    b = v;
                    low = true;
                } else if hhi_p[vi] && int_lt_q(hi, q, &mut self.ovf) {
                    b = v;
                    low = false;
                }
            }
        }
        return (b, low);
    }

    // Pivot until every basic variable is within its bounds (L_FEAS), a row shows that one cannot be
    // (L_CONFLICT, its rows in `expl`), or `budget` pivots or B bits run out (L_ABORT).
    fn check(self: &mut Self, budget: u32) u8 {
        for _p in 0..budget {
            if unlikely(self.ovf.hit) {
                return L_ABORT;
            }
            let (b, low) = self.find_violated();
            if b == NONE {
                return pick(self.ovf.hit, L_ABORT, L_FEAS);
            }
            let r = self.row_of[b as usize] as usize;
            let mut enter = NONE;
            let mut enter_a = q_int(Num::zero());
            for k in 0..self.rows.at(r).len() {
                let cell = *self.rows.at(r).at(k);
                let (j, a) = (cell.j as usize, cell.q);
                if self.row_of[j] != NONE || a.n.is_zero() {
                    continue;
                }
                let up = a.n.is_negative() != low;
                let room = if up {
                    !self.has_hi[j] || q_lt_int(self.val[j], self.hi[j], &mut self.ovf)
                } else {
                    !self.has_lo[j] || int_lt_q(self.lo[j], self.val[j], &mut self.ovf)
                };
                if room {
                    enter = j as u32;
                    enter_a = a;
                    break;
                }
            }
            if enter == NONE {
                self.explain(r, b as usize, low);
                return pick(self.ovf.hit, L_ABORT, L_CONFLICT);
            }
            let target = q_int(
                if low {
                    self.lo[b as usize]
                } else {
                    self.hi[b as usize]
                },
            );
            self.pivot_to(r, enter as usize, enter_a, target);
            self.pivots += 1;
        }
        return L_ABORT;
    }

    // The conflict of row `r`, whose basic variable `b` is below (`low`) or above its bound while each
    // nonbasic variable of the row sits at the bound that keeps it there: that bound of `b` with
    // multiplier 1, and the bound of each such variable with the absolute value of its coefficient.
    // Their sum cancels every atom (the row is an identity) and leaves the gap, above 0.
    fn explain(self: &mut Self, r: usize, b: usize, low: bool) {
        self.expl.clear_copy();
        self.expl.push(
            QMult {
                q: q_int(Num::one()),
                r: if low {
                    self.lo_r[b]
                } else {
                    self.hi_r[b]
                },
            },
        );
        for k in 0..self.rows.at(r).len() {
            let cell = *self.rows.at(r).at(k);
            let (j, a) = (cell.j as usize, cell.q);
            if self.row_of[j] != NONE || a.n.is_zero() {
                continue;
            }
            let pos = !a.n.is_negative();
            let m = if pos {
                a
            } else {
                q_neg(a, &mut self.ovf)
            };
            // Below: a positive coefficient holds `j` at its upper bound; above: at its lower one.
            self.expl.push(
                QMult {
                    q: m,
                    r: if pos == low {
                        self.hi_r[j]
                    } else {
                        self.lo_r[j]
                    },
                },
            );
        }
    }

    // 2-wide SIMD scaling of pivot row `old` by `-inv` into `self.scratch`, inserting `b: inv`.
    @noinline
    fn scale_pivot_row(self: &mut Self, r: usize, j: usize, b: usize, inv: Q, old: &Vector<Cell>) {
        self.scratch.clear_copy();
        let mut put_b = false;
        let inv_inline_unit = inv.d.raw == 2 && (inv.n.raw & 1) == 0 && inv.n.raw != 1u64 << 63;
        let neg_inv2 = Simd::<i64, 2>::splat(pick(inv_inline_unit, -inv.n.to_i64_inline(), 0i64));
        let one64_2 = Simd::<u64, 2>::splat(1);
        let two64_2 = Simd::<u64, 2>::splat(2);
        let old_len = old.len();
        let oldp = old.as_ptr();
        self.scratch.reserve(old_len + 1);
        let mut k: usize = 0;
        while k < old_len {
            if inv_inline_unit && k + 2 <= old_len {
                let c0 = unsafe oldp[k];
                let c1 = unsafe oldp[k + 1];
                if c0.j as usize != j && c1.j as usize != j && !c0.q.n.is_zero() && !c1.q.n.is_zero() {
                    let ns = Simd::<u64, 2>::from_array([c0.q.n.raw, c1.q.n.raw]);
                    let ds = Simd::<u64, 2>::from_array([c0.q.d.raw, c1.q.d.raw]);
                    if simd::reduce_or(ds ^ two64_2 | ns & one64_2) == 0 {
                        let (prod, ovf_m) = ns.bitcast::<i64, 2>().checked_mul(neg_inv2);
                        if ovf_m.to_bits() == 0 {
                            if !put_b && c0.j as usize > b {
                                self.scratch.push(Cell { j: b as u32, q: inv });
                                put_b = true;
                            }
                            let p0 = prod[0] as u64;
                            if p0 != 0 {
                                self.scratch.push(Cell { j: c0.j, q: Q { n: Num { raw: p0 }, d: Num::one() } });
                            } else {
                                self.col_clear(r, c0.j as usize);
                            }
                            if !put_b && c1.j as usize > b {
                                self.scratch.push(Cell { j: b as u32, q: inv });
                                put_b = true;
                            }
                            let p1 = prod[1] as u64;
                            if p1 != 0 {
                                self.scratch.push(Cell { j: c1.j, q: Q { n: Num { raw: p1 }, d: Num::one() } });
                            } else {
                                self.col_clear(r, c1.j as usize);
                            }
                            k += 2;
                            continue;
                        }
                    }
                }
            }
            let c = unsafe oldp[k];
            k += 1;
            if c.j as usize == j || c.q.n.is_zero() {
                continue;
            }
            if !put_b && c.j as usize > b {
                self.scratch.push(Cell { j: b as u32, q: inv });
                put_b = true;
            }
            let nv = q_neg(q_mul(c.q, inv, &mut self.ovf), &mut self.ovf);
            if !nv.n.is_zero() {
                self.scratch.push(Cell { j: c.j, q: nv });
            } else {
                self.col_clear(r, c.j as usize);
            }
        }
        if !put_b {
            self.scratch.push(Cell { j: b as u32, q: inv });
        }
    }

    // Set basic variable of row `r` to `v` through nonbasic `j`, then swap them.
    fn pivot_to(self: &mut Self, r: usize, j: usize, a: Q, v: Q) {
        let b = self.var_of[r] as usize;
        let diff = q_sub(v, self.val[b], &mut self.ovf);
        let (theta, inv) = if a.d.raw == 2 && a.n.raw == 2 {
            (diff, a)
        } else if a.d.raw == 2 && a.n.raw == 0xFFFFFFFFFFFFFFFEu64 {
            (q_neg(diff, &mut self.ovf), a)
        } else {
            (q_div(diff, a, &mut self.ovf), q_inv(a, &mut self.ovf))
        };
        self.val.set(b, v);
        self.val.set(j, q_add(self.val[j], theta, &mut self.ovf));
        // b = a * x_j + sum c_k x_k, so x_j = b / a - sum (c_k / a) x_k.
        self.col_clear(r, j);
        self.col_set(r, b);
        let old = replace(self.rows.index_mut(r), Vector::<Cell>::new());
        self.scale_pivot_row(r, j, b, inv, &old);
        let pr = replace(&mut self.scratch, old);
        let pp = pr.as_ptr();
        let plen = pr.len();
        // Single pass over column `j`'s occurrence bitmatrix: update `val` and eliminate `j` together.
        let one = Num::one();
        let theta_zero = theta.n.is_zero();
        let theta_inline = theta.d.raw == 2 && (theta.n.raw & 1) == 0;
        let ti = pick(theta_inline, theta.n.to_i64_inline(), 0i64);
        let base = j * self.col_stride;
        let stride = self.col_stride;
        let mut w: usize = 0;
        while w < stride {
            let cbs = self.col_bits.as_slice();
            let cb_len = cbs.len();
            let bw = base.wrapping_add(w);
            if stride - w >= 2 && likely(bw <= cb_len && cb_len - bw >= 2) {
                if simd::reduce_or(simd::load::<u64, 2>(cbs, bw)) == 0 {
                    w += 2;
                    continue;
                }
            }
            let mut bits = if likely(bw < cb_len) {
                cbs[bw]
            } else {
                0u64
            };
            for _b in 0..64 {
                if bits == 0 {
                    break;
                }
                let tz = bits.trailing_zeros();
                bits &= bits - 1;
                let r2 = (w << 6) + tz;
                if r2 == r || r2 >= self.nr {
                    continue;
                }
                let c = self.at(r2, j);
                self.col_clear(r2, j);
                if c.n.is_zero() {
                    continue;
                }
                let c_inline = c.d.raw == 2 && (c.n.raw & 1) == 0;
                let ci = pick(c_inline, c.n.to_i64_inline(), 0i64);
                if !theta_zero {
                    let vw = (unsafe self.var_of.as_ptr()[r2]) as usize;
                    let cur_v = unsafe self.val.as_ptr()[vw];
                    let mut val_fast = false;
                    if c_inline && theta_inline && cur_v.d.raw == 2 && (cur_v.n.raw & 1) == 0 {
                        if let Some(prod) = (c.n.raw as i64).checked_mul(ti) {
                            if let Some(sum) = (cur_v.n.raw as i64).checked_add(prod) {
                                unsafe self.val.as_mut_ptr()[vw] = Q { n: Num { raw: sum as u64 }, d: one };
                                val_fast = true;
                            }
                        }
                    }
                    if !val_fast {
                        self.val.set(vw, q_fma(cur_v, c, theta, &mut self.ovf));
                    }
                }
                let cur = replace(self.rows.index_mut(r2), Vector::<Cell>::new());
                let cp = cur.as_ptr();
                let clen = cur.len();
                let max_out = clen + plen;
                let zero_cell = Cell { j: 0, q: Q { n: Num::zero(), d: one } };
                if self.scratch.len() < max_out {
                    self.scratch.reserve(max_out - self.scratch.len());
                    while self.scratch.len() < max_out {
                        self.scratch.push(zero_cell);
                    }
                }
                let sp = self.scratch.as_mut_ptr();
                let mut sn: usize = 0;
                let cbp_m = self.col_bits.as_mut_ptr();
                let r2_word = r2 >> 6;
                let r2_mask = 1u64 << (r2 & 63) as u64;
                let (mut p, mut q) = (0usize, 0usize);
                while p < clen && q < plen {
                    let cj = unsafe cp[p].j;
                    if cj == j as u32 {
                        p += 1;
                        continue;
                    }
                    let pj = unsafe pp[q].j;
                    if cj < pj {
                        unsafe sp[sn] = unsafe cp[p];
                        sn += 1;
                        p += 1;
                    } else if pj < cj {
                        let prq = unsafe pp[q].q;
                        q += 1;
                        let mut nv = Q { n: Num::zero(), d: one };
                        let mut fast_ok = false;
                        if c_inline && prq.d.raw == 2 && (prq.n.raw & 1) == 0 {
                            if let Some(prod) = (prq.n.raw as i64).checked_mul(ci) {
                                nv = Q { n: Num { raw: prod as u64 }, d: one };
                                fast_ok = true;
                            }
                        }
                        if !fast_ok {
                            nv = q_mul(c, prq, &mut self.ovf);
                        }
                        if !nv.n.is_zero() {
                            unsafe sp[sn] = Cell { j: pj, q: nv };
                            sn += 1;
                            unsafe cbp_m[pj as usize * stride + r2_word] |= r2_mask;
                        }
                    } else {
                        let curp = unsafe cp[p].q;
                        let prq = unsafe pp[q].q;
                        p += 1;
                        q += 1;
                        let mut nv = Q { n: Num::zero(), d: one };
                        let mut fast_ok = false;
                        if c_inline && curp.d.raw == 2 && (curp.n.raw & 1) == 0 && prq.d.raw == 2 && (prq.n.raw & 1) == 0 {
                            if let Some(prod) = (prq.n.raw as i64).checked_mul(ci) {
                                if let Some(sum) = (curp.n.raw as i64).checked_add(prod) {
                                    nv = Q { n: Num { raw: sum as u64 }, d: one };
                                    fast_ok = true;
                                }
                            }
                        }
                        if !fast_ok {
                            nv = q_fma(curp, c, prq, &mut self.ovf);
                        }
                        if !nv.n.is_zero() {
                            unsafe sp[sn] = Cell { j: cj, q: nv };
                            sn += 1;
                        } else {
                            unsafe cbp_m[cj as usize * stride + r2_word] &= ~r2_mask;
                        }
                    }
                }
                while p < clen {
                    let cell = unsafe cp[p];
                    p += 1;
                    if cell.j != j as u32 {
                        unsafe sp[sn] = cell;
                        sn += 1;
                    }
                }
                while q < plen {
                    let pj = unsafe pp[q].j;
                    let prq = unsafe pp[q].q;
                    q += 1;
                    let mut nv = Q { n: Num::zero(), d: one };
                    let mut fast_ok = false;
                    if c_inline && prq.d.raw == 2 && (prq.n.raw & 1) == 0 {
                        if let Some(prod) = (prq.n.raw as i64).checked_mul(ci) {
                            nv = Q { n: Num { raw: prod as u64 }, d: one };
                            fast_ok = true;
                        }
                    }
                    if !fast_ok {
                        nv = q_mul(c, prq, &mut self.ovf);
                    }
                    if !nv.n.is_zero() {
                        unsafe sp[sn] = Cell { j: pj, q: nv };
                        sn += 1;
                        unsafe cbp_m[pj as usize * stride + r2_word] |= r2_mask;
                    }
                }
                self.scratch.truncate_copy(sn);
                let next_row = replace(&mut self.scratch, cur);
                let _ = replace(self.rows.index_mut(r2), next_row);
            }
            w += 1;
        }
        let _ = replace(self.rows.index_mut(r), pr);
        self.var_of.set(r, j as u32);
        self.row_of.set(j, r as u32);
        self.row_of.set(b, NONE);
    }

    // Slow rational/BigInt fallback for one basic-variable update in `shift_inline`.
    @noinline
    fn shift_one_slow(self: &mut Self, vwi: usize, c: Q, d: Q) {
        self.val.set(vwi, q_fma(self.val[vwi], c, d, &mut self.ovf));
    }

    // Leaf 2-wide SIMD update of a pair of inline-integer basic variables (`val += c * di`).
    // Inline-integer fast path for `Lp::shift`.
    @noinline
    fn shift_inline(self: &mut Self, j: usize, d: Q, di: i64) {
        let base = j * self.col_stride;
        let stride = self.col_stride;
        let mut w: usize = 0;
        while w < stride {
            if w + 2 <= stride {
                if simd::reduce_or(simd::load::<u64, 2>(&self.col_bits, base + w)) == 0 {
                    w += 2;
                    continue;
                }
            }
            let mut bits = self.col_bits[base + w];
            for _b in 0..64 {
                if bits == 0 {
                    break;
                }
                let tz = bits.trailing_zeros();
                bits &= bits - 1;
                let r = (w << 6) + tz;
                if r >= self.nr {
                    continue;
                }
                let c = self.at(r, j);
                if c.n.is_zero() {
                    continue;
                }
                let vw = self.var_of[r] as usize;
                let cur = self.val[vw];
                if likely(c.d.raw == 2 && cur.d.raw == 2 && ((c.n.raw | cur.n.raw) & 1) == 0) {
                    if let Some(prod) = (c.n.raw as i64).checked_mul(di) {
                        if let Some(sum) = (cur.n.raw as i64).checked_add(prod) {
                            self.val[vw] = Q { n: Num { raw: sum as u64 }, d: Num::one() };
                            continue;
                        }
                    }
                }
                self.shift_one_slow(vw, c, d);
            }
            w += 1;
        }
    }

    // Move nonbasic `j` to `v`, and the basic variables with it.
    fn shift(self: &mut Self, j: usize, v: Q) {
        let d = q_sub(v, self.val[j], &mut self.ovf);
        if likely(d.d.raw == 2 && (d.n.raw & 1) == 0) {
            self.shift_inline(j, d, d.n.to_i64_inline());
            self.val.set(j, v);
            return;
        }
        let base = j * self.col_stride;
        let stride = self.col_stride;
        let mut w: usize = 0;
        while w < stride {
            if w + 2 <= stride {
                if simd::reduce_or(simd::load::<u64, 2>(&self.col_bits, base + w)) == 0 {
                    w += 2;
                    continue;
                }
            }
            let mut bits = self.col_bits[base + w];
            for _b in 0..64 {
                if bits == 0 {
                    break;
                }
                let tz = bits.trailing_zeros();
                bits &= bits - 1;
                let r = (w << 6) + tz;
                if r >= self.nr {
                    continue;
                }
                let c = self.at(r, j);
                if c.n.is_zero() {
                    continue;
                }
                let vw = self.var_of[r] as usize;
                self.val.set(vw, q_fma(self.val[vw], c, d, &mut self.ovf));
            }
            w += 1;
        }
        self.val.set(j, v);
    }

    // Bound atom `j` by `v` from above (`upper`) or below, for reason `r`.
    fn bound(self: &mut Self, j: usize, upper: bool, v: Num, r: RowRef) {
        if upper {
            self.hi.set(j, v);
            self.has_hi.set(j, true);
            self.hi_r.set(j, r);
        } else {
            self.lo.set(j, v);
            self.has_lo.set(j, true);
            self.lo_r.set(j, r);
        }
        if self.row_of[j] == NONE && (upper && self.above(j) || !upper && self.below(j)) {
            self.shift(j, q_int(v));
        }
    }

    // A row over the atoms of `terms[0, n)` with an unbounded slack, basic in the new last tableau
    // row: the slack's variable, or NONE when an atom is not the simplex's or the tableau is over its
    // bound.
    fn add_row(self: &mut Self, terms: &Vector<LinTerm>, n: usize) u32 {
        let nv0 = self.nv;
        if (self.nr + 1) * (nv0 + 1) > LP_CELLS_MAX {
            self.big = true;
            return NONE;
        }
        for j in 0..n {
            if !self.ix.contains_key(&terms[j].atom) {
                return NONE;
            }
        }
        let z = q_int(Num::zero());
        self.acc.assign_fill(nv0, z);
        // Over the nonbasic variables: a basic atom contributes its tableau row.
        let mut s = z;
        for j in 0..n {
            let e = terms[j];
            let v = (*self.ix.get(&e.atom).unwrap()) as usize;
            let c = q_int(e.c);
            s = q_add(s, q_mul(c, self.val[v], &mut self.ovf), &mut self.ovf);
            let rv = self.row_of[v];
            if rv == NONE {
                self.acc.set(v, q_add(self.acc[v], c, &mut self.ovf));
                continue;
            }
            for k in 0..self.rows.at(rv as usize).len() {
                let x = *self.rows.at(rv as usize).at(k);
                if !x.q.n.is_zero() {
                    self.acc.set(
                        x.j as usize,
                        q_add(self.acc[x.j as usize], q_mul(c, x.q, &mut self.ovf), &mut self.ovf),
                    );
                }
            }
        }
        let nr0 = self.nr;
        if nr0 >= self.col_stride * 64 {
            self.grow_col_stride(self.col_stride + 1);
        }
        for _w in 0..self.col_stride {
            self.col_bits.push(0);
        }
        self.spare_row(nr0);
        for k in 0..nv0 {
            let ak = self.acc[k];
            if !ak.n.is_zero() {
                self.rows.index_mut(nr0).push(Cell { j: k as u32, q: ak });
                self.col_set(nr0, k);
            }
        }
        self.nv = nv0 + 1;
        self.nr += 1;
        if nv0 < self.lo.len() {
            self.lo.set(nv0, Num::zero());
        } else {
            self.lo.push(Num::zero());
        }
        if nv0 < self.hi.len() {
            self.hi.set(nv0, Num::zero());
        } else {
            self.hi.push(Num::zero());
        }
        if nv0 < self.has_lo.len() {
            self.has_lo.set(nv0, false);
        } else {
            self.has_lo.push(false);
        }
        if nv0 < self.has_hi.len() {
            self.has_hi.set(nv0, false);
        } else {
            self.has_hi.push(false);
        }
        if nv0 < self.lo_r.len() {
            self.lo_r.set(nv0, NO_ROW);
        } else {
            self.lo_r.push(NO_ROW);
        }
        if nv0 < self.hi_r.len() {
            self.hi_r.set(nv0, NO_ROW);
        } else {
            self.hi_r.push(NO_ROW);
        }
        if nv0 < self.val.len() {
            self.val.set(nv0, s);
        } else {
            self.val.push(s);
        }
        if nv0 < self.row_of.len() {
            self.row_of.set(nv0, (self.nr - 1) as u32);
        } else {
            self.row_of.push((self.nr - 1) as u32);
        }
        if nr0 < self.var_of.len() {
            self.var_of.set(nr0, nv0 as u32);
        } else {
            self.var_of.push(nv0 as u32);
        }
        return nv0 as u32;
    }
}

// The bounds of an atom before a split, to restore after its subtree.
struct Frame {
    lo: Num,
    hi: Num,
    lo_r: RowRef,
    hi_r: RowRef,
    node: u32,
    j: u32,
    has_lo: bool,
    has_hi: bool,
    right: bool,
}

// An operand of a product that branch and bound sets to a value: its simplex variable and the value.
struct Fix {
    j: u32,
    c: Num,
}

// What `fix` did at an integer model: nothing, a product's rows set, or a split to make.
const FX_NONE: u8 = 0;
const FX_ROWS: u8 = 1;
const FX_SPLIT: u8 = 2;

// ---- congruence closure --------------------------------------------------------------------------

// Why two terms of the closure were merged (`Edge.kind`).
const E_IN: u8 = 0; // `p`: the branch's equality
const E_CONG: u8 = 1; // one operation over merged operands
const E_ARITH: u8 = 2; // trees `p` (`u < v`) and `q` (`v < u`) refute the rows
const E_LIT: u8 = 3; // `p`: the branch's literal `u`, `v` the constant of its polarity
const E_SEL: u8 = 4; // `u` is member `k` of term `p` (or of its downcast), merged with aggregate or update `q` (`sel_fold_read`)
const E_SEQ: u8 = 5; // `u` is element `i` of sequence `p`, merged with array view `q`'s member (`seq_fold`)
const WANT_MAX: usize = 32;

// A merge, between the closure's terms `u` and `v` (not their classes): the edges form a forest whose
// paths explain each equality.
struct Edge {
    u: u32,
    v: u32,
    p: u32,
    q: u32,
    kind: u8,
}

const NONE_LIT: u64 = 0xFFFFFFFFFFFFFFFF;

// A union-find over 64-bit keys (`Solver::suggest`): `node` names a key's node, `join` merges two
// components, `find` names a node's component.
struct SuggestSlot {
    key: u64,
    stamp: u32,
    val: u32,
    aux: u32,
}

struct KeyFind {
    ix: HashU64U32,
    up: Vector<u32>,
    dense_n: usize,
    up_init: bool,
}

extend KeyFind {
    fn new() KeyFind {
        return KeyFind { ix: HashU64U32::new(), up: Vector::<u32>::new(), dense_n: 0, up_init: false };
    }

    const fn reset(self: &mut Self, dense_n: usize) {
        self.ix.clear();
        self.dense_n = dense_n;
        self.up_init = false;
        if dense_n == 0 {
            self.up.clear_copy();
        }
    }

    fn node(self: &mut Self, key: u64) u32 {
        if unlikely(!self.up_init) {
            vec_simd_iota_u32(&mut self.up, self.dense_n);
            self.up_init = true;
        }
        let (n, added) = self.ix.get_or_insert(key, self.up.len() as u32);
        if added {
            self.up.push(n);
        }
        return n;
    }

    const fn join(self: &mut Self, a: u32, b: u32) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.up.set(ra.max(rb) as usize, ra.min(rb));
        }
    }

    // Associate `key` with class representative `r`; if another representative already mapped to
    // `key`, union them lazily (initializing `up` only on the first actual merge) and return true.
    @inline
    fn join_key(self: &mut Self, key: u64, r: u32) bool {
        let (prev, added) = self.ix.get_or_insert(key, r);
        if added || prev == r {
            return false;
        }
        if unlikely(!self.up_init) {
            vec_simd_iota_u32(&mut self.up, self.dense_n);
            self.up_init = true;
        }
        let (ra, rb) = (self.find(r), self.find(prev));
        if ra != rb {
            self.up.set(ra.max(rb) as usize, ra.min(rb));
            return true;
        }
        return false;
    }
    // Path halving: each step points a node at its grandparent. A path has fewer steps than nodes.
    @always_inline
    const fn find(self: &mut Self, n0: u32) u32 {
        let up = self.up.as_mut_ptr();
        let mut n = n0;
        let p0 = unsafe up[n as usize];
        if likely(p0 == n) {
            return n;
        }
        let lim = self.up.len();
        for _s in 0..lim {
            let p = unsafe up[n as usize];
            if p == n {
                break;
            }
            let g = unsafe up[p as usize];
            unsafe up[n as usize] = g;
            n = g;
        }
        return n;
    }
}

// The failed literal sets one walk keeps (`Solver::fails`).
const FAILS_KEPT: usize = 4096;

// A zero-alloc order-independent multiset hash of the theory literals `lits`.
const fn lits_hash(lits: &Vector<u64>) u64 {
    let mut s1: u64 = 0;
    let mut s2: u64 = 0;
    let mut x1: u64 = 0x9E3779B97F4A7C15;
    for j in 0..lits.len() {
        let mut z = lits[j].wrapping_add(0x9E3779B97F4A7C15);
        z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EB);
        z = z ^ z >> 31;
        s1 = s1.wrapping_add(z);
        s2 = s2.wrapping_add(z.wrapping_mul(0xD6E8FEB86659FD93));
        x1 = x1 ^ z;
    }
    return hmix(hmix(s1, s2), x1 ^ lits.len() as u64);
}

const fn pair(a: u32, b: u32) u64 {
    return a as u64 << 32 | b as u64;
}

const ARITH_INT_MASK: u64 = (1u64 << (T_CAST - T_ADD + 1) as u64) - 1 << T_ADD as u64 | (1u64 << (T_OR - T_LT + 1) as u64) - 1 << T_LT as u64 | 1u64 << T_ORD as u64 | 1u64 << T_CLZ as u64;
const LEAVES_ARITH_MASK: u64 = ARITH_INT_MASK | (1u64 << (T_FMID - T_FADD + 1) as u64) - 1 << T_FADD as u64;
const UNARY_INT_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_NOT as u64 | 1u64 << T_CLZ as u64;
const EXACT_KEEP_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_MUL as u64 | 1u64 << T_NEG as u64 | 1u64 << T_DIV as u64 | 1u64 << T_REM as u64 | 1u64 << T_CAST as u64;
const NO_OPND_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
const CC_USER_MASK: u64 = 1u64 << T_CALL as u64 | 1u64 << T_SEL as u64 | 1u64 << T_UPD as u64 | 1u64 << T_AGG as u64 | 1u64 << T_LOAD as u64 | 1u64 << T_REF as u64;
const SIG_WIDE_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64;

@derive(Copy, Default)
struct ModelSlot {
    ml_stamp_val: u16, // bits 0..14: m_now (1..32767), bit 15: forced (level <= root_level)
    mv_stamp_val: u16, // bits 0..14: m_now (1..32767), bit 15: mv_val
}

@derive(Copy, Default)
struct LitSlot {
    lit_stamp: u16,
    ref_stamp: u16,
    lit_bits: u8,
    ref_depth: u8,
    _pad: u16,
}

// Undo record for one `self.sig` slot mutated during `cc_run` (`old_val == NONE` means newly inserted).
struct SigUndo {
    slot: u32,
    old_val: u32,
}

pub(package) struct Solver {
    // The source literals of the last closure (`cc_build`), and whether its term table holds them.
    cc_prev_lits: Vector<u64>,
    cc_tm_ptr: usize,
    cc_tm_gen: u64,
    cc_valid: bool,
    // The literal sets the walk's solvers did not refute (`lemma_with`): each one's model, the atoms
    // `fatom` and compact values (`fval_i64` inline `i64`, or bit 31 of `fatom` indexing `fval_big`) in
    // [fstart[e], fstart[e + 1]); `sat_cut` when the steps left stopped the last SAT run.
    fails: HashU64U32,
    fatom: Vector<u32>,
    fval_i64: Vector<i64>,
    fval_big: Vector<Num>,
    fstart: Vector<u32>,
    sat_cut: bool,
    pub(package) bits_cap: u32,
    pub(package) bits_aborted: bool,
    last_lemma_bits: bool,
    cc_big: bool, // a closure since `lemma_found` began was over CC_MAX terms
    // The value of each atom in the last integer model of the walk's simplex (`implied`).
    warm: Map<u32, Num>,
    pub(package) steps: u32, // the steps spent, against the body's budget with the walk's (`Prover::budget`)
    // The steps a check may reach: the body's budget, or fewer for a stage that rarely proves
    // (`Prover::holds_in`).
    pub(package) limit: u32,
    // Whether a check ended on a number past B bits that the rows of small numbers do not avoid, with
    // big constants in narrow numbers (`stops_on_ovf`): the wide prover proves the body (`Prover::oblige`).
    pub(package) gave_up: bool,
    // The language server's stop poll (`set_poll`), about every POLL_STEPS steps: once it asks to stop
    // (`halted`) every check gives up, and the caller drops the body's answer.
    poll: fn(*mut void, bool) bool,
    pctx: *mut void,
    pub(package) polling: bool,
    poll_left: u32,
    pub(package) halted: bool,
    // The integer model of the last branch no solver refuted: atom << 32 | its index in `mval`.
    pub(package) model: Vector<u32>,
    // Reads through a class, at most WANT_MAX: read << 32 | term. An element read or a length of a
    // sequence the class equates with a term of a sequence function, a member read of a value it equates
    // with an aggregate or an update that names no such member, or with an array a copy wrote. The
    // prover makes the read of that term, whose facts the read then has by congruence (`Prover::holds`);
    // it clears the list.
    pub(package) want: Vector<u64>,
    // Per `want` entry: NONE, or for a member read of an array whose view the class equates with a
    // sequence term, that view (the entry's term is the sequence).
    pub(package) want_via: Vector<u32>,
    pub(package) mval: Vector<Num>,
    lin: Vector<LinTerm>,
    stack: Vector<LinTerm>,
    lrows: Vector<LRow>,
    lpool: Vector<LinTerm>,
    lp: Lp,
    frames: Vector<Frame>,
    fixes: Vector<Fix>, // the operands `fix` set to a value in this branch and bound
    tangents: u32, // the rows `tangent` added in this branch and bound
    // Whether the simplex rows hold products of rows (`nla_rows`) and branch and bound adds them at
    // integer models (`tangent`): a second attempt, after one without them found an integer model.
    nla_on: bool,
    // Whether a branch with such a model makes that attempt (`nla_attempt`): the prover's last try at an
    // obligation (`Prover::oblige`), so a proof that holds without it costs nothing more.
    pub(package) nla_allowed: bool,
    gden: Vector<Num>, // `gomory_row`'s denominators
    pf: Proof,
    kn: Kernel,
    sat: Sat,
    // Generation-stamped term visit table for `leaves_of`, `unknowns`, `names_exact`.
    bv_stamp: Vector<u16>,
    bv_now: u16,
    // Persistent per-term leaf and bloom cache for `ring_refute` (valid for one `Terms` table).
    leaf_ix: HybridU32Map,
    leaf_span: Vector<u64>,
    leaf_bloom: Vector<u64x2>,
    leaf_data: Vector<u32>,
    leaf_tm_ptr: usize,
    leaf_tm_len: usize,
    // Reusable scratch for `ring_refute`.
    ring_lspan: Vector<u64>,
    ring_bloom: Vector<u64x2>,
    ring_taken: Vector<bool>,
    ring_add: Vector<u32>,
    ring_sub: Vector<u64>,
    ring_stamp: Vector<u16>,
    ring_now: u16,
    uf: HybridU32Map, // the sets of unknowns of `cone`, each one's parent
    ufirst: Vector<u32>,
    // The closure: its terms, each one's class (`rep`) and the next member of that class (a cycle),
    // the operands of each term and the terms using each one as an operand (both [start, end) lists),
    // the classes of the applications by signature, the merges waiting and done, and the facts that
    // explain equalities already.
    cc_on: bool,
    sel_round: u32, // the `cc_run` rounds open after member selection merges (`sel_merges`)
    cc_term: Vector<u32>,
    cc_consts: Vector<u32>,
    cc_sels: Vector<u32>,
    cc_apps: Vector<u32>,
    cc_seq_at: Vector<u32>,
    cc_seq_viewa: Vector<u32>,
    cc_ix: HybridU32Map,
    rep: Vector<u32>,
    next: Vector<u32>,
    size: Vector<u32>,
    ostart: Vector<u32>,
    olist: Vector<u32>,
    uhead: Vector<u32>,
    unext: Vector<u32>,
    uval: Vector<u32>,
    sig: HashU64U32,
    sig_base_valid: bool,
    sig_undo: Vector<SigUndo>,
    cc_sig_base_undo: Vector<SigUndo>,
    cc_init_cong: Vector<u64>,
    pend: Vector<Edge>,
    edges: Vector<Edge>,
    ehead: Vector<u32>,
    enext: Vector<u32>,
    memo: HashU64U32,
    eqf: Vector<u32>, // the facts whose equalities the arithmetic takes as rows
    eqk: HashU64U32, // their pairs
    tested: HashU64U32,
    stated_eqs: HashU64U32,
    eq_seen: HashU64U32,
    opp_seen: HashU64U32,
    cc_tmp: Vector<u32>,
    seen: Vector<u16>, // the explanation search: each term's edge to its parent, stamped by `now`
    sedge: Vector<u32>,
    now: u16,
    queue: Vector<u32>,
    members: Vector<u32>,
    // Generation-stamped term set of atoms of the branch's rows (`refute` / `eq_rows`).
    ratom_stamp: Vector<u16>,
    ratom_now: u16,
    // The elimination: its equalities, and the cuts it made for the current rows (`cut_for`: the
    // equality facts they read, NONE when none were made), as simplex rows.
    erows: Vector<ERow>,
    epool: Vector<LinTerm>,
    cut_for: u32,
    crows: Vector<LRow>,
    cpool: Vector<LinTerm>,
    // Reusable scratch for `model_lits`/`model_val`/`model_level`, `refuted`, `cc_build`, `suggest`.
    m_now: u16,
    model_slots: Vector<ModelSlot>,
    ml_todo: Vector<u64>,
    ml_split_g: Vector<u64>,
    ml_split_h: Vector<u64>,
    lit_now: u16,
    lit_indexed: usize,
    ref_now: u16,
    lit_slots: Vector<LitSlot>,
    eqc_map: HashU64U32, // non-const term `v` -> index into `eqc_pair` (`t1 | (t2 << 32)`)
    eqc_pair: Vector<u64>,
    eqm_head: HashU64U32, // reusable hash chain for `eq_row_mask`
    eqm_prev: Vector<u32>,
    cc_k_terms: Vector<u32>,
    cc_sig_h: Vector<u64>,
    cc_sig_id: Vector<u32>,
    cc_sig_base: Vector<u64>,
    cc_sig_comm: Vector<u8>,
    cc_lit_stamp: Vector<u16>,
    cc_lit_p1: Vector<u32>,
    cc_lit_p2: Vector<u32>,
    cc_lit_i1: Vector<u32>,
    cc_lit_i2: Vector<u32>,
    cc_lit_now: u16,
    kuf: KeyFind,
    s_ht: Vector<SuggestSlot>,
    s_ht_now: u32,
    s_bh_slot: Vector<u32>,
    s_active: Vector<u32>,
    s_bnext: Vector<u32>,
    s_multi: Vector<u32>,
    s_pairs: Vector<u64>,
    elim_rtag: Vector<u32>,
    elim_emask: Vector<u64x2>,
    sort_buf: Vector<u64>,
    s_cand: Vector<u64>,
    s_sure: Vector<bool>,
    s_used: Vector<bool>,
    s_named: Vector<bool>,
    kl_first: Vector<u32>,
    op_seen_stamp: Vector<u16>,
    op_seen_now: u16,
    op_flags: Vector<u8>, // bit 0 = lin_form ok, bit 1 = model value ok (`suggest` operand cache)
    op_form_h: Vector<u64>,
    op_model_h: Vector<u64>,
    // Whether the simplex's values are an integer model of the rows of `refute`'s round (its search, or a
    // test of `implied` that failed, ended at one).
    wit: bool,
    pub(package) facts_mode: bool,
    // The joins of classes `agreed` makes: each representative's parent, empty outside it (`cls`).
    jroot: Vector<u32>,
    ag_has: Vector<bool>,
    ag_held: Vector<bool>,
    ag_val: Vector<Num>,
    ag_size: Vector<u32>,
    ag_next: Vector<u32>,
    ag_pos: Vector<u32>,
    ag_neg: Vector<u32>,
    ag_byv: HashU64U32,
    ag_sig: HashU64U32,
    br_ix: HybridU32Map,
    br_atoms: Vector<u32>,
    br_ea: Vector<u32>,
    br_eb: Vector<u32>,
    br_ek: Vector<Num>,
    br_er: Vector<RowRef>,
    br_has_lo: Vector<bool>,
    br_has_hi: Vector<bool>,
    br_lo: Vector<Num>,
    br_hi: Vector<Num>,
    br_lo_id: Vector<u32>,
    br_hi_id: Vector<u32>,
    br_lo_d: Vector<u8>,
    br_hi_d: Vector<u8>,
    br_log_prev: Vector<u32>,
    br_log_r: Vector<RowRef>,
    sel_views: HashU32U32,
    sim_active: bool,
    sim_model: Vector<bool>,
    sim_val: Vector<u64x2>,
    // Reusable scratch for `implies`, `minimize`, `lemma_found`, `bits_refute`, `refute`, `explain`.
    s_imp_lits: Vector<u64>,
    s_imp_cuts: Vector<u32>,
    s_imp_part: Vector<u64>,
    s_base_fail: Vector<u64>,
    s_imp_svars: Vector<u32>,
    s_imp_lvars: Vector<u32>,
    s_imp_bv: Vector<u32>,
    s_min_cur: Vector<u64>,
    s_min_at: HashU64U32,
    s_min_ch: Vector<u64>,
    s_min_first: Vector<u64>,
    s_min_trial: Vector<u64>,
    s_min_model: Vector<u32>,
    s_min_mval: Vector<Num>,
    s_bits_sub: Vector<u64>,
    s_bits_in: Vector<bool>,
    s_bits_rest: Vector<u64>,
    s_ref_iseq: Vector<bool>,
    s_ref_cands: Vector<u64>,
    s_ref_sure: Vector<bool>,
    s_exp_path: Vector<u32>,
    s_exp_args: Vector<u32>,
    s_two: Vector<u64>,
    s_cegar_va: Vector<u32>,
    s_cegar_vb: Vector<u32>,
    s_cegar_vt: Vector<u32>,
    s_cegar_ref: Vector<u32>,
    s_class_fs: Vector<u32>,
    s_nla_first: Vector<RowRef>,
    s_nla_second: Vector<RowRef>,
    s_nla_ra: Vector<LinTerm>,
    s_nla_rb: Vector<LinTerm>,
    pub(package) bits_pool: *const BitsPool,
    heavy_held: bool,
    bits_is_float: bool,
    dirty: bool,
}

extend Solver {
    pub(package) fn new() Solver {
        let mut fstart = Vector::<u32>::new();
        fstart.push(0);
        return Solver {
            fails: HashU64U32::new(),
            fstart: fstart,
            limit: STEP_BUDGET,
            poll: no_poll,
            lp: Lp::new(),
            pf: Proof::new(),
            kn: Kernel::new(),
            sat: Sat::new(),
            leaf_ix: HybridU32Map::new(),
            uf: HybridU32Map::new(),
            cc_ix: HybridU32Map::new(),
            sig: HashU64U32::new(),
            memo: HashU64U32::new(),
            eqk: HashU64U32::new(),
            tested: HashU64U32::new(),
            stated_eqs: HashU64U32::new(),
            eq_seen: HashU64U32::new(),
            opp_seen: HashU64U32::new(),
            ag_byv: HashU64U32::new(),
            ag_sig: HashU64U32::new(),
            eqc_map: HashU64U32::new(),
            eqm_head: HashU64U32::new(),
            cut_for: NONE,
            kuf: KeyFind::new(),
            br_ix: HybridU32Map::new(),
            sel_views: HashU32U32::new(),
            s_min_at: HashU64U32::new(),
            bits_pool: null,
        };
    }

    fn spend(self: &mut Self, n: u32) bool {
        self.steps = self.steps.saturating_add(n);
        if self.polling && self.tick(n) {
            self.gave_up = true;
        }
        return self.steps <= self.limit && !self.gave_up;
    }

    /// Poll `poll(pctx, true)` about every POLL_STEPS steps from now on (`tick`).
    pub(package) const fn set_poll(self: &mut Self, poll: fn(*mut void, bool) bool, pctx: *mut void) {
        self.poll = poll;
        self.pctx = pctx;
        self.polling = true;
        self.poll_left = POLL_STEPS;
    }

    /// Count `n` steps toward the next poll of a solver that polls (`set_poll`): true once a poll asked
    /// to stop.
    pub(package) fn tick(self: &mut Self, n: u32) bool {
        if !self.halted {
            if n >= self.poll_left {
                self.poll_left = POLL_STEPS;
                self.halted = self.poll(self.pctx, true);
            } else {
                self.poll_left -= n;
            }
        }
        return self.halted;
    }

    // A value of the proof that leaves B bits.
    pub(package) const fn note_overflow(self: &mut Self) {
        self.lp.ovf_seen = true;
    }

    // Whether the hypotheses `hyps` imply `goal`: the hypotheses and the negated goal have no integer
    // model. The SAT solver finds a model of the skeleton of the hypotheses, the negated goal and the
    // lemmas' negations; the theory literals the model needs (`model_lits`) go to the theories
    // (`lemma_with`): the theory solvers refute them (`refute`), or, with `bits`, a SAT refutation of
    // their bits does when they hold a bit operation. The refutation gives a lemma, its literals the
    // core of the proof, which the next skeleton excludes. No model: the kernel checks that the skeleton
    // Prove `hyps => goal` in one monolithic bit-blasted CDCL SAT call, LRAT-verified by the kernel.
    // On `SAT_ABORT`, splits recursively on preferred bit hints `splits` (`term << 16 | bit`, skipping
    // bits already fixed at root level) or the highest-activity unassigned bit of a fixed-width leaf,
    // pushing unit assumptions directly onto the blasted CNF (zero re-blasting, each leaf LRAT-verified).
    // Returns 1 if proved, 2 if SAT found a counterexample model, 3 if SAT/step budget ran out,
    // or 0 if `blast_all` declined to encode the formula.
    fn swap_bits_slot(self: &mut Self, slot: &mut BitsSlot) {
        let tmp_bl = replace(&mut self.kn.bl, Blaster::empty());
        self.kn.bl = replace(&mut slot.bl, tmp_bl);
        let tmp_sat = replace(&mut self.sat, Sat::new());
        self.sat = replace(&mut slot.sat, tmp_sat);
        let tmp_lr = replace(&mut self.kn.lr, Lrat::new());
        self.kn.lr = replace(&mut slot.lr, tmp_lr);
    }

    pub(package) fn implies_bits(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32, splits: &Vector<u64>) u8 {
        self.dirty = true;
        self.model.clear_copy();
        self.mval.clear_copy();
        if tm.is_true(goal) {
            return 1;
        }
        for j in 0..hyps.len() {
            if hyps[j] == goal || tm.is_false(hyps[j]) {
                return 1;
            }
        }
        if self.steps > self.limit {
            return 3;
        }
        let heavy = Solver::has_float_terms(tm, hyps, goal);
        self.bits_is_float = heavy;
        if self.bits_pool != null {
            let bp = unsafe &*self.bits_pool;
            let mut slot = bp.take(heavy);
            self.heavy_held = heavy;
            self.swap_bits_slot(slot.deref_mut());
            let r = self.implies_bits_inner(tm, hyps, goal, splits);
            self.swap_bits_slot(slot.deref_mut());
            let rel_extra = !heavy && self.heavy_held;
            self.heavy_held = false;
            bp.give(slot, heavy, rel_extra);
            if rel_extra {
                bp.release_heavy_permit();
            }
            return r;
        }
        let r = self.implies_bits_inner(tm, hyps, goal, splits);
        self.kn.reset_inc();
        self.sat.inc_reset();
        return r;
    }

    fn implies_bits_inner(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32, splits: &Vector<u64>) u8 {
        if !self.kn.blast_all_cegar(tm, hyps, goal) {
            return 0;
        }
        // Fast path: plain CDCL with in-place CEGAR refinement for heavy nonlinear ops.
        let b0 = self.sat_budget(SAT_STEPS);
        let r0 = self.solve_bits_cegar(tm, b0, false);
        if r0 == SAT_REFUTED {
            return pick(self.kn.blast_covered_lr(), 1u8, 3u8);
        }
        if r0 == SAT_MODEL {
            self.sat_model();
            return 2;
        }
        if self.steps > self.limit {
            return 3;
        }
        if !self.bits_is_float && self.kn.bits().has_nonlin && self.kn.bits().cnf.nv >= 20000 {
            return 3;
        }
        if self.kn.bits().has_unrefined() {
            self.ensure_heavy_permit();
            if !self.kn.bits_mut().refine_all_abst(tm) {
                return 3;
            }
        }
        // Resolve preferred split hints and fixed-width leaf variables only after the fast path aborts.
        let mut svars = replace(&mut self.s_imp_svars, Vector::<u32>::new());
        let mut lvars = replace(&mut self.s_imp_lvars, Vector::<u32>::new());
        let mut bv = replace(&mut self.s_imp_bv, Vector::<u32>::new());
        svars.clear_copy();
        lvars.clear_copy();
        bv.clear_copy();
        {
            let bl = self.kn.bits();
            for s in 0..splits.len() {
                let u = (splits[s] >> 16) as u32;
                let bi = (splits[s] & 0xFFFF) as usize;
                let xu = tm.ref_at(u);
                if xu.w == 0 || xu.w == W_INT || xu.w == W_BOOL || bi >= xu.w as usize {
                    continue;
                }
                let mut is_lf = false;
                for li in 0..bl.leaves.len() {
                    if bl.leaves[li] == u {
                        is_lf = true;
                        break;
                    }
                }
                if !is_lf {
                    continue;
                }
                bl.leaf_bits(u, &mut bv);
                if bi < bv.len() && bv[bi] != L_TRUE && bv[bi] != L_FALSE {
                    svars.push(bv[bi] >> 1);
                }
            }
            for j in 0..bl.leaves.len() {
                let u = bl.leaves[j];
                let xu = tm.ref_at(u);
                if xu.w == 0 || xu.w == W_INT || xu.w == W_BOOL || xu.w > 64 {
                    continue;
                }
                bl.leaf_bits(u, &mut bv);
                let n = bv.len().min(xu.w as usize);
                for bi in 0..n {
                    if bv[bi] != L_TRUE && bv[bi] != L_FALSE {
                        lvars.push(bv[bi] >> 1);
                    }
                }
            }
        }
        self.s_imp_bv = bv;
        // Second pass: seed primary input / control bit activity so CDCL branches forward from inputs.
        if svars.len() != 0 {
            let b1 = self.sat_budget(SAT_STEPS);
            let r1 = self.sat.solve_prior_checked(self.kn.blast_begin_lr(), b1, true, &svars);
            let _ = self.spend(self.sat.steps / SAT_STEP_COST);
            if r1 == SAT_REFUTED {
                self.s_imp_svars = svars;
                self.s_imp_lvars = lvars;
                return pick(self.kn.blast_covered_lr(), 1u8, 3u8);
            }
            if r1 == SAT_MODEL {
                self.sat_model();
                self.s_imp_svars = svars;
                self.s_imp_lvars = lvars;
                return 2;
            }
            if self.steps > self.limit {
                self.s_imp_svars = svars;
                self.s_imp_lvars = lvars;
                return 3;
            }
        }
        let ans = self.implies_bits_rec(&svars, &lvars, 0);
        self.s_imp_svars = svars;
        self.s_imp_lvars = lvars;
        return ans;
    }

    fn implies_bits_rec(self: &mut Self, svars: &Vector<u32>, lvars: &Vector<u32>, depth: u32) u8 {
        if self.steps > self.limit {
            return 3;
        }
        let max_depth: u32 = if svars.len() == 0 {
            4u32
        } else if svars.len() <= 11 {
            svars.len() as u32
        } else {
            6u32
        };
        if depth > 0 {
            let step_cap = pick(depth >= max_depth, SAT_STEPS, 150000u32);
            let budget = self.sat_budget(step_cap);
            let r = self.sat.solve_checked(self.kn.blast_begin_lr(), budget, false);
            let _ = self.spend(self.sat.steps / SAT_STEP_COST);
            if r == SAT_REFUTED {
                return pick(self.kn.blast_covered_lr(), 1u8, 3u8);
            }
            if r == SAT_MODEL {
                self.sat_model();
                return 2;
            }
            if depth >= max_depth || self.steps > self.limit {
                return 3;
            }
        }
        // Pick the first unassigned preferred split variable, else the highest-activity unassigned leaf var.
        let mut best_v: u32 = 0;
        for s in 0..svars.len() {
            let v = svars[s];
            if !self.sat.root_fixed(v) {
                best_v = v;
                break;
            }
        }
        if best_v == 0 {
            let mut best_act: u64 = 0;
            for j in 0..lvars.len() {
                let v = lvars[j];
                if self.sat.root_fixed(v) {
                    continue;
                }
                let a = self.sat.activity(v);
                if best_v == 0 || a > best_act {
                    best_v = v;
                    best_act = a;
                }
            }
        }
        if best_v == 0 {
            // Every candidate bit is already fixed: give this leaf the full step cap before giving up.
            if depth > 0 && depth < max_depth {
                let fb = self.sat_budget(SAT_STEPS);
                let fr = self.sat.solve_checked(self.kn.blast_begin_lr(), fb, false);
                let _ = self.spend(self.sat.steps / SAT_STEP_COST);
                if fr == SAT_REFUTED && self.kn.blast_covered_lr() {
                    return 1;
                }
                if fr == SAT_MODEL {
                    self.sat_model();
                    return 2;
                }
            }
            return 3;
        }
        self.kn.blast_push(best_v << 1 | 1);
        let r0 = self.implies_bits_rec(svars, lvars, depth + 1);
        self.kn.blast_pop();
        if r0 != 1 {
            return r0;
        }
        self.kn.blast_push(best_v << 1);
        let r1 = self.implies_bits_rec(svars, lvars, depth + 1);
        self.kn.blast_pop();
        return r1;
    }

    // and the lemmas have none (LRAT, `Kernel::covered`).
    pub(package) fn implies(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32, bits: bool) bool {
        self.dirty = true;
        self.bits_aborted = false;
        self.model.clear_copy();
        self.mval.clear_copy();
        if tm.is_true(goal) {
            return true;
        }
        for j in 0..hyps.len() {
            if hyps[j] == goal || tm.is_false(hyps[j]) {
                return true;
            }
        }
        if self.steps > self.limit {
            return false;
        }
        let mut lits = replace(&mut self.s_imp_lits, Vector::<u64>::new());
        let mut cuts = replace(&mut self.s_imp_cuts, Vector::<u32>::new());
        let mut part = replace(&mut self.s_imp_part, Vector::<u64>::new());
        let mut root0 = NONE_LIT;
        let mut int_neq = NONE;
        let mut int_neq_g = false;
        let uk = self.unit_lits(tm, hyps, goal, &mut lits, &mut root0, &mut int_neq, &mut int_neq_g);
        if uk == 1 {
            self.s_imp_lits = lits;
            self.s_imp_cuts = cuts;
            self.s_imp_part = part;
            return true;
        }
        let mut out = false;
        self.lp.ovf.wide = tm.big_seen;
        for lp_pass in 0..2u32 {
            if lp_pass == 1 {
                if out || self.lp.ovf.wide || !(self.lp.ovf_seen || self.lp.ovf.hit) || self.steps > self.limit {
                    break;
                }
                self.lp.ovf.wide = true;
            }
            self.lp.ovf_seen = false;
            self.lp.ovf.hit = false;
            self.kn.begin();
            if uk == 2 {
                if int_neq == NONE {
                    if self.lemma_with(tm, &lits, root0, bits, true) {
                        out = true;
                        break;
                    }
                } else {
                    // Match `Sat`'s polarity order: try `SEL_GT` first (tail), then `SEL_LT`
                    // (head, matching forced level-0 placement in `model_lits`).
                    let gt = tlit(int_neq, SEL_GT, true);
                    let lt = tlit(int_neq, SEL_LT, true);
                    let r_gt = pick(root0 == NONE_LIT && int_neq_g, gt, root0);
                    let r_lt = pick(root0 == NONE_LIT && int_neq_g, lt, root0);
                    let base_n = lits.len();
                    lits.push(gt);
                    let ok1 = self.lemma_with(tm, &lits, r_gt, bits, true);
                    lits.truncate_copy(base_n);
                    if ok1 {
                        part.clear_copy();
                        part.push(lt);
                        part.extend_copy(&lits);
                        if self.lemma_with(tm, &part, r_lt, bits, true) {
                            out = true;
                            break;
                        }
                    }
                }
                continue;
            }
            let use_inc = !bits;
            let mut base_fail = replace(&mut self.s_base_fail, Vector::<u64>::new());
            base_fail.clear_copy();
            let mut retried_proof = false;
            for _r in 0..SPLITS_MAX + 1 {
                if use_inc {
                    if !self.kn.seal_inc(tm, hyps, goal) {
                        break;
                    }
                    let sb = self.sat_budget(SAT_STEPS);
                    let r = self.sat.solve_inc(self.kn.skeleton(), self.kn.sk_inc_gen, self.kn.sk_assump, sb);
                    if !self.spend(self.sat.steps / SAT_STEP_COST) {
                        break;
                    }
                    if r == SAT_REFUTED {
                        out = self.kn.covered_inc(self.sat.proof_slice());
                        break;
                    }
                    if r == SAT_ABORT && self.sat.inc_proof_over() && !retried_proof {
                        retried_proof = true;
                        self.kn.reset_inc();
                        self.sat.inc_reset();
                        continue;
                    }
                    if r != SAT_MODEL {
                        break;
                    }
                } else {
                    self.kn.reset_inc();
                    if !self.kn.seal(tm, hyps, goal) {
                        break;
                    }
                    let sb = self.sat_budget(SAT_STEPS);
                    let r = self.sat.solve_checked(self.kn.sk_lr_begin(), sb, false);
                    if !self.spend(self.sat.steps / SAT_STEP_COST) {
                        break;
                    }
                    if r == SAT_REFUTED {
                        out = self.kn.covered_lr();
                        break;
                    }
                    if r != SAT_MODEL {
                        break;
                    }
                }
                let mut root = NONE_LIT;
                lits.clear_copy();
                cuts.clear_copy();
                if !self.model_lits(tm, hyps, goal, &mut lits, &mut cuts, &mut root) {
                    break;
                }
                // The literals before a choice (`model_lits`), at the first, second, fourth.. choice: fewer
                // literals give the theories fewer rows, and a lemma of fewer choices excludes more models.
                // Then all of them, with the model's guesses.
                let mut done = false;
                let n0 = self.kn.lemma_count();
                let mut prev: usize = 0;
                let mut q: usize = 0;
                while q < cuts.len() {
                    let is_base = q == 0;
                    if self.facts_mode && _r == 0 && !is_base {
                        break;
                    }
                    let n = cuts[q] as usize;
                    q = pick(is_base, 1usize, q * 2);
                    if n == 0 || n == prev || n >= lits.len() {
                        continue;
                    }
                    prev = n;
                    // Run bit-blasting on the 0-choice base prefix (`cuts[0]`) and full `lits`
                    // (where `extract_blast_core` recovers the minimal LRAT core); intermediate
                    // choice prefixes run cheap CC/LP only. Skip re-testing an identical 0-choice
                    // base prefix that already proved satisfiable on an earlier DPLL(T) round.
                    if is_base && base_fail.len() == n && lits[0..n] == base_fail.as_slice() {
                        continue;
                    }
                    part.clear_copy();
                    part.extend_from_slice(lits[0..n]);
                    let s0 = self.steps;
                    let try_bits = bits && is_base;
                    if self.lemma_with(tm, &part, root, try_bits, false) {
                        self.minimize(tm, &lits, &cuts, root, try_bits, false, n0, self.steps - s0, _r);
                        done = true;
                        break;
                    }
                    if is_base && !self.sat_cut && !self.lp.ovf.hit && !self.lp.ovf_seen {
                        base_fail.clear_copy();
                        base_fail.extend_copy(&part);
                    }
                }
                if !done {
                    let s0 = self.steps;
                    if !self.lemma_with(tm, &lits, root, bits, true) {
                        break;
                    }
                    self.minimize(tm, &lits, &cuts, root, bits, true, n0, self.steps - s0, _r);
                }
            }
            self.s_base_fail = base_fail;
        }
        self.s_imp_lits = lits;
        self.s_imp_cuts = cuts;
        self.s_imp_part = part;
        return out;
    }

    // Drop the choices (`model_lits`: the literals of `lits` past the first cut, `cuts[0]`) of the last
    // lemma that the rest refutes without, the latest first: a lemma of fewer choices excludes more
    // models, where the theories' first refutation read a choice another proof needs not. Each try is a
    // refutation of a lemma's few literals (`lemma_with`, as `guess` there), at most MIN_TRIES, each within
    // the `cost` steps that found the lemma: fewer literals refute in as few, and a set they do not refute
    // runs branch and bound to its bound. Only a lemma found past the first `n0` (an earlier one the
    // literals hold is no new lemma: `subsumed`).
    fn minimize(
        self: &mut Self,
        tm: &Terms,
        lits: &Vector<u64>,
        cuts: &Vector<u32>,
        root: u64,
        bits: bool,
        guess: bool,
        n0: usize,
        cost: u32,
        round: u32,
    ) {
        if cuts.len() == 0 || cuts.len() == 1 && lits.len() <= cuts[0] as usize + 1 || self.kn.lemma_count() == n0 {
            return;
        }
        // A bit-blasted lemma already extracted its exact LRAT UNSAT core (`extract_blast_core`).
        // On early DPLL(T) splits (`round < 2`), re-blasting trial subsets from scratch costs more
        // than the remaining splits; when `last_blast_exact` holds and `round < 8`, only `BLIT_FIXED`
        // (leaf-fixed/aliased) choice literals were kept conservatively and need trial dropping.
        if self.last_lemma_bits && round < 4 && !self.cc_big && !self.lp.big {
            return;
        }
        let min_bits = bits && self.last_lemma_bits;
        let only_fixed = min_bits && self.kn.last_blast_exact && round < 8;
        if only_fixed && self.kn.last_blast_fixed.len() == 0 {
            return;
        }
        let mut cur = replace(&mut self.s_min_cur, Vector::<u64>::new());
        self.kn.last_lemma(&mut cur);
        // The choices of the lemma by their place in `lits`, the latest first.
        self.s_min_at.clear();
        for j in cuts[0] as usize..lits.len() {
            let lj = lits[j];
            if !self.s_min_at.contains_key(&lj) {
                self.s_min_at.insert(lj, j as u32);
            }
        }
        let mut ch = replace(&mut self.s_min_ch, Vector::<u64>::new());
        ch.clear_copy();
        for j in 0..cur.len() {
            if let Some(p) = self.s_min_at.get(&cur[j]) {
                if !only_fixed || self.kn.last_blast_fixed.contains(&cur[j]) {
                    ch.push((*p) as u64 << 32 | j as u64);
                }
            }
        }
        if ch.len() == 0 || ch.len() == 1 && cuts[0] > 0 && (!guess || !self.sat_cut) && !self.cc_big && !self.lp.big {
            self.s_min_cur = cur;
            self.s_min_ch = ch;
            return;
        }
        let mut first = replace(&mut self.s_min_first, Vector::<u64>::new());
        first.clear_copy();
        first.extend_copy(&cur);
        ch.sort();
        // The model of the last failed check stays the search's (`model`, the instantiation's).
        let mut m0 = replace(&mut self.s_min_model, Vector::<u32>::new());
        let mut v0 = replace(&mut self.s_min_mval, Vector::<Num>::new());
        m0.clear_copy();
        m0.extend_copy(&self.model);
        v0.clear_copy();
        v0.extend_copy(&self.mval);
        let mut trial = replace(&mut self.s_min_trial, Vector::<u64>::new());
        let max_tries: u32 = pick(min_bits, 2u32, MIN_TRIES);
        let trial_cost = pick(min_bits, (cost + 1) / 2, cost);
        let mut tries: u32 = 0;
        let mut k = ch.len();
        while k > 0 && tries < max_tries {
            k -= 1;
            let lit = first[(ch[k] & 0xFFFFFFFFu64) as usize];
            if !cur.contains(&lit) {
                continue;
            }
            trial.clear_copy();
            for j in 0..cur.len() {
                if cur[j] != lit {
                    trial.push(cur[j]);
                }
            }
            tries += 1;
            let c0 = self.kn.lemma_count();
            let lim = self.limit;
            self.limit = lim.min(self.steps.saturating_add(trial_cost));
            let ok = self.lemma_with(tm, &trial, root, min_bits, guess);
            self.limit = lim;
            if ok {
                if self.kn.lemma_count() > c0 {
                    self.kn.last_lemma(&mut cur);
                } else {
                    let tmp = cur;
                    cur = trial;
                    trial = tmp;
                }
            }
        }
        self.s_min_model = replace(&mut self.model, m0);
        self.s_min_mval = replace(&mut self.mval, v0);
        self.s_min_cur = cur;
        self.s_min_ch = ch;
        self.s_min_first = first;
        self.s_min_trial = trial;
    }

    // Flatten `hyps` (positive) and `goal` (negative) directly when no boolean disjunction or boolean
    // equality splits the query and at most one integer disequality appears. Returns 0 when SAT must
    // split, 1 on a syntactic contradiction (`hyps |- goal`), or 2 with unit literals in `out` and an
    // optional single integer disequality in `int_neq`.
    fn unit_lits(
        self: &mut Self,
        tm: &Terms,
        hyps: &Vector<u32>,
        goal: u32,
        out: &mut Vector<u64>,
        root: &mut u64,
        int_neq: &mut u32,
        int_neq_g: &mut bool,
    ) u8 {
        let nt = tm.ts.len();
        if self.lit_slots.len() < nt {
            self.lit_slots.resize_default(nt);
        }
        self.lit_now = self.lit_now.wrapping_add(1);
        if self.lit_now == 0 {
            zero_vec(&mut self.lit_slots);
            self.lit_now = 1;
            self.ref_now = 1;
        }
        let now = self.lit_now;
        let lsp = self.lit_slots.as_mut_ptr();
        out.clear_copy();
        *root = NONE_LIT;
        *int_neq = NONE;
        *int_neq_g = false;
        self.ml_todo.clear_copy();
        for j in 0..hyps.len() {
            self.ml_todo.push(hyps[j] as u64 << 2 | 1);
        }
        self.ml_todo.push(goal as u64 << 2 | 2);
        for _s in 0..FACTS_MAX * 4 {
            if self.ml_todo.len() == 0 {
                if *int_neq != NONE {
                    let nx = tm.ref_at(*int_neq);
                    if nx.a == nx.b {
                        return 1;
                    }
                    let eq_lit = tlit(*int_neq, SEL_ATOM, nx.op == T_EQ);
                    let ti = (*int_neq) as usize;
                    let sl = unsafe &lsp[ti];
                    if sl.lit_stamp == now && (sl.lit_bits & 1u8 << (eq_lit & 7) as u8) != 0 {
                        return 1;
                    }
                }
                return 2;
            }
            let e = self.ml_todo.pop().unwrap();
            let mut t = (e >> 2) as u32;
            let g = e & 2;
            let mut pos = (e & 1) != 0;
            let mut tx = tm.ref_at(t);
            let mut op = tx.op;
            for _u in 0..FACTS_MAX * 4 {
                if op == T_NOT {
                    t = tx.a;
                    pos = !pos;
                    tx = tm.ref_at(t);
                    op = tx.op;
                    continue;
                }
                if op == T_AND && pos || op == T_OR && !pos {
                    self.ml_todo.push(tx.a as u64 << 2 | g | pos as u64);
                    t = tx.b;
                    tx = tm.ref_at(t);
                    op = tx.op;
                    continue;
                }
                break;
            }
            let xa = tx.a;
            let xb = tx.b;
            if op == T_BOOL {
                if tm.is_true(t) != pos {
                    return 1;
                }
                continue;
            }
            if op == T_AND || op == T_OR {
                return 0;
            }
            if (op == T_EQ || op == T_NE) && tm.is_bool(xa) && tm.is_bool(xb) {
                return 0;
            }
            if (op == T_EQ || op == T_NE) && tm.is_int(xa) && tm.is_int(xb) && op == T_EQ != pos {
                if *int_neq == NONE {
                    *int_neq = t;
                    *int_neq_g = g != 0;
                    continue;
                }
                if *int_neq == t {
                    if g != 0 {
                        *int_neq_g = true;
                    }
                    continue;
                }
                return 0;
            }
            let lit = tlit(t, SEL_ATOM, pos);
            let ti = t as usize;
            let bit = 1u8 << (lit & 7) as u8;
            let opp = 1u8 << ((lit ^ 1) & 7) as u8;
            let sl = unsafe (lsp + ti);
            if unsafe (*sl).lit_stamp == now {
                let lb = unsafe (*sl).lit_bits;
                if (lb & opp) != 0 {
                    return 1;
                }
                if (lb & bit) != 0 {
                    if g != 0 && *root == NONE_LIT && op != T_VAR {
                        *root = lit;
                    }
                    continue;
                }
                unsafe (*sl).lit_bits = lb | bit;
            } else {
                unsafe (*sl).lit_stamp = now;
                unsafe (*sl).lit_bits = bit;
            }
            if g != 0 && *root == NONE_LIT && op != T_VAR {
                *root = lit;
            }
            out.push(lit);
        }
        return 0;
    }

    // Whether the SAT model fixes the case of split formula `t` at decision level 0: the order of an
    // integer disequality, the side of a disjunction that holds (of a conjunction that fails), both
    // sides of an equality of booleans (`model_lits`).
    // Whether the SAT model fixes the value of formula `t` at or below `rl` (root_level):
    // of a conjunction that fails (a disjunction that holds), any part with that value is forced;
    // else both parts must be forced.
    fn model_forced(self: &mut Self, tm: &Terms, t: u32, rl: u32) bool {
        let ti = t as usize;
        let sl0 = unsafe self.model_slots.as_ptr()[ti].ml_stamp_val;
        if (sl0 & 0x7FFFu16) == self.m_now {
            return sl0 >> 15 != 0;
        }
        let ts = tm.ts.as_slice();
        if unlikely(ti >= ts.len()) {
            return false;
        }
        let tx = &ts[ti];
        let op = tx.op;
        let xa = tx.a;
        let xb = tx.b;
        let res = if op == T_BOOL {
            true
        } else if op == T_NOT {
            self.model_forced(tm, xa, rl)
        } else if op == T_AND || op == T_OR {
            let v = self.model_val(tm, t);
            if op == T_OR == v {
                if self.model_val(tm, xa) == v {
                    self.model_forced(tm, xa, rl) || self.model_val(tm, xb) == v && self.model_forced(tm, xb, rl)
                } else {
                    self.model_forced(tm, xb, rl)
                }
            } else {
                self.model_forced(tm, xa, rl) && self.model_forced(tm, xb, rl)
            }
        } else if (op == T_EQ || op == T_NE) && tm.is_bool(xa) && tm.is_bool(xb) {
            self.model_forced(tm, xa, rl) && self.model_forced(tm, xb, rl)
        } else {
            let a = self.kn.skel().atom_var(t, SEL_ATOM);
            a != NONE && self.sat.level_of(a) <= rl
        };
        unsafe self.model_slots.as_mut_ptr()[ti].ml_stamp_val = self.m_now | res as u16 << 15;
        return res;
    }

    // The truth of formula `t` in the SAT model of the skeleton: its boolean structure over the atoms'
    // values (`model_slots`); false for a formula the skeleton has no atom of.
    fn model_val(self: &mut Self, tm: &Terms, t: u32) bool {
        let ti = t as usize;
        let sv = unsafe self.model_slots.as_ptr()[ti].mv_stamp_val;
        if (sv & 0x7FFFu16) == self.m_now {
            return sv >> 15 != 0;
        }
        let ts = tm.ts.as_slice();
        if unlikely(ti >= ts.len()) {
            return false;
        }
        let tx = &ts[ti];
        let op = tx.op;
        let xa = tx.a;
        let xb = tx.b;
        let v = if op == T_BOOL {
            tx.k_ix != 0
        } else if op == T_NOT {
            !self.model_val(tm, xa)
        } else if op == T_AND {
            self.model_val(tm, xa) && self.model_val(tm, xb)
        } else if op == T_OR {
            self.model_val(tm, xa) || self.model_val(tm, xb)
        } else if (op == T_EQ || op == T_NE) && xa as usize < ts.len() && ts[xa as usize].w == W_BOOL && xb as usize < ts.len() && ts[xb as usize].w == W_BOOL {
            self.model_val(tm, xa) == self.model_val(tm, xb) == (op == T_EQ)
        } else {
            let a = self.kn.skel().atom_var(t, SEL_ATOM);
            a != NONE && self.sat.holds(a)
        };
        unsafe self.model_slots.as_mut_ptr()[ti].mv_stamp_val = self.m_now | v as u16 << 15;
        return v;
    }

    // The theory literals the SAT model of the skeleton needs to satisfy the hypotheses and the negated
    // goal (a branch), into `out`: the formulas taken apart from the goal's back to the first
    // hypothesis; a disjunction that holds, a conjunction that fails, an integer disequality and an
    // equality of booleans are choices, which wait until the rest is taken apart, the goal's first (its
    // literals are the ones the hypotheses' cases conflict with), and then take the side the model takes;
    // a choice the SAT search fixed with no decision (`forced`) is taken at once. `cuts` gets the literal
    // count before each choice. `root` is the goal's first literal. False past a bound. The theories
    // stop at bounds, so the order of the literals counts.
    @always_inline
    fn model_lits(
        self: &mut Self,
        tm: &Terms,
        hyps: &Vector<u32>,
        goal: u32,
        out: &mut Vector<u64>,
        cuts: &mut Vector<u32>,
        root: &mut u64,
    ) bool {
        let nt = tm.ts.len();
        if self.model_slots.len() < nt {
            self.model_slots.resize_default(nt);
        }
        self.m_now = self.m_now.wrapping_add(1) & 0x7FFFu16;
        if self.m_now == 0 {
            zero_vec(&mut self.model_slots);
            self.m_now = 1;
        }
        if self.lit_slots.len() < nt {
            self.lit_slots.resize_default(nt);
        }
        self.lit_now = self.lit_now.wrapping_add(1);
        self.ref_now = self.ref_now.wrapping_add(1);
        if self.lit_now == 0 || self.ref_now == 0 {
            zero_vec(&mut self.lit_slots);
            self.lit_now = 1;
            self.ref_now = 1;
        }
        if self.eqc_pair.len() != 0 {
            self.eqc_map.clear();
            self.eqc_pair.clear_copy();
        }
        self.lit_indexed = 0;
        let rl = self.sat.root_level();
        // Entries: term << 2 | 2 for the goal's | 1 for positive.
        self.ml_todo.clear_copy();
        self.ml_split_g.clear_copy();
        self.ml_split_h.clear_copy();
        for j in 0..hyps.len() {
            self.ml_todo.push(hyps[j] as u64 << 2 | 1);
        }
        self.ml_todo.push(goal as u64 << 2 | 2);
        for _s in 0..FACTS_MAX * 4 {
            let mut deferred = false;
            if self.ml_todo.len() == 0 {
                if self.ml_split_g.len() != 0 {
                    cuts.push(out.len() as u32);
                    self.ml_todo.push(self.ml_split_g.pop().unwrap());
                    deferred = true;
                } else if self.ml_split_h.len() != 0 {
                    cuts.push(out.len() as u32);
                    self.ml_todo.push(self.ml_split_h.pop().unwrap());
                    deferred = true;
                } else {
                    return true;
                }
            }
            let e0 = self.ml_todo.pop().unwrap();
            let mut t = (e0 >> 2) as u32;
            let g = e0 & 2;
            let mut pos = (e0 & 1) != 0;
            let tsp = tm.ts.as_ptr();
            let mut tx = unsafe &tsp[t as usize];
            let mut op = tx.op;
            for _u in 0..FACTS_MAX * 4 {
                if op == T_NOT {
                    t = tx.a;
                    pos = !pos;
                    tx = unsafe &tsp[t as usize];
                    op = tx.op;
                    continue;
                }
                if op == T_AND && pos || op == T_OR && !pos {
                    self.ml_todo.push(tx.a as u64 << 2 | g | pos as u64);
                    t = tx.b;
                    tx = unsafe &tsp[t as usize];
                    op = tx.op;
                    continue;
                }
                break;
            }
            if op == T_BOOL {
                continue;
            }
            let e = t as u64 << 2 | g | pos as u64;
            let xa = tx.a;
            let xb = tx.b;
            let mut lit = NONE_LIT;
            if op == T_AND || op == T_OR {
                // A case the SAT search fixed with no decision (level 0) is no choice: taken at once, the
                // literals before each choice hold all those the formula forces (unit propagation).
                if !deferred && !self.model_forced(tm, t, rl) {
                    if g != 0 {
                        self.ml_split_g.push(e);
                    } else {
                        self.ml_split_h.push(e);
                    }
                    continue;
                }
                // A side the literals already make true satisfies it; one they make false leaves the other.
                if unlikely(self.lit_indexed < out.len()) {
                    self.sync_lit_index(tm, out);
                }
                if self.refuted(tm, xa, !pos, REFUTE_DEPTH) || self.refuted(tm, xb, !pos, REFUTE_DEPTH) {
                    continue;
                }
                let side = if self.refuted(tm, xa, pos, REFUTE_DEPTH) {
                    xb
                } else if self.model_val(tm, xa) == pos || self.refuted(tm, xb, pos, REFUTE_DEPTH) {
                    xa
                } else {
                    xb
                };
                self.ml_todo.push(side as u64 << 2 | g | pos as u64);
                continue;
            }
            if op == T_EQ || op == T_NE {
                let wa = unsafe tsp[xa as usize].w;
                let wb = unsafe tsp[xb as usize].w;
                if wa == W_BOOL && wb == W_BOOL {
                    if !deferred && !self.model_forced(tm, t, rl) {
                        if g != 0 {
                            self.ml_split_g.push(e);
                        } else {
                            self.ml_split_h.push(e);
                        }
                        continue;
                    }
                    // Equal booleans: the closure merges them, so that `f(a)` and `f(b)` are one value.
                    let va = self.model_val(tm, xa);
                    let vb = self.model_val(tm, xb);
                    if va == vb {
                        lit = tlit(t, SEL_ATOM, op == T_EQ);
                    }
                    self.ml_todo.push(xa as u64 << 2 | g | va as u64);
                    self.ml_todo.push(xb as u64 << 2 | g | vb as u64);
                } else if wa != W_BOOL && wa != 0 && wb != W_BOOL && wb != 0 && op == T_EQ != pos {
                    let lt_var = self.kn.skel().atom_var(t, SEL_LT);
                    if !deferred && !(lt_var != NONE && self.sat.level_of(lt_var) <= rl) {
                        if g != 0 {
                            self.ml_split_g.push(e);
                        } else {
                            self.ml_split_h.push(e);
                        }
                        continue;
                    }
                    // A disequality of integers: the order the model takes.
                    lit = if lt_var != NONE && self.sat.holds(lt_var) {
                        tlit(t, SEL_LT, true)
                    } else {
                        tlit(t, SEL_GT, true)
                    };
                } else {
                    lit = tlit(t, SEL_ATOM, pos);
                }
            } else {
                lit = tlit(t, SEL_ATOM, pos);
            }
            if lit != NONE_LIT {
                // A boolean unknown shares no unknown with a theory's literal: it roots no cone.
                if g != 0 && *root == NONE_LIT && op != T_VAR {
                    *root = lit;
                }
                if !self.has_lit(lit) {
                    out.push(lit);
                }
            }
        }
        return false;
    }

    // Incrementally index `lits[lit_indexed..]` into O(1) bitmask and `v == k` tables for `refuted`.
    fn sync_lit_index(self: &mut Self, tm: &Terms, lits: &Vector<u64>) {
        if self.lit_indexed >= lits.len() {
            return;
        }
        let nt = tm.ts.len();
        if self.lit_slots.len() < nt {
            self.lit_slots.resize_default(nt);
        }
        let now = self.lit_now;
        let lp = lits.as_ptr();
        let lsp = self.lit_slots.as_mut_ptr();
        let n = lits.len();
        let mut changed = false;
        for j in self.lit_indexed..n {
            let l = unsafe lp[j];
            let ti = (l >> 3) as usize;
            let bit = 1u8 << (l & 7) as u8;
            let sl = unsafe (lsp + ti);
            if unsafe (*sl).lit_stamp == now {
                let old = unsafe (*sl).lit_bits;
                if (old & bit) == 0 {
                    unsafe (*sl).lit_bits = old | bit;
                    changed = true;
                }
            } else {
                unsafe (*sl).lit_stamp = now;
                unsafe (*sl).lit_bits = bit;
                changed = true;
            }
            if (l >> 1 & 3) == SEL_ATOM {
                let y = tm.ref_at(ti as u32);
                if (y.op == T_EQ || y.op == T_NE) && y.op == T_EQ == ((l & 1) == 1) {
                    let (k2, v2) = pick(tm.ref_at(y.b).op == T_INT, (y.b, y.a), (y.a, y.b));
                    if tm.ref_at(k2).op == T_INT && tm.ref_at(v2).op != T_INT {
                        let vk = v2 as u64;
                        switch self.eqc_map.get(&vk) {
                            None => {
                                let idx = self.eqc_pair.len() as u32;
                                self.eqc_pair.push(ti as u64 | NONE as u64 << 32);
                                self.eqc_map.insert(vk, idx);
                            },
                            Some(idxp) => {
                                let idx = (*idxp) as usize;
                                let pair = self.eqc_pair[idx];
                                if (pair >> 32) as u32 == NONE {
                                    let t1 = (pair & 0xFFFFFFFFu64) as u32;
                                    let y1 = tm.ref_at(t1);
                                    let k1 = pick(tm.ref_at(y1.b).op == T_INT, y1.b, y1.a);
                                    if tm.ref_at(k1).k_ix != tm.ref_at(k2).k_ix && *tm.num_ref(tm.ref_at(k1)) != *tm.num_ref(
                                        tm.ref_at(k2),
                                    ) {
                                        self.eqc_pair.set(idx, t1 as u64 | ti as u64 << 32);
                                    }
                                }
                            },
                        }
                    }
                }
            }
        }
        self.lit_indexed = lits.len();
        if changed {
            self.ref_now = self.ref_now.wrapping_add(1);
            if unlikely(self.ref_now == 0) {
                let lsp2 = self.lit_slots.as_mut_ptr();
                for j in 0..self.lit_slots.len() {
                    unsafe lsp2[j].ref_stamp = 0;
                }
                self.ref_now = 1;
            }
        }
    }

    @always_inline
    const fn has_lit(self: &Self, lit: u64) bool {
        let ti = (lit >> 3) as usize;
        if ti >= self.lit_slots.len() {
            return false;
        }
        let sl = unsafe (self.lit_slots.as_ptr() + ti);
        return unsafe (*sl).lit_stamp == self.lit_now && (unsafe (*sl).lit_bits & 1u8 << (lit & 7) as u8) != 0;
    }

    /// Drop the lemmas: the terms they name are gone.
    pub(package) fn forget(self: &mut Self) {
        if !self.dirty {
            return;
        }
        self.dirty = false;
        self.sat.inc_reset();
        const KEEP: usize = 16384;
        const VA_CAP: usize = 8 * 1024 * 1024;
        self.cc_valid = false;
        self.fails.clear_keeping(4096);
        vec_decommit_keep(&mut self.fatom, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.fval_i64, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.fval_big, KEEP, VA_CAP);
        if self.fstart.capacity() * sizeof(u32) > VA_CAP {
            self.fstart = Vector::<u32>::new();
            self.fstart.push(0);
        } else {
            vec_decommit_trunc(&mut self.fstart, 1, KEEP, VA_CAP);
        }
        if self.warm.len() > 4096 {
            self.warm = Map::<u32, Num>::new();
        } else {
            self.warm.clear();
        }
        self.kn.shrink();
        self.sat.shrink(true);
        self.lp.shrink();
        self.pf.shrink();
        vec_decommit_keep(&mut self.model, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.mval, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.stack, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lrows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lpool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.erows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.epool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.crows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cpool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.frames, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.fixes, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.gden, KEEP, VA_CAP);
        if self.model_slots.len() > 32768 {
            vec_decommit_keep(&mut self.model_slots, KEEP, VA_CAP);
            self.m_now = 0;
        }
        if self.lit_slots.len() > 8192 {
            vec_decommit_keep(&mut self.lit_slots, KEEP, VA_CAP);
            self.lit_now = 0;
            self.ref_now = 0;
        }
        self.eqc_map.clear_keeping(4096);
        vec_decommit_keep(&mut self.eqc_pair, KEEP, VA_CAP);
        self.eqm_head.clear_keeping(4096);
        vec_decommit_keep(&mut self.eqm_prev, KEEP, VA_CAP);
        if self.bv_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.bv_stamp, KEEP, VA_CAP);
            self.bv_now = 0;
        }
        if self.ring_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.ring_stamp, KEEP, VA_CAP);
            self.ring_now = 0;
        }
        vec_decommit_keep(&mut self.ring_lspan, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ring_bloom, KEEP, VA_CAP);
        self.leaf_ix.clear_keeping(4096);
        vec_decommit_keep(&mut self.leaf_span, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.leaf_bloom, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.leaf_data, KEEP, VA_CAP);
        self.leaf_tm_ptr = 0;
        self.leaf_tm_len = 0;
        vec_decommit_keep(&mut self.sort_buf, KEEP, VA_CAP);
        if self.ratom_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.ratom_stamp, KEEP, VA_CAP);
            self.ratom_now = 0;
        }
        if self.op_seen_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.op_seen_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.op_flags, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.op_form_h, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.op_model_h, KEEP, VA_CAP);
            self.op_seen_now = 0;
        }
        if self.s_ht.len() > 32768 {
            vec_decommit_keep(&mut self.s_ht, KEEP, VA_CAP);
            self.s_ht_now = 0;
        }
        vec_decommit_keep(&mut self.s_bh_slot, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_active, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_bnext, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_multi, KEEP, VA_CAP);
        if self.seen.len() > 32768 {
            vec_decommit_keep(&mut self.seen, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.sedge, KEEP, VA_CAP);
            self.now = 0;
        }
        vec_decommit_keep(&mut self.cc_prev_lits, KEEP, VA_CAP);
        self.cc_tm_ptr = 0;
        self.cc_tm_gen = 0;
        vec_decommit_keep(&mut self.cc_term, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_consts, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sels, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_apps, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_seq_at, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_seq_viewa, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.rep, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.next, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.size, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ostart, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.olist, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uhead, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.unext, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uval, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ehead, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_k_terms, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_h, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_id, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_base, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_comm, KEEP, VA_CAP);
        if self.cc_lit_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.cc_lit_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_p1, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_p2, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_i1, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_i2, KEEP, VA_CAP);
            self.cc_lit_now = 0;
        }
        vec_decommit_keep(&mut self.edges, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.enext, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.pend, KEEP, VA_CAP);
        self.uf.clear_keeping(8192);
        self.cc_ix.clear_keeping(8192);
        self.sig.clear_keeping(8192);
        self.sig_base_valid = false;
        self.sig_undo.clear_copy();
        self.cc_sig_base_undo.clear_copy();
        self.cc_init_cong.clear_copy();
        self.memo.clear_keeping(8192);
        self.eqk.clear_keeping(8192);
        self.tested.clear_keeping(8192);
        self.stated_eqs.clear_keeping(8192);
        self.eq_seen.clear_keeping(8192);
        self.opp_seen.clear_keeping(8192);
        self.ag_byv.clear_keeping(8192);
        self.ag_sig.clear_keeping(8192);
        self.br_ix.clear_keeping(8192);
        self.sel_views.clear_keeping(32768);
        self.kuf.ix.clear_keeping(8192);
        self.s_min_at.clear_keeping(8192);
        const VA_SM: usize = 8 * 1024 * 1024;
        vec_decommit_keep(&mut self.ag_val, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_has, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_held, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_size, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_next, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_pos, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_neg, KEEP, VA_SM);
        vec_decommit_keep(&mut self.jroot, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_atoms, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_ea, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_eb, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_ek, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_er, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_has_lo, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_has_hi, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_lo, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_hi, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_lo_id, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_hi_id, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_lo_d, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_hi_d, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_log_prev, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_log_r, KEEP, VA_SM);
        vec_decommit_keep(&mut self.sim_val, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.sim_model, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_imp_lits, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_imp_cuts, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_imp_part, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_cur, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_ch, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_first, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_trial, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_model, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_mval, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_bits_sub, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_bits_in, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_bits_rest, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_ref_iseq, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_ref_cands, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_ref_sure, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_exp_path, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_exp_args, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_two, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_va, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_vb, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_vt, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_ref, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_class_fs, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_first, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_second, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_ra, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_rb, KEEP, VA_SM);
    }

    // Whether the theory literals `lits` cannot all hold, by a proof the kernel accepts: the theory
    // solvers, then with `bits` a SAT refutation of the bits of the literals that share unknowns with the
    // goal's (`cone`), when they hold a bit operation. Without `guess` the theories test only the
    // equalities of one linear form (`refute`).
    fn lemma_with(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, bits: bool, guess: bool) bool {
        // A lemma refutes literals that hold all of its own.
        if self.kn.subsumed(lits) {
            return true;
        }
        // Literals the solvers did not refute earlier in the walk, with the same switches, are not tried
        // again (the prover's stages and the search's models reach many such sets again): their model
        // comes back. A hash that collides only loses a proof.
        let mut key = lits_hash(lits) ^ root.wrapping_mul(0x9E3779B97F4A7C15);
        key = key ^ bits as u64 << 1 ^ guess as u64 << 2 ^ self.nla_allowed as u64 << 3 ^ self.lp.ovf.wide as u64 << 4;
        if let Some(e) = self.fails.get(&key) {
            let (start, end) = (self.fstart[(*e) as usize] as usize, self.fstart[(*e) as usize + 1] as usize);
            self.model.clear_copy();
            self.mval.clear_copy();
            for q in start..end {
                let fa = self.fatom[q];
                let fv = self.fval_i64[q];
                if (fa & 0x80000000u32) == 0 {
                    self.model.push(fa);
                    self.mval.push(Num::from_i64(fv));
                } else {
                    self.model.push(fa & 0x7FFFFFFFu32);
                    self.mval.push(self.fval_big[fv as usize]);
                }
            }
            return false;
        }
        self.sat_cut = false;
        if self.lemma_found(tm, lits, root, bits, guess) {
            return true;
        }
        // A failure for want of steps is not one of the literals.
        if self.steps <= self.limit && !self.gave_up && !self.sat_cut {
            if self.fails.len() >= FAILS_KEPT {
                self.fails.clear();
                self.fatom.clear_copy();
                self.fval_i64.clear_copy();
                self.fval_big.clear_copy();
                self.fstart.truncate_copy(1);
            }
            self.fails.insert(key, (self.fstart.len() - 1) as u32);
            let n = self.model.len();
            self.fatom.reserve(n);
            self.fval_i64.reserve(n);
            for q in 0..n {
                let a = self.model[q];
                let v = self.mval[q];
                if fits_i64(&v) && (a & 0x80000000u32) == 0 {
                    self.fatom.push(a);
                    self.fval_i64.push(v.limb(0) as i64);
                } else {
                    let bi = self.fval_big.len() as i64;
                    self.fval_big.push(v);
                    self.fatom.push(a | 0x80000000u32);
                    self.fval_i64.push(bi);
                }
            }
            self.fstart.push(self.fatom.len() as u32);
        }
        return false;
    }

    // `lemma_with`, past the lemmas and the failures it keeps.
    fn lemma_found(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, bits: bool, guess: bool) bool {
        // The theories first: where they decide, they cost a fraction of a SAT search.
        self.cc_big = false;
        self.lp.big = false;
        self.last_lemma_bits = false;
        if let Some(built) = self.kn.state(tm, lits) {
            let ovf0 = self.lp.ovf_seen;
            self.lp.ovf_seen = false;
            self.lp.ovf.hit = false;
            let mut ref_ok = self.refute(tm, built.get(), guess);
            let ref_ovf = self.lp.ovf.hit || self.lp.ovf_seen;
            if !ref_ok && !self.lp.ovf.wide && ref_ovf && built.get().rows.len() <= 128 {
                self.lp.ovf.wide = true;
                ref_ok = self.refute(tm, built.get(), guess);
                self.lp.ovf.wide = false;
            }
            self.lp.ovf_seen = ovf0 || ref_ovf;
            if ref_ok {
                if self.kn.lemma(tm, built, &self.pf) {
                    return true;
                }
            } else {
                self.kn.recycle(built);
            }
        }
        // Past the closure's or the tableau's bound the theories decide nothing: at the last check of a
        // model (`guess`), the literals near the goal's (`ring_refute`), one and two steps away, each set
        // where it is new and fewer, within RING_STEPS.
        if guess && (self.cc_big || self.lp.big) && root != NONE_LIT && self.ring_refute(tm, lits, root, guess) {
            return true;
        }
        // No bits hold an exact integer at first (`Blaster::run`): such a literal stays out, and the others
        // refute alone; with the goal's own literal out, no SAT search. Then, where that left out a literal
        // whose exact integers the bits bound (`names_exact`), once more with those literals in.
        let mut sub = replace(&mut self.s_bits_sub, Vector::<u64>::new());
        let mut in_sub = replace(&mut self.s_bits_in, Vector::<bool>::new());
        let mut res = false;
        for pass in 0..2u32 {
            sub.clear_copy();
            in_sub.clear_copy();
            let mut bounded = false;
            if bits && Solver::has_bits(tm, lits) {
                self.cone(tm, lits, root, &mut in_sub);
                for j in 0..lits.len() {
                    if !in_sub[j] {
                        continue;
                    }
                    let t = (lits[j] >> 3) as u32;
                    if self.names_exact(tm, t, pass == 0) {
                        bounded = bounded || pass == 0 && !self.names_exact(tm, t, false);
                        in_sub.set(j, false);
                        if lits[j] == root {
                            sub.clear_copy();
                            break;
                        }
                    } else {
                        sub.push(lits[j]);
                    }
                }
            }
            if self.bits_refute(tm, lits, &sub, &in_sub, guess, pass == 0) {
                self.last_lemma_bits = true;
                res = true;
                break;
            }
            if !bounded {
                break;
            }
        }
        self.s_bits_sub = sub;
        self.s_bits_in = in_sub;
        return res;
    }

    // Decode an unsigned bit vector (`len <= 128`) from the current SAT/sim model.
    const fn eval_model_u128(self: &Self, bits: &Vector<u32>) u128 {
        let n = bits.len().min(128);
        let mut u: u128 = 0;
        for i in 0..n {
            if self.bit_of(bits[i]) {
                u |= 1u128 << i;
            }
        }
        return u;
    }

    // Decode a signed two's-complement bit vector (`len <= 63`) from the current SAT/sim model.
    const fn eval_model_i64(self: &Self, bits: &Vector<u32>) i64 {
        let n = bits.len();
        if n == 0 {
            return 0;
        }
        let mut u: u64 = 0;
        for i in 0..n {
            if self.bit_of(bits[i]) {
                u |= 1u64 << i as u64;
            }
        }
        if n < 64 && self.bit_of(bits[n - 1]) {
            u |= ~((1u64 << n as u64) - 1);
        }
        return u as i64;
    }

    fn ensure_heavy_permit(self: &mut Self) {
        if self.bits_pool != null && !self.heavy_held {
            unsafe (*self.bits_pool).acquire_heavy_permit();
            self.heavy_held = true;
        }
    }

    // Solve `self.kn.bits()` with in-place CEGAR refinement for abstracted nonlinear ops (`mul`/`div`/`rem`).
    fn solve_bits_cegar(self: &mut Self, tm: &Terms, budget: u32, use_sim: bool) u8 {
        let mut rem_budget = budget;
        let mut va = replace(&mut self.s_cegar_va, Vector::<u32>::new());
        let mut vb = replace(&mut self.s_cegar_vb, Vector::<u32>::new());
        let mut vt = replace(&mut self.s_cegar_vt, Vector::<u32>::new());
        let mut refine_ids = replace(&mut self.s_cegar_ref, Vector::<u32>::new());
        let mut out_r: u8 = SAT_ABORT;
        for round in 0..4u32 {
            self.sim_active = false;
            let r = if use_sim && self.kn.bits().simulate(&mut self.sim_val, &mut self.sim_model) {
                self.sim_active = true;
                self.sat.steps = 0;
                SAT_MODEL
            } else {
                let mut step_cap = rem_budget;
                if !self.bits_is_float && self.kn.bits().has_nonlin && self.kn.bits().cnf.nv >= 20000 && step_cap > 128000 {
                    step_cap = 128000;
                }
                let res = self.sat.solve_checked(self.kn.blast_begin_lr(), step_cap, true);
                let spent_s = self.sat.steps;
                let _ = self.spend(spent_s / SAT_STEP_COST);
                rem_budget = rem_budget.saturating_sub(spent_s);
                res
            };
            if r != SAT_MODEL || !self.kn.bits().has_unrefined() {
                out_r = r;
                break;
            }
            if round >= 2 {
                self.ensure_heavy_permit();
                if !self.kn.bits_mut().refine_all_abst(tm) {
                    self.sim_active = false;
                    out_r = SAT_ABORT;
                    break;
                }
                if rem_budget == 0 {
                    self.sim_active = false;
                    out_r = SAT_ABORT;
                    break;
                }
                continue;
            }
            refine_ids.clear_copy();
            let na = self.kn.bits().abst.len();
            for i in 0..na {
                let e = self.kn.bits().abst[i];
                if e.refined {
                    continue;
                }
                let x = tm.at(e.t);
                let mut ok_entry = false;
                if x.op == T_MUL && e.kk <= 128 {
                    if self.kn.bits_mut().term_bits(tm, x.a, e.kk, &mut va) && self.kn.bits_mut().term_bits(
                        tm,
                        x.b,
                        e.kk,
                        &mut vb,
                    ) {
                        vt.clear_copy();
                        for bi in 0..e.kk as usize {
                            vt.push(self.kn.bits().vecs[e.start as usize + bi]);
                        }
                        let au = self.eval_model_u128(&va);
                        let bu = self.eval_model_u128(&vb);
                        let tu = self.eval_model_u128(&vt);
                        let mask: u128 = if e.kk == 128 {
                            ~0u128
                        } else {
                            (1u128 << e.kk as usize) - 1
                        };
                        ok_entry = (au.wrapping_mul(&bu) & mask) == (tu & mask);
                    }
                } else if x.op != T_MUL && e.kk <= 64 {
                    let wa = tm.ref_at(x.a).w;
                    let wb = tm.ref_at(x.b).w;
                    let op_w = if exact_w(wa) || exact_w(wb) {
                        64u32
                    } else {
                        (wa as u32 + 1).max(wb as u32 + 1)
                    };
                    if op_w <= 63 && self.kn.bits_mut().term_bits(tm, x.a, op_w, &mut va) && self.kn.bits_mut().term_bits(
                        tm,
                        x.b,
                        op_w,
                        &mut vb,
                    ) {
                        vt.clear_copy();
                        for bi in 0..e.kk as usize {
                            vt.push(self.kn.bits().vecs[e.start as usize + bi]);
                        }
                        let av = self.eval_model_i64(&va);
                        let bv = self.eval_model_i64(&vb);
                        let tv = self.eval_model_i64(&vt);
                        if bv == 0 {
                            ok_entry = true;
                        } else if !(av == i64::MIN && bv == -1) {
                            let qv = av / bv;
                            let rv = av % bv;
                            let mut defined = true;
                            if !exact_w(x.w) {
                                let (lo, hi) = Terms::range(x.w, x.sg);
                                if fits_i64(&lo) && fits_i64(&hi) {
                                    defined = qv >= lo.to_i64() && qv <= hi.to_i64();
                                } else {
                                    defined = false;
                                }
                            }
                            if !defined {
                                ok_entry = true;
                            } else {
                                ok_entry = pick(x.op == T_DIV, qv == tv, rv == tv);
                            }
                        }
                    }
                }
                if !ok_entry {
                    refine_ids.push(i as u32);
                }
            }
            if refine_ids.len() == 0 {
                out_r = SAT_MODEL;
                break;
            }
            let mut need_heavy = false;
            for j in 0..refine_ids.len() {
                let re = self.kn.bits().abst[refine_ids[j] as usize];
                if re.kk > 65 || tm.ref_at(re.t).op != T_MUL {
                    need_heavy = true;
                    break;
                }
            }
            if need_heavy {
                self.ensure_heavy_permit();
            }
            let mut failed_ref = false;
            for j in 0..refine_ids.len() {
                if !self.kn.bits_mut().refine_one(tm, refine_ids[j] as usize) {
                    failed_ref = true;
                    break;
                }
            }
            if failed_ref || rem_budget == 0 {
                self.sim_active = false;
                out_r = SAT_ABORT;
                break;
            }
        }
        va.clear_copy();
        vb.clear_copy();
        vt.clear_copy();
        refine_ids.clear_copy();
        self.s_cegar_va = va;
        self.s_cegar_vb = vb;
        self.s_cegar_vt = vt;
        self.s_cegar_ref = refine_ids;
        if out_r == SAT_ABORT {
            self.sim_active = false;
        }
        return out_r;
    }

    // The SAT search of `lemma_found` over literals `sub` (from `lits`), with exact integers left out
    // (`strict`) or bounded ones in: true where it refutes them.
    fn bits_refute(
        self: &mut Self,
        tm: &Terms,
        lits: &Vector<u64>,
        sub: &Vector<u64>,
        in_sub: &Vector<bool>,
        guess: bool,
        strict: bool,
    ) bool {
        if sub.len() == 0 || !Solver::has_bits(tm, sub) {
            return false;
        }
        let heavy = Solver::has_float_lits(tm, sub);
        self.bits_is_float = heavy;
        if self.bits_pool != null {
            let bp = unsafe &*self.bits_pool;
            let mut slot = bp.take(heavy);
            self.heavy_held = heavy;
            self.swap_bits_slot(slot.deref_mut());
            let ok = self.bits_refute_inner(tm, lits, sub, in_sub, guess, strict);
            self.swap_bits_slot(slot.deref_mut());
            let rel_extra = !heavy && self.heavy_held;
            self.heavy_held = false;
            bp.give(slot, heavy, rel_extra);
            if rel_extra {
                bp.release_heavy_permit();
            }
            return ok;
        }
        return self.bits_refute_inner(tm, lits, sub, in_sub, guess, strict);
    }

    fn bits_refute_inner(
        self: &mut Self,
        tm: &Terms,
        lits: &Vector<u64>,
        sub: &Vector<u64>,
        in_sub: &Vector<bool>,
        guess: bool,
        strict: bool,
    ) bool {
        if sub.len() != 0 && Solver::has_bits(tm, sub) && self.kn.blast_cegar(tm, sub) {
            if self.bits_pool == null {
                self.kn.reset_inc();
                self.sat.inc_reset();
            }
            // An attempt before a split (no `guess`) has a smaller SAT search: its literals often have a
            // model the split then removes, and a search for that model can take all the steps.
            let main_cap = pick(self.bits_cap != 0, self.bits_cap, SAT_STEPS);
            let cap = pick(guess, main_cap, SAT_EARLY_STEPS.min(main_cap));
            let budget = self.sat_budget(cap);
            let r = self.solve_bits_cegar(tm, budget, true);
            if r == SAT_REFUTED {
                self.sim_active = false;
                return self.kn.blast_lemma_lr();
            }
            if r == SAT_MODEL {
                // The goal's literals have a model; the others share none of its unknowns.
                self.sat_model();
            } else if r == SAT_ABORT {
                self.bits_aborted = true;
            }
            self.sim_active = false;
            // A search its own cap stopped stops there again; one the steps left or a probe cap stopped may not.
            self.sat_cut = self.sat_cut || r == SAT_ABORT && (budget < cap || self.bits_cap != 0);
            if r != SAT_MODEL || !guess {
                return false;
            }
            // The others can still contradict each other: the skeleton takes a side of a hypothesis's
            // disjunction (a comparison of a NaN) that the theories refute apart from the goal.
            let mut rest = replace(&mut self.s_bits_rest, Vector::<u64>::new());
            rest.clear_copy();
            for j in 0..lits.len() {
                if !in_sub[j] && !self.names_exact(tm, (lits[j] >> 3) as u32, strict) {
                    rest.push(lits[j]);
                }
            }
            let mut ok2 = false;
            if Solver::has_bits(tm, &rest) && self.kn.blast_cegar(tm, &rest) {
                let b2 = self.sat_budget(cap);
                let r2 = self.solve_bits_cegar(tm, b2, true);
                self.sim_active = false;
                if r2 == SAT_REFUTED {
                    ok2 = self.kn.blast_lemma_lr();
                } else if r2 == SAT_ABORT {
                    self.bits_aborted = true;
                    self.sat_cut = self.sat_cut || b2 < cap || self.bits_cap != 0;
                }
            }
            self.s_bits_rest = rest;
            return ok2;
        }
        return false;
    }

    // Whether formula `t` taken with polarity `pos` (a side of a split: an `or` that holds, an `and` that
    // fails) is false by the literals `lits` alone: a constant, an atom whose opposite literal they hold, a
    // conjunction with such a part, a disjunction of such parts; `depth` levels deep.
    fn refuted(self: &mut Self, tm: &Terms, t0: u32, pos0: bool, depth0: u32) bool {
        let tsp = tm.ts.as_ptr();
        let mut t = t0;
        let mut pos = pos0;
        let mut depth = depth0;
        let mut tx = unsafe &tsp[t as usize];
        let mut op = tx.op;
        if op == T_NOT || op == T_BOOL || op == T_EQ || op == T_NE {
            for _ in 0..REFUTE_DEPTH + 1 {
                if op == T_NOT {
                    if depth == 0 {
                        return false;
                    }
                    t = tx.a;
                    pos = !pos;
                    depth -= 1;
                } else if op == T_BOOL {
                    return tx.k_ix != 0 != pos;
                } else if (op == T_EQ || op == T_NE) && depth != 0 {
                    let xa = tx.a;
                    let ax = unsafe &tsp[xa as usize];
                    if ax.w == W_BOOL {
                        let xb = tx.b;
                        let bx = unsafe &tsp[xb as usize];
                        if bx.op == T_BOOL {
                            let same = bx.k_ix != 0 == (op == T_EQ);
                            t = xa;
                            pos = pos == same;
                            depth -= 1;
                        } else if ax.op == T_BOOL {
                            let same = ax.k_ix != 0 == (op == T_EQ);
                            t = xb;
                            pos = pos == same;
                            depth -= 1;
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                } else {
                    break;
                }
                tx = unsafe &tsp[t as usize];
                op = tx.op;
            }
        }
        if op == T_AND || op == T_OR {
            if depth == 0 {
                return false;
            }
            let ti = t as usize;
            let tbit = pick(pos, 128u8, 64u8);
            let sl0 = unsafe *(self.lit_slots.as_ptr() + ti);
            if sl0.lit_stamp == self.lit_now && (sl0.lit_bits & tbit) != 0 {
                return true;
            }
            let d1 = (depth + 1).min(15) as u8;
            if sl0.ref_stamp == self.ref_now {
                let fd = sl0.ref_depth;
                let cur = if pos {
                    fd >> 4
                } else {
                    fd & 0xFu8
                };
                if cur >= d1 {
                    return false;
                }
            }
            let xa = tx.a;
            let xb = tx.b;
            let ra = self.refuted(tm, xa, pos, depth - 1);
            // A conjunction that holds (a disjunction that fails) is false where one part is.
            let res = if op == T_AND == pos {
                ra || self.refuted(tm, xb, pos, depth - 1)
            } else {
                ra && self.refuted(tm, xb, pos, depth - 1)
            };
            let sl = unsafe (self.lit_slots.as_mut_ptr() + ti);
            if res {
                if unsafe (*sl).lit_stamp == self.lit_now {
                    unsafe (*sl).lit_bits = unsafe (*sl).lit_bits | tbit;
                } else {
                    unsafe (*sl).lit_stamp = self.lit_now;
                    unsafe (*sl).lit_bits = tbit;
                }
            } else if unsafe (*sl).ref_stamp != self.ref_now {
                unsafe (*sl).ref_stamp = self.ref_now;
                unsafe (*sl).ref_depth = if pos {
                    d1 << 4
                } else {
                    d1
                };
            } else {
                let old = unsafe (*sl).ref_depth;
                let nv = if pos {
                    if old >> 4 < d1 {
                        old & 0xFu8 | d1 << 4
                    } else {
                        old
                    }
                } else if (old & 0xFu8) < d1 {
                    old & 0xF0u8 | d1
                } else {
                    old
                };
                unsafe (*sl).ref_depth = nv;
            }
            return res;
        }
        // Check literal table first (single L1D load) before cold equality-constant / type-bounds paths.
        let sl_a = unsafe *(self.lit_slots.as_ptr() + t as usize);
        if sl_a.lit_stamp == self.lit_now && (sl_a.lit_bits & pick(pos, 1u8, 2u8)) != 0 {
            return true;
        }
        if op == T_EQ || op == T_NE {
            if op == T_EQ == pos && self.eqc_pair.len() != 0 {
                let xa = tx.a;
                let aw = unsafe tsp[xa as usize].w;
                if aw != W_BOOL && aw != 0 {
                    return self.refuted_eqc_slow(tm, t, pos, xa, tx.b);
                }
            }
            return false;
        }
        if op == T_LT || op == T_LE {
            let xa = tx.a;
            let xb = tx.b;
            let ax = unsafe &tsp[xa as usize];
            let bx = unsafe &tsp[xb as usize];
            if ax.w != W_BOOL && ax.w != 0 && bx.w != W_BOOL && bx.w != 0 {
                let op_a = ax.op;
                let op_b = bx.op;
                if op_a == T_INT || op_b == T_INT || op_a == T_REM || op_a == T_BAND || op_b == T_REM || op_b == T_BAND {
                    return self.refuted_ord_slow(tm, op == T_LT, pos, xa, xb);
                }
            }
        }
        return false;
    }

    @cold
    @noinline
    fn refuted_eqc_slow(self: &mut Self, tm: &Terms, t: u32, pos: bool, xa: u32, xb: u32) bool {
        let tsp = tm.ts.as_ptr();
        let ax = unsafe &tsp[xa as usize];
        let bx = unsafe &tsp[xb as usize];
        let (k, v, kop, vop) = if bx.op == T_INT {
            (xb, xa, bx.op, ax.op)
        } else {
            (xa, xb, ax.op, bx.op)
        };
        if kop == T_INT && vop != T_INT {
            let vk = v as u64;
            if let Some(idxp) = self.eqc_map.get(&vk) {
                let pair = self.eqc_pair[(*idxp) as usize];
                let t1 = (pair & 0xFFFFFFFFu64) as u32;
                let y1 = unsafe &tsp[t1 as usize];
                let k1 = pick(unsafe tsp[y1.b as usize].op == T_INT, y1.b, y1.a);
                let conflict_t = if unsafe tsp[k1 as usize].k_ix != unsafe tsp[k as usize].k_ix && tm.num_at(k1) != tm.num_at(
                    k,
                ) {
                    t1
                } else {
                    (pair >> 32) as u32
                };
                if conflict_t != NONE {
                    let conflict_lit = tlit(conflict_t, SEL_ATOM, unsafe tsp[conflict_t as usize].op == T_EQ);
                    let mut two = replace(&mut self.s_two, Vector::<u64>::new());
                    two.clear_copy();
                    two.push(conflict_lit);
                    two.push(tlit(t, SEL_ATOM, pos));
                    let ok = self.lemma_with(tm, &two, NONE_LIT, false, false);
                    self.s_two = two;
                    return ok;
                }
            }
        }
        return false;
    }

    @cold
    @noinline
    const fn refuted_ord_slow(self: &Self, tm: &Terms, strict: bool, pos: bool, xa: u32, xb: u32) bool {
        if pos {
            if let Some(al) = tm.low(xa) {
                if let Some(bh) = tm.high(xb) {
                    return bh < al || strict && bh == al;
                }
            }
        } else if let Some(ah) = tm.high(xa) {
            if let Some(bl) = tm.low(xb) {
                return ah < bl || !strict && ah == bl;
            }
        }
        return false;
    }

    // The SAT steps one run may take: SAT_STEPS, and no more than the steps left.
    const fn sat_budget(self: &Self, cap: u32) u32 {
        return cap.min((self.limit + 1 - self.steps.min(self.limit)).saturating_mul(SAT_STEP_COST));
    }

    // Marks in `in_sub` the literals of `lits` that share an unknown with `root` (the goal's first,
    // `model_lits`; the first literal when the goal has none), directly or through other literals: the
    // rest hold none of their unknowns, so they cannot help refute it.
    fn cone(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, in_sub: &mut Vector<bool>) {
        in_sub.clear_copy();
        in_sub.reserve(lits.len());
        self.uf.clear();
        self.ufirst.clear_copy();
        let mut r = 0usize;
        for j in 0..lits.len() {
            let f = self.unknowns(tm, (lits[j] >> 3) as u32);
            self.ufirst.push(f);
            if lits[j] == root {
                r = j;
            }
        }
        let r0 = self.find(self.ufirst[r]);
        for j in 0..lits.len() {
            in_sub.push(j == r || r0 != NONE && self.find(self.ufirst[j]) == r0);
        }
    }

    // Advance the term-visit stamp (`bv_stamp`), ensuring `nt` slots exist.
    @inline
    fn bv_reset(self: &mut Self, nt: usize) u16 {
        if unlikely(self.bv_stamp.len() < nt) {
            let nl = nt.max(self.bv_stamp.len() * 2);
            vec_grow_zero_u16(&mut self.bv_stamp, nl);
        }
        self.bv_now = self.bv_now.wrapping_add(1);
        if unlikely(self.bv_now == 0) {
            zero_vec(&mut self.bv_stamp);
            self.bv_now = 1;
        }
        return self.bv_now;
    }

    // Try refuting the literals of `lits` within 1 and 2 steps of `root` (sharing a term from
    // `leaves_of`), flattening all literal leaf lists into one CSR with 128-bit `u64x2` SIMD bloom
    // pre-filtering and expanding depth 1 -> 2.
    fn ring_refute(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, guess: bool) bool {
        let n = lits.len();
        let nt = tm.ts.len();
        if unlikely(self.ring_stamp.len() < nt) {
            let nl = nt.max(self.ring_stamp.len() * 2);
            vec_grow_zero_u16(&mut self.ring_stamp, nl);
        }
        self.ring_now = self.ring_now.wrapping_add(1);
        if unlikely(self.ring_now == 0) {
            zero_vec(&mut self.ring_stamp);
            self.ring_now = 1;
        }
        let rnow = self.ring_now;
        let tptr = (tm as *const Terms) as usize;
        if unlikely(tptr != self.leaf_tm_ptr || nt < self.leaf_tm_len) {
            self.leaf_ix.clear();
            self.leaf_span.clear_copy();
            self.leaf_bloom.clear_copy();
            self.leaf_data.clear_copy();
            self.leaf_tm_ptr = tptr;
        }
        self.leaf_tm_len = nt;
        let mut lspan = replace(&mut self.ring_lspan, Vector::<u64>::new());
        let mut taken = replace(&mut self.ring_taken, Vector::<bool>::new());
        let mut add = replace(&mut self.ring_add, Vector::<u32>::new());
        let mut sub = replace(&mut self.ring_sub, Vector::<u64>::new());
        const RING_BLOOM_STACK: usize = 256;
        let mut sbloom: [u64x2; 256] = [u64x2::splat(0u64); 256];
        let use_heap_bloom = n > RING_BLOOM_STACK;
        let mut bloom = if use_heap_bloom {
            let mut b = replace(&mut self.ring_bloom, Vector::<u64x2>::new());
            b.clear_copy();
            b.reserve(n);
            b
        } else {
            Vector::<u64x2>::new()
        };
        lspan.clear_copy();
        taken.clear_copy();
        lspan.reserve(n);
        taken.reserve(n);
        let lp_ptr = lits.as_slice();
        let mut cur_bloom = u64x2::splat(0u64);
        let mut ldata = replace(&mut self.leaf_data, Vector::<u32>::new());
        for j in 0..n {
            let lit = lp_ptr[j];
            let t = (lit >> 3) as u32;
            let (ci, added) = self.leaf_ix.get_or_insert(t, self.leaf_span.len() as u32);
            let mut sp: u64 = 0;
            let bm = if added {
                let s0 = ldata.len();
                self.leaves_of(tm, t, &mut ldata);
                let s1 = ldata.len();
                let mut m0: u64 = 0;
                let mut m1: u64 = 0;
                for q in s0..s1 {
                    let h = (ldata[q] as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
                    let bit = 1u64 << (h >> 58);
                    let hi = h >> 57 & 1;
                    m0 |= bit & hi.wrapping_sub(1);
                    m1 |= bit & 0u64.wrapping_sub(hi);
                }
                let v = u64x2::from_array([m0, m1]);
                sp = s0 as u64 << 32 | (s1 - s0) as u64 + 1;
                self.leaf_span.push(sp);
                self.leaf_bloom.push(v);
                v
            } else {
                sp = self.leaf_span[ci as usize];
                self.leaf_bloom[ci as usize]
            };
            let s0 = (sp >> 32) as usize;
            let s1 = s0 + ((sp & 0xFFFFFFFFu64) as usize - 1);
            lspan.push(s0 as u64 << 32 | s1 as u64);
            if use_heap_bloom {
                bloom.push(bm);
            } else {
                sbloom[j] = bm;
            }
            let is_root = lit == root;
            if is_root {
                cur_bloom = cur_bloom | bm;
                for q in s0..s1 {
                    self.ring_stamp[ldata[q] as usize] = rnow;
                }
            }
            taken.push(is_root);
        }
        let mut prev: usize = 0;
        let mut refuted = false;
        let bp: []u64x2 = if use_heap_bloom {
            bloom.as_slice()
        } else {
            &sbloom[0..n]
        };
        for depth in 0..2u32 {
            add.clear_copy();
            let mut next_bloom = cur_bloom;
            for j in 0..n {
                if taken[j] {
                    continue;
                }
                let bm = bp[j];
                if simd::reduce_or(bm & cur_bloom) == 0 {
                    continue;
                }
                let sp = lspan[j];
                let s0 = (sp >> 32) as usize;
                let s1 = (sp & 0xFFFFFFFFu64) as usize;
                let mut hit = false;
                for q in s0..s1 {
                    if self.ring_stamp[ldata[q] as usize] == rnow {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    taken[j] = true;
                    if depth == 0 {
                        next_bloom = next_bloom | bm;
                        for q in s0..s1 {
                            add.push(ldata[q]);
                        }
                    }
                }
            }
            if depth == 0 {
                cur_bloom = next_bloom;
                for q in 0..add.len() {
                    self.ring_stamp[add[q] as usize] = rnow;
                }
            }
            sub.clear_copy();
            for j in 0..n {
                if taken[j] {
                    sub.push(lp_ptr[j]);
                }
            }
            if sub.len() != prev && sub.len() < n {
                prev = sub.len();
                let lim = self.limit;
                self.limit = lim.min(self.steps.saturating_add(RING_STEPS));
                let mut ok = false;
                if let Some(built) = self.kn.state(tm, &sub) {
                    if self.refute(tm, built.get(), guess) {
                        ok = self.kn.lemma(tm, built, &self.pf);
                    } else {
                        self.kn.recycle(built);
                    }
                }
                self.limit = lim;
                if ok {
                    refuted = true;
                    break;
                }
            }
            if add.len() == 0 {
                break;
            }
        }
        self.leaf_data = ldata;
        self.ring_lspan = lspan;
        if use_heap_bloom {
            self.ring_bloom = bloom;
        }
        self.ring_taken = taken;
        self.ring_add = add;
        self.ring_sub = sub;
        return refuted;
    }

    // The terms under formula `t` an integer or a congruence relates, into `out`: past the arithmetic and
    // the connectives, each other term, and the operands of an application but a member's base (a
    // congruence relates applications through their operands).
    fn leaves_of(self: &mut Self, tm: &Terms, t: u32, out: &mut Vector<u32>) {
        let x0 = tm.ref_at(t);
        let op0 = x0.op;
        if op0 == T_INT || op0 == T_BOOL {
            return;
        }
        if op0 == T_VAR || op0 == T_SEL {
            out.push(t);
            return;
        }
        let now = self.bv_reset(tm.ts.len());
        let bvp = self.bv_stamp.as_mut_slice();
        bvp[t as usize] = now;
        self.queue.clear_copy();
        self.queue.push(t);
        let ap = tm.args.as_slice();
        for _s in 0..LIN_MAX * 16 {
            if self.queue.len() == 0 {
                break;
            }
            let u = self.queue.pop().unwrap();
            let x = tm.ref_at(u);
            let op = x.op;
            if op == T_INT || op == T_BOOL {
                continue;
            }
            let arith = (LEAVES_ARITH_MASK >> op as u64 & 1u64) != 0;
            if !arith {
                out.push(u);
            }
            if arith || op != T_SEL && op != T_VAR {
                if pooled(op) {
                    let start = x.a as usize;
                    let end = start + x.b as usize;
                    self.queue.reserve(x.b as usize);
                    let mut j = start;
                    while j + 4 <= end {
                        let c0 = ap[j];
                        let c1 = ap[j + 1];
                        let c2 = ap[j + 2];
                        let c3 = ap[j + 3];
                        if bvp[c0 as usize] != now {
                            bvp[c0 as usize] = now;
                            self.queue.push(c0);
                        }
                        if bvp[c1 as usize] != now {
                            bvp[c1 as usize] = now;
                            self.queue.push(c1);
                        }
                        if bvp[c2 as usize] != now {
                            bvp[c2 as usize] = now;
                            self.queue.push(c2);
                        }
                        if bvp[c3 as usize] != now {
                            bvp[c3 as usize] = now;
                            self.queue.push(c3);
                        }
                        j += 4;
                    }
                    while j < end {
                        let c = ap[j];
                        if bvp[c as usize] != now {
                            bvp[c as usize] = now;
                            self.queue.push(c);
                        }
                        j += 1;
                    }
                } else if (NO_OPND_MASK >> op as u64 & 1u64) == 0 {
                    let ca = x.a;
                    if bvp[ca as usize] != now {
                        bvp[ca as usize] = now;
                        self.queue.push(ca);
                    }
                    if !unary_op(op) {
                        let cb = x.b;
                        if bvp[cb as usize] != now {
                            bvp[cb as usize] = now;
                            self.queue.push(cb);
                        }
                    }
                }
            }
        }
    }

    // Join the unknowns under formula `t` (the terms the bits leave free) into one set: one of them,
    // NONE when there is none.
    fn unknowns(self: &mut Self, tm: &Terms, t: u32) u32 {
        let now = self.bv_reset(tm.ts.len());
        self.queue.clear_copy();
        self.queue.push(t);
        let mut first = NONE;
        for _s in 0..LIN_MAX * 16 {
            if self.queue.len() == 0 {
                break;
            }
            let u = self.queue.pop().unwrap();
            if self.bv_stamp[u as usize] == now {
                continue;
            }
            self.bv_stamp[u as usize] = now;
            let x = tm.ref_at(u);
            let op = x.op;
            if op == T_INT || op == T_BOOL {
                continue;
            }
            if (ARITH_INT_MASK >> op as u64 & 1u64) != 0 {
                if self.bv_stamp[x.a as usize] != now {
                    self.queue.push(x.a);
                }
                if (UNARY_INT_MASK >> op as u64 & 1u64) == 0 && self.bv_stamp[x.b as usize] != now {
                    self.queue.push(x.b);
                }
                continue;
            }
            // A float operation is defined by its operands' bits, as an integer operation is.
            if float_op(op) {
                if op == T_FFMA {
                    for j in x.a..x.a + x.b {
                        let c = tm.args[j as usize];
                        if self.bv_stamp[c as usize] != now {
                            self.queue.push(c);
                        }
                    }
                } else {
                    if self.bv_stamp[x.a as usize] != now {
                        self.queue.push(x.a);
                    }
                    if !unary_op(op) && self.bv_stamp[x.b as usize] != now {
                        self.queue.push(x.b);
                    }
                }
                continue;
            }
            // A bit count is a function of its operand's bits: the operand's unknowns join its set, so that
            // the facts of the operand go to the bits with the count's definition.
            if is_count(tm, x) {
                let c = tm.args[x.a as usize];
                if self.bv_stamp[c as usize] != now {
                    self.queue.push(c);
                }
            }
            if first == NONE {
                first = u;
            } else {
                let a = self.find(first);
                let b = self.find(u);
                if a != b {
                    self.uf.insert(b, a);
                }
            }
        }
        return first;
    }

    // The set of unknown `u` (`uf`): its root, NONE for NONE.
    fn find(self: &mut Self, u: u32) u32 {
        if u == NONE {
            return NONE;
        }
        let mut x = u;
        for _k in 0..self.uf.len() + 1 {
            let (p, _) = self.uf.get_or_insert(x, x);
            if p == x {
                break;
            }
            let g = *self.uf.get(&p).unwrap();
            self.uf.insert(x, g);
            x = g;
        }
        return x;
    }

    // Whether formula `t` names an integer term of an exact type (`int`, `nat`): any (`strict`), else one whose
    // value has no bound the bits can hold (`Blaster::nat_of`): an unknown or a call of such a type, or an operation past the
    // constants, fixed-width values cast to it, and their sums, differences, products, quotients and
    // remainders.
    fn names_exact(self: &mut Self, tm: &Terms, t: u32, strict: bool) bool {
        let now = self.bv_reset(tm.ts.len());
        let bvp = self.bv_stamp.as_mut_slice();
        self.queue.clear_copy();
        self.queue.push(t);
        for _s in 0..LIN_MAX * 16 {
            if self.queue.len() == 0 {
                return false;
            }
            let u = self.queue.pop().unwrap();
            if bvp[u as usize] == now {
                continue;
            }
            bvp[u as usize] = now;
            let x = tm.ref_at(u);
            let op = x.op;
            if tm.is_int(u) && exact_w(x.w) && (strict || (EXACT_KEEP_MASK >> op as u64 & 1u64) == 0) {
                return true;
            }
            if op == T_CALL || op == T_VAR {
                continue;
            }
            if pooled(op) {
                let ap = tm.args.as_slice();
                for j in x.a..x.a + x.b {
                    let c = ap[j as usize];
                    if bvp[c as usize] != now {
                        self.queue.push(c);
                    }
                }
            } else if (NO_OPND_MASK >> op as u64 & 1u64) == 0 {
                if bvp[x.a as usize] != now {
                    self.queue.push(x.a);
                }
                if !unary_op(op) && bvp[x.b as usize] != now {
                    self.queue.push(x.b);
                }
            }
        }
        return true;
    }

    // Whether a literal of `lits` holds an operation the bits define and the arithmetic does not
    // (`Terms.bitty`).
    const fn has_bits(tm: &Terms, lits: &Vector<u64>) bool {
        for j in 0..lits.len() {
            if (tm.bitty[(lits[j] >> 3) as usize] & 1) != 0 {
                return true;
            }
        }
        return false;
    }

    const fn has_float_lits(tm: &Terms, lits: &Vector<u64>) bool {
        for j in 0..lits.len() {
            if (tm.bitty[(lits[j] >> 3) as usize] & 2) != 0 {
                return true;
            }
        }
        return false;
    }

    const fn has_float_terms(tm: &Terms, hyps: &Vector<u32>, goal: u32) bool {
        if (tm.bitty[goal as usize] & 2) != 0 {
            return true;
        }
        for j in 0..hyps.len() {
            if (tm.bitty[hyps[j] as usize] & 2) != 0 {
                return true;
            }
        }
        return false;
    }

    // The values of the integer unknowns in the SAT model of the bits, as the model.
    fn sat_model(self: &mut Self) {
        self.model.clear_copy();
        self.mval.clear_copy();
        let bl = self.kn.bits();
        let mut v = replace(&mut self.s_exp_args, Vector::<u32>::new());
        v.clear_copy();
        for j in 0..bl.leaves.len() {
            let t = bl.leaves[j];
            bl.leaf_bits(t, &mut v);
            let n = v.len();
            let mut x = Num::zero();
            for i in 0..n {
                x = x + x + wide(self.bit_of(v[n - 1 - i]) as i64);
            }
            if n > 0 && self.bit_of(v[n - 1]) {
                x = x - Num::one().shl(n);
            }
            self.model.push(t);
            self.mval.push(x);
        }
        self.s_exp_args = v;
    }

    // Whether literal `l` holds in the SAT model.
    const fn bit_of(self: &Self, l: u32) bool {
        if l == L_TRUE {
            return true;
        }
        if l == L_FALSE {
            return false;
        }
        let v = (l >> 1) as usize;
        let h = if self.sim_active {
            self.sim_model[v]
        } else {
            self.sat.holds(v as u32)
        };
        return h == ((l & 1) == 0);
    }

    // Whether the theory solvers refute what branch `st` states; the proof is in `pf`, for the kernel.
    // When they do not, an integer model they found is kept (`model`).
    fn refute(self: &mut Self, tm: &Terms, st: &Stated, guess: bool) bool {
        if st.rows.len() == 0 && st.eqs.len() == 0 {
            return false;
        }
        self.pf.clear();
        self.cc_on = false;
        self.cut_for = NONE;
        // The atoms of the rows, but of the rows of a stated equality of two atoms: the closure takes
        // that one, and its atoms need no row of the class (`eq_rows`).
        let nt = tm.ts.len();
        if unlikely(self.ratom_stamp.len() < nt) {
            let nl = nt.max(self.ratom_stamp.len() * 2);
            self.ratom_stamp.resize_default(nl);
        }
        self.ratom_now = self.ratom_now.wrapping_add(1);
        if unlikely(self.ratom_now == 0) {
            zero_vec(&mut self.ratom_stamp);
            self.ratom_now = 1;
        }
        let ranow = self.ratom_now;
        let n_rows = st.rows.len();
        if n_rows != 0 {
            let neqs_in = st.eqs.len();
            let use_eq_map = neqs_in > 4;
            let eqp = st.eqs.as_slice();
            if use_eq_map {
                self.stated_eqs.clear();
                for j in 0..neqs_in {
                    let e = eqp[j];
                    let u = (e >> 32) as u32;
                    let v = e as u32;
                    self.stated_eqs.insert(pair(u.min(v), u.max(v)), 1);
                }
            }
            let rap = self.ratom_stamp.as_mut_slice();
            let rowp = st.rows.as_slice();
            let poolp = st.pool.as_slice();
            for r in 0..n_rows {
                let x = rowp[r];
                if neqs_in != 0 && x.len == 2 && x.k.is_zero() {
                    let p0 = poolp[x.start as usize];
                    let p1 = poolp[x.start as usize + 1];
                    let is_opp = if likely((p0.c.raw & 1) == 0 && (p1.c.raw & 1) == 0) {
                        p0.c.raw.wrapping_add(p1.c.raw) == 0 && p0.c.raw != 0x8000000000000000u64
                    } else {
                        p0.c.is_opposite(&p1.c)
                    };
                    if is_opp {
                        let (u, v) = (p0.atom, p1.atom);
                        let pk = pair(u.min(v), u.max(v));
                        let skip = if use_eq_map {
                            self.stated_eqs.contains_key(&pk)
                        } else {
                            let mut hit = false;
                            for ej in 0..neqs_in {
                                let e = eqp[ej];
                                let eu = (e >> 32) as u32;
                                let ev = e as u32;
                                if pair(eu.min(ev), eu.max(ev)) == pk {
                                    hit = true;
                                    break;
                                }
                            }
                            hit
                        };
                        if skip {
                            continue;
                        }
                    }
                }
                for j in x.start..x.start + x.len {
                    rap[poolp[j as usize].atom as usize] = ranow;
                }
            }
            // The atoms of a product's operands too: an equality that fixes one (`a == 0`) reaches the
            // simplex, which then fixes the product (`fix`).
            if st.has_mul {
                let n_pool = st.pool.len();
                for j in 0..n_pool {
                    let x = tm.ref_at(poolp[j].atom);
                    if x.op != T_MUL || tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT {
                        continue;
                    }
                    let (xa, xb) = (x.a, x.b);
                    for side in 0..2 {
                        self.lin.clear_copy();
                        let mut k = Num::zero();
                        if lin_form(tm, pick(side == 0, xa, xb), Num::one(), &mut k, &mut self.lin, &mut self.stack) {
                            let rap2 = self.ratom_stamp.as_mut_slice();
                            let ln = self.lin.len();
                            for q in 0..ln {
                                rap2[self.lin[q].atom as usize] = ranow;
                            }
                        }
                    }
                }
            }
        }
        self.eqf.clear_copy();
        self.eqk.clear();
        self.tested.clear();
        // A literal and a disequality need the closure too: under `x`, `f(x) != f(true)` is refuted.
        if st.eqs.len() != 0 || st.lits.len() != 0 && st.neqs.len() != 0 {
            if !self.cc_build(tm, st) {
                return false;
            }
            let neq_e = st.eqs.len();
            self.pend.reserve(neq_e);
            let eqp = st.eqs.as_ptr();
            let cfl = self.cc_ix.fast_len();
            let cfp = self.cc_ix.fast_mut_ptr();
            let cfn = self.cc_ix.stamp_now();
            for j in 0..neq_e {
                let e = unsafe eqp[j];
                let t0 = (e >> 32) as u32;
                let t1 = e as u32;
                let u = if likely(t0 as usize < cfl) && unsafe cfp[t0 as usize].stamp == cfn {
                    unsafe cfp[t0 as usize].val
                } else {
                    *self.cc_ix.get(&t0).unwrap()
                };
                let v = if likely(t1 as usize < cfl) && unsafe cfp[t1 as usize].stamp == cfn {
                    unsafe cfp[t1 as usize].val
                } else {
                    *self.cc_ix.get(&t1).unwrap()
                };
                self.pend.push(Edge { u: u, v: v, p: j as u32, q: NONE, kind: E_IN });
            }
            self.lit_edges(tm, st);
            switch self.cc_run(tm, st) {
                Some(c) => {
                    if c {
                        return true;
                    }
                },
                None => {
                    return false;
                },
            }
            self.opp_row_edges(tm, st);
            if self.pend.len() != 0 {
                switch self.cc_run(tm, st) {
                    Some(c) => {
                        if c {
                            return true;
                        }
                    },
                    None => {
                        return false;
                    },
                }
            }
            if self.class_row(tm, st) {
                return true;
            }
        }
        if st.rows.len() >= 48 {
            let broot = self.bound_refute_st(tm, st);
            if broot != NONE {
                self.pf.facts.clear_copy();
                self.pf.trees.push(Tree { root: broot, ha: NONE, hb: NONE, upto: 0 });
                self.pf.end = X_LA;
                self.pf.p = (self.pf.trees.len() - 1) as u32;
                return true;
            }
        }
        let mut tests: u32 = 0;
        let mut is_eq = replace(&mut self.s_ref_iseq, Vector::<bool>::new());
        let mut cands = replace(&mut self.s_ref_cands, Vector::<u64>::new());
        let mut sure = replace(&mut self.s_ref_sure, Vector::<bool>::new());
        is_eq.clear_copy();
        let mut has_is_eq = false;
        let mut res = false;
        for _round in 0..ROUNDS_MAX {
            if self.cc_on && !self.eq_rows(tm) {
                break;
            }
            self.rows_of(tm, st, NONE, NONE);
            let upto = self.pf.facts.len() as u32;
            // From the last integer model: the rows it held hold again, and only the others take pivots. Not
            // over products of atoms: `fix` splits at the model's values of their operands, and the old
            // model's lead branch and bound far from the point near 0 a cold start finds.
            let has_prod = if !st.has_mul && self.eqf.len() == 0 && self.crows.len() == 0 {
                false
            } else {
                self.pool_products(tm)
            };
            let (mut r, mut root) = self.bb(tm, self.warm.len() != 0 && !has_prod);
            // A number past B bits stops the simplex: the rows of small numbers alone may conflict still
            // (`x <= 1`, `1 <= x`, `x <= 0` beside a row of 2^200), first those below the size whose
            // products fit B bits, then those below a quarter of B bits.
            let shifts: [usize; 2] = if self.lp.ovf.wide {
                [NUM_BITS / 2 - 8, NUM_BITS / 4]
            } else {
                [NUM_NARROW / 2 - 8, NUM_NARROW / 4]
            };
            for shift in shifts {
                if r == L_ABORT && self.lp.ovf.hit && self.keep_small_rows(shift) {
                    let again = self.bb(tm, false);
                    r = again.0;
                    root = again.1;
                }
            }
            if r == L_ABORT {
                // Operands with one linear form (`a + (b - 1)` and `(a + b) - 1`) need no simplex model:
                // merge them before giving up so congruence closure can still refute the branch.
                if self.same_form_refute(tm, st) {
                    res = true;
                    break;
                }
                break;
            }
            if r == L_CONFLICT {
                self.pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
                self.pf.end = X_LA;
                self.pf.p = (self.pf.trees.len() - 1) as u32;
                res = true;
                break;
            }
            self.keep_model();
            self.wit = true;
            // An integer model: try the equalities it suggests between the operands of applications.
            if !self.cc_on {
                if !st.has_app && st.eqs.len() == 0 && st.neqs.len() == 0 && st.lits.len() == 0 {
                    break;
                }
                if !self.cc_build(tm, st) {
                    break;
                }
                self.opp_row_edges(tm, st);
            }
            // The congruences the build found merge too.
            let mut merged = self.pend.len() != 0;
            cands.clear_copy();
            sure.clear_copy();
            if !self.suggest(tm, st, true, &mut cands, &mut sure) {
                break;
            }
            // The pairs of one linear form first, then those implied by equalities alone (tiny tableau),
            // and only when neither merges anything, the model's guesses against the full tableau.
            for pass in 0..3u32 {
                if pass >= 1 && (merged || !guess) {
                    break;
                }
                // Values that agree with all the equalities they suggest: no test of these refutes.
                if pass == 1 {
                    let mut open = false;
                    for k in 0..cands.len() {
                        open = open || !sure[k] && !self.tested.contains_key(&cands[k]);
                    }
                    if open && self.wit && self.agreed(tm, st) {
                        break;
                    }
                    if open && !has_is_eq && st.rows.len() + self.eqf.len() * 2 >= 8 {
                        self.eq_row_mask(st, &mut is_eq);
                        has_is_eq = true;
                    }
                    if !open || !has_is_eq {
                        continue;
                    }
                    let mut eq_tests: u32 = 0;
                    self.eq_seen.clear();
                    for k in 0..cands.len() {
                        if sure[k] || self.tested.contains_key(&cands[k]) {
                            continue;
                        }
                        if eq_tests >= TESTS_MAX {
                            break;
                        }
                        if !self.eq_seen.insert_if_new(cands[k], 1) {
                            continue;
                        }
                        let u = (cands[k] >> 32) as u32;
                        let v = cands[k] as u32;
                        if self.rep[u as usize] == self.rep[v as usize] {
                            self.tested.insert(cands[k], 1);
                            continue;
                        }
                        let a = self.cc_term[u as usize];
                        let b = self.cc_term[v as usize];
                        eq_tests += 1;
                        let t1 = self.implied_eq(tm, st, &is_eq, a, b);
                        if t1 == NONE {
                            continue;
                        }
                        let t2 = self.implied_eq(tm, st, &is_eq, b, a);
                        if t2 == NONE {
                            continue;
                        }
                        self.tested.insert(cands[k], 1);
                        self.pend.push(Edge { u: u, v: v, p: t1, q: t2, kind: E_ARITH });
                        merged = true;
                    }
                    continue;
                }
                for k in 0..cands.len() {
                    if sure[k] != (pass == 0) || self.tested.contains_key(&cands[k]) {
                        continue;
                    }
                    let u = (cands[k] >> 32) as u32;
                    let v = cands[k] as u32;
                    let a = self.cc_term[u as usize];
                    let b = self.cc_term[v as usize];
                    // An integer model of the rows where the two differ (`wit`): one of the two tests fails.
                    if pass != 0 && self.wit && self.parted(tm, a, b) {
                        self.tested.insert(cands[k], 1);
                        continue;
                    }
                    if tests >= TESTS_MAX {
                        break;
                    }
                    tests += 1;
                    self.tested.insert(cands[k], 1);
                    if self.rep[u as usize] == self.rep[v as usize] {
                        continue;
                    }
                    let t1 = if pass == 0 {
                        self.implied_same(tm, a, b)
                    } else {
                        self.implied(tm, st, a, b)
                    };
                    if t1 == NONE {
                        continue;
                    }
                    let t2 = if pass == 0 {
                        self.implied_same(tm, b, a)
                    } else {
                        self.implied(tm, st, b, a)
                    };
                    if t2 == NONE {
                        continue;
                    }
                    self.pend.push(Edge { u: u, v: v, p: t1, q: t2, kind: E_ARITH });
                    merged = true;
                }
            }
            if !merged {
                res = self.nla_attempt(tm, st);
                break;
            }
            switch self.cc_run(tm, st) {
                Some(c) => {
                    if c {
                        res = true;
                        break;
                    }
                },
                None => {
                    break;
                },
            }
        }
        self.s_ref_iseq = is_eq;
        self.s_ref_cands = cands;
        self.s_ref_sure = sure;
        return res;
    }

    // Whether a row of `st` over atoms of one class, whose coefficients cancel and whose constant is
    // positive (`a < b` with `a == b`), refutes the branch: it and the class's equalities alone, a few
    // rows where the whole branch's may not fit the tableau (`LP_CELLS_MAX`).
    fn class_row(self: &mut Self, tm: &Terms, st: &Stated) bool {
        for r in 0..st.rows.len() {
            let x = st.rows[r];
            if x.len < 2 || !(Num::zero() < x.k) {
                continue;
            }
            let u0 = switch self.cc_ix.get(&st.pool[x.start as usize].atom) {
                Some(u) => *u,
                None => {
                    continue;
                },
            };
            let mut sum = Num::zero();
            let mut one = true;
            for j in x.start..x.start + x.len {
                let t = st.pool[j as usize];
                switch ck(sum.checked_add(&t.c)) {
                    Some(s) => sum = s,
                    None => {
                        one = false;
                    },
                }
                switch self.cc_ix.get(&t.atom) {
                    Some(u) => {
                        one = one && self.rep[(*u) as usize] == self.rep[u0 as usize];
                    },
                    None => {
                        one = false;
                    },
                }
            }
            if !one || !sum.is_zero() {
                continue;
            }
            let mut fs = replace(&mut self.s_class_fs, Vector::<u32>::new());
            fs.clear_copy();
            for j in x.start + 1..x.start + x.len {
                let u = *self.cc_ix.get(&st.pool[j as usize].atom).unwrap();
                let f = if u == u0 {
                    NONE
                } else {
                    self.explain(u0, u, 0)
                };
                if u != u0 && f == NONE {
                    fs.clear_copy();
                    break;
                }
                if f != NONE {
                    fs.push(f);
                }
            }
            if fs.len() == 0 {
                self.s_class_fs = fs;
                continue;
            }
            self.lrows.clear_copy();
            self.lpool.clear_copy();
            self.lin.clear_copy();
            for j in x.start..x.start + x.len {
                self.lin.push(st.pool[j as usize]);
            }
            self.push_lrow(x.k, RowRef { i: r as u32, kind: RW_IN });
            for j in 0..fs.len() {
                let f = self.pf.facts[fs[j] as usize];
                for d in 0..2 {
                    let (a, b) = pick(d == 0, (f.a, f.b), (f.b, f.a));
                    self.push_diff_lrow(
                        tm,
                        a,
                        b,
                        Num::zero(),
                        RowRef { i: fs[j], kind: pick(d == 0, RW_EQ_LE, RW_EQ_GE) },
                    );
                }
            }
            fs.clear_copy();
            self.s_class_fs = fs;
            let upto = self.pf.facts.len() as u32;
            let (res, root) = self.bb(tm, false);
            if res == L_CONFLICT {
                self.pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
                self.pf.end = X_LA;
                self.pf.p = (self.pf.trees.len() - 1) as u32;
                return true;
            }
        }
        return false;
    }

    // Merge operand pairs that share one linear form without a simplex model, and check whether
    // congruence closure or `class_row` refutes the branch (`L_ABORT` fallback).
    fn same_form_refute(self: &mut Self, tm: &Terms, st: &Stated) bool {
        if !self.cc_on && !self.cc_build(tm, st) {
            return false;
        }
        let mut cands = replace(&mut self.s_ref_cands, Vector::<u64>::new());
        let mut sure = replace(&mut self.s_ref_sure, Vector::<bool>::new());
        cands.clear_copy();
        sure.clear_copy();
        if !self.suggest(tm, st, false, &mut cands, &mut sure) {
            self.s_ref_cands = cands;
            self.s_ref_sure = sure;
            return false;
        }
        let mut sm = false;
        for k in 0..cands.len() {
            if !sure[k] || !self.tested.insert_if_new(cands[k], 1) {
                continue;
            }
            let u = (cands[k] >> 32) as u32;
            let v = cands[k] as u32;
            if self.rep[u as usize] == self.rep[v as usize] {
                continue;
            }
            let a = self.cc_term[u as usize];
            let b = self.cc_term[v as usize];
            let t1 = self.implied_same(tm, a, b);
            if t1 == NONE {
                continue;
            }
            let t2 = self.implied_same(tm, b, a);
            if t2 == NONE {
                continue;
            }
            self.pend.push(Edge { u: u, v: v, p: t1, q: t2, kind: E_ARITH });
            sm = true;
        }
        cands.clear_copy();
        sure.clear_copy();
        self.s_ref_cands = cands;
        self.s_ref_sure = sure;
        if !sm {
            return false;
        }
        switch self.cc_run(tm, st) {
            Some(c) => {
                if c {
                    return true;
                }
            },
            None => {
                return false;
            },
        }
        return self.class_row(tm, st);
    }

    fn implied_same(self: &mut Self, tm: &Terms, a: u32, b: u32) u32 {
        self.lrows.clear_copy();
        self.lpool.clear_copy();
        self.push_diff_lrow(tm, a, b, Num::one(), RowRef { i: NONE, kind: RW_HYP });
        if self.lrows.len() != 1 || self.lrows[0].len != 0 || !(Num::zero() < self.lrows[0].k) {
            return NONE;
        }
        let upto = self.pf.facts.len() as u32;
        let (r, root) = self.bb(tm, false);
        if r != L_CONFLICT {
            return NONE;
        }
        self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
        return (self.pf.trees.len() - 1) as u32;
    }

    // The tree that refutes the rows with the hypothesis `a < b`, NONE when there is none (`wit`: whether
    // the search ended at a model).
    fn implied(self: &mut Self, tm: &Terms, st: &Stated, a: u32, b: u32) u32 {
        self.rows_of(tm, st, a, b);
        self.keep_linked(tm);
        let upto = self.pf.facts.len() as u32;
        // From the rows' model (`refute`): only the hypothesis's row is new. The model of a refutation's
        // own rows starts as near 0 as it can: the equalities it suggests (`suggest`) come from it.
        let (r, root) = self.bb(tm, true);
        self.wit = r == L_FEAS;
        if r != L_CONFLICT {
            return NONE;
        }
        self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
        return (self.pf.trees.len() - 1) as u32;
    }

    // Whether rows `i` and `j` of `st` are negations of one another (together forming a linear equality).
    fn row_eq_opp(st: &Stated, i: usize, j: usize) bool {
        let x = st.rows[i];
        let y = st.rows[j];
        if x.len != y.len || x.len == 0 || !opposite(x.k, y.k) {
            return false;
        }
        for q in 0..x.len {
            let a = st.pool[(x.start + q) as usize];
            let b = st.pool[(y.start + q) as usize];
            if a.atom != b.atom || !opposite(a.c, b.c) {
                return false;
            }
        }
        return true;
    }

    // Marks each row of `st` that has an opposite partner (so the pair states a linear equality).
    fn eq_row_mask(self: &mut Self, st: &Stated, out: &mut Vector<bool>) {
        let n = st.rows.len();
        out.assign_fill(n, false);
        let mut i: usize = 0;
        let mut rem: usize = 0;
        while i + 1 < n {
            if Solver::row_eq_opp(st, i, i + 1) {
                out.set(i, true);
                out.set(i + 1, true);
                i += 2;
            } else {
                rem += (st.rows[i].len != 0) as usize;
                i += 1;
            }
        }
        if i < n && st.rows[i].len != 0 {
            rem += 1;
        }
        if rem < 2 {
            return;
        }
        self.eqm_head.clear();
        vec_simd_fill_u32(&mut self.eqm_prev, n, NONE);
        for r in 0..n {
            if out[r] || st.rows[r].len == 0 {
                continue;
            }
            let x = st.rows[r];
            let mut h: u64 = hmix(0x9E3779B97F4A7C15, x.len);
            for q in 0..x.len {
                h = hmix(h, st.pool[(x.start + q) as usize].atom);
            }
            let mut hprev = NONE;
            if let Some(p) = self.eqm_head.get(&h) {
                hprev = *p;
                let mut cur = hprev;
                for _s in 0..n {
                    if cur == NONE {
                        break;
                    }
                    if Solver::row_eq_opp(st, cur as usize, r) {
                        out.set(cur as usize, true);
                        out.set(r, true);
                        break;
                    }
                    cur = self.eqm_prev[cur as usize];
                }
            }
            if !out[r] {
                self.eqm_prev.set(r, hprev);
                self.eqm_head.insert(h, r as u32);
            }
        }
    }

    // Load the branch's rows (filtered by `mask` when non-empty), `eqf` equalities, and `crows` cuts
    // into `lrows`/`lpool`, optionally running `eliminate` and `nla_rows` (`full`).
    fn load_rows(self: &mut Self, tm: &Terms, st: &Stated, mask: []bool, full: bool) {
        self.lrows.clear_copy();
        self.lpool.clear_copy();
        let nr_st = st.rows.len();
        self.lrows.reserve(nr_st + self.eqf.len() * 2);
        self.lpool.reserve(st.pool.len() + self.eqf.len() * 2);
        let filt = mask.len() != 0;
        let stp = st.pool.as_ptr();
        let rowp = st.rows.as_ptr();
        for r in 0..nr_st {
            if filt && !mask[r] {
                continue;
            }
            let x = unsafe rowp[r];
            let s = x.start as usize;
            let n = x.len as usize;
            // Half of a stated equality of two atoms of one class: the class's own rows (`eq_rows`)
            // state it, and a second copy only widens the tableau.
            if self.cc_on && n == 2 && x.k.is_zero() && self.same_class(unsafe &stp[s], unsafe &stp[s + 1]) {
                continue;
            }
            // `st.rows` are already `merge_terms`-normalized (`add_le`): fast-path when any
            // coefficient is `±1` (gcd == 1), avoiding `self.lin` copy, `merge_terms`, and `coef_gcd`.
            let mut unit = n == 0;
            if !unit {
                for j in s..s + n {
                    let cr = unsafe stp[j].c.raw;
                    if cr == 2u64 || cr == 0xFFFFFFFFFFFFFFFEu64 {
                        unit = true;
                        break;
                    }
                }
            }
            if unit {
                let start = self.lpool.len() as u32;
                for j in s..s + n {
                    self.lpool.push(unsafe stp[j]);
                }
                self.lrows.push(LRow { k: x.k, start: start, len: x.len, r: RowRef { i: r as u32, kind: RW_IN } });
            } else if let Some(g) = coef_gcd(&st.pool, s, s + n) {
                let div_g = !g.is_zero() && g != Num::one();
                let start = self.lpool.len() as u32;
                if div_g {
                    for j in s..s + n {
                        let t = unsafe stp[j];
                        self.lpool.push(LinTerm { c: t.c.div_euclid(&g), atom: t.atom });
                    }
                    let k = Num::zero() - (Num::zero() - x.k).div_euclid(&g);
                    self.lrows.push(LRow { k: k, start: start, len: x.len, r: RowRef { i: r as u32, kind: RW_IN } });
                } else {
                    for j in s..s + n {
                        self.lpool.push(unsafe stp[j]);
                    }
                    self.lrows.push(LRow { k: x.k, start: start, len: x.len, r: RowRef { i: r as u32, kind: RW_IN } });
                }
            }
        }
        let one = Num::one();
        let mone = wide(-1);
        let zero = Num::zero();
        for j in 0..self.eqf.len() {
            let fi = self.eqf[j];
            let f = self.pf.facts[fi as usize];
            let op_a = tm.ref_at(f.a).op;
            let op_b = tm.ref_at(f.b).op;
            let plain_a = op_a != T_INT && op_a != T_ADD && op_a != T_SUB && op_a != T_NEG && op_a != T_MUL;
            let plain_b = op_b != T_INT && op_b != T_ADD && op_b != T_SUB && op_b != T_NEG && op_b != T_MUL;
            if plain_a && plain_b {
                if f.a == f.b {
                    let s0 = self.lpool.len() as u32;
                    self.lrows.push(LRow { k: zero, start: s0, len: 0, r: RowRef { i: fi, kind: RW_EQ_LE } });
                    self.lrows.push(LRow { k: zero, start: s0, len: 0, r: RowRef { i: fi, kind: RW_EQ_GE } });
                } else {
                    let (lo, hi, c_lo, c_hi) = pick(f.a < f.b, (f.a, f.b, one, mone), (f.b, f.a, mone, one));
                    let s0 = self.lpool.len() as u32;
                    self.lpool.push(LinTerm { c: c_lo, atom: lo });
                    self.lpool.push(LinTerm { c: c_hi, atom: hi });
                    self.lrows.push(LRow { k: zero, start: s0, len: 2, r: RowRef { i: fi, kind: RW_EQ_LE } });
                    let s1 = self.lpool.len() as u32;
                    self.lpool.push(LinTerm { c: c_hi, atom: lo });
                    self.lpool.push(LinTerm { c: c_lo, atom: hi });
                    self.lrows.push(LRow { k: zero, start: s1, len: 2, r: RowRef { i: fi, kind: RW_EQ_GE } });
                }
            } else {
                self.lin.clear_copy();
                let mut k0 = zero;
                if lin_form(tm, f.a, one, &mut k0, &mut self.lin, &mut self.stack) && lin_form(
                    tm,
                    f.b,
                    mone,
                    &mut k0,
                    &mut self.lin,
                    &mut self.stack,
                ) {
                    let n0 = self.lin.len();
                    switch merge_terms(&mut self.lin, 0, n0) {
                        Some(n) => {
                            if let Some(g) = coef_gcd(&self.lin, 0, n) {
                                let div_g = !g.is_zero() && g != one;
                                let (k_le, k_ge) = if div_g {
                                    for i in 0..n {
                                        let t = self.lin[i];
                                        self.lin.set(i, LinTerm { c: t.c.div_euclid(&g), atom: t.atom });
                                    }
                                    (zero - (zero - k0).div_euclid(&g), zero - k0.div_euclid(&g))
                                } else {
                                    (k0, zero - k0)
                                };
                                let s0 = self.lpool.len() as u32;
                                for i in 0..n {
                                    self.lpool.push(self.lin[i]);
                                }
                                self.lrows.push(
                                    LRow { k: k_le, start: s0, len: n as u32, r: RowRef { i: fi, kind: RW_EQ_LE } },
                                );
                                let s1 = self.lpool.len() as u32;
                                for i in 0..n {
                                    let t = self.lin[i];
                                    self.lpool.push(LinTerm { c: zero - t.c, atom: t.atom });
                                }
                                self.lrows.push(
                                    LRow { k: k_ge, start: s1, len: n as u32, r: RowRef { i: fi, kind: RW_EQ_GE } },
                                );
                            }
                        },
                        None => {
                            self.lp.ovf_seen = true;
                        },
                    }
                }
            }
        }
        // The cuts of the equalities among these rows, made once for each set of equality facts.
        if full && self.cut_for != self.eqf.len() as u32 {
            self.eliminate();
            self.cut_for = self.eqf.len() as u32;
        }
        for j in 0..self.crows.len() {
            let x = self.crows[j];
            let start = self.lpool.len() as u32;
            for q in x.start..x.start + x.len {
                self.lpool.push(self.cpool[q as usize]);
            }
            self.lrows.push(LRow { k: x.k, start: start, len: x.len, r: x.r });
        }
        if full && self.nla_on {
            self.nla_rows(tm, st);
        }
    }

    // Like `implied`, but loads only the equality rows of `st`, `eqf`, and `crows`.
    fn implied_eq(self: &mut Self, tm: &Terms, st: &Stated, is_eq: &Vector<bool>, a: u32, b: u32) u32 {
        self.load_rows(tm, st, is_eq.as_slice(), false);
        let n_before = self.lrows.len();
        self.push_diff_lrow(tm, a, b, Num::one(), RowRef { i: NONE, kind: RW_HYP });
        if self.lrows.len() == n_before {
            return NONE;
        }
        self.keep_linked(tm);
        if self.lrows.len() <= 1 && (self.lrows.len() == 0 || self.lrows[0].len != 0) {
            return NONE;
        }
        let full_rows = st.rows.len() + self.eqf.len() * 2;
        if self.lrows.len() > 32 || self.lrows.len() * 2 >= full_rows {
            return NONE;
        }
        self.wit = false;
        let upto = self.pf.facts.len() as u32;
        let dr = self.lp.try_diff_i64(tm, &self.lrows, &self.lpool, &self.warm, true);
        if dr == L_FEAS {
            return NONE;
        }
        if dr == L_CONFLICT {
            if !self.spend(1) {
                return NONE;
            }
            let root = self.new_node();
            if !self.leaf(root) {
                return NONE;
            }
            self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
            return (self.pf.trees.len() - 1) as u32;
        }
        if !self.lp.load(tm, &self.lrows, &self.lpool, &self.warm, true) {
            return NONE;
        }
        if !self.spend(1) {
            return NONE;
        }
        let cost = 1 + (self.lp.nr * self.lp.nv / PIVOT_CELLS) as u32;
        let room = ((self.limit + 1 - self.steps.min(self.limit)) / cost + 1).min(32);
        let p0 = self.lp.pivots;
        let r = self.lp.check(room);
        let _ = self.spend((self.lp.pivots - p0).saturating_mul(cost));
        if r != L_CONFLICT {
            return NONE;
        }
        let root = self.new_node();
        if !self.leaf(root) {
            return NONE;
        }
        self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
        return (self.pf.trees.len() - 1) as u32;
    }

    // Whether `p + q` is `a - b` (or `b - a`) for two atoms `a` and `b` the closure merged.
    fn same_class(self: &Self, p: &LinTerm, q: &LinTerm) bool {
        if !opposite(p.c, q.c) || !(p.c == Num::one() || q.c == Num::one()) {
            return false;
        }
        let (u, v) = (self.cc_ix.get(&p.atom), self.cc_ix.get(&q.atom));
        if u.is_none() || v.is_none() {
            return false;
        }
        return self.rep[(*u.unwrap()) as usize] == self.rep[(*v.unwrap()) as usize];
    }

    fn push_diff_lrow(self: &mut Self, tm: &Terms, a: u32, b: u32, mut k: Num, rref: RowRef) {
        self.lin.clear_copy();
        if lin_form(tm, a, Num::one(), &mut k, &mut self.lin, &mut self.stack) && lin_form(
            tm,
            b,
            wide(-1),
            &mut k,
            &mut self.lin,
            &mut self.stack,
        ) {
            self.push_lrow(k, rref);
        }
    }

    // The simplex rows: the branch's, two per equality fact of `eqf`, and the hypothesis `ha < hb`
    // when `ha` is not NONE; each divided by the gcd of its coefficients.
    fn rows_of(self: &mut Self, tm: &Terms, st: &Stated, ha: u32, hb: u32) {
        let empty: [bool; 0] = [];
        self.load_rows(tm, st, empty, true);
        if ha != NONE {
            self.push_diff_lrow(tm, ha, hb, Num::one(), RowRef { i: NONE, kind: RW_HYP });
        }
    }

    // Products of rows (`RW_PROD`) for the product atoms `p == x * y` of the simplex rows: each branch row
    // that names `x` (and `x`'s own bounds) times each bound of `y` (its type's, a branch row of `y`
    // alone), and the same with `x` and `y` exchanged, when every product of two atoms is a product atom
    // of the rows. So `a <= c` and `b >= 0` give `a * b <= c * b`, and two bounds give a bound of their
    // product. At most NLA_ROWS rows.
    fn nla_rows(self: &mut Self, tm: &Terms, st: &Stated) {
        let ms = self.pf.monos.len() as u32;
        for r in 0..self.lrows.len() {
            let x = self.lrows[r];
            for q in x.start..x.start + x.len {
                let a = self.lpool[q as usize].atom;
                let y = tm.ref_at(a);
                if y.op != T_MUL || tm.ref_at(y.a).op == T_INT || tm.ref_at(y.b).op == T_INT {
                    continue;
                }
                let mut seen = false;
                for j in ms..self.pf.monos.len() as u32 {
                    seen = seen || self.pf.monos[j as usize] == a;
                }
                if !seen {
                    self.pf.monos.push(a);
                }
            }
        }
        let mn = self.pf.monos.len() as u32 - ms;
        let mut added: u32 = 0;
        let mut firsts = replace(&mut self.s_nla_first, Vector::<RowRef>::new());
        let mut seconds = replace(&mut self.s_nla_second, Vector::<RowRef>::new());
        let mut ra = replace(&mut self.s_nla_ra, Vector::<LinTerm>::new());
        let mut rb = replace(&mut self.s_nla_rb, Vector::<LinTerm>::new());
        let mut done = false;
        for pi in 0..mn {
            if done {
                break;
            }
            let x = tm.ref_at(self.pf.monos[(ms + pi) as usize]);
            let (xa, xb) = (x.a, x.b);
            for side in 0..2u32 {
                if done {
                    break;
                }
                let (u, v) = if side == 0 {
                    (xa, xb)
                } else {
                    (xb, xa)
                };
                firsts.clear_copy();
                seconds.clear_copy();
                for r in 0..st.rows.len() {
                    let row = st.rows[r];
                    let mut has_u = false;
                    for j in row.start..row.start + row.len {
                        has_u = has_u || st.pool[j as usize].atom == u;
                    }
                    if has_u {
                        firsts.push(RowRef { i: r as u32, kind: RW_IN });
                    }
                    if row.len == 1 && st.pool[row.start as usize].atom == v {
                        seconds.push(RowRef { i: r as u32, kind: RW_IN });
                    }
                }
                for (t0, list) in [(u, 0u32), (v, 1u32)] {
                    if tm.low(t0).is_some() {
                        if list == 0 {
                            firsts.push(RowRef { i: t0, kind: RW_LO });
                        } else {
                            seconds.push(RowRef { i: t0, kind: RW_LO });
                        }
                    }
                    if tm.high(t0).is_some() {
                        if list == 0 {
                            firsts.push(RowRef { i: t0, kind: RW_HI });
                        } else {
                            seconds.push(RowRef { i: t0, kind: RW_HI });
                        }
                    }
                }
                for f in 0..firsts.len() {
                    if done {
                        break;
                    }
                    let mut ka = Num::zero();
                    if !self.base_row(tm, st, firsts[f], &mut ra, &mut ka) {
                        continue;
                    }
                    for g in 0..seconds.len() {
                        if added >= NLA_ROWS {
                            done = true;
                            break;
                        }
                        let mut kb = Num::zero();
                        if !self.base_row(tm, st, seconds[g], &mut rb, &mut kb) {
                            continue;
                        }
                        let mut k = Num::zero();
                        if !product_row(tm, &ra, ka, &rb, kb, &self.pf.monos, ms, mn, &mut self.lin, &mut k) {
                            continue;
                        }
                        let idx = self.pf.prods.len() as u32;
                        self.pf.prods.push(Prod { a: firsts[f], b: seconds[g], ms: ms, mn: mn });
                        self.push_lrow(k, RowRef { i: idx, kind: RW_PROD });
                        added += 1;
                    }
                }
            }
        }
        firsts.clear_copy();
        seconds.clear_copy();
        ra.clear_copy();
        rb.clear_copy();
        self.s_nla_first = firsts;
        self.s_nla_second = seconds;
        self.s_nla_ra = ra;
        self.s_nla_rb = rb;
    }

    // At an integer model that gives a product atom `p == x * y` another value than its operands'
    // product: a product row of a bound of `x` and a bound of `y` in place (a branch row, a type's bound,
    // a split of this subtree; `RW_PROD`) that the model breaks, one of the tangent planes at the corners
    // of their box, kept for the subtree (a frame). Whether one was added; at most TANGENTS_MAX.
    fn tangent(self: &mut Self, tm: &Terms, cur: u32) bool {
        if self.tangents >= TANGENTS_MAX {
            return false;
        }
        let mut rx = replace(&mut self.s_nla_ra, Vector::<LinTerm>::new());
        let mut ry = replace(&mut self.s_nla_rb, Vector::<LinTerm>::new());
        let mut out_ok = false;
        let mut stop = false;
        for a in 0..self.lp.na {
            if stop {
                break;
            }
            let p = self.lp.atom[a];
            let x = tm.ref_at(p);
            if x.op != T_MUL || tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT {
                continue;
            }
            let xj = switch self.lp.ix.get(&x.a) {
                Some(v) => (*v) as usize,
                None => {
                    continue;
                },
            };
            let yj = switch self.lp.ix.get(&x.b) {
                Some(v) => (*v) as usize,
                None => {
                    continue;
                },
            };
            let m = ck(self.lp.val[xj].n.checked_mul(&self.lp.val[yj].n));
            if m.is_none() || m.unwrap() == self.lp.val[a].n {
                continue;
            }
            for cx in 0..2u32 {
                if stop {
                    break;
                }
                for cy in 0..2u32 {
                    let fx = self.bound_ref(xj, cx == 1);
                    let fy = self.bound_ref(yj, cy == 1);
                    if fx.i == NONE || fy.i == NONE {
                        continue;
                    }
                    let mut kx = Num::zero();
                    let mut ky = Num::zero();
                    if !self.factor_row(tm, fx, &mut rx, &mut kx) || !self.factor_row(tm, fy, &mut ry, &mut ky) {
                        continue;
                    }
                    let ms = self.pf.monos.len() as u32;
                    self.pf.monos.push(p);
                    let mut k = Num::zero();
                    if !product_row(tm, &rx, kx, &ry, ky, &self.pf.monos, ms, 1, &mut self.lin, &mut k) || !self.breaks(
                        &self.lin,
                        k,
                    ) {
                        self.pf.monos.truncate(ms as usize);
                        continue;
                    }
                    let idx = self.pf.prods.len() as u32;
                    self.pf.prods.push(Prod { a: fx, b: fy, ms: ms, mn: 1 });
                    if self.scoped_row(k, RowRef { i: idx, kind: RW_PROD }, cur) {
                        self.tangents += 1;
                        out_ok = true;
                    }
                    stop = true;
                    break;
                }
            }
        }
        rx.clear_copy();
        ry.clear_copy();
        self.s_nla_ra = rx;
        self.s_nla_rb = ry;
        return out_ok;
    }

    // The reason of the lower (`upper` false) or upper bound in place of simplex variable `j` when the
    // kernel can read it as a factor of a product row (`kernel::prod_base`), else a reference with `i`
    // NONE.
    const fn bound_ref(self: &Self, j: usize, upper: bool) RowRef {
        let none = RowRef { i: NONE, kind: RW_IN };
        let (has, r) = if upper {
            (self.lp.has_hi[j], self.lp.hi_r[j])
        } else {
            (self.lp.has_lo[j], self.lp.lo_r[j])
        };
        if !has || r.i == NONE {
            return none;
        }
        let ok = r.kind == RW_LO || r.kind == RW_HI || r.kind == RW_SPLIT_LO || r.kind == RW_SPLIT_HI;
        return pick(ok, r, none);
    }

    fn bound_row(self: &Self, tm: &Terms, r: RowRef, out: &mut Vector<LinTerm>, k: &mut Num) bool {
        out.clear();
        let b = if r.kind == RW_LO {
            tm.low(r.i)
        } else {
            tm.high(r.i)
        };
        if b.is_none() {
            return false;
        }
        if r.kind == RW_LO {
            out.push(LinTerm { c: wide(-1), atom: r.i });
            *k = b.unwrap();
        } else {
            out.push(LinTerm { c: Num::one(), atom: r.i });
            *k = Num::zero() - b.unwrap();
        }
        return true;
    }

    // The row of factor `r` (`RW_LO`, `RW_HI`, a split) as the kernel reads it, into `out` and `k`.
    fn factor_row(self: &Self, tm: &Terms, r: RowRef, out: &mut Vector<LinTerm>, k: &mut Num) bool {
        if r.kind != RW_SPLIT_LO && r.kind != RW_SPLIT_HI {
            return self.bound_row(tm, r, out, k);
        }
        let nd = self.pf.nodes[r.i as usize];
        out.clear();
        if r.kind == RW_SPLIT_LO {
            out.push(LinTerm { c: Num::one(), atom: nd.atom });
            *k = Num::zero() - nd.v;
            return true;
        }
        out.push(LinTerm { c: wide(-1), atom: nd.atom });
        let one = Num::one();
        switch ck(nd.v.checked_add(&one)) {
            Some(v) => *k = v,
            None => {
                return false;
            },
        }
        return true;
    }

    // Whether the simplex's point breaks row `row + k <= 0`.
    fn breaks(self: &Self, row: &Vector<LinTerm>, k: Num) bool {
        let mut s = k;
        for q in 0..row.len() {
            let j = switch self.lp.ix.get(&row[q].atom) {
                Some(v) => (*v) as usize,
                None => {
                    return false;
                },
            };
            if self.lp.val[j].d != Num::one() {
                return false;
            }
            switch ck(row[q].c.checked_mul(&self.lp.val[j].n)) {
                Some(m) => {
                    switch ck(s.checked_add(&m)) {
                        Some(t) => s = t,
                        None => {
                            return false;
                        },
                    }
                },
                None => {
                    return false;
                },
            }
        }
        return Num::zero() < s;
    }

    fn scoped_row_in(self: &mut Self, k: Num, r: RowRef, cur: u32, with_lo: bool, lo_r: RowRef) bool {
        let n = switch merge_terms(&mut self.lin, 0, self.lin.len()) {
            Some(v) => v,
            None => {
                self.lp.ovf_seen = true;
                return false;
            },
        };
        let g = switch coef_gcd(&self.lin, 0, n) {
            Some(v) => v,
            None => {
                return false;
            },
        };
        if n == 0 || g.is_zero() {
            return false;
        }
        let g_one = g == Num::one();
        if !g_one {
            for j in 0..n {
                let e = self.lin[j];
                self.lin.set(j, LinTerm { c: e.c.div_euclid(&g), atom: e.atom });
            }
        }
        // `s + ceil(k / g) <= 0` for the slack `s` of the divided form.
        let hi = if g_one {
            Num::zero() - k
        } else {
            (Num::zero() - k).div_euclid(&g)
        };
        let sj = self.lp.add_row(&self.lin, n);
        if sj == NONE {
            return false;
        }
        self.keep_row(n, Num::zero() - hi, r);
        let s0 = sj as usize;
        self.frames.push(
            Frame {
                lo: self.lp.lo[s0],
                hi: self.lp.hi[s0],
                lo_r: self.lp.lo_r[s0],
                hi_r: self.lp.hi_r[s0],
                node: cur,
                j: sj,
                has_lo: false,
                has_hi: false,
                right: true,
            },
        );
        self.lp.bound(s0, true, hi, r);
        if with_lo {
            let lo = if g_one {
                Num::zero() - k
            } else {
                Num::zero() - k.div_euclid(&g)
            };
            self.lp.bound(s0, false, lo, lo_r);
        }
        return true;
    }

    // Row `lin + k <= 0` of reason `r` as a new simplex row whose slack's upper bound is the row, undone
    // with the subtree of node `cur` (a frame). False when an atom is not the simplex's or the tableau
    // is full.
    fn scoped_row(self: &mut Self, k: Num, r: RowRef, cur: u32) bool {
        return self.scoped_row_in(k, r, cur, false, r);
    }

    // The last attempt at a branch whose rows have an integer model and products of atoms: the rows with
    // the products of rows (`nla_rows`), and branch and bound that adds them at its models (`tangent`).
    fn nla_attempt(self: &mut Self, tm: &Terms, st: &Stated) bool {
        if !self.nla_allowed || !self.has_products(tm) {
            return false;
        }
        self.nla_on = true;
        self.rows_of(tm, st, NONE, NONE);
        let upto = self.pf.facts.len() as u32;
        let (r, root) = self.bb(tm, false);
        self.nla_on = false;
        if r != L_CONFLICT {
            return false;
        }
        self.pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
        self.pf.end = X_LA;
        self.pf.p = (self.pf.trees.len() - 1) as u32;
        return true;
    }

    // Whether the simplex rows name a product of two atoms.
    // Whether the rows' terms (`lpool`) have a product of two atoms that are not constants.
    const fn pool_products(self: &Self, tm: &Terms) bool {
        for j in 0..self.lpool.len() {
            let x = tm.ref_at(self.lpool[j].atom);
            if x.op == T_MUL && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
                return true;
            }
        }
        return false;
    }

    const fn has_products(self: &Self, tm: &Terms) bool {
        for a in 0..self.lp.na {
            let x = tm.ref_at(self.lp.atom[a]);
            if x.op == T_MUL && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
                return true;
            }
        }
        return false;
    }

    // The row of `r` (`RW_IN`, `RW_LO`, `RW_HI`) as the kernel reads it, into `out` and `k`.
    fn base_row(self: &Self, tm: &Terms, st: &Stated, r: RowRef, out: &mut Vector<LinTerm>, k: &mut Num) bool {
        if r.kind != RW_IN {
            return self.bound_row(tm, r, out, k);
        }
        out.clear();
        let x = st.rows[r.i as usize];
        for j in x.start..x.start + x.len {
            out.push(st.pool[j as usize]);
        }
        *k = x.k;
        return true;
    }

    // Integer elimination over the equalities among the simplex rows (two rows of opposite forms):
    // an atom with coefficient 1 or -1 in one equality leaves every other one, each new equality the
    // sum of the old one and a multiple of the first, divided by the gcd of its coefficients. Each new
    // row is a cut (a combination of rows, divided by the gcd), so a gcd that does not divide the
    // constant leaves two cuts that sum to a constant above 0: `x == 2 * y + 1, x == 2 * z` has no
    // integer point, which branch and bound alone would not find within its bounds. The new rows go to
    // `crows`.
    fn eliminate(self: &mut Self) {
        self.crows.clear_copy();
        self.cpool.clear_copy();
        self.erows.clear_copy();
        self.epool.clear_copy();
        let n = self.lrows.len();
        if n > ELIM_ROWS_MAX || n < 2 {
            return;
        }
        let lrp = self.lrows.as_slice();
        let lpp = self.lpool.as_slice();
        if unlikely(self.elim_rtag.len() < n) {
            self.elim_rtag.resize_default(n.max(128));
        }
        let rtag = self.elim_rtag.as_mut_slice();
        let mut pos_bloom: u64 = 0;
        let mut neg_bloom: u64 = 0;
        for i in 0..n {
            let x = lrp[i];
            if x.len != 0 {
                let t0 = lpp[x.start as usize];
                let a0 = t0.atom;
                let neg = t0.c.is_negative();
                let base = x.len << 16 | (a0 ^ a0 >> 16) & 0x7FFF;
                rtag[i] = base | pick(neg, 0x8000u32, 0u32);
                let bbit = 1u64 << ((base ^ base >> 16) & 63) as u64;
                if neg {
                    neg_bloom |= bbit;
                } else {
                    pos_bloom |= bbit;
                }
            } else {
                rtag[i] = 0xFFFFFFFFu32;
            }
        }
        let both_bloom = pos_bloom & neg_bloom;
        if both_bloom == 0 {
            return;
        }
        for i in 0..n {
            if self.erows.len() >= ELIM_EQS_MAX {
                break;
            }
            let ti = rtag[i];
            if ti == 0xFFFFFFFFu32 {
                continue;
            }
            let base = ti & ~0x8000u32;
            if (both_bloom >> ((base ^ base >> 16) & 63) as u64 & 1u64) == 0 {
                continue;
            }
            let opp_ti = ti ^ 0x8000u32;
            let x = lrp[i];
            let x0 = lpp[x.start as usize].atom;
            // Fast path: opposite rows from `state_lit`/`eqf` are almost always adjacent (`i + 1`).
            let mut matched_j: usize = n;
            if i + 1 < n && rtag[i + 1] == opp_ti {
                let y = lrp[i + 1];
                if y.len == x.len && lpp[y.start as usize].atom == x0 && opposite(x.k, y.k) {
                    let mut opp = true;
                    for q in 0..x.len {
                        let a = lpp[(x.start + q) as usize];
                        let b = lpp[(y.start + q) as usize];
                        if a.atom != b.atom || !opposite(a.c, b.c) {
                            opp = false;
                            break;
                        }
                    }
                    if opp {
                        matched_j = i + 1;
                    }
                }
            }
            if matched_j == n {
                let rts = &rtag[0..n];
                let tv = Simd::<u32, 4>::splat(opp_ti);
                let mut j = i + 1;
                while j < n {
                    if n - j >= 4 {
                        let v = simd::load::<u32, 4>(rts, j);
                        if simd::reduce_min(v ^ tv) != 0 {
                            j += 4;
                            continue;
                        }
                    }
                    if rts[j] != opp_ti {
                        j += 1;
                        continue;
                    }
                    let y = lrp[j];
                    if y.len != x.len || lpp[y.start as usize].atom != x0 || !opposite(x.k, y.k) {
                        j += 1;
                        continue;
                    }
                    let mut opp = true;
                    for q in 0..x.len {
                        let a = lpp[(x.start + q) as usize];
                        let b = lpp[(y.start + q) as usize];
                        if a.atom != b.atom || !opposite(a.c, b.c) {
                            opp = false;
                            break;
                        }
                    }
                    if opp {
                        matched_j = j;
                        break;
                    }
                    j += 1;
                }
            }
            if matched_j < n {
                let y = lrp[matched_j];
                let start = self.epool.len() as u32;
                for q in x.start..x.start + x.len {
                    self.epool.push(lpp[q as usize]);
                }
                self.erows.push(ERow { k: x.k, start: start, len: x.len, pos: x.r, neg: y.r });
                rtag[matched_j] = 0xFFFFFFFFu32;
            }
        }
        let ne = self.erows.len();
        if ne < 2 {
            return;
        }
        if unlikely(self.elim_emask.len() < 32) {
            self.elim_emask.assign_fill(32, u64x2::splat(0u64));
        }
        let emask = self.elim_emask.as_mut_ptr();
        let epp = self.epool.as_ptr();
        for ei in 0..ne {
            let ex = self.erows[ei];
            let mut m0: u64 = 0;
            let mut m1: u64 = 0;
            for q in ex.start..ex.start + ex.len {
                let h = ((unsafe epp[q as usize].atom) as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
                let bit = 1u64 << (h >> 58);
                let hi = h >> 57 & 1;
                m0 |= bit & hi.wrapping_sub(1);
                m1 |= bit & 0u64.wrapping_sub(hi);
            }
            unsafe emask[ei] = u64x2::from_array([m0, m1]);
        }
        let upto = self.pf.facts.len() as u32;
        let mut changed: u32 = 0;
        for e in 0..ne {
            let ex = self.erows[e];
            // The pivot: the first atom of coefficient 1 or -1.
            let mut piv = NONE;
            let mut pc = Num::zero();
            for q in ex.start..ex.start + ex.len {
                let t = self.epool[q as usize];
                if t.c == Num::one() || t.c == wide(-1) {
                    piv = t.atom;
                    pc = t.c;
                    break;
                }
            }
            if piv == NONE {
                continue;
            }
            let ph = (piv as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
            let pbit = 1u64 << (ph >> 58);
            let phi = ph >> 57 & 1;
            let piv_mask = u64x2::from_array([pbit & phi.wrapping_sub(1), pbit & 0u64.wrapping_sub(phi)]);
            for f in 0..ne {
                if f == e || simd::reduce_or(unsafe emask[f] & piv_mask) == 0 {
                    continue;
                }
                let fx = self.erows[f];
                let mut c = Num::zero();
                for q in fx.start..fx.start + fx.len {
                    let qa = self.epool[q as usize].atom;
                    if qa >= piv {
                        if qa == piv {
                            c = self.epool[q as usize].c;
                        }
                        break;
                    }
                }
                if c.is_zero() || !self.spend(1) {
                    continue;
                }
                // f - m * e cancels the pivot: c - m * pc == 0 with pc * pc == 1.
                let mo = if pc.is_negative() {
                    ck(Num::zero().checked_sub(&c))
                } else {
                    Some(c)
                };
                if mo.is_none() || mag(mo.unwrap()).is_none() {
                    continue;
                }
                let m = mo.unwrap();
                let am = mag(m).unwrap();
                // f.pos + |m| * (the side of e that is `-m * e`), and its negation from f.neg.
                let (sp, sn) = if m.is_negative() {
                    (ex.pos, ex.neg)
                } else {
                    (ex.neg, ex.pos)
                };
                self.lin.clear_copy();
                let mut ok = true;
                for q in fx.start..fx.start + fx.len {
                    self.lin.push(self.epool[q as usize]);
                }
                for q in ex.start..ex.start + ex.len {
                    let t = self.epool[q as usize];
                    switch ck(t.c.checked_mul(&m)) {
                        Some(v) => self.lin.push(LinTerm { c: Num::zero() - v, atom: t.atom }),
                        None => {
                            ok = false;
                        },
                    }
                }
                let mut k = fx.k;
                switch ck(ex.k.checked_mul(&m)) {
                    Some(v) => {
                        switch ck(k.checked_sub(&v)) {
                            Some(d) => k = d,
                            None => {
                                ok = false;
                            },
                        }
                    },
                    None => {
                        ok = false;
                    },
                }
                let len0 = self.lin.len();
                let len = switch merge_terms(&mut self.lin, 0, len0) {
                    Some(v) if ok => v,
                    _ => {
                        self.lp.ovf_seen = true;
                        continue;
                    },
                };
                self.lin.truncate(len);
                let cp = self.add_cut(fx.pos, sp, am, upto);
                let cn = self.add_cut(fx.neg, sn, am, upto);
                if cp == NONE || cn == NONE {
                    return;
                }
                let mut has_unit = false;
                for q in 0..len {
                    let cr = self.lin[q].c.raw;
                    if cr == 2u64 || cr == 0xFFFFFFFFFFFFFFFEu64 {
                        has_unit = true;
                        break;
                    }
                }
                let g = if has_unit {
                    Num::one()
                } else {
                    switch coef_gcd(&self.lin, 0, len) {
                        Some(x) => x,
                        None => {
                            return;
                        },
                    }
                };
                let g_one = g == Num::one();
                if g.is_zero() || !g_one && !k.rem_euclid(&g).is_zero() {
                    // No integer point: the two cuts refute the rows by themselves.
                    self.push_cut_rows(cp, cn, k);
                    return;
                }
                if !g_one {
                    for q in 0..len {
                        let t = self.lin[q];
                        self.lin.set(q, LinTerm { c: t.c.div_euclid(&g), atom: t.atom });
                    }
                    k = k.div_euclid(&g);
                }
                let start = self.epool.len() as u32;
                let mut nm0: u64 = 0;
                let mut nm1: u64 = 0;
                let linp = self.lin.as_slice();
                for q in 0..len {
                    let h = (linp[q].atom as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
                    let bit = 1u64 << (h >> 58);
                    let hi = h >> 57 & 1;
                    nm0 |= bit & hi.wrapping_sub(1);
                    nm1 |= bit & 0u64.wrapping_sub(hi);
                }
                unsafe emask[f] = u64x2::from_array([nm0, nm1]);
                self.epool.extend_copy(&self.lin);
                self.erows.set(
                    f,
                    ERow {
                        k: k,
                        start: start,
                        len: len as u32,
                        pos: RowRef { i: cp, kind: RW_CUT },
                        neg: RowRef { i: cn, kind: RW_CUT },
                    },
                );
                changed |= 1u32 << f as u32;
            }
        }
        for f in 0..ne {
            if (changed & 1u32 << f as u32) == 0 {
                continue;
            }
            let fx = self.erows[f];
            for d in 0..2 {
                self.lin.clear_copy();
                for q in fx.start..fx.start + fx.len {
                    let t = self.epool[q as usize];
                    self.lin.push(LinTerm { c: pick(d == 0, t.c, Num::zero() - t.c), atom: t.atom });
                }
                let start = self.cpool.len() as u32;
                self.cpool.extend_copy(&self.lin);
                self.crows.push(
                    LRow {
                        k: pick(d == 0, fx.k, Num::zero() - fx.k),
                        start: start,
                        len: fx.len,
                        r: pick(d == 0, fx.pos, fx.neg),
                    },
                );
            }
        }
    }

    // The cut `row a + m * row b`, NONE past a bound.
    fn add_cut(self: &mut Self, a: RowRef, b: RowRef, m: Num, upto: u32) u32 {
        if self.pf.cuts.len() >= FACTS_MAX {
            return NONE;
        }
        let ms = self.pf.mults.len() as u32;
        self.pf.mults.push(Mult { m: Num::one(), r: a });
        self.pf.mults.push(Mult { m: m, r: b });
        self.pf.cuts.push(Cut { ms: ms, mn: 2, upto: upto });
        return (self.pf.cuts.len() - 1) as u32;
    }

    // The cuts `cp` and `cn` of an equality `lin + k == 0` whose gcd does not divide `k`, as simplex
    // rows: `lin / g + ceil(k / g) <= 0` and `-lin / g + ceil(-k / g) <= 0`, which sum to 1 <= 0.
    fn push_cut_rows(self: &mut Self, cp: u32, cn: u32, k: Num) {
        let g = switch coef_gcd(&self.lin, 0, self.lin.len()) {
            Some(x) => x,
            None => {
                return;
            },
        };
        let one = Num::one();
        let gg = pick(g.is_zero(), one, g);
        for d in 0..2 {
            let start = self.cpool.len() as u32;
            for q in 0..self.lin.len() {
                let t = self.lin[q];
                let c = t.c.div_euclid(&gg);
                self.cpool.push(LinTerm { c: pick(d == 0, c, Num::zero() - c), atom: t.atom });
            }
            let kk = pick(d == 0, k, Num::zero() - k);
            let kc = Num::zero() - (Num::zero() - kk).div_euclid(&gg);
            self.crows.push(
                LRow {
                    k: kc,
                    start: start,
                    len: self.lin.len() as u32,
                    r: RowRef { i: pick(d == 0, cp, cn), kind: RW_CUT },
                },
            );
        }
    }

    // The row `lin + k <= 0`, merged and divided by the gcd of its coefficients (its constant rounded
    // up), into the simplex rows. Dropped when a value leaves B bits: fewer rows refute less.
    fn push_lrow(self: &mut Self, k0: Num, r: RowRef) {
        let n0 = self.lin.len();
        let n = switch merge_terms(&mut self.lin, 0, n0) {
            Some(v) => v,
            None => {
                self.lp.ovf_seen = true;
                return;
            },
        };
        let g = switch coef_gcd(&self.lin, 0, n) {
            Some(x) => x,
            None => {
                return;
            },
        };
        let mut k = k0;
        if !g.is_zero() && g != Num::one() {
            for j in 0..n {
                let x = self.lin[j];
                self.lin.set(j, LinTerm { c: x.c.div_euclid(&g), atom: x.atom });
            }
            k = Num::zero() - (Num::zero() - k0).div_euclid(&g);
        }
        let start = self.lpool.len() as u32;
        for j in 0..n {
            self.lpool.push(self.lin[j]);
        }
        self.lrows.push(LRow { k: k, start: start, len: n as u32, r: r });
    }

    // The rows linked to the hypothesis of `implied` (the last row): those that share an atom with it,
    // directly or through other rows, a product linking its operands' atoms (`fix`). The round's model
    // satisfies the others apart from these, so they take no part in a refutation of the hypothesis.
    fn keep_linked(self: &mut Self, tm: &Terms) {
        let n = self.lrows.len();
        if n == 0 || self.lrows[n - 1].r.kind != RW_HYP {
            return;
        }
        if self.lrows[n - 1].len == 0 {
            if Num::zero() < self.lrows[n - 1].k {
                self.lrows.set(0, self.lrows[n - 1]);
                self.lrows.truncate(1);
            }
            return;
        }
        // Each row's first atom, joined with its other atoms and a product's operands' atoms.
        self.kuf.reset(0);
        self.kl_first.clear_copy();
        self.kl_first.reserve(n);
        for i in 0..n {
            let x = self.lrows[i];
            let mut f = NONE;
            for j in x.start..x.start + x.len {
                let a = self.lpool[j as usize].atom;
                let k = self.kuf.node(a);
                if f == NONE {
                    f = k;
                }
                self.kuf.join(f, k);
                let y = tm.ref_at(a);
                if y.op == T_MUL && tm.ref_at(y.a).op != T_INT && tm.ref_at(y.b).op != T_INT {
                    for o in [y.a, y.b] {
                        self.lin.clear_copy();
                        let mut c = Num::zero();
                        if !lin_form(tm, o, Num::one(), &mut c, &mut self.lin, &mut self.stack) {
                            return;
                        }
                        for q in 0..self.lin.len() {
                            let at = self.lin[q].atom;
                            let m = self.kuf.node(at);
                            self.kuf.join(f, m);
                        }
                    }
                }
            }
            self.kl_first.push(f);
        }
        let h = self.kuf.find(self.kl_first[n - 1]);
        let mut w: usize = 0;
        for i in 0..n {
            let fi = self.kl_first[i];
            if fi != NONE && self.kuf.find(fi) == h {
                self.lrows.set(w, self.lrows[i]);
                w += 1;
            }
        }
        self.lrows.truncate(w);
    }

    // Drop the simplex rows that hold a number of at least 2^`shift` in magnitude; whether some rows go
    // and some stay.
    fn keep_small_rows(self: &mut Self, shift: usize) bool {
        let big = Num::one().shl(shift);
        let nbig = Num::zero() - big;
        let small = |x: Num| x < big && nbig < x;
        let mut w: usize = 0;
        for i in 0..self.lrows.len() {
            let x = self.lrows[i];
            let mut keep = small(x.k);
            for j in x.start..x.start + x.len {
                keep = keep && small(self.lpool[j as usize].c);
            }
            if keep {
                self.lrows.set(w, x);
                w += 1;
            }
        }
        let dropped = w < self.lrows.len();
        self.lrows.truncate(w);
        return dropped && w != 0;
    }

    // Branch and bound over the simplex rows (`lrows`), from the last integer model with `from_warm`
    // (`Lp::load`): L_CONFLICT with the root of a tree that refutes them, L_FEAS with an integer model
    // in `lp.val` (kept in `warm`), or L_ABORT past a bound.
    fn bb(self: &mut Self, tm: &Terms, from_warm: bool) (u8, u32) {
        let dr = self.lp.try_diff_i64(tm, &self.lrows, &self.lpool, &self.warm, from_warm);
        if dr == L_CONFLICT {
            if !self.spend(1) {
                return L_ABORT, NONE;
            }
            let root = self.new_node();
            if !self.leaf(root) {
                return L_ABORT, NONE;
            }
            return L_CONFLICT, root;
        }
        if dr == L_FEAS {
            let mut has_mul = false;
            for a in 0..self.lp.na {
                let tx = tm.ref_at(self.lp.atom[a]);
                if tx.op == T_MUL && tm.ref_at(tx.a).op != T_INT && tm.ref_at(tx.b).op != T_INT {
                    has_mul = true;
                    break;
                }
            }
            if !has_mul {
                if !self.spend(1) {
                    return L_ABORT, NONE;
                }
                for a in 0..self.lp.na {
                    self.warm.insert(self.lp.atom[a], self.lp.val[a].n);
                }
                return L_FEAS, NONE;
            }
        }
        if !self.lp.load(tm, &self.lrows, &self.lpool, &self.warm, from_warm) {
            return L_ABORT, NONE;
        }
        self.frames.clear_copy();
        self.fixes.clear_copy();
        self.tangents = 0;
        let mut rounds: u32 = 0;
        let root = self.new_node();
        let mut cur = root;
        let mut made: usize = 1;
        for _it in 0..2 * NODES_MAX + 2 {
            if !self.spend(1) {
                return L_ABORT, NONE;
            }
            // A pivot costs a step per PIVOT_CELLS cells of the tableau's full size, zeros included (the
            // rows hold only their nonzero cells): the step caps of the proofs' stages assume this charge.
            let cost = 1 + (self.lp.nr * self.lp.nv / PIVOT_CELLS) as u32;
            let room = (self.limit + 1 - self.steps.min(self.limit)) / cost + 1;
            let p0 = self.lp.pivots;
            let r = self.lp.check(room);
            let _ = self.spend((self.lp.pivots - p0).saturating_mul(cost));
            if r == L_ABORT {
                return L_ABORT, NONE;
            }
            if r == L_CONFLICT {
                if !self.leaf(cur) {
                    return L_ABORT, NONE;
                }
                // Back to the nearest split whose right side is still open.
                let mut next = NONE;
                for _f in 0..NODES_MAX + 1 {
                    if self.frames.len() == 0 {
                        break;
                    }
                    let f = self.frames[self.frames.len() - 1];
                    self.restore(&f);
                    if f.right {
                        let _ = self.frames.pop();
                        continue;
                    }
                    let last = self.frames.len() - 1;
                    let mut g = f;
                    g.right = true;
                    self.frames.set(last, g);
                    let rt = self.new_node();
                    made += 1;
                    let mut nd = self.pf.nodes[f.node as usize];
                    nd.right = rt;
                    self.pf.nodes.set(f.node as usize, nd);
                    let v1 = nd.v + Num::one();
                    self.lp.bound(f.j as usize, false, v1, RowRef { i: f.node, kind: RW_SPLIT_HI });
                    next = rt;
                    break;
                }
                if next == NONE {
                    return L_CONFLICT, root;
                }
                cur = next;
                continue;
            }
            // Feasible: split on the smallest atom with a fractional value; at an integer model, make a
            // product linear (`fix`) or stop. Scan 4 `Q` values at once via `u64x2` `deinterleave_odd`.
            let mut j = NONE;
            let mut v = Num::zero();
            let na = self.lp.na;
            let two64_2 = Simd::<u64, 2>::splat(2);
            let mut a: usize = 0;
            while a + 4 <= na {
                let d01 = Simd::<u64, 2>::from_array([self.lp.val[a].d.raw, self.lp.val[a + 1].d.raw]);
                let d23 = Simd::<u64, 2>::from_array([self.lp.val[a + 2].d.raw, self.lp.val[a + 3].d.raw]);
                if simd::reduce_or(d01 ^ two64_2 | d23 ^ two64_2) == 0 {
                    a += 4;
                    continue;
                }
                break;
            }
            while a < na {
                let x = self.lp.val[a];
                if x.d != Num::one() {
                    j = a as u32;
                    v = x.n.div_euclid(&x.d);
                    break;
                }
                a += 1;
            }
            // At the root, cut the fractional point off first: a split of one atom cannot end a slab
            // of rational points with no integer one (`1 <= 7 * (x - y) <= 6`), a cut does.
            if j != NONE && self.frames.len() == 0 && rounds < GOMORY_ROUNDS {
                rounds += 1;
                if self.gomory() {
                    continue;
                }
            }
            if j == NONE && self.nla_on && self.tangent(tm, cur) {
                continue;
            }
            if j == NONE {
                let (fx, fj, fv) = self.fix(tm, cur);
                if fx == FX_NONE {
                    for a in 0..self.lp.na {
                        self.warm.insert(self.lp.atom[a], self.lp.val[a].n);
                    }
                    return L_FEAS, NONE;
                }
                if fx == FX_ROWS {
                    continue;
                }
                j = fj;
                v = fv;
            }
            if made + 2 > NODES_MAX {
                return L_ABORT, NONE;
            }
            self.frames.push(
                Frame {
                    lo: self.lp.lo[j as usize],
                    hi: self.lp.hi[j as usize],
                    lo_r: self.lp.lo_r[j as usize],
                    hi_r: self.lp.hi_r[j as usize],
                    node: cur,
                    j: j,
                    has_lo: self.lp.has_lo[j as usize],
                    has_hi: self.lp.has_hi[j as usize],
                    right: false,
                },
            );
            let lt = self.new_node();
            made += 1;
            self.pf.nodes.set(
                cur as usize,
                TreeNode { v: v, atom: self.lp.atom[j as usize], left: lt, right: NONE, ms: 0, mn: 0, kind: N_SPLIT },
            );
            self.lp.bound(j as usize, true, v, RowRef { i: cur, kind: RW_SPLIT_LO });
            cur = lt;
        }
        return L_ABORT, NONE;
    }

    // At an integer model that gives a product `p == x * y` (two terms that are not constants) another
    // value than its operands' product: set `y`, an atom of value `c` in the model, to `c` with splits
    // (`y <= c` and `y >= c`, FX_SPLIT with the atom and the split value), then, below splits that
    // leave `y` only `c`, add the rows `p - c * x <= 0` and `c * x - p <= 0` (FX_ROWS). A `y` the rows
    // force to `c` (`requires k == 3`) makes the other sides of the splits conflicts at once. At most
    // FIXES_MAX values per branch and bound, so a `y` the rows leave free stops at an integer model
    // as before.
    fn fix(self: &mut Self, tm: &Terms, cur: u32) (u8, u32, Num) {
        for a in 0..self.lp.na {
            let p = self.lp.atom[a];
            let x = tm.ref_at(p);
            if x.op != T_MUL || tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT {
                continue;
            }
            let (xa, xb) = (x.a, x.b);
            // An operand at 0 makes the product 0, whatever the other's value.
            let oa = self.lp_value(tm, xa);
            let ob = self.lp_value(tm, xb);
            let za = oa.is_some() && oa.unwrap().is_zero();
            let zb = ob.is_some() && ob.unwrap().is_zero();
            if (oa.is_none() || ob.is_none()) && !za && !zb {
                continue;
            }
            let vb = ob.unwrap_or(Num::zero());
            let m = if za || zb {
                Some(Num::zero())
            } else {
                ck(oa.unwrap().checked_mul(&vb))
            };
            if m.is_some() && m.unwrap() == self.lp.val[a].n {
                continue;
            }
            for side in 0..2u32 {
                let o = 1 - side;
                let y = pick(o == 1, x.b, x.a);
                // With an operand at 0, that one is fixed.
                if (za || zb) && !pick(o == 1, zb, za) {
                    continue;
                }
                let yj = switch self.lp.ix.get(&y) {
                    Some(v) => *v,
                    None => {
                        continue;
                    },
                };
                let c = self.lp.val[yj as usize].n;
                let mut known = false;
                for f in 0..self.fixes.len() {
                    known = known || self.fixes[f].j == yj && self.fixes[f].c == c;
                }
                if !known {
                    if self.fixes.len() >= FIXES_MAX {
                        continue;
                    }
                    self.fixes.push(Fix { j: yj, c: c });
                }
                let y0 = yj as usize;
                let at_hi = self.lp.has_hi[y0] && self.lp.hi[y0] == c;
                if !at_hi {
                    return FX_SPLIT, yj, c;
                }
                if !self.lp.has_lo[y0] || self.lp.lo[y0] != c {
                    return FX_SPLIT, yj, c - Num::one();
                }
                if self.fix_rows(tm, a, o, c, cur) {
                    return FX_ROWS, NONE, Num::zero();
                }
            }
        }
        return FX_NONE, NONE, Num::zero();
    }

    // The rows `p - c * x <= 0` and `c * x - p <= 0` of product atom `a` with operand `o` at `c`, as one
    // new simplex row whose slack both bounds hold, undone with the subtree (a frame). False when an
    // atom of `x` is not the simplex's or the tableau is full.
    fn fix_rows(self: &mut Self, tm: &Terms, a: usize, o: u32, c: Num, cur: u32) bool {
        let p = self.lp.atom[a];
        let x = tm.ref_at(p);
        let other = pick(o == 1, x.a, x.b);
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, p, Num::one(), &mut k, &mut self.lin, &mut self.stack) || !lin_form(
            tm,
            other,
            Num::zero() - c,
            &mut k,
            &mut self.lin,
            &mut self.stack,
        ) {
            return false;
        }
        let ri = p << 1 | o;
        return self.scoped_row_in(k, RowRef { i: ri, kind: RW_FIX_LE }, cur, true, RowRef { i: ri, kind: RW_FIX_GE });
    }

    // The row of the simplex row `add_row` just made from `lin[0, n)`, with constant `k` and reason
    // `r`, after the loaded rows (`lrows`): slack `na + q` is the row `lrows[q]`.
    fn keep_row(self: &mut Self, n: usize, k: Num, r: RowRef) {
        let start = self.lpool.len() as u32;
        for j in 0..n {
            self.lpool.push(self.lin[j]);
        }
        self.lrows.push(LRow { k: k, start: start, len: n as u32, r: r });
    }

    // Gomory cuts of the simplex's point at the root: for up to GOMORY_CUTS basic variables of a
    // fractional value `b`, a cut that point breaks. Whether one was added.
    //
    // A tableau row is `x = b + sum(a_j * t_j)`, `t_j >= 0` the distance of nonbasic `j` from the bound
    // it sits at, whose row is `-t_j <= 0`. The rows with multipliers `frac(a_j)` sum to
    // `-x + sum(floor(a_j) * t_j) + b <= 0`, integer coefficients but `b`; scaled to integers, the
    // checker divides them by their gcd and rounds the constant up, which keeps every integer point
    // and drops this one (`kernel::Cut`). A row of a split, a product or the hypothesis holds on part
    // of the branch only: a tableau row that needs one gives no cut.
    fn gomory(self: &mut Self) bool {
        let nr = self.lp.nr;
        let mut added: u32 = 0;
        for r in 0..nr {
            if added >= GOMORY_CUTS {
                break;
            }
            let b = self.lp.var_of[r] as usize;
            if self.lp.val[b].d != Num::one() && self.gomory_row(r) {
                added += 1;
            }
        }
        return added != 0;
    }

    fn gomory_row(self: &mut Self, r: usize) bool {
        let nv = self.lp.nv;
        let one = Num::one();
        // The multipliers' common denominator, then each nonbasic's fractional part and bound row.
        let mut l = one;
        let ms = self.pf.mults.len();
        for j in 0..nv {
            if self.lp.row_of[j] != NONE {
                continue;
            }
            let a = self.lp.at(r, j);
            if a.n.is_zero() {
                continue;
            }
            let x = self.lp.val[j];
            let at_lo = self.lp.has_lo[j] && x.d == one && x.n == self.lp.lo[j];
            let at_hi = self.lp.has_hi[j] && x.d == one && x.n == self.lp.hi[j];
            let an = pick(at_lo || !at_hi, a.n, Num::zero() - a.n);
            let f = an.rem_euclid(&a.d);
            if f.is_zero() {
                continue;
            }
            let rr = pick(at_lo, self.lp.lo_r[j], self.lp.hi_r[j]);
            let global = rr.i != NONE && (rr.kind == RW_IN || rr.kind == RW_LO || rr.kind == RW_HI || rr.kind == RW_EQ_LE || rr.kind == RW_EQ_GE || rr.kind == RW_CUT);
            if !at_lo && !at_hi || !global || self.pf.cuts.len() >= FACTS_MAX {
                self.pf.mults.truncate(ms);
                return false;
            }
            let g = gcd(l, a.d);
            switch ck(l.div_euclid(&g).checked_mul(&a.d)) {
                Some(v) => l = v,
                None => {
                    self.pf.mults.truncate(ms);
                    return false;
                },
            }
            // The fraction `f / d` for now; scaled by `l` below.
            self.pf.mults.push(Mult { m: f, r: rr });
            self.gden.push(a.d);
        }
        let mn = self.pf.mults.len() - ms;
        let dens = self.gden.len() - mn;
        // The combination of the bound rows, each as the checker rebuilds it.
        self.lin.clear_copy();
        let mut k = Num::zero();
        let mut ok = mn != 0;
        for q in 0..mn {
            if !ok {
                break;
            }
            let mut e = self.pf.mults[ms + q];
            let d = self.gden[dens + q];
            let scale = l.div_euclid(&d);
            let m = switch ck(e.m.checked_mul(&scale)) {
                Some(v) => v,
                None => {
                    ok = false;
                    continue;
                },
            };
            e.m = m;
            self.pf.mults.set(ms + q, e);
            ok = self.add_bound_row(e.r, m, &mut k);
        }
        self.gden.truncate(dens);
        if !ok {
            self.pf.mults.truncate(ms);
            return false;
        }
        let n = switch merge_terms(&mut self.lin, 0, self.lin.len()) {
            Some(v) => v,
            None => {
                self.pf.mults.truncate(ms);
                self.lp.ovf_seen = true;
                return false;
            },
        };
        self.lin.truncate(n);
        let g = switch coef_gcd(&self.lin, 0, n) {
            Some(v) => v,
            None => {
                self.pf.mults.truncate(ms);
                return false;
            },
        };
        if n == 0 || g.is_zero() {
            self.pf.mults.truncate(ms);
            return false;
        }
        let g_one = g == Num::one();
        if !g_one {
            for j in 0..n {
                let e = self.lin[j];
                self.lin.set(j, LinTerm { c: e.c.div_euclid(&g), atom: e.atom });
            }
        }
        let kc = if g_one {
            k
        } else {
            Num::zero() - (Num::zero() - k).div_euclid(&g)
        };
        // Only a cut the point breaks.
        let mut v = q_int(kc);
        for j in 0..n {
            let e = self.lin[j];
            let x = switch self.lp.ix.get(&e.atom) {
                Some(i) => self.lp.val[(*i) as usize],
                None => {
                    self.pf.mults.truncate(ms);
                    return false;
                },
            };
            v = q_add(v, q_mul(q_int(e.c), x, &mut self.lp.ovf), &mut self.lp.ovf);
        }
        if self.lp.ovf.hit || !q_lt(q_int(Num::zero()), v, &mut self.lp.ovf) {
            self.pf.mults.truncate(ms);
            return false;
        }
        let sj = self.lp.add_row(&self.lin, n);
        if sj == NONE {
            self.pf.mults.truncate(ms);
            return false;
        }
        self.pf.cuts.push(Cut { ms: ms as u32, mn: mn as u32, upto: self.pf.facts.len() as u32 });
        let ci = (self.pf.cuts.len() - 1) as u32;
        let rr = RowRef { i: ci, kind: RW_CUT };
        self.keep_row(n, kc, rr);
        self.lp.bound(sj as usize, true, Num::zero() - kc, rr);
        return true;
    }

    // `m` times the row `rr` names (a loaded row, an atom's bound), added to `lin` and `k`.
    fn add_bound_row(self: &mut Self, rr: RowRef, m: Num, k: &mut Num) bool {
        let mut rk = Num::zero();
        if rr.kind == RW_LO || rr.kind == RW_HI {
            let j = switch self.lp.ix.get(&rr.i) {
                Some(v) => (*v) as usize,
                None => {
                    return false;
                },
            };
            let ec = if rr.kind == RW_LO {
                rk = self.lp.lo[j];
                wide(-1)
            } else {
                rk = Num::zero() - self.lp.hi[j];
                Num::one()
            };
            switch ck(ec.checked_mul(&m)) {
                Some(c) => self.lin.push(LinTerm { c: c, atom: rr.i }),
                None => {
                    return false;
                },
            }
        } else {
            let mut found = false;
            for q in 0..self.lrows.len() {
                let x = self.lrows[q];
                if x.r.i == rr.i && x.r.kind == rr.kind {
                    for t in x.start..x.start + x.len {
                        let e = self.lpool[t as usize];
                        switch ck(e.c.checked_mul(&m)) {
                            Some(c) => self.lin.push(LinTerm { c: c, atom: e.atom }),
                            None => {
                                return false;
                            },
                        }
                    }
                    rk = x.k;
                    found = true;
                    break;
                }
            }
            if !found {
                return false;
            }
        }
        return switch ck(rk.checked_mul(&m)) {
            Some(v) => {
                switch ck(k.checked_add(&v)) {
                    Some(s) => {
                        *k = s;
                        true
                    },
                    None => false,
                }
            },
            None => false,
        };
    }

    // The value of integer term `t` at the simplex's point, None when an atom of it is not the
    // simplex's.
    fn lp_value(self: &mut Self, tm: &Terms, t: u32) Option<Num> {
        switch self.lp.ix.get(&t) {
            Some(v) => {
                return Some(self.lp.val[(*v) as usize].n);
            },
            None => {},
        }
        let mut lin = replace(&mut self.lin, Vector::<LinTerm>::new());
        lin.clear_copy();
        let mut k = Num::zero();
        let ok = lin_form(tm, t, Num::one(), &mut k, &mut lin, &mut self.stack);
        let res = if ok {
            self.eval_lin_model(&lin, k, false)
        } else {
            Option::<Num>::None
        };
        self.lin = lin;
        return res;
    }

    fn new_node(self: &mut Self) u32 {
        self.pf.nodes.push(TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: 0, mn: 0, kind: N_LEAF });
        return (self.pf.nodes.len() - 1) as u32;
    }

    const fn restore(self: &mut Self, f: &Frame) {
        let j = f.j as usize;
        self.lp.lo.set(j, f.lo);
        self.lp.hi.set(j, f.hi);
        self.lp.lo_r.set(j, f.lo_r);
        self.lp.hi_r.set(j, f.hi_r);
        self.lp.has_lo.set(j, f.has_lo);
        self.lp.has_hi.set(j, f.has_hi);
    }

    // TreeNode `n` as the leaf of the simplex's last conflict, its multipliers made integers (scaled by the
    // least common multiple of their denominators). False when a value leaves B bits.
    fn leaf(self: &mut Self, n: u32) bool {
        let one = Num::one();
        let mut l = one;
        for j in 0..self.lp.expl.len() {
            let d = self.lp.expl[j].q.d;
            if d == one || d == l {
                continue;
            }
            let g = gcd(l, d);
            let q = if g == one {
                l
            } else {
                l.div_euclid(&g)
            };
            switch ck(q.checked_mul(&d)) {
                Some(v) => l = v,
                None => {
                    return false;
                },
            }
        }
        let ms = self.pf.mults.len() as u32;
        for j in 0..self.lp.expl.len() {
            let e = self.lp.expl[j];
            if l == e.q.d {
                self.pf.mults.push(Mult { m: e.q.n, r: e.r });
                continue;
            }
            let scale = if e.q.d == one {
                l
            } else {
                l.div_euclid(&e.q.d)
            };
            switch ck(e.q.n.checked_mul(&scale)) {
                Some(m) => self.pf.mults.push(Mult { m: m, r: e.r }),
                None => {
                    return false;
                },
            }
        }
        let mn = self.pf.mults.len() as u32 - ms;
        self.pf.nodes.set(
            n as usize,
            TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: ms, mn: mn, kind: N_LEAF },
        );
        return true;
    }

    // The integer model of the simplex into `model` and `mval`.
    fn keep_model(self: &mut Self) {
        self.model.clear_copy();
        self.mval.clear_copy();
        for j in 0..self.lp.na {
            self.model.push(self.lp.atom[j]);
            self.mval.push(self.lp.val[j].n);
        }
    }

    fn eval_lin_model(self: &Self, lin: &Vector<LinTerm>, k: Num, require_int: bool) Option<Num> {
        let one = Num::one();
        let neg_one = wide(-1);
        let mut s = k;
        for j in 0..lin.len() {
            let e = lin[j];
            let v = switch self.lp.ix.get(&e.atom) {
                Some(x) => self.lp.val[(*x) as usize],
                None => {
                    return None;
                },
            };
            if require_int && v.d != one {
                return None;
            }
            if v.n.is_zero() {
                continue;
            }
            let m = if e.c == one {
                v.n
            } else if e.c == neg_one {
                switch ck(Num::zero().checked_sub(&v.n)) {
                    Some(p) => p,
                    None => {
                        return None;
                    },
                }
            } else {
                switch ck(e.c.checked_mul(&v.n)) {
                    Some(p) => p,
                    None => {
                        return None;
                    },
                }
            };
            s = (switch ck(s.checked_add(&m)) {
                Some(q) => q,
                None => {
                    return None;
                },
            });
        }
        return Some(s);
    }

    // Whether the simplex's values (`wit`) and the closure agree once every two integer classes of one value
    // join, with the joins of congruence that follow: no class then holds two values or two constants, the
    // two sides of a disequality of the branch or opposite literals, and no join reaches a class whose terms
    // the member and element reads fold (`sel_merges`). The literals then have a model of both theories, so
    // no equality the values suggest refutes them. False past a bound.
    fn agreed(self: &mut Self, tm: &Terms, st: &Stated) bool {
        let n = self.cc_term.len();
        // Each class's value (where `ag_has`), its size, and whether no join may reach it (`ag_held`).
        vec_simd_fill_bool(&mut self.ag_has, n, false);
        vec_simd_fill_bool(&mut self.ag_held, n, false);
        vec_simd_fill_num_zero(&mut self.ag_val, n);
        vec_simd_fill_u32(&mut self.ag_size, n, 1);
        vec_simd_iota_u32(&mut self.jroot, n);
        let mut ok = self.spend(n as u32);
        let ctp = self.cc_term.as_ptr();
        let rp = self.rep.as_ptr();
        let ahas = self.ag_has.as_mut_ptr();
        let aval = self.ag_val.as_mut_ptr();
        let aheld = self.ag_held.as_mut_ptr();
        for i in 0..n {
            if !ok {
                break;
            }
            let t = unsafe ctp[i];
            let x = tm.ref_at(t);
            let r = (unsafe rp[i]) as usize;
            let (op, xa) = (x.op, x.a);
            let v = if op == T_BOOL || op == T_INT {
                Some(tm.num(x))
            } else if tm.is_int(t) {
                self.model_value(tm, t)
            } else {
                Option::<Num>::None
            };
            if let Some(v) = v {
                ok = !unsafe ahas[r] || unsafe aval[r] == v;
                unsafe ahas[r] = true;
                unsafe aval[r] = v;
            }
            let mut base = NONE;
            if op == T_AGG || op == T_UPD {
                unsafe aheld[r] = true;
            } else if op == T_SEL {
                base = xa;
            } else if op == T_CALL {
                let kix = x.k_ix;
                if unlikely(kix == tm.seq_viewa_kix) {
                    unsafe aheld[r] = true;
                } else if unlikely(kix == tm.seq_len_kix || kix == tm.seq_at_kix) {
                    base = unsafe tm.args.as_ptr()[xa as usize];
                }
            }
            if base != NONE {
                if let Some(b) = self.cc_ix.get(&base) {
                    unsafe aheld[(unsafe rp[(*b) as usize]) as usize] = true;
                }
            }
        }
        // Every two integer classes of one value (bucket-chained to handle hash collisions safely).
        self.ag_byv.clear();
        vec_simd_fill_u32(&mut self.ag_next, n, NONE);
        let anext = self.ag_next.as_mut_ptr();
        for i in 0..n {
            if !ok {
                break;
            }
            if (unsafe rp[i]) as usize != i || !unsafe ahas[i] || !tm.is_int(unsafe ctp[i]) {
                continue;
            }
            let h = (unsafe aval[i]).hash_mix(0);
            let (head, added) = self.ag_byv.get_or_insert(h, i as u32);
            if !added {
                let mut cur = head;
                let mut found = false;
                for _s in 0..n {
                    if cur == NONE {
                        break;
                    }
                    if unsafe aval[cur as usize] == unsafe aval[i] {
                        ok = self.join(cur, i as u32);
                        found = true;
                        break;
                    }
                    cur = unsafe anext[cur as usize];
                }
                if !found {
                    unsafe anext[i] = head;
                    self.ag_byv.insert(h, i as u32);
                }
            }
        }
        // The joins of congruence, to a fixed point.
        let osp = self.ostart.as_ptr();
        let olp = self.olist.as_ptr();
        let csb = self.cc_sig_base.as_ptr();
        let csc = self.cc_sig_comm.as_ptr();
        for _round in 0..n + 1 {
            if !ok || !self.spend((n / 2) as u32) {
                ok = false;
                break;
            }
            self.ag_sig.clear();
            vec_simd_fill_u32(&mut self.ag_next, n, NONE);
            let anext2 = self.ag_next.as_mut_ptr();
            let mut joined = false;
            for i in 0..n {
                if !ok {
                    break;
                }
                let s = (unsafe osp[i]) as usize;
                let end = (unsafe osp[i + 1]) as usize;
                if s == end {
                    continue;
                }
                let mut h = unsafe csb[i];
                if unsafe csc[i] != 0 {
                    let p = self.cls(unsafe olp[s]);
                    let q2 = self.cls(unsafe olp[s + 1]);
                    h = hmix(hmix(h, p.min(q2)), p.max(q2));
                } else {
                    let mut k2 = s;
                    while k2 < end {
                        h = hmix(h, self.cls(unsafe olp[k2]));
                        k2 += 1;
                    }
                }
                let (head, added) = self.ag_sig.get_or_insert(h, i as u32);
                if !added {
                    let mut cur = head;
                    let mut matched = false;
                    for _s in 0..n {
                        if cur == NONE {
                            break;
                        }
                        if self.congruent(tm, i as u32, cur) {
                            matched = true;
                            let ci = self.cls(i as u32);
                            let cj = self.cls(cur);
                            if ci != cj {
                                ok = self.join(ci, cj);
                                joined = true;
                            }
                            break;
                        }
                        cur = unsafe anext2[cur as usize];
                    }
                    if !matched {
                        unsafe anext2[i] = head;
                        self.ag_sig.insert(h, i as u32);
                    }
                }
            }
            if !joined {
                break;
            }
        }
        // The disequalities and the literals of the branch (`conflict_st`).
        for j in 0..st.neqs.len() {
            if !ok {
                break;
            }
            let e = st.neqs[j];
            ok = self.cls(*self.cc_ix.get(&((e >> 32) as u32)).unwrap()) != self.cls(
                *self.cc_ix.get(&(e as u32)).unwrap(),
            );
        }
        if ok && st.lits.len() != 0 {
            const MULTI: u32 = NONE - 1;
            vec_simd_fill_u32(&mut self.ag_pos, n, NONE);
            vec_simd_fill_u32(&mut self.ag_neg, n, NONE);
            for i in 0..st.lits.len() {
                let l = st.lits[i];
                let u = *self.cc_ix.get(&((l >> 1) as u32)).unwrap();
                let c = self.cls(u) as usize;
                if (l & 1) != 0 {
                    let other = self.ag_neg[c];
                    if other != NONE && other != u {
                        ok = false;
                        break;
                    }
                    if self.ag_pos[c] == NONE {
                        self.ag_pos.set(c, u);
                    } else if self.ag_pos[c] != u {
                        self.ag_pos.set(c, MULTI);
                    }
                } else {
                    let other = self.ag_pos[c];
                    if other != NONE && other != u {
                        ok = false;
                        break;
                    }
                    if self.ag_neg[c] == NONE {
                        self.ag_neg.set(c, u);
                    } else if self.ag_neg[c] != u {
                        self.ag_neg.set(c, MULTI);
                    }
                }
            }
        }
        self.jroot.clear_copy();
        return ok;
    }

    // `agreed`'s join of the classes of closure terms `a` and `b`: false where they hold two values or a
    // class no join may reach.
    const fn join(self: &mut Self, a: u32, b: u32) bool {
        let (ra, rb) = (self.cls(a) as usize, self.cls(b) as usize);
        if ra == rb {
            return true;
        }
        if self.ag_held[ra] || self.ag_held[rb] || self.ag_has[ra] && self.ag_has[rb] && self.ag_val[ra] != self.ag_val[rb] {
            return false;
        }
        let (small, big) = if self.ag_size[ra] < self.ag_size[rb] {
            (ra, rb)
        } else {
            (rb, ra)
        };
        self.jroot.set(small, big as u32);
        self.ag_size.set(big, self.ag_size[big] + self.ag_size[small]);
        if self.ag_has[small] && !self.ag_has[big] {
            self.ag_has.set(big, true);
            self.ag_val.set(big, self.ag_val[small]);
        }
        return true;
    }

    // Whether the simplex's values give terms `a` and `b` two values.
    fn parted(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        let va = self.model_value(tm, a);
        let vb = self.model_value(tm, b);
        return va.is_some() && vb.is_some() && va.unwrap() != vb.unwrap();
    }

    // The value of integer term `t` in the simplex's model, None when an atom of it has none.
    fn model_value(self: &mut Self, tm: &Terms, t: u32) Option<Num> {
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, t, Num::one(), &mut k, &mut self.lin, &mut self.stack) {
            return None;
        }
        return self.eval_lin_model(&self.lin, k, true);
    }

    // ---- the closure ---------------------------------------------------------------------------

    // The closure over the terms of `st` and their operands, each term its own class. The terms take
    // their indices literal by literal (`Stated.ends`): a literal's terms, then their operands not
    // seen before, each term once. A set of literals keeps its terms' indices in a set that extends
    // it, so a build over such a set registers only the new terms (`cc_roots`). False past CC_MAX
    // terms.
    fn cc_build(self: &mut Self, tm: &Terms, st: &Stated) bool {
        self.cc_on = true;
        // Find the longest matching literal prefix of the previous build using `st.src_lits`:
        // exact extension keeps everything; partial match rolls back only the diverged tail when
        // `cc_ix` has no overflow.
        let nlit_blk = st.src_lits.len().min(st.ends.len() >> 2);
        let endp = st.ends.index_range(0..nlit_blk << 2);
        let src = st.src_lits.index_range(0..nlit_blk);
        let prev_n_all = self.cc_term.len();
        let mut start_k: usize = 0;
        let mut keep = false;
        let prev_nk = self.cc_prev_lits.len();
        if self.cc_valid && self.cc_tm_ptr == st.tm_ptr && self.cc_tm_gen == st.tm_gen && prev_nk != 0 && self.cc_k_terms.len() == prev_nk {
            let max_k = prev_nk.min(nlit_blk);
            let pl = self.cc_prev_lits.as_slice();
            let mut match_k: usize = 0;
            while match_k <= max_k && max_k - match_k >= 2 {
                let v0 = simd::load::<u64, 2>(src, match_k);
                let v1 = simd::load::<u64, 2>(pl, match_k);
                if simd::reduce_or(v0 ^ v1) != 0 {
                    break;
                }
                match_k += 2;
            }
            while match_k < max_k && src[match_k] == pl[match_k] {
                match_k += 1;
            }
            if match_k == prev_nk {
                keep = true;
                start_k = match_k;
            } else if match_k > 0 && self.cc_ix.ovf_empty() {
                let keep_n = self.cc_k_terms[match_k - 1] as usize;
                let cur_n = self.cc_term.len();
                let ctp = self.cc_term.as_slice();
                for ci in keep_n..cur_n {
                    let _ = self.cc_ix.remove_fast(ctp[ci]);
                }
                self.cc_term.truncate_copy(keep_n);
                self.cc_sig_base.truncate_copy(keep_n);
                self.cc_sig_comm.truncate_copy(keep_n);
                let kn32 = keep_n as u32;
                while self.cc_consts.len() != 0 && self.cc_consts[self.cc_consts.len() - 1] >= kn32 {
                    self.cc_consts.truncate_copy(self.cc_consts.len() - 1);
                }
                while self.cc_sels.len() != 0 && self.cc_sels[self.cc_sels.len() - 1] >= kn32 {
                    self.cc_sels.truncate_copy(self.cc_sels.len() - 1);
                }
                while self.cc_apps.len() != 0 && self.cc_apps[self.cc_apps.len() - 1] >= kn32 {
                    self.cc_apps.truncate_copy(self.cc_apps.len() - 1);
                }
                while self.cc_seq_at.len() != 0 && self.cc_seq_at[self.cc_seq_at.len() - 1] >= kn32 {
                    self.cc_seq_at.truncate_copy(self.cc_seq_at.len() - 1);
                }
                while self.cc_seq_viewa.len() != 0 && self.cc_seq_viewa[self.cc_seq_viewa.len() - 1] >= kn32 {
                    self.cc_seq_viewa.truncate_copy(self.cc_seq_viewa.len() - 1);
                }
                let nsig_old = self.cc_sig_id.len();
                while self.cc_sig_id.len() != 0 && self.cc_sig_id[self.cc_sig_id.len() - 1] >= kn32 {
                    self.cc_sig_id.truncate_copy(self.cc_sig_id.len() - 1);
                    self.cc_sig_h.truncate_copy(self.cc_sig_h.len() - 1);
                }
                let nsig_keep = self.cc_sig_id.len();
                if self.sig_base_valid && self.sig.slots.len() != 0 && self.cc_sig_base_undo.len() == nsig_old {
                    let sp = self.sig.slots.as_mut_ptr();
                    let up = self.sig_undo.as_ptr();
                    let mut ui = self.sig_undo.len();
                    let mut slen = self.sig.len;
                    while ui > 0 {
                        ui -= 1;
                        let u = unsafe up[ui];
                        let p = unsafe (sp + u.slot as usize);
                        if u.old_val == NONE {
                            unsafe (*p).stamp = 0;
                            slen -= 1;
                        } else {
                            unsafe (*p).val = u.old_val;
                        }
                    }
                    self.sig_undo.clear_copy();
                    let bup = self.cc_sig_base_undo.as_ptr();
                    let mut bi = nsig_old;
                    while bi > nsig_keep {
                        bi -= 1;
                        let u = unsafe bup[bi];
                        if u.slot != NONE {
                            let p = unsafe (sp + u.slot as usize);
                            if u.old_val == NONE {
                                unsafe (*p).stamp = 0;
                                slen -= 1;
                            } else {
                                unsafe (*p).val = u.old_val;
                            }
                        }
                    }
                    self.sig.len = slen;
                    self.cc_sig_base_undo.truncate_copy(nsig_keep);
                    while self.cc_init_cong.len() != 0 && (self.cc_init_cong[self.cc_init_cong.len() - 1] >> 32) as u32 >= kn32 {
                        self.cc_init_cong.truncate_copy(self.cc_init_cong.len() - 1);
                    }
                } else {
                    self.sig_base_valid = false;
                    self.cc_sig_base_undo.clear_copy();
                }
                let o_keep = self.ostart[keep_n] as usize;
                let olp0 = self.olist.as_ptr();
                let unp0 = self.unext.as_ptr();
                let uhp0 = self.uhead.as_mut_ptr();
                let mut oj = self.olist.len();
                while oj > o_keep {
                    oj -= 1;
                    unsafe uhp0[(unsafe olp0[oj]) as usize] = unsafe unp0[oj];
                }
                self.uhead.truncate_copy(keep_n);
                self.unext.truncate_copy(o_keep);
                self.uval.truncate_copy(o_keep);
                self.ostart.truncate_copy(keep_n + 1);
                self.olist.truncate_copy(o_keep);
                self.cc_prev_lits.truncate_copy(match_k);
                self.cc_k_terms.truncate_copy(match_k);
                keep = true;
                start_k = match_k;
            }
        }
        if !keep {
            self.sig_base_valid = false;
            self.cc_sig_base_undo.clear_copy();
            start_k = 0;
            self.cc_term.clear_copy();
            self.cc_consts.clear_copy();
            self.cc_sels.clear_copy();
            self.cc_apps.clear_copy();
            self.cc_seq_at.clear_copy();
            self.cc_seq_viewa.clear_copy();
            self.cc_sig_h.clear_copy();
            self.cc_sig_id.clear_copy();
            self.cc_sig_base.clear_copy();
            self.cc_sig_comm.clear_copy();
            self.cc_ix.clear();
            self.ostart.clear_copy();
            self.ostart.push(0);
            self.olist.clear_copy();
            self.uhead.clear_copy();
            self.unext.clear_copy();
            self.uval.clear_copy();
            self.cc_prev_lits.clear_copy();
            self.cc_k_terms.clear_copy();
        }
        let n0 = self.cc_term.len();
        let apps0 = self.cc_apps.len();
        if start_k < nlit_blk {
            let mut q = n0;
            let _ = self.ostart.pop();
            self.cc_ix.ensure_fast(tm.ts.len());
            let flen = self.cc_ix.fast_len();
            let fptr = self.cc_ix.fast_mut_ptr();
            let fnow = self.cc_ix.stamp_now();
            let tsp = tm.ts.as_ptr();
            let ap = tm.args.as_ptr();
            let eqp = st.eqs.as_slice();
            let neqp = st.neqs.as_slice();
            let litp = st.lits.as_slice();
            let rowp = st.rows.as_slice();
            let poolp = st.pool.as_slice();
            let eq_len = eqp.len();
            let neq_len = neqp.len();
            let lit_len = litp.len();
            let row_len = rowp.len();
            let pool_len = poolp.len();
            let (mut r0, mut e0, mut d0, mut l0) = if start_k == 0 {
                (0usize, 0usize, 0usize, 0usize)
            } else {
                let pb = start_k - 1 << 2;
                (endp[pb] as usize, endp[pb + 1] as usize, endp[pb + 2] as usize, endp[pb + 3] as usize)
            };
            for k in start_k..nlit_blk {
                let kb = k << 2;
                let (r1, e1, d1, l1) = (
                    endp[kb] as usize,
                    endp[kb + 1] as usize,
                    endp[kb + 2] as usize,
                    endp[kb + 3] as usize
                );
                self.queue.clear_copy();
                let e1c = e1.min(eq_len);
                for j in e0..e1c {
                    let eqv = eqp[j];
                    self.queue.push((eqv >> 32) as u32);
                    self.queue.push(eqv as u32);
                }
                let d1c = d1.min(neq_len);
                for j in d0..d1c {
                    let nqv = neqp[j];
                    self.queue.push((nqv >> 32) as u32);
                    self.queue.push(nqv as u32);
                }
                let l1c = l1.min(lit_len);
                for j in l0..l1c {
                    self.queue.push((litp[j] >> 1) as u32);
                }
                let r1c = r1.min(row_len);
                for r in r0..r1c {
                    let x = rowp[r];
                    let xs = x.start as usize;
                    let end = xs.wrapping_add(x.len as usize).min(pool_len);
                    for j in xs..end {
                        self.queue.push(poolp[j].atom);
                    }
                }
                r0 = r1;
                e0 = e1;
                d0 = d1;
                l0 = l1;
                let qn = self.queue.len();
                let qp = self.queue.as_slice();
                for j in 0..qn {
                    let t = qp[j];
                    let tu = t as usize;
                    if likely(tu < flen) {
                        let sl = unsafe (fptr + tu);
                        if unsafe (*sl).stamp != fnow {
                            let id = self.cc_term.len() as u32;
                            unsafe (*sl).stamp = fnow;
                            unsafe (*sl).val = id;
                            self.cc_term.push(t);
                        }
                    } else {
                        let (_, added) = self.cc_ix.get_or_insert_ovf(t, self.cc_term.len() as u32);
                        if added {
                            self.cc_term.push(t);
                        }
                    }
                }
                // Their operands, each term once, recording `ostart`/`olist` in the same pass.
                for _s in 0..CC_MAX + 1 {
                    if q == self.cc_term.len() || self.cc_term.len() > CC_MAX {
                        break;
                    }
                    let ci = q as u32;
                    let t = unsafe self.cc_term.as_ptr()[q];
                    q += 1;
                    self.ostart.push(self.olist.len() as u32);
                    let tx = unsafe &tsp[t as usize];
                    let op = tx.op;
                    if op == T_INT || op == T_BOOL {
                        self.cc_consts.push(ci);
                        continue;
                    } else if op == T_SEL {
                        self.cc_sels.push(ci);
                    } else if op == T_CALL {
                        let xk = tm.num_ref(tx);
                        if unlikely(xk.is_seq_tag()) {
                            let l0 = xk.limb(0);
                            if l0 == SEQ_LEN || l0 == SEQ_AT {
                                self.cc_seq_at.push(ci);
                            } else if l0 == SEQ_VIEWA {
                                self.cc_seq_viewa.push(ci);
                            }
                        }
                    }
                    if pooled(op) {
                        for j in tx.a..tx.a + tx.b {
                            let o = unsafe ap[j as usize];
                            let ou = o as usize;
                            let cid = if likely(ou < flen) {
                                let sl = unsafe (fptr + ou);
                                if unsafe (*sl).stamp == fnow {
                                    unsafe (*sl).val
                                } else {
                                    let id = self.cc_term.len() as u32;
                                    unsafe (*sl).stamp = fnow;
                                    unsafe (*sl).val = id;
                                    self.cc_term.push(o);
                                    id
                                }
                            } else {
                                let (c, added) = self.cc_ix.get_or_insert_ovf(o, self.cc_term.len() as u32);
                                if added {
                                    self.cc_term.push(o);
                                }
                                c
                            };
                            self.olist.push(cid);
                        }
                    } else if (NO_OPND_MASK >> (op & 63) as u64 & 1u64) == 0 {
                        let o0 = tx.a;
                        let o0u = o0 as usize;
                        let cid0 = if likely(o0u < flen) {
                            let sl = unsafe (fptr + o0u);
                            if unsafe (*sl).stamp == fnow {
                                unsafe (*sl).val
                            } else {
                                let id = self.cc_term.len() as u32;
                                unsafe (*sl).stamp = fnow;
                                unsafe (*sl).val = id;
                                self.cc_term.push(o0);
                                id
                            }
                        } else {
                            let (c, added) = self.cc_ix.get_or_insert_ovf(o0, self.cc_term.len() as u32);
                            if added {
                                self.cc_term.push(o0);
                            }
                            c
                        };
                        self.olist.push(cid0);
                        if !unary_op(op) {
                            let o1 = tx.b;
                            let o1u = o1 as usize;
                            let cid1 = if likely(o1u < flen) {
                                let sl = unsafe (fptr + o1u);
                                if unsafe (*sl).stamp == fnow {
                                    unsafe (*sl).val
                                } else {
                                    let id = self.cc_term.len() as u32;
                                    unsafe (*sl).stamp = fnow;
                                    unsafe (*sl).val = id;
                                    self.cc_term.push(o1);
                                    id
                                }
                            } else {
                                let (c, added) = self.cc_ix.get_or_insert_ovf(o1, self.cc_term.len() as u32);
                                if added {
                                    self.cc_term.push(o1);
                                }
                                c
                            };
                            self.olist.push(cid1);
                        }
                    }
                }
                if unlikely(q != self.cc_term.len() || self.cc_term.len() > CC_MAX) {
                    self.cc_ix.set_len(self.cc_term.len());
                    self.cc_big = true;
                    self.cc_valid = false;
                    return false;
                }
                self.cc_k_terms.push(self.cc_term.len() as u32);
            }
            self.ostart.push(self.olist.len() as u32);
            self.cc_prev_lits.truncate_copy(start_k);
            self.cc_prev_lits.extend_from_slice(src[start_k..nlit_blk]);
        }
        let n = self.cc_term.len();
        self.cc_ix.set_len(n);
        // Half a step per term for the classes below, half per new term for its registration. A build the
        // steps stop leaves the users below unbuilt: the next one starts over.
        if unlikely(!self.spend(((n + n - n0) / 2) as u32)) {
            self.cc_valid = false;
            return false;
        }
        self.cc_tm_ptr = st.tm_ptr;
        self.cc_tm_gen = st.tm_gen;
        self.cc_valid = true;
        if unlikely(self.rep.len() < n) {
            let nl = n.max(self.rep.len() * 2);
            vec_grow_zero_u32(&mut self.rep, nl);
            vec_grow_zero_u32(&mut self.next, nl);
            vec_grow_zero_u32(&mut self.size, nl);
            vec_grow_zero_u32(&mut self.ehead, nl);
        }
        let sparse_init = keep && prev_n_all <= self.rep.len() && self.edges.len() * 8 < n0;
        {
            let rp = self.rep.as_mut_slice();
            let np = self.next.as_mut_slice();
            let sp = self.size.as_mut_slice();
            let ep = self.ehead.as_mut_slice();
            let lim = rp.len().min(np.len()).min(sp.len()).min(ep.len());
            let n_lim = n.min(lim);
            if sparse_init {
                let edges_s = self.edges.as_slice();
                let en = edges_s.len();
                for ei in 0..en {
                    let e = edges_s[ei];
                    let mut m = e.u as usize;
                    if likely(m < lim) && (ep[m] != NONE || rp[m] != e.u || np[m] != e.u) {
                        for _k in 0..lim {
                            let nxt = np[m] as usize;
                            rp[m] = m as u32;
                            np[m] = m as u32;
                            sp[m] = 1;
                            ep[m] = NONE;
                            if unlikely(nxt >= lim) || ep[nxt] == NONE && rp[nxt] == nxt as u32 && np[nxt] == nxt as u32 {
                                break;
                            }
                            m = nxt;
                        }
                    }
                    m = e.v as usize;
                    if likely(m < lim) && (ep[m] != NONE || rp[m] != e.v || np[m] != e.v) {
                        for _k in 0..lim {
                            let nxt = np[m] as usize;
                            rp[m] = m as u32;
                            np[m] = m as u32;
                            sp[m] = 1;
                            ep[m] = NONE;
                            if unlikely(nxt >= lim) || ep[nxt] == NONE && rp[nxt] == nxt as u32 && np[nxt] == nxt as u32 {
                                break;
                            }
                            m = nxt;
                        }
                    }
                }
                let mut i = n0;
                while i < n_lim {
                    rp[i] = i as u32;
                    np[i] = i as u32;
                    sp[i] = 1;
                    ep[i] = NONE;
                    i += 1;
                }
            } else {
                let mut iv = Simd::<u32, 4>::from_array([0u32, 1u32, 2u32, 3u32]);
                let step4 = Simd::<u32, 4>::splat(4u32);
                let one4 = Simd::<u32, 4>::splat(1u32);
                let none4 = Simd::<u32, 4>::splat(NONE);
                let mut i: usize = 0;
                while i <= n_lim && n_lim - i >= 4 {
                    simd::store::<u32, 4>(rp, i, iv);
                    simd::store::<u32, 4>(np, i, iv);
                    simd::store::<u32, 4>(sp, i, one4);
                    simd::store::<u32, 4>(ep, i, none4);
                    iv = iv.wrapping_add(step4);
                    i += 4;
                }
                while i < n_lim {
                    rp[i] = i as u32;
                    np[i] = i as u32;
                    sp[i] = 1;
                    ep[i] = NONE;
                    i += 1;
                }
            }
        }
        if unlikely(self.seen.len() < n) {
            let nl = n.max(self.seen.len() * 2);
            vec_grow_zero_u16(&mut self.seen, nl);
            vec_grow_zero_u32(&mut self.sedge, nl);
        }
        // Incremental reversible user adjacency list (`uhead`/`unext`/`uval`): O(delta) on extension.
        self.cc_valid = true;
        let nsig0 = self.cc_sig_id.len();
        self.pend.clear_copy();
        self.edges.clear_copy();
        self.enext.clear_copy();
        if self.memo.len() != 0 {
            self.memo.clear();
        }
        if n > n0 {
            if self.cc_sig_base.len() < n {
                self.cc_sig_base.resize_default(n);
            } else {
                self.cc_sig_base.truncate_copy(n);
            }
            if self.cc_sig_comm.len() < n {
                self.cc_sig_comm.resize_default(n);
            } else {
                self.cc_sig_comm.truncate_copy(n);
            }
            self.cc_sig_h.reserve(n - n0);
            self.cc_sig_id.reserve(n - n0);
            let sbp = self.cc_sig_base.as_mut_ptr();
            let scp = self.cc_sig_comm.as_mut_ptr();
            let osp = self.ostart.as_ptr();
            let olp = self.olist.as_ptr();
            let ctp = self.cc_term.as_ptr();
            for i in n0..n {
                let s = unsafe osp[i];
                let nu = unsafe osp[i + 1] - s;
                let x = tm.ref_at(unsafe ctp[i]);
                if nu != 0 {
                    self.cc_apps.push(i as u32);
                }
                if nu != 0 || x.op == T_INT {
                    let op = x.op;
                    let ty = pick(exact_op(op) || op == T_INT, 0u64, x.w as u64 << 1 | x.sg as u64);
                    let mut bh = hmix(0x9E3779B97F4A7C15u64, op as u64 << 24 | ty);
                    if has_k(op) {
                        let xk = tm.num_ref(x);
                        if likely((xk.raw & 1) == 0) {
                            let v = xk.raw as i64 >> 1;
                            bh = hmix(bh, v as u64);
                            if (SIG_WIDE_K_MASK >> op as u64 & 1u64) != 0 {
                                let hi = (v >> 63) as u64;
                                bh = hmix(hmix(hmix(bh, hi), hi), hi);
                            }
                        } else {
                            bh = hmix(bh, xk.limb(0));
                            if (SIG_WIDE_K_MASK >> op as u64 & 1u64) != 0 {
                                bh = hmix(bh, xk.limb(1));
                                bh = hmix(bh, xk.limb(2));
                                bh = hmix(bh, xk.limb(3));
                            }
                        }
                    }
                    bh = hmix(bh, nu);
                    let is_comm = nu == 2 && commutes(op);
                    unsafe sbp[i] = bh;
                    unsafe scp[i] = pick(is_comm, 1u8, 0u8);
                    let mut h = bh;
                    if is_comm {
                        let p = unsafe olp[s as usize];
                        let q = unsafe olp[(s + 1) as usize];
                        h = hmix(hmix(h, p.min(q)), p.max(q));
                    } else {
                        for j in s..s + nu {
                            h = hmix(h, unsafe olp[j as usize]);
                        }
                    }
                    self.cc_sig_h.push(h);
                    self.cc_sig_id.push(i as u32);
                } else {
                    unsafe sbp[i] = 0;
                    unsafe scp[i] = 0;
                }
            }
            // Extend `uhead`/`unext`/`uval` for only the newly added terms `n0..n` and apps `apps0..napps`.
            if !keep || n0 == 0 {
                vec_simd_fill_u32(&mut self.uhead, n, NONE);
                vec_prep_u32(&mut self.unext, self.olist.len());
                vec_prep_u32(&mut self.uval, self.olist.len());
            } else {
                vec_grow_zero_u32(&mut self.uhead, n);
                let uhp_init = self.uhead.as_mut_slice();
                let u_lim = n.min(uhp_init.len());
                let none4 = Simd::<u32, 4>::splat(NONE);
                let mut ui = n0;
                while ui <= u_lim && u_lim - ui >= 4 {
                    simd::store::<u32, 4>(uhp_init, ui, none4);
                    ui += 4;
                }
                while ui < u_lim {
                    uhp_init[ui] = NONE;
                    ui += 1;
                }
                let olen = self.olist.len();
                vec_grow_zero_u32(&mut self.unext, olen);
                vec_grow_zero_u32(&mut self.uval, olen);
            }
            let uhp = self.uhead.as_mut_ptr();
            let unp = self.unext.as_mut_ptr();
            let uvp = self.uval.as_mut_ptr();
            let app_p = self.cc_apps.as_ptr();
            let napps = self.cc_apps.len();
            for ai in apps0..napps {
                let i = unsafe app_p[ai];
                let s0 = (unsafe osp[i as usize]) as usize;
                let s1 = (unsafe osp[i as usize + 1]) as usize;
                for j in s0..s1 {
                    let o = (unsafe olp[j]) as usize;
                    unsafe unp[j] = unsafe uhp[o];
                    unsafe uvp[j] = i;
                    unsafe uhp[o] = j as u32;
                }
            }
        }
        let nsig = self.cc_sig_id.len();
        let mut sig_from: usize = 0;
        let mut reuse_sig = keep && self.sig_base_valid && self.sig.slots.len() != 0 && self.cc_sig_base_undo.len() == nsig0;
        if reuse_sig {
            let cap0 = self.sig.slots.len();
            let sp = self.sig.slots.as_mut_ptr();
            let up = self.sig_undo.as_ptr();
            let mut ui = self.sig_undo.len();
            let mut slen = self.sig.len;
            while ui > 0 {
                ui -= 1;
                let u = unsafe up[ui];
                let p = unsafe (sp + u.slot as usize);
                if u.old_val == NONE {
                    unsafe (*p).stamp = 0;
                    slen -= 1;
                } else {
                    unsafe (*p).val = u.old_val;
                }
            }
            self.sig.len = slen;
            self.sig_undo.clear_copy();
            self.sig.reserve(n);
            if self.sig.slots.len() != cap0 {
                reuse_sig = false;
            } else {
                let n_ic = self.cc_init_cong.len();
                let icp = self.cc_init_cong.as_ptr();
                for ic in 0..n_ic {
                    let e = unsafe icp[ic];
                    self.pend.push(Edge { u: (e >> 32) as u32, v: e as u32, p: NONE, q: NONE, kind: E_CONG });
                }
                sig_from = nsig0;
            }
        }
        if !reuse_sig {
            self.sig.clear();
            self.sig.reserve(n);
            self.sig_undo.clear_copy();
            self.cc_sig_base_undo.clear_copy();
            self.cc_init_cong.clear_copy();
            self.sig_base_valid = true;
            sig_from = 0;
        }
        if sig_from < nsig {
            let shp = self.cc_sig_h.as_ptr();
            let sip = self.cc_sig_id.as_ptr();
            let sig_cap = self.sig.slots.len();
            let sig_mask = sig_cap - 1;
            let sig_now = self.sig.now;
            let sig_sp = self.sig.slots.as_mut_ptr();
            let mut sig_len = self.sig.len;
            self.cc_sig_base_undo.reserve(nsig - sig_from);
            for si in sig_from..nsig {
                let h = unsafe shp[si];
                let id = unsafe sip[si];
                // Two terms of one value at two types (`same_op`) are congruent from the start.
                let mut slot = HashU64U32::slot_of(h, sig_mask);
                for _ in 0..sig_cap {
                    let p = unsafe (sig_sp + slot);
                    if unsafe (*p).stamp != sig_now {
                        unsafe (*p).stamp = sig_now;
                        unsafe (*p).key = h;
                        unsafe (*p).val = id;
                        sig_len += 1;
                        self.cc_sig_base_undo.push(SigUndo { slot: slot as u32, old_val: NONE });
                        break;
                    }
                    if unsafe (*p).key == h {
                        let hit = unsafe (*p).val;
                        if self.congruent(tm, id, hit) {
                            self.cc_init_cong.push(id as u64 << 32 | hit as u64);
                            self.pend.push(Edge { u: id, v: hit, p: NONE, q: NONE, kind: E_CONG });
                            self.cc_sig_base_undo.push(SigUndo { slot: NONE, old_val: NONE });
                        } else {
                            unsafe (*p).val = id;
                            self.cc_sig_base_undo.push(SigUndo { slot: slot as u32, old_val: hit });
                        }
                        break;
                    }
                    slot = slot + 1 & sig_mask;
                }
            }
            self.sig.len = sig_len;
        }
        return true;
    }

    // The class of closure term `o`: its representative, or within `agreed` the root of its joins.
    @always_inline
    const fn cls(self: &Self, o: u32) u32 {
        let mut c = unsafe self.rep.as_ptr()[o as usize];
        let jlen = self.jroot.len();
        if jlen == 0 {
            return c;
        }
        let jp = self.jroot.as_ptr();
        for _k in 0..jlen {
            let p = unsafe jp[c as usize];
            if p == c {
                break;
            }
            c = p;
        }
        return c;
    }

    // Whether applications `u` and `v` are one operation over operands of the same classes.
    const fn congruent(self: &Self, tm: &Terms, u: u32, v: u32) bool {
        let x = tm.ref_at(self.cc_term[u as usize]);
        let y = tm.ref_at(self.cc_term[v as usize]);
        let nu = self.ostart[u as usize + 1] - self.ostart[u as usize];
        let nv = self.ostart[v as usize + 1] - self.ostart[v as usize];
        if !same_op(tm, x, y) || nu != nv || nu == 0 && x.op != T_INT {
            return false;
        }
        return nu == 0 || self.paired(u, v, false) || nu == 2 && commutes(x.op) && self.paired(u, v, true);
    }

    // Whether each operand of application `u` is in the class of `v`'s at its place, or with `swap` at
    // the other place of two.
    const fn paired(self: &Self, u: u32, v: u32, swap: bool) bool {
        let su = self.ostart[u as usize] as usize;
        let sv = self.ostart[v as usize] as usize;
        let nu = self.ostart[u as usize + 1] as usize - su;
        let olp = self.olist.as_slice();
        if !swap && self.jroot.len() == 0 {
            let rp = self.rep.as_slice();
            for j in 0..nu {
                if rp[olp[su + j] as usize] != rp[olp[sv + j] as usize] {
                    return false;
                }
            }
            return true;
        }
        for j in 0..nu {
            let a = olp[su + j];
            let b = olp[sv + pick(swap, nu - 1 - j, j)];
            if self.cls(a) != self.cls(b) {
                return false;
            }
        }
        return true;
    }

    // The merges of the branch's literals over terms of the closure with the constant of their polarity
    // (`true` for a literal, `false` for a negated one), where the closure holds that constant: an
    // application of a bool argument is then one with the constant (`f(x)` and `f(true)` under `x`).
    fn lit_edges(self: &mut Self, tm: &Terms, st: &Stated) {
        if st.lits.len() == 0 {
            return;
        }
        let mut kc: [u32; 2] = [NONE, NONE];
        if tm.false_id != NONE {
            if let Some(p) = self.cc_ix.get(&tm.false_id) {
                kc[0] = *p;
            }
        }
        if tm.true_id != NONE {
            if let Some(p) = self.cc_ix.get(&tm.true_id) {
                kc[1] = *p;
            }
        }
        if kc[0] == NONE && kc[1] == NONE {
            return;
        }
        for j in 0..st.lits.len() {
            let l = st.lits[j];
            let c = kc[(l & 1) as usize];
            let t = (l >> 1) as u32;
            if c == NONE || !tm.is_bool(t) {
                continue;
            }
            let u = *self.cc_ix.get(&t).unwrap();
            self.pend.push(Edge { u: u, v: c, p: j as u32, q: NONE, kind: E_LIT });
        }
    }

    // One-leaf tree proving `!(a < b)` from branch row `r` (`b - a <= 0`).
    fn opp_row_tree(self: &mut Self, a: u32, b: u32, r: u32) u32 {
        let one = Num::one();
        let ms = self.pf.mults.len() as u32;
        self.pf.mults.push(Mult { m: one, r: RowRef { i: r, kind: RW_IN } });
        self.pf.mults.push(Mult { m: one, r: RowRef { i: NONE, kind: RW_HYP } });
        let nd = self.pf.nodes.len() as u32;
        self.pf.nodes.push(
            TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: ms, mn: 2, kind: N_LEAF },
        );
        self.pf.trees.push(Tree { root: nd, ha: a, hb: b, upto: 0 });
        return (self.pf.trees.len() - 1) as u32;
    }

    // Whether closure term `u` is an operand of an application outside linear/product arithmetic
    // (where congruence closure needs `a == b` that simplex already has from `a <= b && b <= a`).
    const fn has_cc_user(self: &Self, tm: &Terms, u: u32) bool {
        let unp = self.unext.as_slice();
        let uvp = self.uval.as_slice();
        let ctp = self.cc_term.as_slice();
        let mut ue = self.uhead[u as usize];
        while ue != NONE {
            let op = tm.ref_at(ctp[uvp[ue as usize] as usize]).op;
            if (CC_USER_MASK >> op as u64 & 1u64) != 0 {
                return true;
            }
            ue = unp[ue as usize];
        }
        return false;
    }

    // Opposite unit two-atom rows `a - b <= 0` and `b - a <= 0` (such as a loop exit `i <= n && n <= i`):
    // merge `a` and `b` in the closure directly when both feed non-arithmetic applications, without
    // waiting for simplex or `suggest`.
    fn opp_row_edges(self: &mut Self, tm: &Terms, st: &Stated) {
        let nr = st.rows.len();
        if nr < 2 {
            return;
        }
        if self.opp_seen.len() != 0 {
            self.opp_seen.clear();
        }
        let rows = st.rows.as_slice();
        let pool = st.pool.as_slice();
        let plen = pool.len();
        let cfl = self.cc_ix.fast_len();
        let cfp = self.cc_ix.fast_mut_ptr();
        let cfn = self.cc_ix.stamp_now();
        let rp = self.rep.as_ptr();
        for r in 0..nr {
            let x = rows[r];
            if x.len != 2 || !x.k.is_zero() {
                continue;
            }
            let s = x.start as usize;
            if unlikely(s + 1 >= plen) {
                continue;
            }
            let t0 = pool[s];
            let t1 = pool[s + 1];
            let (pos, neg) = if t0.c.raw == 2u64 && t1.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                (t0.atom, t1.atom)
            } else if t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 && t1.c.raw == 2u64 {
                (t1.atom, t0.atom)
            } else {
                continue;
            };
            if !tm.is_int(pos) || !tm.is_int(neg) {
                continue;
            }
            let u = if likely(pos as usize < cfl) {
                let sl = unsafe (cfp + pos as usize);
                if unsafe (*sl).stamp == cfn {
                    unsafe (*sl).val
                } else {
                    continue;
                }
            } else {
                switch self.cc_ix.get(&pos) {
                    Some(v) => *v,
                    None => {
                        continue;
                    },
                }
            };
            let v = if likely(neg as usize < cfl) {
                let sl = unsafe (cfp + neg as usize);
                if unsafe (*sl).stamp == cfn {
                    unsafe (*sl).val
                } else {
                    continue;
                }
            } else {
                switch self.cc_ix.get(&neg) {
                    Some(w) => *w,
                    None => {
                        continue;
                    },
                }
            };
            if unsafe rp[u as usize] == unsafe rp[v as usize] || !self.has_cc_user(tm, u) || !self.has_cc_user(tm, v) {
                continue;
            }
            if let Some(ro) = self.opp_seen.get(&pair(neg, pos)) {
                let t_ab = self.opp_row_tree(pos, neg, *ro);
                let t_ba = self.opp_row_tree(neg, pos, r as u32);
                self.pend.push(Edge { u: u, v: v, p: t_ab, q: t_ba, kind: E_ARITH });
            } else {
                self.opp_seen.insert(pair(pos, neg), r as u32);
            }
        }
    }

    // Fast unit-difference bound propagation over 1- and 2-atom unit rows of `st.rows` (and type bounds)
    // before congruence closure or simplex: refutes contradictions `lo[a] > hi[a]` in O(rows) with
    // zero `pf.facts` so the kernel core holds only the contradicting bound literals.
    fn bound_refute_st(self: &mut Self, tm: &Terms, st: &Stated) u32 {
        if st.rows.len() == 0 {
            return NONE;
        }
        let one = Num::one();
        let zero = Num::zero();
        self.br_ix.clear();
        self.br_ix.ensure_fast(tm.ts.len());
        let br_flen = self.br_ix.fast_len();
        let br_fptr = self.br_ix.fast_mut_ptr();
        let br_fnow = self.br_ix.stamp_now();
        self.br_atoms.clear_copy();
        self.br_ea.clear_copy();
        self.br_eb.clear_copy();
        self.br_ek.clear_copy();
        self.br_er.clear_copy();
        let nrows = st.rows.len();
        let mut has_unit = false;
        for i in 0..nrows {
            let x = st.rows[i];
            if x.len == 0 {
                if zero < x.k {
                    let rr = RowRef { i: i as u32, kind: RW_IN };
                    let ms = self.pf.mults.len() as u32;
                    self.pf.mults.push(Mult { m: one, r: rr });
                    let nd = self.pf.nodes.len() as u32;
                    self.pf.nodes.push(
                        TreeNode { v: zero, atom: NONE, left: NONE, right: NONE, ms: ms, mn: 1, kind: N_LEAF },
                    );
                    return nd;
                }
                continue;
            }
            if x.len == 1 {
                let t0 = st.pool[x.start as usize];
                if t0.c.raw == 2u64 || t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                    has_unit = true;
                    let tu = t0.atom as usize;
                    if likely(tu < br_flen) {
                        let sl = unsafe (br_fptr + tu);
                        if unsafe (*sl).stamp != br_fnow {
                            let id = self.br_atoms.len() as u32;
                            unsafe (*sl).stamp = br_fnow;
                            unsafe (*sl).val = id;
                            self.br_atoms.push(t0.atom);
                        }
                    } else {
                        let next_id = self.br_atoms.len() as u32;
                        let (_, ins) = self.br_ix.get_or_insert_ovf(t0.atom, next_id);
                        if ins {
                            self.br_atoms.push(t0.atom);
                        }
                    }
                }
                continue;
            }
            if x.len == 2 {
                let t0 = st.pool[x.start as usize];
                let t1 = st.pool[(x.start + 1) as usize];
                if t0.atom == t1.atom {
                    continue;
                }
                let (pa, pb) = if t0.c.raw == 2u64 && t1.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                    (t0.atom, t1.atom)
                } else if t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 && t1.c.raw == 2u64 {
                    (t1.atom, t0.atom)
                } else {
                    continue;
                };
                let pau = pa as usize;
                let ua = if likely(pau < br_flen) {
                    let sl = unsafe (br_fptr + pau);
                    if unsafe (*sl).stamp == br_fnow {
                        unsafe (*sl).val
                    } else {
                        let id = self.br_atoms.len() as u32;
                        unsafe (*sl).stamp = br_fnow;
                        unsafe (*sl).val = id;
                        self.br_atoms.push(pa);
                        id
                    }
                } else {
                    let id_a = self.br_atoms.len() as u32;
                    let (u0, ins_a) = self.br_ix.get_or_insert_ovf(pa, id_a);
                    if ins_a {
                        self.br_atoms.push(pa);
                    }
                    u0
                };
                let pbu = pb as usize;
                let ub = if likely(pbu < br_flen) {
                    let sl = unsafe (br_fptr + pbu);
                    if unsafe (*sl).stamp == br_fnow {
                        unsafe (*sl).val
                    } else {
                        let id = self.br_atoms.len() as u32;
                        unsafe (*sl).stamp = br_fnow;
                        unsafe (*sl).val = id;
                        self.br_atoms.push(pb);
                        id
                    }
                } else {
                    let id_b = self.br_atoms.len() as u32;
                    let (u1, ins_b) = self.br_ix.get_or_insert_ovf(pb, id_b);
                    if ins_b {
                        self.br_atoms.push(pb);
                    }
                    u1
                };
                self.br_ea.push(ua);
                self.br_eb.push(ub);
                self.br_ek.push(x.k);
                self.br_er.push(RowRef { i: i as u32, kind: RW_IN });
            }
        }
        let na = self.br_atoms.len();
        self.br_ix.set_len(na);
        if na == 0 || !self.spend(1) {
            return NONE;
        }
        vec_simd_fill_bool(&mut self.br_has_lo, na, false);
        vec_simd_fill_bool(&mut self.br_has_hi, na, false);
        vec_simd_fill_num_zero(&mut self.br_lo, na);
        vec_simd_fill_num_zero(&mut self.br_hi, na);
        vec_simd_fill_u32(&mut self.br_lo_id, na, NONE);
        vec_simd_fill_u32(&mut self.br_hi_id, na, NONE);
        vec_simd_fill_u8(&mut self.br_lo_d, na, 0);
        vec_simd_fill_u8(&mut self.br_hi_d, na, 0);
        self.br_log_prev.clear_copy();
        self.br_log_r.clear_copy();
        {
            let atoms = self.br_atoms[0..na];
            let hlo = self.br_has_lo.index_range_mut(0..na);
            let hhi = self.br_has_hi.index_range_mut(0..na);
            let lo_s = self.br_lo.index_range_mut(0..na);
            let hi_s = self.br_hi.index_range_mut(0..na);
            let lo_id = self.br_lo_id.index_range_mut(0..na);
            let hi_id = self.br_hi_id.index_range_mut(0..na);
            for u in 0..na {
                let a = atoms[u];
                let (lo, hi) = tm.atom_bounds(a);
                if let Some(l) = lo {
                    hlo[u] = true;
                    lo_s[u] = l;
                    lo_id[u] = self.br_log_r.len() as u32;
                    self.br_log_prev.push(NONE);
                    self.br_log_r.push(RowRef { i: a, kind: RW_LO });
                }
                if let Some(h) = hi {
                    hhi[u] = true;
                    hi_s[u] = h;
                    hi_id[u] = self.br_log_r.len() as u32;
                    self.br_log_prev.push(NONE);
                    self.br_log_r.push(RowRef { i: a, kind: RW_HI });
                }
            }
        }
        let mut bad = NONE;
        if has_unit {
            for i in 0..nrows {
                let x = st.rows[i];
                if x.len != 1 {
                    continue;
                }
                let t0 = st.pool[x.start as usize];
                if t0.c.raw != 0xFFFFFFFFFFFFFFFEu64 && t0.c.raw != 2u64 {
                    continue;
                }
                let u = if likely(t0.atom as usize < br_flen) {
                    let sl = unsafe (br_fptr + t0.atom as usize);
                    if unsafe (*sl).stamp == br_fnow {
                        (unsafe (*sl).val) as usize
                    } else {
                        continue;
                    }
                } else {
                    switch self.br_ix.get(&t0.atom) {
                        Some(v) => (*v) as usize,
                        None => {
                            continue;
                        },
                    }
                };
                let rr = RowRef { i: i as u32, kind: RW_IN };
                if t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                    if !self.br_has_lo[u] || self.br_lo[u] < x.k {
                        self.br_has_lo[u] = true;
                        self.br_lo[u] = x.k;
                        self.br_lo_id[u] = self.br_log_r.len() as u32;
                        self.br_lo_d[u] = 0;
                        self.br_log_prev.push(NONE);
                        self.br_log_r.push(rr);
                    }
                } else {
                    let vo = if likely((x.k.raw & 1) == 0 && x.k.raw != 0x8000000000000000u64) {
                        Some(Num { raw: 0u64.wrapping_sub(x.k.raw) })
                    } else {
                        ck(zero.checked_sub(&x.k))
                    };
                    if let Some(v) = vo {
                        if !self.br_has_hi[u] || v < self.br_hi[u] {
                            self.br_has_hi[u] = true;
                            self.br_hi[u] = v;
                            self.br_hi_id[u] = self.br_log_r.len() as u32;
                            self.br_hi_d[u] = 0;
                            self.br_log_prev.push(NONE);
                            self.br_log_r.push(rr);
                        }
                    }
                }
                if self.br_has_lo[u] && self.br_has_hi[u] && self.br_hi[u] < self.br_lo[u] {
                    bad = u as u32;
                    break;
                }
            }
        }
        let ne = self.br_ea.len();
        // Pack Bellman-Ford pass generation in upper 4 bits of `br_lo_d`/`br_hi_d` and chain depth in low 4 bits
        // so passes 1..5 skip edges whose source bound was not tightened on the previous pass.
        for pass in 0..6u32 {
            if bad != NONE || ne == 0 || !self.spend(1) {
                break;
            }
            let p_u8 = pass as u8;
            let next_gen = p_u8 + 1 << 4;
            let mut ch = false;
            {
                let ea = self.br_ea[0..ne];
                let eb = self.br_eb[0..ne];
                let ek = self.br_ek[0..ne];
                let er = self.br_er[0..ne];
                let hlo = self.br_has_lo.index_range_mut(0..na);
                let hhi = self.br_has_hi.index_range_mut(0..na);
                let lo_s = self.br_lo.index_range_mut(0..na);
                let hi_s = self.br_hi.index_range_mut(0..na);
                let lo_id = self.br_lo_id.index_range_mut(0..na);
                let hi_id = self.br_hi_id.index_range_mut(0..na);
                let lo_d = self.br_lo_d.index_range_mut(0..na);
                let hi_d = self.br_hi_d.index_range_mut(0..na);
                for e in 0..ne {
                    let ua = ea[e] as usize;
                    let ub = eb[e] as usize;
                    if unlikely(ua >= na || ub >= na) {
                        continue;
                    }
                    let k = ek[e];
                    // ua - ub + k <= 0  ==>  ub >= ua + k  and  ua <= ub - k.
                    let da = lo_d[ua];
                    if hlo[ua] && da >> 4 >= p_u8 && (da & 15) < 8 {
                        let la = lo_s[ua];
                        let v_opt = if likely((la.raw & 1) == 0 && (k.raw & 1) == 0) {
                            if let Some(s) = (la.raw as i64).checked_add(k.raw as i64) {
                                Some(Num { raw: s as u64 })
                            } else {
                                ck(la.checked_add(&k))
                            }
                        } else {
                            ck(la.checked_add(&k))
                        };
                        if let Some(v) = v_opt {
                            if !hlo[ub] || lo_s[ub] < v {
                                hlo[ub] = true;
                                lo_s[ub] = v;
                                let nid = self.br_log_r.len() as u32;
                                self.br_log_prev.push(lo_id[ua]);
                                self.br_log_r.push(er[e]);
                                lo_id[ub] = nid;
                                lo_d[ub] = next_gen | (da & 15) + 1;
                                ch = true;
                                if hhi[ub] && hi_s[ub] < v {
                                    bad = ub as u32;
                                    break;
                                }
                            }
                        }
                    }
                    let db = hi_d[ub];
                    if hhi[ub] && db >> 4 >= p_u8 && (db & 15) < 8 {
                        let hb = hi_s[ub];
                        let v_opt = if likely((hb.raw & 1) == 0 && (k.raw & 1) == 0) {
                            if let Some(s) = (hb.raw as i64).checked_sub(k.raw as i64) {
                                Some(Num { raw: s as u64 })
                            } else {
                                ck(hb.checked_sub(&k))
                            }
                        } else {
                            ck(hb.checked_sub(&k))
                        };
                        if let Some(v) = v_opt {
                            if !hhi[ua] || v < hi_s[ua] {
                                hhi[ua] = true;
                                hi_s[ua] = v;
                                let nid = self.br_log_r.len() as u32;
                                self.br_log_prev.push(hi_id[ub]);
                                self.br_log_r.push(er[e]);
                                hi_id[ua] = nid;
                                hi_d[ua] = next_gen | (db & 15) + 1;
                                ch = true;
                                if hlo[ua] && v < lo_s[ua] {
                                    bad = ua as u32;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        if bad == NONE {
            return NONE;
        }
        let u = bad as usize;
        // Guard against B-bit overflow when the kernel sums the rows' constants.
        if ck(self.br_lo[u].checked_sub(&self.br_hi[u])).is_none() {
            return NONE;
        }
        let ms = self.pf.mults.len() as u32;
        let mut cur = self.br_lo_id[u];
        for _s in 0..16 {
            if cur == NONE {
                break;
            }
            self.pf.mults.push(Mult { m: one, r: self.br_log_r[cur as usize] });
            cur = self.br_log_prev[cur as usize];
        }
        cur = self.br_hi_id[u];
        for _s in 0..16 {
            if cur == NONE {
                break;
            }
            self.pf.mults.push(Mult { m: one, r: self.br_log_r[cur as usize] });
            cur = self.br_log_prev[cur as usize];
        }
        let mn = self.pf.mults.len() as u32 - ms;
        let nd = self.pf.nodes.len() as u32;
        self.pf.nodes.push(TreeNode { v: zero, atom: NONE, left: NONE, right: NONE, ms: ms, mn: mn, kind: N_LEAF });
        return nd;
    }

    // Do the waiting merges and the congruences they cause, then look for a conflict: Some(true) with
    // its proof's end set, Some(false) for none, None past a bound.
    fn cc_run(self: &mut Self, tm: &Terms, st: &Stated) Option<bool> {
        let mut q: usize = 0;
        let nc = self.cc_term.len();
        let rp = self.rep.as_mut_ptr();
        let np = self.next.as_mut_ptr();
        let sp = self.size.as_mut_ptr();
        let ehp = self.ehead.as_mut_ptr();
        let uhp = self.uhead.as_ptr();
        let unp = self.unext.as_ptr();
        let uvp = self.uval.as_ptr();
        let csb = self.cc_sig_base.as_ptr();
        let csc = self.cc_sig_comm.as_ptr();
        let osp = self.ostart.as_ptr();
        let olp = self.olist.as_ptr();
        let mut sig_cap = self.sig.slots.len();
        let mut sig_mask = sig_cap.wrapping_sub(1);
        let mut sig_now = self.sig.now;
        let mut sig_sp = self.sig.slots.as_mut_ptr();
        let mut sig_len = self.sig.len;
        let mut sig_base_valid = self.sig_base_valid;
        let sig_undo_lim = self.cc_sig_id.len() >> 1;
        for _s in 0..CC_MAX * 8 {
            if q == self.pend.len() {
                break;
            }
            let e = unsafe self.pend.as_ptr()[q];
            q += 1;
            let ru = unsafe rp[e.u as usize];
            let rv = unsafe rp[e.v as usize];
            if ru == rv {
                continue;
            }
            if !self.spend(1) {
                self.sig.len = sig_len;
                self.sig_base_valid = sig_base_valid;
                return None;
            }
            // The edge, between the terms themselves, joins two trees of the forest.
            let ei = self.edges.len() as u32;
            self.edges.push(e);
            self.enext.push(unsafe ehp[e.u as usize]);
            unsafe ehp[e.u as usize] = ei * 2;
            self.enext.push(unsafe ehp[e.v as usize]);
            unsafe ehp[e.v as usize] = ei * 2 + 1;
            // The smaller class joins the larger: traverse `small`'s circular list twice before
            // splicing so no scratch `members` vector is needed.
            let (small, big) = if unsafe sp[ru as usize] < unsafe sp[rv as usize] {
                (ru, rv)
            } else {
                (rv, ru)
            };
            let mut m = small;
            for _k in 0..nc {
                unsafe rp[m as usize] = big;
                m = unsafe np[m as usize];
                if m == small {
                    break;
                }
            }
            // The applications over a member of the smaller class have new signatures.
            m = small;
            for _k in 0..nc {
                let mu = m as usize;
                let mut ue = unsafe uhp[mu];
                while ue != NONE {
                    let u = unsafe uvp[ue as usize];
                    ue = unsafe unp[ue as usize];
                    let ui = u as usize;
                    let mut h = unsafe csb[ui];
                    let s = (unsafe osp[ui]) as usize;
                    let end = (unsafe osp[ui + 1]) as usize;
                    if unsafe csc[ui] != 0 {
                        let p = unsafe rp[(unsafe olp[s]) as usize];
                        let q2 = unsafe rp[(unsafe olp[s + 1]) as usize];
                        h = hmix(hmix(h, p.min(q2)), p.max(q2));
                    } else {
                        let mut k2 = s;
                        while k2 < end {
                            h = hmix(h, unsafe rp[(unsafe olp[k2]) as usize]);
                            k2 += 1;
                        }
                    }
                    if unlikely(2 * (sig_len + 1) > sig_cap) {
                        self.sig.len = sig_len;
                        self.sig.reserve(sig_len + 1);
                        sig_cap = self.sig.slots.len();
                        sig_mask = sig_cap - 1;
                        sig_now = self.sig.now;
                        sig_sp = self.sig.slots.as_mut_ptr();
                        sig_base_valid = false;
                        self.sig_undo.clear_copy();
                    }
                    let mut slot = HashU64U32::slot_of(h, sig_mask);
                    for _ in 0..sig_cap {
                        let p = unsafe (sig_sp + slot);
                        if unsafe (*p).stamp != sig_now {
                            unsafe (*p).stamp = sig_now;
                            unsafe (*p).key = h;
                            unsafe (*p).val = u;
                            sig_len += 1;
                            if sig_base_valid {
                                if self.sig_undo.len() < sig_undo_lim {
                                    self.sig_undo.push(SigUndo { slot: slot as u32, old_val: NONE });
                                } else {
                                    sig_base_valid = false;
                                    self.sig_undo.clear_copy();
                                }
                            }
                            break;
                        }
                        if unsafe (*p).key == h {
                            let hit = unsafe (*p).val;
                            if hit != u && unsafe rp[hit as usize] != unsafe rp[u as usize] && self.congruent(
                                tm,
                                u,
                                hit,
                            ) {
                                self.pend.push(Edge { u: u, v: hit, p: NONE, q: NONE, kind: E_CONG });
                            } else if hit != u {
                                unsafe (*p).val = u;
                                if sig_base_valid {
                                    if self.sig_undo.len() < sig_undo_lim {
                                        self.sig_undo.push(SigUndo { slot: slot as u32, old_val: hit });
                                    } else {
                                        sig_base_valid = false;
                                        self.sig_undo.clear_copy();
                                    }
                                }
                            }
                            break;
                        }
                        slot = slot + 1 & sig_mask;
                    }
                }
                m = unsafe np[mu];
                if m == small {
                    break;
                }
            }
            let nb = unsafe np[big as usize];
            unsafe np[big as usize] = unsafe np[small as usize];
            unsafe np[small as usize] = nb;
            unsafe sp[big as usize] = unsafe sp[big as usize] + unsafe sp[small as usize];
        }
        self.sig.len = sig_len;
        self.sig_base_valid = sig_base_valid;
        if q != self.pend.len() {
            return None;
        }
        self.pend.clear_copy();
        // Members of aggregates and updates: a class with one gives each member selection of its terms
        // the folded member (`sel_fold`), then the closure again.
        if self.sel_round < SEL_ROUNDS && self.sel_merges(tm) {
            self.sel_round += 1;
            let r = self.cc_run(tm, st);
            self.sel_round -= 1;
            return r;
        }
        switch self.conflict(tm) {
            Some(c) => {
                if c {
                    return Some(true);
                }
            },
            None => {
                return None;
            },
        }
        return self.conflict_st(st);
    }

    fn push_want(self: &mut Self, a: u32, b: u32, via: u32) {
        if self.want.len() >= WANT_MAX {
            return;
        }
        let e = a as u64 << 32 | b as u64;
        if !self.want.contains(&e) {
            self.want.push(e);
            self.want_via.push(via);
        }
    }

    // The merges member selection gives (`cc_run`): for each `T_SEL` term `s = sel(t, k)` of the closure
    // whose `t` shares a class with an aggregate or an update `u` that folds at `k` to a term `w` of the
    // closure in another class, an edge. Whether any was pushed.
    fn sel_merges(self: &mut Self, tm: &Terms) bool {
        if self.cc_seq_at.len() == 0 && self.cc_seq_viewa.len() == 0 && self.cc_sels.len() == 0 {
            return false;
        }
        let n = self.cc_term.len();
        let mut any = false;
        for si_idx in 0..self.cc_seq_at.len() {
            let i = self.cc_seq_at[si_idx] as usize;
            let ti = self.cc_term[i];
            let is_len = seq_term(tm, ti, SEQ_LEN);
            let s = tm.args[tm.ref_at(ti).a as usize];
            let si = switch self.cc_ix.get(&s) {
                Some(v) => *v,
                None => {
                    continue;
                },
            };
            let mut m = si;
            for _k in 0..n {
                let mt = self.cc_term[m as usize];
                let mtx = tm.ref_at(mt);
                if m != si && mtx.op == T_CALL && tm.num_ref(mtx).shr72_is_one() && !seq_term(tm, mt, SEQ_AT) {
                    self.push_want(ti, mt, NONE);
                }
                if !is_len && seq_term(tm, mt, SEQ_VIEWA) {
                    let x = tm.args[mtx.a as usize];
                    let xx = tm.ref_at(x);
                    if xx.op == T_AGG || xx.op == T_UPD {
                        let w = sel_fold(tm, x, tm.args[(tm.ref_at(ti).a + 1) as usize]);
                        if w != NONE {
                            if let Some(wi) = self.cc_ix.get(&w) {
                                if self.rep[(*wi) as usize] != self.rep[i] {
                                    self.pend.push(Edge { u: i as u32, v: *wi, p: si, q: m, kind: E_SEQ });
                                    any = true;
                                    break;
                                }
                            }
                        }
                    } else if let Some(xi0) = self.cc_ix.get(&x) {
                        let xi = (*xi0) as usize;
                        let mut ue = self.uhead[xi];
                        while ue != NONE {
                            let j = self.uval[ue as usize] as usize;
                            ue = self.unext[ue as usize];
                            let t = self.cc_term[j];
                            let tx = tm.ref_at(t);
                            if tx.op == T_SEL && tx.a == x && self.rep[j] != self.rep[i] && seq_fold(tm, ti, mt, t) {
                                self.pend.push(Edge { u: i as u32, v: j as u32, p: si, q: m, kind: E_SEQ });
                                any = true;
                                break;
                            }
                        }
                    }
                }
                m = self.next[m as usize];
                if m == si {
                    break;
                }
            }
        }
        // Member reads of arrays whose views the closure holds: the view's class may hold another sequence, a
        // term of a sequence function (the view of another array among them) or a variable.
        // A small array is the aggregate of its members' reads (`Prover::eta`): its view is also the view of
        // the array they read.
        let mut has_views = false;
        for vi_idx in 0..self.cc_seq_viewa.len() {
            let i = self.cc_seq_viewa[vi_idx] as usize;
            let ti = self.cc_term[i];
            if !has_views {
                self.sel_views.clear();
                has_views = true;
            }
            let a0 = tm.args[tm.ref_at(ti).a as usize];
            self.sel_views.insert(a0, i as u32);
            let ax = tm.ref_at(a0);
            if ax.op == T_AGG && ax.b != 0 && tm.ref_at(tm.args[ax.a as usize]).op == T_SEL {
                let base = tm.ref_at(tm.args[ax.a as usize]).a;
                let mut whole = true;
                for j in 0..ax.b {
                    let ej = tm.ref_at(tm.args[(ax.a + j) as usize]);
                    let kj = tm.ref_at(ej.b);
                    whole = whole && ej.op == T_SEL && ej.a == base && kj.op == T_INT && *tm.num_ref(kj) == wide(j);
                }
                if whole {
                    self.sel_views.insert(base, i as u32);
                }
            }
        }
        for sel_idx in 0..self.cc_sels.len() {
            let i = self.cc_sels[sel_idx] as usize;
            let cti = self.cc_term[i];
            let x = tm.ref_at(cti);
            let (xa, xb) = (x.a, x.b);
            if has_views {
                if let Some(vi0) = self.sel_views.get(&xa) {
                    let vi = *vi0;
                    let mut m = vi;
                    for _k in 0..n {
                        let mt = self.cc_term[m as usize];
                        let mtx = tm.ref_at(mt);
                        let sq = mtx.op == T_VAR || mtx.op == T_CALL && tm.num_ref(mtx).shr72_is_one();
                        if m != vi && sq {
                            self.push_want(cti, mt, self.cc_term[vi as usize]);
                        }
                        m = self.next[m as usize];
                        if m == vi {
                            break;
                        }
                    }
                }
            }
            // A member of a downcast `down(y, v)` (`T_DOWN`): where `y`'s class holds a literal of variant `v`
            // (`T_AGG` marked `v + 1`), that literal's member.
            let bx = tm.ref_at(xa);
            if bx.op == T_DOWN {
                let (bxa, bxk) = (bx.a, tm.num(bx));
                if let Some(yi) = self.cc_ix.get(&bxa) {
                    let yi = *yi;
                    let mut m = yi;
                    for _k in 0..n {
                        let mt = self.cc_term[m as usize];
                        let mx = tm.ref_at(mt);
                        if mx.op == T_AGG && *tm.num_ref(mx) == bxk + Num::one() {
                            let w = sel_fold(tm, mt, xb);
                            if w != NONE {
                                if let Some(wi) = self.cc_ix.get(&w) {
                                    if self.rep[(*wi) as usize] != self.rep[i] {
                                        self.pend.push(Edge { u: i as u32, v: *wi, p: yi, q: m, kind: E_SEL });
                                        any = true;
                                        break;
                                    }
                                }
                            }
                        }
                        m = self.next[m as usize];
                        if m == yi {
                            break;
                        }
                    }
                }
            }
            let ti = switch self.cc_ix.get(&xa) {
                Some(v) => *v,
                None => {
                    continue;
                },
            };
            let mut m = ti;
            for _k in 0..n {
                let mx = tm.ref_at(self.cc_term[m as usize]);
                // An array a copy wrote (four operands, `Prover::mem_copy`): its members by cases, which
                // the prover makes.
                if mx.op == T_CALL && mx.b == 4 && tm.num_ref(mx).shr72_is_zero() && m != ti {
                    self.push_want(self.cc_term[i], self.cc_term[m as usize], NONE);
                }
                if mx.op == T_AGG || mx.op == T_UPD {
                    let w = sel_fold_read(tm, self.cc_term[m as usize], self.cc_term[i]);
                    let wi = if w != NONE {
                        switch self.cc_ix.get(&w) {
                            Some(v) => *v,
                            None => NONE,
                        }
                    } else {
                        NONE
                    };
                    if wi != NONE {
                        if self.rep[wi as usize] != self.rep[i] {
                            self.pend.push(Edge { u: i as u32, v: wi, p: ti, q: m, kind: E_SEL });
                            any = true;
                            break;
                        }
                    } else if m != ti {
                        self.push_want(self.cc_term[i], self.cc_term[m as usize], NONE);
                    }
                }
                m = self.next[m as usize];
                if m == ti {
                    break;
                }
            }
        }
        return any;
    }

    // A merged pair the branch states unequal, opposite literals in one class, or two different
    // constants in one class: Some(true) with the proof's end set.
    fn conflict(self: &mut Self, tm: &Terms) Option<bool> {
        // The constants of each class, by their first member.
        let nc = self.cc_consts.len();
        if nc < 2 {
            return Some(false);
        }
        let n = self.cc_term.len();
        vec_prep_u32(&mut self.cc_tmp, n);
        let kp = self.cc_tmp.as_mut_slice();
        let rp = self.rep.as_slice();
        let ctp = self.cc_term.as_slice();
        let ccp = self.cc_consts.as_slice();
        for j in 0..nc {
            let i = ccp[j] as usize;
            kp[rp[i] as usize] = NONE;
        }
        for j in 0..nc {
            let i = ccp[j] as usize;
            let r = rp[i] as usize;
            let c = kp[r];
            if c == NONE {
                kp[r] = i as u32;
            } else {
                let x = tm.ref_at(ctp[i]);
                let cx = tm.ref_at(ctp[c as usize]);
                if cx.k_ix != x.k_ix && *tm.num_ref(cx) != *tm.num_ref(x) {
                    return self.end_with(X_CONST, c, i as u32, NONE);
                }
            }
        }
        return Some(false);
    }

    // The branch-level conflicts, which need the branch: its disequalities and literals.
    fn conflict_st(self: &mut Self, st: &Stated) Option<bool> {
        let rp = self.rep.as_ptr();
        let nneq = st.neqs.len();
        let neqp = st.neqs.as_ptr();
        for j in 0..nneq {
            let e = unsafe neqp[j];
            let u = *self.cc_ix.get(&((e >> 32) as u32)).unwrap();
            let v = *self.cc_ix.get(&(e as u32)).unwrap();
            if unsafe rp[u as usize] == unsafe rp[v as usize] {
                return self.end_with(X_NEQ, u, v, j as u32);
            }
        }
        let nl = st.lits.len();
        if nl < 2 {
            return Some(false);
        }
        let nc = self.cc_term.len();
        if unlikely(self.cc_lit_stamp.len() < nc) {
            let ns = nc.max(self.cc_lit_stamp.len() * 2);
            vec_grow_zero_u16(&mut self.cc_lit_stamp, ns);
            vec_grow_zero_u32(&mut self.cc_lit_p1, ns);
            vec_grow_zero_u32(&mut self.cc_lit_p2, ns);
            vec_grow_zero_u32(&mut self.cc_lit_i1, ns);
            vec_grow_zero_u32(&mut self.cc_lit_i2, ns);
        }
        self.cc_lit_now = self.cc_lit_now.wrapping_add(1);
        if unlikely(self.cc_lit_now == 0) {
            zero_vec(&mut self.cc_lit_stamp);
            self.cc_lit_now = 1;
        }
        let now = self.cc_lit_now;
        let stp = self.cc_lit_stamp.as_mut_ptr();
        let p1p = self.cc_lit_p1.as_mut_ptr();
        let p2p = self.cc_lit_p2.as_mut_ptr();
        let i1p = self.cc_lit_i1.as_mut_ptr();
        let i2p = self.cc_lit_i2.as_mut_ptr();
        let lp = st.lits.as_ptr();
        let mut any_pos = false;
        for i in 0..nl {
            let a = unsafe lp[i];
            if (a & 1) == 0 {
                continue;
            }
            any_pos = true;
            let u = *self.cc_ix.get(&((a >> 1) as u32)).unwrap();
            let ru = (unsafe rp[u as usize]) as usize;
            if unsafe stp[ru] != now {
                unsafe stp[ru] = now;
                unsafe p1p[ru] = u;
                unsafe p2p[ru] = NONE;
                unsafe i1p[ru] = i as u32;
            } else if unsafe p2p[ru] == NONE && unsafe p1p[ru] != u {
                unsafe p2p[ru] = u;
                unsafe i2p[ru] = i as u32;
            }
        }
        if !any_pos {
            return Some(false);
        }
        let mut best_i: u32 = NONE;
        let mut best_u: u32 = 0;
        let mut best_v: u32 = 0;
        for j in 0..nl {
            let b = unsafe lp[j];
            if (b & 1) != 0 {
                continue;
            }
            let v = *self.cc_ix.get(&((b >> 1) as u32)).unwrap();
            let rv = (unsafe rp[v as usize]) as usize;
            if unsafe stp[rv] == now {
                let mut u = unsafe p1p[rv];
                let mut ci = unsafe i1p[rv];
                if u == v {
                    u = unsafe p2p[rv];
                    if u == NONE {
                        continue;
                    }
                    ci = unsafe i2p[rv];
                }
                if ci < best_i {
                    best_i = ci;
                    best_u = u;
                    best_v = v;
                }
            }
        }
        if best_i != NONE {
            return self.end_with(X_LITS, best_u, best_v, NONE);
        }
        return Some(false);
    }

    // End the proof with conflict `kind` on the equality of closure terms `u` and `v`.
    fn end_with(self: &mut Self, kind: u8, u: u32, v: u32, q: u32) Option<bool> {
        let f = self.explain(u, v, 0);
        if f == NONE {
            return None;
        }
        self.pf.end = kind;
        self.pf.p = f;
        self.pf.q = q;
        return Some(true);
    }

    // The fact that proves closure terms `u` and `v` equal, from the path between them in the forest of
    // merges; NONE past a bound.
    fn explain(self: &mut Self, u: u32, v: u32, depth: u32) u32 {
        if depth > DEPTH_MAX {
            return NONE;
        }
        let key = pair(pick(u < v, u, v), pick(u < v, v, u));
        if let Some(f) = self.memo.get(&key) {
            return *f;
        }
        // The path from `v` back to `u`: a search from `u` that records each term's edge.
        self.now = self.now.wrapping_add(1);
        if unlikely(self.now == 0) {
            zero_vec(&mut self.seen);
            self.now = 1;
        }
        self.queue.clear_copy();
        self.queue.push(u);
        self.seen.set(u as usize, self.now);
        self.sedge.set(u as usize, NONE);
        let mut q: usize = 0;
        for _s in 0..self.cc_term.len() + 1 {
            if q == self.queue.len() || self.seen[v as usize] == self.now {
                break;
            }
            let x = self.queue[q];
            q += 1;
            let mut h = self.ehead[x as usize];
            for _e in 0..2 * self.edges.len() + 1 {
                if h == NONE {
                    break;
                }
                let ed = self.edges[(h / 2) as usize];
                let y = pick((h & 1) == 0, ed.v, ed.u);
                if self.seen[y as usize] != self.now {
                    self.seen.set(y as usize, self.now);
                    self.sedge.set(y as usize, h);
                    self.queue.push(y);
                }
                h = self.enext[h as usize];
            }
        }
        if self.seen[v as usize] != self.now {
            return NONE;
        }
        let path_start = self.s_exp_path.len();
        let mut x = v;
        for _s in 0..self.cc_term.len() + 1 {
            if x == u {
                break;
            }
            let h = self.sedge[x as usize];
            self.s_exp_path.push(h);
            let ed = self.edges[(h / 2) as usize];
            x = pick((h & 1) == 0, ed.u, ed.v);
        }
        // Walk it from `u`: each edge's fact, chained by transitivity.
        let mut cur = NONE;
        let mut j = self.s_exp_path.len();
        while j > path_start {
            j -= 1;
            let h = self.s_exp_path[j];
            let g = self.edge_fact(h / 2, depth);
            if g == NONE {
                self.s_exp_path.truncate_copy(path_start);
                return NONE;
            }
            if cur == NONE {
                cur = g;
                continue;
            }
            let ed = self.edges[(h / 2) as usize];
            let far = pick((h & 1) == 0, ed.v, ed.u);
            cur = self.add_fact(
                Fact { a: self.cc_term[u as usize], b: self.cc_term[far as usize], p: cur, q: g, kind: F_TRANS },
            );
            if cur == NONE {
                self.s_exp_path.truncate_copy(path_start);
                return NONE;
            }
        }
        self.s_exp_path.truncate_copy(path_start);
        self.memo.insert(key, cur);
        return cur;
    }

    // The fact of merge `e`.
    fn edge_fact(self: &mut Self, e: u32, depth: u32) u32 {
        let ed = self.edges[e as usize];
        let a = self.cc_term[ed.u as usize];
        let b = self.cc_term[ed.v as usize];
        if ed.kind == E_IN {
            return self.add_fact(Fact { a: a, b: b, p: ed.p, q: NONE, kind: F_IN });
        }
        if ed.kind == E_LIT {
            return self.add_fact(Fact { a: a, b: b, p: ed.p, q: NONE, kind: F_LIT });
        }
        if ed.kind == E_ARITH {
            return self.add_fact(Fact { a: a, b: b, p: ed.p, q: ed.q, kind: F_ARITH });
        }
        if ed.kind == E_SEL {
            let g = if ed.p == ed.q {
                NONE
            } else {
                let f = self.explain(ed.p, ed.q, depth + 1);
                if f == NONE {
                    return NONE;
                }
                f
            };
            return self.add_fact(Fact { a: a, b: b, p: g, q: self.cc_term[ed.q as usize], kind: F_SEL });
        }
        if ed.kind == E_SEQ {
            let g = if ed.p == ed.q {
                NONE
            } else {
                let f = self.explain(ed.p, ed.q, depth + 1);
                if f == NONE {
                    return NONE;
                }
                f
            };
            return self.add_fact(Fact { a: a, b: b, p: g, q: self.cc_term[ed.q as usize], kind: F_SEQ });
        }
        let n = self.ostart[ed.u as usize + 1] - self.ostart[ed.u as usize];
        let swap = !self.paired(ed.u, ed.v, false);
        let args_start = self.s_exp_args.len();
        for j in 0..n {
            let x = self.olist[(self.ostart[ed.u as usize] + j) as usize];
            let y = self.olist[(self.ostart[ed.v as usize] + pick(swap, n - 1 - j, j)) as usize];
            if x == y {
                self.s_exp_args.push(NONE);
                continue;
            }
            let f = self.explain(x, y, depth + 1);
            if f == NONE {
                self.s_exp_args.truncate_copy(args_start);
                return NONE;
            }
            self.s_exp_args.push(f);
        }
        let p = self.pf.cargs.len() as u32;
        for j in args_start..args_start + n as usize {
            self.pf.cargs.push(self.s_exp_args[j]);
        }
        self.s_exp_args.truncate_copy(args_start);
        return self.add_fact(Fact { a: a, b: b, p: p, q: n, kind: F_CONG });
    }

    fn add_fact(self: &mut Self, f: Fact) u32 {
        if self.pf.facts.len() >= FACTS_MAX || !self.spend(1) {
            return NONE;
        }
        self.pf.facts.push(f);
        return (self.pf.facts.len() - 1) as u32;
    }

    // The facts that give the arithmetic each class's integer equalities: in each class, its first
    // member that is an atom of the rows or a constant, joined to each later one. False past a bound.
    fn eq_rows(self: &mut Self, tm: &Terms) bool {
        let n = self.cc_term.len();
        if n == 0 || self.edges.len() == 0 {
            return true;
        }
        vec_simd_fill_u32(&mut self.cc_tmp, n, NONE);
        let ranow = self.ratom_now;
        let ralen = self.ratom_stamp.len();
        let rastp = self.ratom_stamp.as_ptr();
        let ctp = self.cc_term.as_ptr();
        let tsp = tm.ts.as_ptr();
        let rp = self.rep.as_ptr();
        let szp = self.size.as_ptr();
        let tmpp = self.cc_tmp.as_mut_ptr();
        for i in 0..n {
            let r = (unsafe rp[i]) as usize;
            if unsafe szp[r] <= 1 {
                continue;
            }
            let t = unsafe ctp[i];
            let ti = t as usize;
            let x = unsafe &tsp[ti];
            if x.w == W_BOOL || x.w == 0 {
                continue;
            }
            if x.op != T_INT && !(ti < ralen && unsafe rastp[ti] == ranow) {
                continue;
            }
            let f0 = unsafe tmpp[r];
            if f0 == NONE {
                unsafe tmpp[r] = i as u32;
                continue;
            }
            let key = pair(f0, i as u32);
            if self.eqk.contains_key(&key) {
                continue;
            }
            let f = self.explain(f0, i as u32, 0);
            if f == NONE {
                return false;
            }
            self.eqk.insert(key, 1);
            self.eqf.push(f);
        }
        return true;
    }

    // The operand pairs of applications `u` and `v` (with `swap`, the second's two operands swapped) in
    // different classes, into `cand` (cleared first), and into `sure` whether each pair has one linear
    // form: true when each pair has one linear form or is of integers of one value in the model.
    fn pairs_equal(
        self: &mut Self,
        tm: &Terms,
        u: u32,
        v: u32,
        swap: bool,
        use_model: bool,
        cand: &mut Vector<u64>,
        sure: &mut Vector<bool>,
    ) bool {
        cand.clear_copy();
        sure.clear_copy();
        let su = self.ostart[u as usize] as usize;
        let sv = self.ostart[v as usize] as usize;
        let n = self.ostart[u as usize + 1] as usize - su;
        for j in 0..n {
            let a = self.olist[su + j];
            let b = self.olist[sv + pick(swap, n - 1 - j, j)];
            if self.rep[a as usize] == self.rep[b as usize] {
                continue;
            }
            let fa = self.op_flags[a as usize];
            let fb = self.op_flags[b as usize];
            if (fa & fb & 1) == 0 {
                return false;
            }
            let ta = self.cc_term[a as usize];
            let tb = self.cc_term[b as usize];
            let same = ((fa & 4) == 0 || (fb & 4) == 0 || self.op_form_h[a as usize] == self.op_form_h[b as usize]) && self.same_form(
                tm,
                ta,
                tb,
            );
            if !same {
                if !use_model || (fa & fb & 2) == 0 || self.op_model_h[a as usize] != self.op_model_h[b as usize] {
                    return false;
                }
                let va = self.model_value(tm, ta);
                let vb = self.model_value(tm, tb);
                if va.is_none() || vb.is_none() || va.unwrap() != vb.unwrap() {
                    return false;
                }
            }
            cand.push(pair(pick(a < b, a, b), pick(a < b, b, a)));
            sure.push(same);
        }
        return true;
    }

    // Whether integers `a` and `b` have one linear form (`(x + y) - 1` and `x + (y - 1)`), whatever
    // their atoms' values.
    fn same_form(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        if let Some(r) = tm.same_lin(a, b, &mut self.lin, &mut self.stack) {
            return r;
        }
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, a, Num::one(), &mut k, &mut self.lin, &mut self.stack) || !lin_form(
            tm,
            b,
            wide(-1),
            &mut k,
            &mut self.lin,
            &mut self.stack,
        ) {
            return false;
        }
        return k.is_zero() && merge_terms(&mut self.lin, 0, self.lin.len()) == Some(0);
    }

    // The equalities to test: for two applications of one operation in different classes, each pair
    // of operands in different classes (`pairs_equal`), not tested before, into `out`, and into
    // `outsure` whether the pair has one linear form. Only pairs of applications where every
    // differing operand is such a pair, but pairs of sums whose merge changes nothing (below). False past
    // a bound. The pairs come from buckets of one key (`app_key`), in the order of the applications.
    fn suggest(
        self: &mut Self,
        tm: &Terms,
        st: &Stated,
        use_model: bool,
        out: &mut Vector<u64>,
        outsure: &mut Vector<bool>,
    ) bool {
        let nc = self.cc_term.len();
        let napps = self.cc_apps.len();
        if napps > APPS_MAX || napps < 2 {
            return true;
        }
        let rp = self.rep.as_ptr();
        let sap = self.cc_apps.as_ptr();
        let csb = self.cc_sig_base.as_ptr();
        // Pre-filter `cc_apps`: an app can only pair with another app that has the same
        // `cc_sig_base` (op/type/arity) and a different equivalence class `rep`. Skip
        // `KeyFind`, `operand_nodes`, and bucketing entirely when no base bucket has >= 2 reps.
        let mut cap: usize = 64;
        let need_cap = napps * 2;
        while cap < need_cap {
            cap = cap << 1;
        }
        if self.s_ht.len() < cap {
            self.s_ht.assign_fill(cap, SuggestSlot { key: 0, stamp: 0, val: 0, aux: 0 });
        }
        self.s_ht_now = self.s_ht_now.wrapping_add(1);
        if self.s_ht_now == 0 {
            let htp0 = self.s_ht.as_mut_ptr();
            for z in 0..self.s_ht.len() {
                unsafe htp0[z].stamp = 0;
            }
            self.s_ht_now = 1;
        }
        let now_a = self.s_ht_now;
        if self.s_bh_slot.len() < napps {
            self.s_bh_slot.resize_default(napps);
        }
        let htp = self.s_ht.as_mut_ptr();
        let bsp = self.s_bh_slot.as_mut_ptr();
        let mask_a = cap - 1;
        let mut any_active = false;
        for x in 0..napps {
            let ui = (unsafe sap[x]) as usize;
            let bh = unsafe csb[ui];
            let r = unsafe rp[ui];
            let mut slot = bh as usize & mask_a;
            for _p in 0..cap {
                let sp = unsafe (htp + slot);
                if unsafe (*sp).stamp != now_a {
                    unsafe (*sp).stamp = now_a;
                    unsafe (*sp).key = bh;
                    unsafe (*sp).val = r;
                    unsafe bsp[x] = slot as u32;
                    break;
                }
                if unsafe (*sp).key == bh {
                    let pv = unsafe (*sp).val;
                    if pv != NONE && pv != r {
                        unsafe (*sp).val = NONE;
                        any_active = true;
                    }
                    unsafe bsp[x] = slot as u32;
                    break;
                }
                slot = slot + 1 & mask_a;
            }
        }
        if !any_active {
            return true;
        }
        self.s_active.clear_copy();
        for x in 0..napps {
            if unsafe htp[(unsafe bsp[x]) as usize].val == NONE {
                self.s_active.push(x as u32);
            }
        }
        let nactive = self.s_active.len();
        let sactp = self.s_active.as_ptr();
        let mut uf = replace(&mut self.kuf, KeyFind::new());
        uf.reset(nc);
        if self.op_seen_stamp.len() < nc {
            let ns = nc.max(self.op_seen_stamp.len() * 2);
            self.op_seen_stamp.resize_default(ns);
            self.op_flags.resize_default(ns);
            self.op_form_h.resize_default(ns);
            self.op_model_h.resize_default(ns);
        }
        self.op_seen_now = self.op_seen_now.wrapping_add(1);
        if self.op_seen_now == 0 {
            zero_vec(&mut self.op_seen_stamp);
            self.op_seen_now = 1;
        }
        let now = self.op_seen_now;
        let olp = self.olist.as_ptr();
        let osp2 = self.ostart.as_ptr();
        let stp = self.op_seen_stamp.as_mut_ptr();
        let mut any_join = false;
        for k in 0..nactive {
            let u = (unsafe sap[(unsafe sactp[k]) as usize]) as usize;
            let q0 = (unsafe osp2[u]) as usize;
            let q1 = (unsafe osp2[u + 1]) as usize;
            for q in q0..q1 {
                let a = unsafe olp[q];
                if unsafe stp[a as usize] != now {
                    unsafe stp[a as usize] = now;
                    if self.operand_nodes(tm, a, &mut uf, use_model) {
                        any_join = true;
                    }
                }
            }
        }
        // If no two distinct operand classes shared a linear form or model value, no two
        // applications with any differing operand class can land in the same bucket.
        if !any_join {
            self.kuf = uf;
            return true;
        }
        // Bucket active applications by full 64-bit operand-component hash in O(nactive) without
        // sorting `s_keyed`; only buckets with >= 2 distinct classes emit candidate pairs.
        let mut cap_b: usize = 64;
        let need_b = nactive * 2;
        while cap_b < need_b {
            cap_b = cap_b << 1;
        }
        self.s_ht_now = self.s_ht_now.wrapping_add(1);
        if self.s_ht_now == 0 {
            let htp0 = self.s_ht.as_mut_ptr();
            for z in 0..self.s_ht.len() {
                unsafe htp0[z].stamp = 0;
            }
            self.s_ht_now = 1;
        }
        let now_b = self.s_ht_now;
        if self.s_bnext.len() < nactive {
            self.s_bnext.resize_default(nactive);
        }
        self.s_multi.clear_copy();
        let htp_b = self.s_ht.as_mut_ptr();
        let bnp = self.s_bnext.as_mut_ptr();
        let csc = self.cc_sig_comm.as_ptr();
        let mask_b = cap_b - 1;
        for k in 0..nactive {
            let ui = (unsafe sap[(unsafe sactp[k]) as usize]) as usize;
            let mut h = unsafe csb[ui];
            let s = (unsafe osp2[ui]) as usize;
            let end = (unsafe osp2[ui + 1]) as usize;
            if unsafe csc[ui] != 0 {
                let k0 = uf.find(unsafe rp[(unsafe olp[s]) as usize]) as u64;
                let k1 = uf.find(unsafe rp[(unsafe olp[s + 1]) as usize]) as u64;
                h = hmix(hmix(h, k0.min(k1)), k0.max(k1));
            } else {
                let mut k2 = s;
                while k2 < end {
                    h = hmix(h, uf.find(unsafe rp[(unsafe olp[k2]) as usize]));
                    k2 += 1;
                }
            }
            let r = unsafe rp[ui];
            let mut slot = h as usize & mask_b;
            for _p in 0..cap_b {
                let sp = unsafe (htp_b + slot);
                if unsafe (*sp).stamp != now_b {
                    unsafe (*sp).stamp = now_b;
                    unsafe (*sp).key = h;
                    unsafe (*sp).val = k as u32;
                    unsafe (*sp).aux = r;
                    unsafe bnp[k] = NONE;
                    break;
                }
                if unsafe (*sp).key == h {
                    unsafe bnp[k] = unsafe (*sp).val;
                    unsafe (*sp).val = k as u32;
                    let pv = unsafe (*sp).aux;
                    if pv != NONE && pv != r {
                        unsafe (*sp).aux = NONE;
                        self.s_multi.push(slot as u32);
                    }
                    break;
                }
                slot = slot + 1 & mask_b;
            }
        }
        self.kuf = uf;
        let nmulti = self.s_multi.len();
        if nmulti == 0 {
            return true;
        }
        // Emit pairs `(ix << 32 | iy)` with `ix < iy` and `rep[u] != rep[v]`; each slot's chain
        // walks `k` in strictly descending order so `sactp[kb] < sactp[ka]`.
        self.s_pairs.clear_copy();
        let smp = self.s_multi.as_ptr();
        let mut prev_pair: u64 = 0;
        let mut pairs_sorted = true;
        for m in 0..nmulti {
            let slot = (unsafe smp[m]) as usize;
            let mut ka = unsafe htp_b[slot].val;
            for _a in 0..nactive {
                if ka == NONE {
                    break;
                }
                let iy = (unsafe sactp[ka as usize]) as usize;
                let ruy = unsafe rp[(unsafe sap[iy]) as usize];
                let mut kb = unsafe bnp[ka as usize];
                for _b in 0..nactive {
                    if kb == NONE {
                        break;
                    }
                    let ix = (unsafe sactp[kb as usize]) as usize;
                    if ruy != unsafe rp[(unsafe sap[ix]) as usize] {
                        let pv = ix as u64 << 32 | iy as u64;
                        if pv < prev_pair {
                            pairs_sorted = false;
                        }
                        prev_pair = pv;
                        self.s_pairs.push(pv);
                    }
                    kb = unsafe bnp[kb as usize];
                }
                ka = unsafe bnp[ka as usize];
            }
        }
        let npairs = self.s_pairs.len();
        if npairs == 0 {
            return true;
        }
        if !pairs_sorted {
            sort_u64_scratch(&mut self.s_pairs, &mut self.sort_buf);
        }
        // The classes with users, and the classes a disequality or a literal of the branch names
        // (computed only when at least one candidate pair exists).
        vec_simd_fill_bool(&mut self.s_used, nc, false);
        vec_simd_fill_bool(&mut self.s_named, nc, false);
        let uhp = self.uhead.as_ptr();
        let sup = self.s_used.as_mut_slice();
        let su_len = sup.len();
        let none4 = Simd::<u32, 4>::splat(NONE);
        let mut ui: usize = 0;
        while ui + 4 <= nc {
            let v0 = unsafe simd::load_unaligned::<u32, 4>(uhp + ui);
            if simd::reduce_or((v0 ^ none4).bitcast::<u64, 2>()) != 0 {
                if unsafe uhp[ui] != NONE {
                    let r0 = (unsafe rp[ui]) as usize;
                    if likely(r0 < su_len) {
                        sup[r0] = true;
                    }
                }
                if unsafe uhp[ui + 1] != NONE {
                    let r1 = (unsafe rp[ui + 1]) as usize;
                    if likely(r1 < su_len) {
                        sup[r1] = true;
                    }
                }
                if unsafe uhp[ui + 2] != NONE {
                    let r2 = (unsafe rp[ui + 2]) as usize;
                    if likely(r2 < su_len) {
                        sup[r2] = true;
                    }
                }
                if unsafe uhp[ui + 3] != NONE {
                    let r3 = (unsafe rp[ui + 3]) as usize;
                    if likely(r3 < su_len) {
                        sup[r3] = true;
                    }
                }
            }
            ui += 4;
        }
        while ui < nc {
            if unsafe uhp[ui] != NONE {
                let r = (unsafe rp[ui]) as usize;
                if likely(r < su_len) {
                    sup[r] = true;
                }
            }
            ui += 1;
        }
        let snpm = self.s_named.as_mut_ptr();
        let neqp = st.neqs.as_ptr();
        for j in 0..st.neqs.len() {
            let nv = unsafe neqp[j];
            let t0 = (nv >> 32) as u32;
            let t1 = nv as u32;
            unsafe snpm[(unsafe rp[(*self.cc_ix.get(&t0).unwrap()) as usize]) as usize] = true;
            unsafe snpm[(unsafe rp[(*self.cc_ix.get(&t1).unwrap()) as usize]) as usize] = true;
        }
        let litp = st.lits.as_ptr();
        for j in 0..st.lits.len() {
            let t = (unsafe litp[j] >> 1) as u32;
            unsafe snpm[(unsafe rp[(*self.cc_ix.get(&t).unwrap()) as usize]) as usize] = true;
        }
        let mut cand = replace(&mut self.s_cand, Vector::<u64>::new());
        let mut sure = replace(&mut self.s_sure, Vector::<bool>::new());
        let mut ok = true;
        let ctp = self.cc_term.as_ptr();
        let sup2 = self.s_used.as_ptr();
        let snp = self.s_named.as_ptr();
        let spp = self.s_pairs.as_ptr();
        let ts_s = tm.ts.as_slice();
        let ts_len = ts_s.len();
        for p in 0..npairs {
            let pair_xy = unsafe spp[p];
            let u = unsafe sap[(pair_xy >> 32) as usize];
            let v = unsafe sap[(pair_xy & 0xFFFFFFFF) as usize];
            let ru = (unsafe rp[u as usize]) as usize;
            let rv = (unsafe rp[v as usize]) as usize;
            if ru == rv {
                continue;
            }
            let n = unsafe osp2[u as usize + 1] - unsafe osp2[u as usize];
            if n != unsafe osp2[v as usize + 1] - unsafe osp2[v as usize] {
                continue;
            }
            let tu_ix = (unsafe ctp[u as usize]) as usize;
            let tv_ix = (unsafe ctp[v as usize]) as usize;
            if unlikely(tu_ix >= ts_len || tv_ix >= ts_len) {
                continue;
            }
            let tu = &ts_s[tu_ix];
            let tv = &ts_s[tv_ix];
            if !same_op(tm, tu, tv) {
                continue;
            }
            if !self.spend(1) {
                ok = false;
                break;
            }
            if !self.pairs_equal(tm, u, v, false, use_model, &mut cand, &mut sure) && !(n == 2 && commutes(tu.op) && self.pairs_equal(
                tm,
                u,
                v,
                true,
                use_model,
                &mut cand,
                &mut sure,
            )) {
                continue;
            }
            // Two sums (`lin_form`) where one class has no users: the rows hold their equality once their
            // operands are equal, and no two applications become congruent. Where no disequality or
            // literal names a class involved, the merge changes nothing.
            let mut idle = is_sum(tm, unsafe ctp[u as usize]) && is_sum(tm, unsafe ctp[v as usize]) && !(unsafe sup2[ru] && unsafe sup2[rv]) && !unsafe snp[ru] && !unsafe snp[rv];
            for j in 0..cand.len() {
                let cj = cand[j];
                idle = idle && !unsafe snp[(unsafe rp[(cj >> 32) as usize]) as usize] && !unsafe snp[(unsafe rp[(cj & 0xFFFFFFFF) as usize]) as usize];
            }
            if idle {
                continue;
            }
            for j in 0..cand.len() {
                if !self.tested.contains_key(&cand[j]) {
                    out.push(cand[j]);
                    outsure.push(sure[j]);
                }
            }
        }
        self.s_cand = cand;
        self.s_sure = sure;
        return ok;
    }

    // Operand `a`'s class in `uf`, joined for an integer with its value in the simplex's model and
    // with its linear form: operands of one class, of one value or of one form (the cases of
    // `pairs_equal`) are in one component. Returns true if any distinct classes were merged.
    fn operand_nodes(self: &mut Self, tm: &Terms, a: u32, uf: &mut KeyFind, use_model: bool) bool {
        let ai = a as usize;
        let t = unsafe self.cc_term.as_ptr()[ai];
        if !tm.is_int(t) {
            unsafe self.op_flags.as_mut_ptr()[ai] = 0;
            return false;
        }
        let r = unsafe self.rep.as_ptr()[ai];
        let tx = tm.ref_at(t);
        let op = tx.op;
        if op == T_INT {
            let kh = tm.num_ref(tx).hash_mix(0);
            let mut fl: u8 = 5; // bit 0 = lin_form ok, bit 2 = form_h valid
            let mut joined = false;
            if use_model {
                joined = uf.join_key(2u64 << 62 | kh >> 2, r);
                unsafe self.op_model_h.as_mut_ptr()[ai] = kh;
                fl |= 2;
            }
            if uf.join_key(3u64 << 62 | kh >> 2, r) {
                joined = true;
            }
            unsafe self.op_form_h.as_mut_ptr()[ai] = kh;
            unsafe self.op_flags.as_mut_ptr()[ai] = fl;
            return joined;
        }
        if op != T_ADD && op != T_SUB && op != T_NEG && op != T_MUL {
            // Plain integer atom: linear form is `1 * t + 0` (no `lin_form` or `merge_terms` needed).
            let mut fl: u8 = 5;
            let mut joined = false;
            if use_model {
                if let Some(ixp) = self.lp.ix.get(&t) {
                    let v = self.lp.val[(*ixp) as usize];
                    if v.d == Num::one() {
                        let mh = v.n.hash_mix(0);
                        joined = uf.join_key(2u64 << 62 | mh >> 2, r);
                        unsafe self.op_model_h.as_mut_ptr()[ai] = mh;
                        fl |= 2;
                    }
                }
            }
            let fh = Num::one().hash_mix(hmix(Num::zero().hash_mix(0), t));
            if uf.join_key(3u64 << 62 | fh >> 2, r) {
                joined = true;
            }
            unsafe self.op_form_h.as_mut_ptr()[ai] = fh;
            unsafe self.op_flags.as_mut_ptr()[ai] = fl;
            return joined;
        }
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, t, Num::one(), &mut k, &mut self.lin, &mut self.stack) {
            unsafe self.op_flags.as_mut_ptr()[ai] = 0;
            return false;
        }
        let mut fl: u8 = 1;
        let mut joined = false;
        if use_model {
            if let Some(v) = self.eval_lin_model(&self.lin, k, true) {
                let h = v.hash_mix(0);
                joined = uf.join_key(2u64 << 62 | h >> 2, r);
                unsafe self.op_model_h.as_mut_ptr()[ai] = h;
                fl |= 2;
            }
        }
        let n = self.lin.len();
        if let Some(m) = merge_terms(&mut self.lin, 0, n) {
            let mut h = k.hash_mix(0);
            for j in 0..m {
                h = hmix(h, self.lin[j].atom);
                h = self.lin[j].c.hash_mix(h);
            }
            if uf.join_key(3u64 << 62 | h >> 2, r) {
                joined = true;
            }
            unsafe self.op_form_h.as_mut_ptr()[ai] = h;
            fl |= 4;
        }
        unsafe self.op_flags.as_mut_ptr()[ai] = fl;
        return joined;
    }
}
