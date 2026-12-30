// Prover SMT solver state, rationals, Simplex LP, and core model helpers.
import ast::ast as *;
import prove::terms as *;
import prove::kernel as *;
import prove::blast as *;
import prove::sat as *;
import sc_runtime;
import std::parallel::sync;
import std::simd;

/// Reusable untrusted bit-blasting bundle (circuit builder, CDCL SAT solver, and LRAT proof buffer)
/// owned by the solver and reset per bit-blasting query; emitted LRAT proofs are verified by `kernel.spc`.
pub(package) struct BitsSlot {
    pub(package) bl: Blaster,
    pub(package) sat: Sat,
    pub(package) lr: Lrat,
}

/// Two-tier bounded pool of bit-blasting contexts shared across parallel prover workers:
/// a narrow heavy tier for floats and nonlinear CEGAR refinements, and a wider light tier for bit/shift/cast blasts.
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

pub(package) const STEP_BUDGET: u32 = 4000000;
const POLL_STEPS: u32 = 4096;

const fn no_poll(_ctx: *mut void, _between: bool) bool {
    return false;
}
pub(module) const SPLITS_MAX: u32 = 256;
pub(module) const MIN_TRIES: u32 = 8;
pub(module) const REFUTE_DEPTH: u32 = 8;
pub(module) const SAT_STEPS: u32 = 4000000;
pub(module) const SAT_EARLY_STEPS: u32 = 250000;
pub(module) const SAT_STEP_COST: u32 = 64;
const LP_CELLS_MAX: usize = 65536;
pub(module) const NLA_ROWS: u32 = 24;
pub(module) const TANGENTS_MAX: u32 = 32;
pub(module) const NODES_MAX: usize = 256;
pub(module) const CC_MAX: usize = 4096;
pub(module) const RING_STEPS: u32 = 16384;
pub(module) const SEL_ROUNDS: u32 = 8;
pub(module) const FACTS_MAX: usize = 4096;
pub(module) const DEPTH_MAX: u32 = 64;
pub(module) const ELIM_ROWS_MAX: usize = 128;
pub(module) const ELIM_EQS_MAX: usize = 32;
pub(module) const ROUNDS_MAX: u32 = 8;
pub(module) const TESTS_MAX: u32 = 32;
pub(module) const APPS_MAX: usize = 512;
pub(module) const FIXES_MAX: usize = 4;
pub(module) const PIVOT_CELLS: usize = 16;
pub(module) const GOMORY_ROUNDS: u32 = 8;
pub(module) const GOMORY_CUTS: u32 = 4;

// Reduced exact rational `n / d` (`d > 0`). Arithmetic overflowing `NUM_BITS` sets `LpOvf.ovf`
// and yields 0 so callers abort cleanly with "not proved".
pub(module) struct Q {
    pub(module) n: Num,
    pub(module) d: Num,
}

pub(module) const fn q_int(v: Num) Q {
    return Q { n: v, d: Num::one() };
}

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

// Overflow state threaded through untrusted exact-rational (`Q`) LP arithmetic:
// `hit` triggers LP abort (and optional retry with `wide = true` allowing >256-bit intermediates).
@derive(Copy)
pub(module) struct LpOvf {
    pub(module) hit: bool,
    pub(module) wide: bool, // false caps intermediates at 256 bits for speed; true allows full `Big` width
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

// Exact rational addition `x + y` (untrusted Simplex arithmetic; sets `ovf.hit` on overflow
// instead of panicking). Fast-paths equal denominators, `i64`/`i128` fits, and falls back to `Big`.
pub(module) fn q_add(x: Q, y: Q, ovf: &mut LpOvf) Q {
    if x.n.is_zero() {
        return y;
    }
    if y.n.is_zero() {
        return x;
    }
    // Phase 1: shared denominator fast path (`x.d == y.d`).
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
    // Phase 2: all-`i64` cross-multiply path with GCD reduction.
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
    // Phase 3: `i64` denominators with `i128` numerators before escalating to arbitrary-precision `Big`.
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
    // Phase 4: `Big` fallback subject to `ovf.wide` width limit.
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

pub(module) fn q_mul(x: Q, y: Q, ovf: &mut LpOvf) Q {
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

// Exact rational fused multiply-add `acc + x * y` for Simplex pivot row updates (untrusted).
// Specializes unit denominators (`raw == 2`), `i128` integers, and `i64` denominators before `Big`.
fn q_fma(acc: Q, x: Q, y: Q, ovf: &mut LpOvf) Q {
    if x.n.is_zero() || y.n.is_zero() {
        return acc;
    }
    if acc.n.is_zero() {
        return q_mul(x, y, ovf);
    }
    // Phase 1: +/-1 factor shortcuts (`raw == 2` encodes inline integer `1`).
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
    // Phase 2: all-integer `i128` and shared-denominator fast paths.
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
    // Phase 3: `i64` denominators with `i128` numerators.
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
    let (xn, yn) = (x.n.to_big(), y.n.to_big());
    let pd_opt = if x.d.raw == 2 {
        Some(y.d.to_big())
    } else if y.d.raw == 2 {
        Some(x.d.to_big())
    } else {
        let (xd, yd) = (x.d.to_big(), y.d.to_big());
        ck_w(big_mul_checked(&xd, &yd))
    };
    // Phase 4: arbitrary-precision `Big` fallback guarded by `ovf.wide`.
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

pub(module) fn q_lt(x: Q, y: Q, ovf: &mut LpOvf) bool {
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

// Linear inequality row `sum(lpool[start..start+len]) + k <= 0` tracked in the untrusted solver,
// carrying its provenance `RowRef` so Farkas certificates reconstruct proof trees for `kernel.spc`.
pub(module) struct LRow {
    pub(module) k: Num,
    pub(module) start: u32, // offset into `Solver.lpool`
    pub(module) len: u32,
    pub(module) r: RowRef, // origin row/fact/cut reference for TCB certificate emission
}

// Equality row `sum(epool[start..start+len]) + k == 0` formed from opposing `LRow`s during Gaussian
// elimination; stores both `pos` (`<= 0`) and `neg` (`>= 0`) `RowRef`s for signed Farkas proofs.
pub(module) struct ERow {
    pub(module) k: Num,
    pub(module) start: u32, // offset into `Solver.epool`
    pub(module) len: u32,
    pub(module) pos: RowRef,
    pub(module) neg: RowRef,
}

// Non-negative rational Farkas multiplier `q > 0` paired with its source inequality `RowRef`.
pub(module) struct QMult {
    pub(module) q: Q,
    pub(module) r: RowRef,
}

pub(module) const L_FEAS: u8 = 0;
pub(module) const L_CONFLICT: u8 = 1;
pub(module) const L_ABORT: u8 = 2;

// Bounded-variable exact-rational Simplex over atoms `[0, na)` and row slacks `[na, nv)`.
// Nonbasic variables stay within bounds; `check` pivots (Bland's rule) until all basic variables fit or
// a row yields a Farkas conflict in `expl`.
pub(module) struct Lp {
    pub(module) na: usize,
    pub(module) nv: usize,
    pub(module) nr: usize,
    pub(module) atom: Vector<u32>,
    pub(module) ix: HybridU32Map,
    pub(module) lo: Vector<Num>,
    pub(module) hi: Vector<Num>,
    pub(module) has_lo: Vector<bool>,
    pub(module) has_hi: Vector<bool>,
    pub(module) lo_r: Vector<RowRef>,
    pub(module) hi_r: Vector<RowRef>,
    pub(module) val: Vector<Q>,
    pub(module) row_of: Vector<u32>,
    pub(module) var_of: Vector<u32>,
    pub(module) rows: Vector<Vector<Cell>>,
    pub(module) scratch: Vector<Cell>,
    pub(module) acc: Vector<Q>,
    pub(module) col_bits: Vector<u64>,
    pub(module) col_stride: usize,
    pub(module) expl: Vector<QMult>,
    pub(module) diff_head: Vector<u32>,
    pub(module) diff_edges: Vector<DiffEdge>,
    pub(module) diff_dist: Vector<i64>,
    pub(module) diff_pred_v: Vector<u32>,
    pub(module) diff_pred_e: Vector<u32>,
    pub(module) diff_cnt: Vector<u32>,
    pub(module) diff_inq: Vector<u8>,
    pub(module) diff_q: Vector<u32>,
    pub(module) diff_skip_lo: Vector<u32>,
    pub(module) diff_skip_hi: Vector<u32>,
    pub(module) diff_has_lo: Vector<u8>,
    pub(module) diff_has_hi: Vector<u8>,
    pub(module) diff_lo: Vector<i64>,
    pub(module) diff_hi: Vector<i64>,
    pub(module) diff_lo_r: Vector<RowRef>,
    pub(module) diff_hi_r: Vector<RowRef>,
    pub(module) ovf: LpOvf,
    pub(module) ovf_seen: bool,
    pub(module) big: bool,
    pub(module) pivots: u32,
}

const NO_ROW: RowRef = RowRef { i: NONE, kind: RW_IN };

// Directed edge `u -> to` of weight `w` encoding `val[to] <= val[u] + w` in the `i64` difference-logic
// graph (`next` chains per-node adjacency lists in `Lp.diff_edges`; `r` links back to the source row).
@derive(Copy)
pub(module) struct DiffEdge {
    to: u32,
    next: u32, // next edge index from the same source node, or `NONE`
    w: i64,
    r: RowRef,
}

// Sparse Simplex tableau cell storing non-zero rational coefficient `q` for non-basic column `j`.
pub(module) struct Cell {
    pub(module) j: u32,
    pub(module) q: Q,
}

extend Lp {
    pub(module) const fn new() Lp {
        return Lp { ix: HybridU32Map::new() };
    }

    pub(module) fn shrink(self: &mut Self) {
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

    /// Pure-`i64` difference-logic fast path (FIFO SPFA with immediate 1-var bound conflict check and
    /// predecessor-chain cycle detection). Returns `L_CONFLICT` with an exact `Q = 1` Farkas cycle,
    /// `L_FEAS` with an integer model, or `L_ABORT` to escalate to full `Num`/`Q` Simplex.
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
        // Phase 1: validate that every row is an inline-`i64` difference constraint (`a - b + k <= 0` or unary)
        // and collect active atom indices.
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
        self.diff_has_lo.assign_fill(na, 0);
        self.diff_has_hi.assign_fill(na, 0);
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
        // Phase 2: seed unary atom bounds from `Terms::atom_bounds` and warm-start potentials.
        let q1 = q_int(Num::one());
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
        // Phase 3: lower each `LRow` into directed difference edges (catching immediate 0-var/1-var conflicts).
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
                self.diff_add_edge(va, vb, w, x.r);
            } else {
                self.diff_add_edge(vb, va, w, x.r);
            }
        }
        let qcap = nv + 1;
        vec_simd_fill_u32(&mut self.diff_pred_v, nv, NONE);
        vec_simd_fill_u32(&mut self.diff_pred_e, nv, NONE);
        // Phase 4: FIFO SPFA relaxation with predecessor-walk negative-cycle extraction (yields unit Farkas cycle).
        vec_simd_fill_u32(&mut self.diff_cnt, nv, 0);
        self.diff_inq.assign_fill(nv, 0);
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
        // Phase 5: materialize integer model `val[j] = dist[zero] - dist[j]` and verify skipped out-of-range bounds.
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

    // Builds the sparse rational Simplex tableau from `rows`/`pool`: allocates slack variables `na..na+nr`,
    // installs atom type bounds and optional warm-start values, and populates per-column bitsets (`col_bits`).
    // Returns false (setting `self.big`) if `nr * nv > LP_CELLS_MAX` so the caller aborts cleanly.
    pub(module) fn load(
        self: &mut Self,
        tm: &Terms,
        rows: &Vector<LRow>,
        pool: &Vector<LinTerm>,
        warm: &Map<u32, Num>,
        from_warm: bool,
    ) bool {
        // Phase 1: deduplicate referenced atoms into `self.atom` / `self.ix`.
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
        let pools = pool.as_slice();
        let vids = self.diff_cnt.as_mut_slice();
        for j in 0..plen {
            let t = pools[j].atom;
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
            vids[j] = vid;
        }
        self.na = self.atom.len();
        self.ix.set_len(self.na);
        // Phase 2: size tableau buffers and enforce the `LP_CELLS_MAX` memory ceiling.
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
        // Phase 3: initialize non-basic atom bounds (`lo`/`hi`) and initial assignment (`warm` or clamped 0).
        let atoms = self.atom.as_slice();
        let use_warm = from_warm && warm.len() != 0;
        for j in 0..na {
            let t = atoms[j];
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
        let rows_s = rows.as_slice();
        // Phase 4: assemble basic slack rows `s_r = sum(a_ij * x_j) <= -k`, updating slack values and `col_bits`.
        let cbp = self.col_bits.as_mut_ptr();
        let stride = self.col_stride;
        for r in 0..nr {
            let x = rows_s[r];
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
                let e = pools[j];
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
                        let rs2 = row.as_mut_slice();
                        let mut m = rn;
                        while m > k {
                            rs2[m] = rs2[m - 1];
                            m -= 1;
                        }
                        rs2[k] = cell;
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
        self.col_bits[idx] |= 1u64 << (r & 63) as u64;
    }

    @always_inline
    const fn col_clear(self: &mut Self, r: usize, j: usize) {
        let idx = j * self.col_stride + (r >> 6);
        self.col_bits[idx] &= ~(1u64 << (r & 63) as u64);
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

    fn spare_row(self: &mut Self, r: usize) {
        if r < self.rows.len() {
            self.rows.index_mut(r).clear_copy();
        } else {
            self.rows.push(Vector::<Cell>::new());
        }
    }

    pub(module) const fn at(self: &Self, r: usize, j: usize) Q {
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

    pub(module) fn check(self: &mut Self, budget: u32) u8 {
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

    // Builds a Farkas conflict certificate from row `r` whose basic variable `b` violates a bound while
    // every nonbasic variable sits at the bound holding it there; multipliers cancel all atoms, leaving `> 0`.
    pub(module) fn explain(self: &mut Self, r: usize, b: usize, low: bool) {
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

    @noinline
    fn scale_pivot_row(self: &mut Self, r: usize, j: usize, b: usize, inv: Q, old: &Vector<Cell>) {
        self.scratch.clear_copy();
        let mut put_b = false;
        let inv_inline_unit = inv.d.raw == 2 && (inv.n.raw & 1) == 0 && inv.n.raw != 1u64 << 63;
        let neg_inv2 = Simd::<i64, 2>::splat(pick(inv_inline_unit, -inv.n.to_i64_inline(), 0i64));
        let one64_2 = Simd::<u64, 2>::splat(1);
        let two64_2 = Simd::<u64, 2>::splat(2);
        let olds = old.as_slice();
        let old_len = olds.len();
        self.scratch.reserve(old_len + 1);
        let mut k: usize = 0;
        while k < old_len {
            if inv_inline_unit && k + 2 <= old_len {
                let c0 = olds[k];
                let c1 = olds[k + 1];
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
            let c = olds[k];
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

    // Performs one Dutertre-de Moura Simplex pivot swapping basic variable `b = var_of[r]` with
    // non-basic variable `j` (`a = T[r, j]`), setting `val[b] = v` and updating every row containing `j`
    // via the sparse column bitset `col_bits`. Preserves `T * val == 0` modulo `self.ovf.hit`.
    fn pivot_to(self: &mut Self, r: usize, j: usize, a: Q, v: Q) {
        // Phase 1: compute step `theta = (v - val[b]) / a`, update `val[b]`/`val[j]`, and rewrite pivot row `r`.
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
        self.col_clear(r, j);
        self.col_set(r, b);
        let old = replace(self.rows.index_mut(r), Vector::<Cell>::new());
        self.scale_pivot_row(r, j, b, inv, &old);
        let pr = replace(&mut self.scratch, old);
        let ps = pr.as_slice();
        let plen = ps.len();
        let one = Num::one();
        let theta_zero = theta.n.is_zero();
        let theta_inline = theta.d.raw == 2 && (theta.n.raw & 1) == 0;
        let ti = pick(theta_inline, theta.n.to_i64_inline(), 0i64);
        let base = j * self.col_stride;
        // Phase 2: SIMD-skip zero words in `col_bits[j]` to substitute the new pivot row into all other rows with `T[k, j] != 0`.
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
                    let vw = self.var_of[r2] as usize;
                    let cur_v = self.val[vw];
                    let mut val_fast = false;
                    if c_inline && theta_inline && cur_v.d.raw == 2 && (cur_v.n.raw & 1) == 0 {
                        if let Some(prod) = (c.n.raw as i64).checked_mul(ti) {
                            if let Some(sum) = (cur_v.n.raw as i64).checked_add(prod) {
                                self.val[vw] = Q { n: Num { raw: sum as u64 }, d: one };
                                val_fast = true;
                            }
                        }
                    }
                    if !val_fast {
                        self.val.set(vw, q_fma(cur_v, c, theta, &mut self.ovf));
                    }
                }
                let cur = replace(self.rows.index_mut(r2), Vector::<Cell>::new());
                let cs = cur.as_slice();
                let clen = cs.len();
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
                let cbs_m = self.col_bits.as_mut_slice();
                let r2_word = r2 >> 6;
                let r2_mask = 1u64 << (r2 & 63) as u64;
                let (mut p, mut q) = (0usize, 0usize);
                while p < clen && q < plen {
                    let cj = cs[p].j;
                    if cj == j as u32 {
                        p += 1;
                        continue;
                    }
                    let pj = ps[q].j;
                    if cj < pj {
                        unsafe sp[sn] = cs[p];
                        sn += 1;
                        p += 1;
                    } else if pj < cj {
                        let prq = ps[q].q;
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
                            cbs_m[pj as usize * stride + r2_word] |= r2_mask;
                        }
                    } else {
                        let curp = cs[p].q;
                        let prq = ps[q].q;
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
                            cbs_m[cj as usize * stride + r2_word] &= ~r2_mask;
                        }
                    }
                }
                while p < clen {
                    let cell = cs[p];
                    p += 1;
                    if cell.j != j as u32 {
                        unsafe sp[sn] = cell;
                        sn += 1;
                    }
                }
                while q < plen {
                    let pj = ps[q].j;
                    let prq = ps[q].q;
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
                        cbs_m[pj as usize * stride + r2_word] |= r2_mask;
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

    @noinline
    fn shift_one_slow(self: &mut Self, vwi: usize, c: Q, d: Q) {
        self.val.set(vwi, q_fma(self.val[vwi], c, d, &mut self.ovf));
    }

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

    pub(module) fn shift(self: &mut Self, j: usize, v: Q) {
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

    pub(module) fn bound(self: &mut Self, j: usize, upper: bool, v: Num, r: RowRef) {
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

    pub(module) fn add_row(self: &mut Self, terms: &Vector<LinTerm>, n: usize) u32 {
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

// Branch-and-bound search frame in `Solver.frames`: saves the prior bound on variable `j` so
// backtracking restores `Lp` state and switches from the left (`<= floor`) to the right (`>= ceil`) branch.
pub(module) struct Frame {
    pub(module) lo: Num,
    pub(module) hi: Num,
    pub(module) lo_r: RowRef,
    pub(module) hi_r: RowRef,
    pub(module) node: u32, // `TreeNode` index in `Solver.pf.nodes`
    pub(module) j: u32, // branched atom column index in `Lp`
    pub(module) has_lo: bool,
    pub(module) has_hi: bool,
    pub(module) right: bool, // false while exploring left child; true after flipping to right child
}

// Non-linear product repair constraint fixing atom column `j` to constant `c` during tangent-plane search.
pub(module) struct Fix {
    pub(module) j: u32,
    pub(module) c: Num,
}

pub(module) const FX_NONE: u8 = 0;
pub(module) const FX_ROWS: u8 = 1;
pub(module) const FX_SPLIT: u8 = 2;

pub(module) const E_IN: u8 = 0;
pub(module) const E_CONG: u8 = 1;
pub(module) const E_ARITH: u8 = 2;
pub(module) const E_LIT: u8 = 3;
pub(module) const E_SEL: u8 = 4;
pub(module) const E_SEQ: u8 = 5;
pub(module) const WANT_MAX: usize = 32;

// Proof-forest merge edge between original closure terms `u` and `v` (not class representatives)
// so forest paths reconstruct checked `kernel::Fact` chains.
pub(module) struct Edge {
    pub(module) u: u32,
    pub(module) v: u32,
    pub(module) p: u32,
    pub(module) q: u32,
    pub(module) kind: u8,
}

pub(module) const NONE_LIT: u64 = 0xFFFFFFFFFFFFFFFF;

// Stamped hash-table slot backing `Solver::suggest` bucketing (`stamp == s_ht_now` denotes live).
pub(module) struct SuggestSlot {
    pub(module) key: u64,
    pub(module) stamp: u32,
    pub(module) val: u32, // head index or bucket tag
    pub(module) aux: u32, // secondary class/count metadata
}

// Hybrid union-find used by `Solver::agreed` to merge CC equivalence classes that share an LP model value
// (`up` stores dense parent links when `dense_n` is set; `ix` maps sparse keys otherwise).
pub(module) struct KeyFind {
    pub(module) ix: HashU64U32,
    pub(module) up: Vector<u32>,
    pub(module) dense_n: usize,
    pub(module) up_init: bool,
}

extend KeyFind {
    pub(module) fn new() KeyFind {
        return KeyFind { ix: HashU64U32::new(), up: Vector::<u32>::new(), dense_n: 0, up_init: false };
    }

    pub(module) const fn reset(self: &mut Self, dense_n: usize) {
        self.ix.clear();
        self.dense_n = dense_n;
        self.up_init = false;
        if dense_n == 0 {
            self.up.clear_copy();
        }
    }

    pub(module) fn node(self: &mut Self, key: u64) u32 {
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

    pub(module) const fn join(self: &mut Self, a: u32, b: u32) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.up.set(ra.max(rb) as usize, ra.min(rb));
        }
    }

    @inline
    pub(module) fn join_key(self: &mut Self, key: u64, r: u32) bool {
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
    @always_inline
    pub(module) const fn find(self: &mut Self, n0: u32) u32 {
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

pub(module) const FAILS_KEPT: usize = 4096;

pub(module) const fn lits_hash(lits: &Vector<u64>) u64 {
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

pub(module) const fn pair(a: u32, b: u32) u64 {
    return a as u64 << 32 | b as u64;
}

pub(module) const ARITH_INT_MASK: u64 = (1u64 << (T_CAST - T_ADD + 1) as u64) - 1 << T_ADD as u64 | (1u64 << (T_OR - T_LT + 1) as u64) - 1 << T_LT as u64 | 1u64 << T_ORD as u64 | 1u64 << T_CLZ as u64;
pub(module) const LEAVES_ARITH_MASK: u64 = ARITH_INT_MASK | (1u64 << (T_FMID - T_FADD + 1) as u64) - 1 << T_FADD as u64;
pub(module) const UNARY_INT_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_NOT as u64 | 1u64 << T_CLZ as u64;
pub(module) const EXACT_KEEP_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_MUL as u64 | 1u64 << T_NEG as u64 | 1u64 << T_DIV as u64 | 1u64 << T_REM as u64 | 1u64 << T_CAST as u64;
pub(module) const NO_OPND_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
pub(module) const CC_USER_MASK: u64 = 1u64 << T_CALL as u64 | 1u64 << T_SEL as u64 | 1u64 << T_UPD as u64 | 1u64 << T_AGG as u64 | 1u64 << T_LOAD as u64 | 1u64 << T_REF as u64;
pub(module) const SIG_WIDE_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64;

// Per-term generation-stamped cache for skeleton SAT model truth (`ml_*`) and visited status (`mv_*`);
// low bit of each u16 holds the cached boolean while high 15 bits hold the epoch stamp.
@derive(Copy, Default)
pub(module) struct ModelSlot {
    pub(module) ml_stamp_val: u16,
    pub(module) mv_stamp_val: u16,
}

// Per-term deduplication and recursion-depth stamp slot used while extracting theory literals (`model_lits`).
@derive(Copy, Default)
pub(module) struct LitSlot {
    pub(module) lit_stamp: u16, // epoch for `lit_bits`
    pub(module) ref_stamp: u16, // epoch for `ref_depth`
    pub(module) lit_bits: u8, // bitmask of emitted polarities/modes for this term
    pub(module) ref_depth: u8, // traversal depth guard against DAG blowup
    pub(module) _pad: u16,
}

// Undo entry recording a single `cc.sig` open-addressed slot overwrite so incremental `cc_build`
// can roll back signature table mutations without rebuilding the full congruence hash table.
pub(module) struct SigUndo {
    pub(module) slot: u32,
    pub(module) old_val: u32,
}

/// Lazy DPLL(T) solver state for one worker: caches unrefuted literal-set models (`fails`),
/// collects lazy sequence/aggregate reads (`want`/`want_via`) for the prover walk, and gates NLA
/// product/tangent rows (`nla_allowed`) to final obligation attempts.
pub(package) struct Solver {
    pub(module) cc_prev_lits: Vector<u64>,
    pub(module) cc_tm_ptr: usize,
    pub(module) cc_tm_gen: u64,
    pub(module) cc_valid: bool,
    pub(module) fails: HashU64U32,
    pub(module) fatom: Vector<u32>,
    pub(module) fval_i64: Vector<i64>,
    pub(module) fval_big: Vector<Num>,
    pub(module) fstart: Vector<u32>,
    pub(module) sat_cut: bool,
    pub(package) bits_cap: u32,
    pub(package) bits_aborted: bool,
    pub(module) last_lemma_bits: bool,
    pub(module) cc_big: bool,
    pub(module) warm: Map<u32, Num>,
    pub(package) steps: u32,
    pub(package) limit: u32,
    pub(package) gave_up: bool,
    pub(module) poll: fn(*mut void, bool) bool,
    pub(module) pctx: *mut void,
    pub(package) polling: bool,
    pub(module) poll_left: u32,
    pub(package) halted: bool,
    pub(package) model: Vector<u32>,
    pub(package) want: Vector<u64>,
    pub(package) want_via: Vector<u32>,
    pub(package) mval: Vector<Num>,
    pub(module) lin: Vector<LinTerm>,
    pub(module) stack: Vector<LinTerm>,
    pub(module) lrows: Vector<LRow>,
    pub(module) lpool: Vector<LinTerm>,
    pub(module) lp: Lp,
    pub(module) frames: Vector<Frame>,
    pub(module) fixes: Vector<Fix>,
    pub(module) tangents: u32,
    pub(module) nla_on: bool,
    pub(package) nla_allowed: bool,
    pub(module) gden: Vector<Num>,
    pub(module) pf: Proof,
    pub(module) kn: Kernel,
    pub(module) sat: Sat,
    pub(module) bv_stamp: Vector<u16>,
    pub(module) bv_now: u16,
    pub(module) leaf_ix: HybridU32Map,
    pub(module) leaf_span: Vector<u64>,
    pub(module) leaf_bloom: Vector<u64x2>,
    pub(module) leaf_data: Vector<u32>,
    pub(module) leaf_tm_ptr: usize,
    pub(module) leaf_tm_len: usize,
    pub(module) ring_lspan: Vector<u64>,
    pub(module) ring_bloom: Vector<u64x2>,
    pub(module) ring_taken: Vector<bool>,
    pub(module) ring_add: Vector<u32>,
    pub(module) ring_sub: Vector<u64>,
    pub(module) ring_stamp: Vector<u16>,
    pub(module) ring_now: u16,
    pub(module) uf: HybridU32Map,
    pub(module) ufirst: Vector<u32>,
    pub(module) cc_on: bool,
    pub(module) sel_round: u32,
    pub(module) cc_term: Vector<u32>,
    pub(module) cc_consts: Vector<u32>,
    pub(module) cc_sels: Vector<u32>,
    pub(module) cc_apps: Vector<u32>,
    pub(module) cc_seq_at: Vector<u32>,
    pub(module) cc_seq_viewa: Vector<u32>,
    pub(module) cc_ix: HybridU32Map,
    pub(module) rep: Vector<u32>,
    pub(module) next: Vector<u32>,
    pub(module) size: Vector<u32>,
    pub(module) ostart: Vector<u32>,
    pub(module) olist: Vector<u32>,
    pub(module) uhead: Vector<u32>,
    pub(module) unext: Vector<u32>,
    pub(module) uval: Vector<u32>,
    pub(module) sig: HashU64U32,
    pub(module) sig_base_valid: bool,
    pub(module) sig_undo: Vector<SigUndo>,
    pub(module) cc_sig_base_undo: Vector<SigUndo>,
    pub(module) cc_init_cong: Vector<u64>,
    pub(module) pend: Vector<Edge>,
    pub(module) edges: Vector<Edge>,
    pub(module) ehead: Vector<u32>,
    pub(module) enext: Vector<u32>,
    pub(module) memo: HashU64U32,
    pub(module) eqf: Vector<u32>,
    pub(module) eqk: HashU64U32,
    pub(module) tested: HashU64U32,
    pub(module) stated_eqs: HashU64U32,
    pub(module) eq_seen: HashU64U32,
    pub(module) opp_seen: HashU64U32,
    pub(module) cc_tmp: Vector<u32>,
    pub(module) seen: Vector<u16>,
    pub(module) sedge: Vector<u32>,
    pub(module) now: u16,
    pub(module) queue: Vector<u32>,
    pub(module) members: Vector<u32>,
    pub(module) ratom_stamp: Vector<u16>,
    pub(module) ratom_now: u16,
    pub(module) erows: Vector<ERow>,
    pub(module) epool: Vector<LinTerm>,
    pub(module) cut_for: u32,
    pub(module) crows: Vector<LRow>,
    pub(module) cpool: Vector<LinTerm>,
    pub(module) m_now: u16,
    pub(module) model_slots: Vector<ModelSlot>,
    pub(module) ml_todo: Vector<u64>,
    pub(module) ml_split_g: Vector<u64>,
    pub(module) ml_split_h: Vector<u64>,
    pub(module) lit_now: u16,
    pub(module) lit_indexed: usize,
    pub(module) ref_now: u16,
    pub(module) lit_slots: Vector<LitSlot>,
    pub(module) eqc_map: HashU64U32,
    pub(module) eqc_pair: Vector<u64>,
    pub(module) eqm_head: HashU64U32,
    pub(module) eqm_prev: Vector<u32>,
    pub(module) cc_k_terms: Vector<u32>,
    pub(module) cc_sig_h: Vector<u64>,
    pub(module) cc_sig_id: Vector<u32>,
    pub(module) cc_sig_base: Vector<u64>,
    pub(module) cc_sig_comm: Vector<u8>,
    pub(module) cc_lit_stamp: Vector<u16>,
    pub(module) cc_lit_p1: Vector<u32>,
    pub(module) cc_lit_p2: Vector<u32>,
    pub(module) cc_lit_i1: Vector<u32>,
    pub(module) cc_lit_i2: Vector<u32>,
    pub(module) cc_lit_now: u16,
    pub(module) kuf: KeyFind,
    pub(module) s_ht: Vector<SuggestSlot>,
    pub(module) s_ht_now: u32,
    pub(module) s_bh_slot: Vector<u32>,
    pub(module) s_active: Vector<u32>,
    pub(module) s_bnext: Vector<u32>,
    pub(module) s_multi: Vector<u32>,
    pub(module) s_pairs: Vector<u64>,
    pub(module) elim_rtag: Vector<u32>,
    pub(module) elim_emask: Vector<u64x2>,
    pub(module) sort_buf: Vector<u64>,
    pub(module) s_cand: Vector<u64>,
    pub(module) s_sure: Vector<bool>,
    pub(module) s_used: Vector<bool>,
    pub(module) s_named: Vector<bool>,
    pub(module) kl_first: Vector<u32>,
    pub(module) op_seen_stamp: Vector<u16>,
    pub(module) op_seen_now: u16,
    pub(module) op_flags: Vector<u8>,
    pub(module) op_form_h: Vector<u64>,
    pub(module) op_model_h: Vector<u64>,
    pub(module) wit: bool,
    pub(package) facts_mode: bool,
    pub(module) jroot: Vector<u32>,
    pub(module) ag_has: Vector<bool>,
    pub(module) ag_held: Vector<bool>,
    pub(module) ag_val: Vector<Num>,
    pub(module) ag_size: Vector<u32>,
    pub(module) ag_next: Vector<u32>,
    pub(module) ag_pos: Vector<u32>,
    pub(module) ag_neg: Vector<u32>,
    pub(module) ag_byv: HashU64U32,
    pub(module) ag_sig: HashU64U32,
    pub(module) br_ix: HybridU32Map,
    pub(module) br_atoms: Vector<u32>,
    pub(module) br_ea: Vector<u32>,
    pub(module) br_eb: Vector<u32>,
    pub(module) br_ek: Vector<Num>,
    pub(module) br_er: Vector<RowRef>,
    pub(module) br_has_lo: Vector<bool>,
    pub(module) br_has_hi: Vector<bool>,
    pub(module) br_lo: Vector<Num>,
    pub(module) br_hi: Vector<Num>,
    pub(module) br_lo_id: Vector<u32>,
    pub(module) br_hi_id: Vector<u32>,
    pub(module) br_lo_d: Vector<u8>,
    pub(module) br_hi_d: Vector<u8>,
    pub(module) br_log_prev: Vector<u32>,
    pub(module) br_log_r: Vector<RowRef>,
    pub(module) sel_views: HashU32U32,
    pub(module) sim_active: bool,
    pub(module) sim_model: Vector<bool>,
    pub(module) sim_val: Vector<u64x2>,
    pub(module) s_imp_lits: Vector<u64>,
    pub(module) s_imp_cuts: Vector<u32>,
    pub(module) s_imp_part: Vector<u64>,
    pub(module) s_base_fail: Vector<u64>,
    pub(module) s_imp_svars: Vector<u32>,
    pub(module) s_imp_lvars: Vector<u32>,
    pub(module) s_imp_bv: Vector<u32>,
    pub(module) s_min_cur: Vector<u64>,
    pub(module) s_min_at: HashU64U32,
    pub(module) s_min_ch: Vector<u64>,
    pub(module) s_min_first: Vector<u64>,
    pub(module) s_min_trial: Vector<u64>,
    pub(module) s_min_model: Vector<u32>,
    pub(module) s_min_mval: Vector<Num>,
    pub(module) s_bits_sub: Vector<u64>,
    pub(module) s_bits_in: Vector<bool>,
    pub(module) s_bits_rest: Vector<u64>,
    pub(module) s_ref_iseq: Vector<bool>,
    pub(module) s_ref_cands: Vector<u64>,
    pub(module) s_ref_sure: Vector<bool>,
    pub(module) s_exp_path: Vector<u32>,
    pub(module) s_exp_args: Vector<u32>,
    pub(module) s_two: Vector<u64>,
    pub(module) s_cegar_va: Vector<u32>,
    pub(module) s_cegar_vb: Vector<u32>,
    pub(module) s_cegar_vt: Vector<u32>,
    pub(module) s_cegar_ref: Vector<u32>,
    pub(module) s_class_fs: Vector<u32>,
    pub(module) s_nla_first: Vector<RowRef>,
    pub(module) s_nla_second: Vector<RowRef>,
    pub(module) s_nla_ra: Vector<LinTerm>,
    pub(module) s_nla_rb: Vector<LinTerm>,
    pub(package) bits_pool: *const BitsPool,
    pub(module) heavy_held: bool,
    pub(module) bits_is_float: bool,
    pub(module) dirty: bool,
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

    pub(module) fn spend(self: &mut Self, n: u32) bool {
        self.steps = self.steps.saturating_add(n);
        if self.polling && self.tick(n) {
            self.gave_up = true;
        }
        return self.steps <= self.limit && !self.gave_up;
    }

    pub(package) const fn set_poll(self: &mut Self, poll: fn(*mut void, bool) bool, pctx: *mut void) {
        self.poll = poll;
        self.pctx = pctx;
        self.polling = true;
        self.poll_left = POLL_STEPS;
    }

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

    pub(package) const fn note_overflow(self: &mut Self) {
        self.lp.ovf_seen = true;
    }

    pub(module) fn swap_bits_slot(self: &mut Self, slot: &mut BitsSlot) {
        let tmp_bl = replace(&mut self.kn.bl, Blaster::empty());
        self.kn.bl = replace(&mut slot.bl, tmp_bl);
        let tmp_sat = replace(&mut self.sat, Sat::new());
        self.sat = replace(&mut slot.sat, tmp_sat);
        let tmp_lr = replace(&mut self.kn.lr, Lrat::new());
        self.kn.lr = replace(&mut slot.lr, tmp_lr);
    }

    pub(module) fn eval_lin_model(self: &Self, lin: &Vector<LinTerm>, k: Num, require_int: bool) Option<Num> {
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

    pub(module) fn model_value(self: &mut Self, tm: &Terms, t: u32) Option<Num> {
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, t, Num::one(), &mut k, &mut self.lin, &mut self.stack) {
            return None;
        }
        return self.eval_lin_model(&self.lin, k, true);
    }
}
