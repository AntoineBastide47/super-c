// Prover hash-consed term table, constant/float folding, and linear form extraction.
import prove::terms::core as *;
import ast::ast as *;
import std::simd;

/// Term operation tags. Integers denote exact mathematical values; `T_DIV`..`T_CALL` are solver atoms
/// constrained only by type bounds; `T_FADD`..`T_FMID` interpret unsigned bit encodings as IEEE-754 floats.
pub(package) const T_INT: u8 = 0;
pub(package) const T_BOOL: u8 = 1;
pub(package) const T_VAR: u8 = 2;
pub(package) const T_ADD: u8 = 3;
pub(package) const T_SUB: u8 = 4;
pub(package) const T_MUL: u8 = 5;
pub(package) const T_NEG: u8 = 6;
pub(package) const T_DIV: u8 = 7;
pub(package) const T_REM: u8 = 8;
pub(package) const T_BAND: u8 = 9;
pub(package) const T_BOR: u8 = 10;
pub(package) const T_BXOR: u8 = 11;
pub(package) const T_SHL: u8 = 12;
pub(package) const T_SHR: u8 = 13;
pub(package) const T_BNOT: u8 = 14;
pub(package) const T_CAST: u8 = 15;
pub(package) const T_CALL: u8 = 16;
pub(package) const T_REF: u8 = 17;
pub(package) const T_LT: u8 = 18;
pub(package) const T_LE: u8 = 19;
pub(package) const T_EQ: u8 = 20;
pub(package) const T_NE: u8 = 21;
pub(package) const T_NOT: u8 = 22;
pub(package) const T_AND: u8 = 23;
pub(package) const T_OR: u8 = 24;
pub(package) const T_AGG: u8 = 25;
pub(package) const T_UPD: u8 = 26;
pub(package) const T_SEL: u8 = 27;
pub(package) const T_LOAD: u8 = 28;
pub(package) const T_MREF: u8 = 29;
pub(package) const T_VIEW: u8 = 30;
pub(package) const T_DOWN: u8 = 31;
pub(package) const T_ORD: u8 = 32;
pub(package) const T_TAG: u8 = 33;
pub(package) const T_PREF: u8 = 34;
/// Float operation tags; `k` encodes fraction width `F` plus `FD_FINITE` (no infinities; saturating
/// overflow, `x / 0` = NaN) and optional mode/source format in bits 32..63. NaN payload is unspecified.
pub(package) const T_FADD: u8 = 35;
pub(package) const T_FMUL: u8 = 36;
pub(package) const T_FDIV: u8 = 37;
pub(package) const T_FSQRT: u8 = 38;
pub(package) const T_FFMA: u8 = 39;
pub(package) const T_ITOF: u8 = 40;
pub(package) const T_FTOI: u8 = 41;
pub(package) const T_FCVT: u8 = 42;
pub(package) const T_FLT: u8 = 43;
pub(package) const T_FLE: u8 = 44;
pub(package) const T_FEQ: u8 = 45;
pub(package) const T_FRINT: u8 = 46;
pub(package) const T_FREM: u8 = 47;
pub(package) const T_FKEY: u8 = 48;
pub(package) const T_FMID: u8 = 49;
pub(package) const T_CLZ: u8 = 50;
pub(package) const FR_ROUND: u16 = 0;
pub(package) const FR_FLOOR: u16 = 1;
pub(package) const FR_CEIL: u16 = 2;
pub(package) const FR_TRUNC: u16 = 3;
pub(package) const FR_EVEN: u16 = 4;
pub(package) const FD_FINITE: u64 = 0x10000;
pub(package) const FD32: u64 = 23;
pub(package) const FD64: u64 = 52;

pub(package) const fn float_op(op: u8) bool {
    return op >= T_FADD && op <= T_FMID;
}

const UNARY_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_REF as u64 | 1u64 << T_NOT as u64 | 1u64 << T_VIEW as u64 | 1u64 << T_DOWN as u64 | 1u64 << T_TAG as u64 | 1u64 << T_FSQRT as u64 | 1u64 << T_ITOF as u64 | 1u64 << T_FTOI as u64 | 1u64 << T_FCVT as u64 | 1u64 << T_FRINT as u64 | 1u64 << T_FKEY as u64 | 1u64 << T_CLZ as u64;

pub(package) const fn unary_op(op: u8) bool {
    return (UNARY_MASK >> op as u64 & 1u64) != 0;
}

pub(package) const fn fsign(w: u16) u64 {
    return 1u64 << (w - 1) as u64;
}

pub(package) const fn host_fw(w: u16, fd: u64) u16 {
    return if w == 32 && fd == FD32 {
        32
    } else if w == 64 && fd == FD64 {
        64
    } else {
        0
    };
}

pub(package) fn fold_float(op: u8, w: u16, sg: bool, k: u64, sw: u16, a: Num, b: Num) Option<Num> {
    let fd = k & 0xFFFFFFFF;
    let xa = a.limb(0);
    let xb = b.limb(0);
    let hw = host_fw(w, fd);
    if op == T_ITOF {
        if hw == 0 || a.is_negative() && !wide(i64::MIN).le(a) || !a.is_negative() && !a.le(u64_val(u64::MAX)) {
            return None;
        }
        let neg = a.is_negative();
        return Some(
            if hw == 32 {
                u64_val(pick(neg, (xa as i64) as f32, xa as f32).to_bits())
            } else {
                u64_val(pick(neg, (xa as i64) as f64, xa as f64).to_bits())
            },
        );
    }
    let sf = pick(op == T_FTOI, fd, pick(op == T_FCVT, k >> 32, fd));
    let shw = host_fw(pick(op == T_FTOI || op == T_FCVT, sw, w), sf);
    if shw == 0 {
        return None;
    }
    let fa = pick(shw == 32, f32::from_bits(xa as u32), f64::from_bits(xa));
    if op == T_FTOI {
        let (lo, hi) = Terms::range(w, sg);
        let v = if sg {
            wide(fa as i64)
        } else {
            u64_val(fa as u64)
        };
        return Some(pick(v.lt(lo), lo, pick(hi.lt(v), hi, v)));
    }
    if op == T_FCVT {
        if fa.is_nan() || hw == 0 {
            return None;
        }
        return Some(u64_val(pick(hw == 32, (fa as f32).to_bits(), fa.to_bits())));
    }
    if op != T_FADD && op != T_FMUL && op != T_FDIV && op != T_FREM {
        return None;
    }
    if hw == 32 {
        let x = f32::from_bits(xa as u32);
        let y = f32::from_bits(xb as u32);
        let r = if op == T_FADD {
            x + y
        } else if op == T_FMUL {
            x * y
        } else if op == T_FDIV {
            x / y
        } else {
            x % y
        };
        return pick(r.is_nan(), Option::<Num>::None, Some(u64_val(r.to_bits())));
    }
    let x = f64::from_bits(xa);
    let y = f64::from_bits(xb);
    let r = if op == T_FADD {
        x + y
    } else if op == T_FMUL {
        x * y
    } else if op == T_FDIV {
        x / y
    } else {
        x % y
    };
    return pick(r.is_nan(), Option::<Num>::None, Some(u64_val(r.to_bits())));
}

pub(package) const fn fold_fcmp(op: u8, w: u16, fd: u64, a: u64, b: u64) Option<bool> {
    let hw = host_fw(w, fd);
    if hw == 0 {
        return None;
    }
    let (x, y) = if hw == 32 {
        (f32::from_bits(a as u32) as f64, f32::from_bits(b as u32) as f64)
    } else {
        (f64::from_bits(a), f64::from_bits(b))
    };
    return Some(
        if op == T_FLT {
            x < y
        } else if op == T_FLE {
            x <= y
        } else {
            x == y
        },
    );
}

pub(module) const fn compound(op: u8) bool {
    return op >= T_ADD && op <= T_NEG;
}

pub(package) const fn same_op(tm: &Terms, x: &Term, y: &Term) bool {
    return x.op == y.op && (x.k_ix == y.k_ix || *tm.num_ref(x) == *tm.num_ref(y)) && (exact_op(x.op) || x.op == T_INT || x.w == y.w && x.sg == y.sg);
}

pub(package) const fn exact_op(op: u8) bool {
    return op >= T_ADD && op <= T_REM;
}

pub(package) const fn is_sum(tm: &Terms, t: u32) bool {
    let x = tm.ref_at(t);
    return x.op == T_ADD || x.op == T_SUB || x.op == T_NEG || x.op == T_MUL && (tm.ref_at(x.a).op == T_INT || tm.ref_at(
        x.b,
    ).op == T_INT);
}

const COMMUTES_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_MUL as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;
const POOLED_MASK: u64 = 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64 | 1u64 << T_UPD as u64 | 1u64 << T_FFMA as u64;

pub(package) const fn commutes(op: u8) bool {
    return (COMMUTES_MASK >> (op & 63) as u64 & 1u64) != 0;
}

@always_inline
pub(package) const fn pooled(op: u8) bool {
    return (POOLED_MASK >> (op & 63) as u64 & 1u64) != 0;
}

/// `Term.w` sentinels: `W_OTHER` (non-scalar), `W_BOOL` (formula), and exact unbounded `W_NAT`/`W_INT`.
/// `W_NAT`/`W_INT` have no fixed bit-vector encoding unless `Blaster::nat_of` bounds their expression.
pub(package) const W_OTHER: u16 = 0;
pub(package) const W_BOOL: u16 = 1;
pub(package) const W_NAT: u16 = 0xFFFE;
pub(package) const W_INT: u16 = 0xFFFF;

pub(package) const fn width_mask(w: u16) u64 {
    return if w >= 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << w as u64) - 1
    };
}

pub(package) fn bits_of(x: Num, w: u16) u64 {
    let b = x.limb(0);
    return if w >= 64 {
        b
    } else {
        b & (1u64 << w as u64) - 1
    };
}

pub(package) fn val_of(b: u64, w: u16, sg: bool) Num {
    if sg && w > 0 && w <= 64 && (b >> (w - 1) as u64 & 1) != 0 {
        if w < 64 {
            let v = b as i64 - (1i64 << w as i64);
            return Num::from_i64(v);
        }
        return Num::from_i64(b as i64);
    }
    return u64_val(b);
}

pub(package) fn count_key(kind: i64) Num {
    return Num::one().shl(71) + wide(kind);
}

pub(package) fn is_count(tm: &Terms, x: &Term) bool {
    let k = tm.num(x);
    return x.op == T_CALL && x.b == 1 && count_key(0).lt(k) && k.le(count_key(3));
}

pub(package) const fn exact_w(w: u16) bool {
    return w >= W_NAT;
}

pub(package) const fn bounded_atom(x: &Term) bool {
    if x.w <= W_BOOL || exact_w(x.w) {
        return false;
    }
    return x.op == T_VAR || x.op == T_LOAD || x.op == T_SEL || x.op == T_CALL || x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR || x.op == T_BNOT || x.op == T_CAST || x.op == T_DIV || x.op == T_SHL || x.op == T_SHR && !x.sg;
}

pub(module) const fn fits_in_type(aw: u16, asg: bool, w: u16, sg: bool) bool {
    if aw <= W_BOOL || exact_w(aw) || w <= W_BOOL || exact_w(w) {
        return false;
    }
    if asg == sg {
        return aw <= w;
    }
    return !asg && sg && aw < w;
}

const SUM_TERMS: usize = 64;

/// 16-byte hash-consed term node (8 per 128 B cache line).
/// Numeric payloads live out-of-line in `Terms.nums`, where `k_ix == 0` is `0` and `k_ix == 1` is `1`.
pub(package) struct Term {
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) k_ix: u32,
    pub(package) w: u16,
    pub(package) op: u8,
    pub(package) sg: bool,
}

const HAS_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64 | 1u64 << T_LOAD as u64 | 1u64 << T_VIEW as u64 | 1u64 << T_DOWN as u64 | ~0u64 << T_FADD as u64;
const HAS_K_OR_POOLED_MASK: u64 = HAS_K_MASK | POOLED_MASK;

@always_inline
pub(package) const fn has_k(op: u8) bool {
    return (HAS_K_MASK >> (op & 63) as u64 & 1u64) != 0;
}

const CTRL_EMPTY: u8 = 0x80;
const WIDE_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64;
const OWN_BITTY_MASK: u64 = 1u64 << T_DIV as u64 | 1u64 << T_REM as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_ORD as u64 | 1u64 << T_CLZ as u64 | (1u64 << (T_FMID - T_FADD + 1) as u64) - 1 << T_FADD as u64;
const OWN_FLOAT_MASK: u64 = (1u64 << (T_FMID - T_FADD + 1) as u64) - 1 << T_FADD as u64;
const OWN_OPFACTS_MASK: u64 = 1u64 << T_DIV as u64 | 1u64 << T_REM as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CAST as u64;
const OWN_BITOP_MASK: u64 = 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CLZ as u64;
const LEAF_BITTY_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
const UNDER_BITTY_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_MUL as u64 | 1u64 << T_NEG as u64 | 1u64 << T_LT as u64 | 1u64 << T_LE as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_NOT as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;
const HEAVY_PROP_UN_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_NOT as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_CLZ as u64;
const HEAVY_PROP_BIN_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_MUL as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_ORD as u64 | 1u64 << T_LT as u64 | 1u64 << T_LE as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;

/// Hash-consed term table with SwissTable SIMD lookup (`ix_ctrl`/`ix_vals`), per-term `bitty` flags
/// (bit 0 = bit/nonlinear/float; bit 1 = float, routed directly to heavy bit-blasting), and cached
/// linear forms (`lf` packing `at | (n << 32)`; low 32 bits `NONE` when uncached or past `FORM_MAX`).
pub(package) struct Terms {
    big_guard: BigPoolGuard,
    pub(package) ts: Vector<Term>,
    pub(package) nums: Vector<Num>,
    ix_ctrl: Vector<u8>,
    ix_vals: Vector<u32>,
    ix_len: usize,
    ix_limit: usize,
    ix_dirty: Vector<u32>,
    ix_dirty_full: bool,
    pub(package) true_id: u32,
    pub(package) false_id: u32,
    pub(package) seq_len_kix: u32,
    pub(package) seq_at_kix: u32,
    pub(package) seq_viewa_kix: u32,
    pub(package) args: Vector<u32>,
    pub(package) nvars: u32,
    pub(package) bitty: Vector<u8>,
    pub(package) big_seen: bool,
    pub(package) gen: u64,
    choices: Map<u32, (u32, u32, u32)>,
    shapes: HashU32U32,
    lf: Vector<u64>,
    forms: Vector<LinTerm>,
    fa: Vector<LinTerm>,
    fb: Vector<LinTerm>,
    pa: Vector<LinTerm>,
    pb: Vector<LinTerm>,
    pc: Vector<LinTerm>,
    pd: Vector<LinTerm>,
    mfs: Vector<u32>,
    mst: Vector<u32>,
}

extend Terms {
    pub(package) fn new() Terms {
        let big_guard = BigPoolGuard::acquire();
        let mut nums = Vector::<Num>::new();
        nums.push(Num::zero());
        nums.push(Num::one());
        return Terms {
            big_guard: big_guard,
            ts: Vector::<Term>::new(),
            nums: nums,
            ix_ctrl: Vector::<u8>::new(),
            ix_vals: Vector::<u32>::new(),
            ix_len: 0,
            ix_limit: 0,
            ix_dirty: Vector::<u32>::new(),
            ix_dirty_full: false,
            true_id: NONE,
            false_id: NONE,
            seq_len_kix: NONE,
            seq_at_kix: NONE,
            seq_viewa_kix: NONE,
            args: Vector::<u32>::new(),
            nvars: 0,
            bitty: Vector::<u8>::new(),
            big_seen: false,
            gen: 1,
            choices: Map::<u32, (u32, u32, u32)>::new(),
            shapes: HashU32U32::new(),
            lf: Vector::<u64>::new(),
            forms: Vector::<LinTerm>::new(),
            fa: Vector::<LinTerm>::new(),
            fb: Vector::<LinTerm>::new(),
            pa: Vector::<LinTerm>::new(),
            pb: Vector::<LinTerm>::new(),
            pc: Vector::<LinTerm>::new(),
            pd: Vector::<LinTerm>::new(),
            mfs: Vector::<u32>::new(),
            mst: Vector::<u32>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.gen = self.gen.wrapping_add(1);
        const KEEP_BYTES: usize = 65536;
        const VA_CAP: usize = 32 * 1024 * 1024;
        vec_decommit_keep(&mut self.ts, KEEP_BYTES, VA_CAP);
        if self.nums.capacity() * sizeof(Num) > VA_CAP {
            self.nums = Vector::<Num>::new();
            self.nums.push(Num::zero());
            self.nums.push(Num::one());
        } else {
            vec_decommit_trunc(&mut self.nums, 2, KEEP_BYTES, VA_CAP);
        }
        if self.ix_ctrl.len() > 16384 || self.ix_ctrl.capacity() > 65536 {
            vec_decommit_trunc(&mut self.ix_ctrl, 4096, 16384, 16 * 1024 * 1024);
            vec_decommit_trunc(&mut self.ix_vals, 4096, 16384, VA_CAP);
            if self.ix_vals.len() < self.ix_ctrl.len() {
                vec_prep_u32(&mut self.ix_vals, self.ix_ctrl.len());
            }
            if self.ix_ctrl.len() != 0 {
                fill_u8(&mut self.ix_ctrl, CTRL_EMPTY);
            }
        } else if self.ix_ctrl.len() > 4096 {
            self.ix_ctrl.truncate_copy(4096);
            fill_u8(&mut self.ix_ctrl, CTRL_EMPTY);
        } else if self.ix_ctrl.len() != 0 {
            if !self.ix_dirty_full && self.ix_dirty.len() * 8 < self.ix_ctrl.len() {
                for i in 0..self.ix_dirty.len() {
                    self.ix_ctrl[self.ix_dirty[i] as usize] = CTRL_EMPTY;
                }
            } else {
                fill_u8(&mut self.ix_ctrl, CTRL_EMPTY);
            }
        }
        self.ix_dirty.clear_copy();
        self.ix_dirty_full = false;
        self.ix_len = 0;
        self.ix_limit = self.ix_ctrl.len() * 4 / 5;
        self.true_id = NONE;
        self.false_id = NONE;
        self.seq_len_kix = NONE;
        self.seq_at_kix = NONE;
        self.seq_viewa_kix = NONE;
        vec_decommit_keep(&mut self.args, KEEP_BYTES, VA_CAP);
        self.nvars = 0;
        vec_decommit_keep(&mut self.bitty, 65536, 4 * 1024 * 1024);
        self.big_seen = false;
        if self.choices.len() != 0 {
            if self.choices.len() > 4096 {
                self.choices = Map::<u32, (u32, u32, u32)>::new();
            } else {
                self.choices.clear();
            }
        }
        if self.shapes.len() != 0 {
            self.shapes.clear_keeping(4096);
        }
        vec_decommit_keep(&mut self.lf, KEEP_BYTES, VA_CAP);
        vec_decommit_keep(&mut self.forms, KEEP_BYTES, VA_CAP);
        vec_decommit_keep(&mut self.fa, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.fb, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pa, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pb, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pc, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pd, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.mfs, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.mst, 65536, 4 * 1024 * 1024);
        self.big_guard.clear_if_sole();
    }

    pub(package) fn reset_fast(self: &mut Self) {
        if self.ix_dirty_full || self.big_seen || self.choices.len() != 0 || self.shapes.len() != 0 || self.ts.len() > 512 || self.ix_ctrl.len() > 65536 {
            self.clear();
            return;
        }
        for i in 0..self.ix_dirty.len() {
            self.ix_ctrl[self.ix_dirty[i] as usize] = CTRL_EMPTY;
        }
        self.ix_dirty.clear_copy();
        self.ix_len = 0;
        self.ts.clear_copy();
        if self.nums.len() > 2 {
            self.nums.truncate_copy(2);
        }
        self.true_id = NONE;
        self.false_id = NONE;
        self.seq_len_kix = NONE;
        self.seq_at_kix = NONE;
        self.seq_viewa_kix = NONE;
        self.args.clear_copy();
        self.nvars = 0;
        self.bitty.clear_copy();
        self.lf.clear_copy();
        self.forms.clear_copy();
    }

    @always_inline
    pub(package) const fn at(self: &Self, t: u32) Term {
        return self.ts[t as usize];
    }

    @always_inline
    pub(package) const fn ref_at(self: &Self, t: u32) &Term {
        return self.ts.at(t as usize);
    }

    @always_inline
    pub(package) const fn num(self: &Self, x: &Term) Num {
        return self.nums[x.k_ix as usize];
    }

    @always_inline
    pub(package) const fn num_ref(self: &Self, x: &Term) &Num {
        return self.nums.at(x.k_ix as usize);
    }

    @always_inline
    pub(package) const fn num_at(self: &Self, t: u32) Num {
        return self.nums[self.ts[t as usize].k_ix as usize];
    }

    @always_inline
    pub(package) const fn k0(self: &Self, x: &Term) u64 {
        return self.nums[x.k_ix as usize].limb(0);
    }

    @always_inline
    pub(package) const fn k0_at(self: &Self, t: u32) u64 {
        return self.nums[self.ts[t as usize].k_ix as usize].limb(0);
    }

    @cold
    @noinline
    const fn key_parts_slow(self: &Self, mut h: u64, op: u8, a: u32, b: u32, k: &Num) u64 {
        let is_pool = pooled(op);
        let pos: u64 = pick(is_pool, 0u64, a);
        h = hmix(h, pos << 32 | b as u64);
        if has_k(op) {
            h = hmix(h, k.raw);
        }
        if is_pool {
            let ap = self.args.as_slice();
            for j in a..a + b {
                h = hmix(h, ap[j as usize]);
            }
        }
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        return h ^ h >> 27;
    }

    @always_inline
    const fn key_parts(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num) u64 {
        let head = (op as u64 << 24 | w as u64 << 1 | sg as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        if unlikely((HAS_K_OR_POOLED_MASK >> (op & 63) as u64 & 1u64) != 0) {
            return self.key_parts_slow(head, op, a, b, k);
        }
        let mut h = head ^ (a as u64 << 32 | b as u64);
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        return h ^ h >> 27;
    }

    @inline
    pub(package) const fn key(self: &Self, t: &Term) u64 {
        return self.key_parts(t.op, t.a, t.b, t.w, t.sg, self.num_ref(t));
    }

    @inline
    const fn same_parts(self: &Self, x: &Term, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num) bool {
        if x.op != op || x.b != b || x.w != w || x.sg != sg {
            return false;
        }
        if !pooled(op) {
            if x.a != a {
                return false;
            }
            return !has_k(op) || *self.num_ref(x) == *k;
        }
        if has_k(op) && *self.num_ref(x) != *k {
            return false;
        }
        let ap = self.args.as_slice();
        let xa = x.a as usize;
        let ya = a as usize;
        for j in 0..b as usize {
            if ap[xa + j] != ap[ya + j] {
                return false;
            }
        }
        return true;
    }

    @inline
    const fn same_kix(self: &Self, x: &Term, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) bool {
        if x.op != op || x.b != b || x.w != w || x.sg != sg {
            return false;
        }
        if !pooled(op) {
            if x.a != a {
                return false;
            }
            if !has_k(op) || x.k_ix == k_ix {
                return true;
            }
            return k_ix > 1 && x.k_ix > 1 && *self.num_ref(x) == self.nums[k_ix as usize];
        }
        if has_k(op) && x.k_ix != k_ix && (k_ix <= 1 || x.k_ix <= 1 || *self.num_ref(x) != self.nums[k_ix as usize]) {
            return false;
        }
        let ap = self.args.as_slice();
        let xa = x.a as usize;
        let ya = a as usize;
        for j in 0..b as usize {
            if ap[xa + j] != ap[ya + j] {
                return false;
            }
        }
        return true;
    }

    @noinline
    fn grow_ix(self: &mut Self) {
        let old_cap = self.ix_ctrl.len();
        let new_cap = if old_cap == 0 {
            64usize
        } else {
            old_cap * 2
        };
        if new_cap <= self.ix_ctrl.capacity() {
            self.ix_ctrl.assign_fill(new_cap, CTRL_EMPTY);
        } else {
            let mut nc = Vector::<u8>::new();
            nc.assign_fill(new_cap, CTRL_EMPTY);
            self.ix_ctrl = nc;
        }
        if new_cap > self.ix_vals.len() {
            if new_cap > self.ix_vals.capacity() {
                self.ix_vals.clear_copy();
                self.ix_vals.reserve_exact(new_cap);
            }
            vec_prep_u32(&mut self.ix_vals, new_cap);
        }
        self.ix_dirty_full = true;
        self.ix_limit = new_cap * 4 / 5;
        let ng = new_cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let nt = self.ts.len();
        for id in 0..nt {
            let h = self.key(self.ref_at(id as u32));
            let tag = (h >> 57) as u8;
            let mut g = (h >> 4) as usize & gmask;
            let mut step: usize = 0;
            for _p in 0..ng {
                let base = g << 4;
                let grp = simd::load::<u8, 16>(&self.ix_ctrl, base);
                let emp = grp.equal(empty_v).to_bits();
                if emp != 0 {
                    let slot = base + emp.trailing_zeros();
                    self.ix_ctrl[slot] = tag;
                    self.ix_vals[slot] = id as u32;
                    break;
                }
                step += 1;
                g = g + step & gmask;
            }
        }
    }

    @inline
    const fn probe_ix_k(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_slice();
        let vp = self.ix_vals.as_slice();
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = simd::load::<u8, 16>(cp, base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base + m.trailing_zeros();
                let id = vp[slot];
                if self.same_parts(self.ts.at(id as usize), op, a, b, w, sg, k) {
                    return id, slot;
                }
                m &= m - 1;
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base + emp.trailing_zeros();
            }
            step += 1;
            g = g + step & gmask;
        }
        return NONE, 0;
    }

    @always_inline
    const fn probe_ix_kix(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_slice();
        let vp = self.ix_vals.as_slice();
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = simd::load::<u8, 16>(cp, base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base + m.trailing_zeros();
                let id = vp[slot];
                if self.same_kix(self.ts.at(id as usize), op, a, b, w, sg, k_ix) {
                    return id, slot;
                }
                m &= m - 1;
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base + emp.trailing_zeros();
            }
            step += 1;
            g = g + step & gmask;
        }
        return NONE, 0;
    }

    @noinline
    const fn find_empty_slot(self: &Self, h: u64) usize {
        let cs = self.ix_ctrl.as_slice();
        let ng = cs.len() >> 4;
        let gmask = ng.wrapping_sub(1);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let mut g = (h >> 4) as usize & gmask;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = simd::load::<u8, 16>(cs, base);
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return base + emp.trailing_zeros();
            }
            step += 1;
            g = g + step & gmask;
        }
        return 0;
    }

    @cold
    @noinline
    fn insert_new(self: &mut Self, t: Term, h: u64, slot0: usize) u32 {
        let mut slot = slot0;
        if unlikely(self.ix_len >= self.ix_limit) {
            self.grow_ix();
            slot = self.find_empty_slot(h);
        }
        let n = self.ts.len() as u32;
        let op = t.op;
        let a = t.a;
        let b = t.b;
        let mul_const = op == T_MUL && (self.ref_at(a).op == T_INT || self.ref_at(b).op == T_INT);
        let opb = 1u64 << (op & 63) as u64;
        let own = (OWN_BITTY_MASK & opb) != 0 || op == T_MUL && !mul_const;
        let own_f = (OWN_FLOAT_MASK & opb) != 0;
        let is_int_t = t.w != 0 && t.w != W_BOOL;
        let own_op = is_int_t && (op == T_MUL && !mul_const || (OWN_OPFACTS_MASK & opb) != 0 && (op == T_DIV || op == T_REM || !exact_w(
            t.w,
        ) && t.w <= 64));
        let own_bit = (OWN_BITOP_MASK & opb) != 0;
        let child_m: u8 = {
            let bs = self.bitty.as_slice();
            if (HEAVY_PROP_BIN_MASK & opb) != 0 {
                bs[a as usize] | bs[b as usize]
            } else if (HEAVY_PROP_UN_MASK & opb) != 0 {
                bs[a as usize]
            } else if (LEAF_BITTY_MASK & opb) != 0 {
                0u8
            } else if pooled(op) {
                let mut m: u8 = 0;
                let a_s = self.args.as_slice();
                let s = a as usize;
                let e = s + b as usize;
                for j in s..e {
                    m |= bs[a_s[j] as usize] & 0x0Cu8;
                }
                m
            } else if unary_op(op) {
                bs[a as usize] & 0x0Cu8
            } else {
                (bs[a as usize] | bs[b as usize]) & 0x0Cu8
            }
        };
        let mut fl: u8 = child_m & 0x0Cu8;
        if own || (UNDER_BITTY_MASK & opb) != 0 && (child_m & 1) != 0 {
            fl |= 1;
        }
        if own_f || (child_m & 2) != 0 {
            fl |= 2;
        }
        if own_op {
            fl |= 4;
        }
        if own_bit {
            fl |= 8;
        }
        self.bitty.push(fl);
        self.ts.push(t);
        self.ix_ctrl[slot] = (h >> 57) as u8;
        self.ix_vals[slot] = n;
        if !self.ix_dirty_full {
            if self.ix_dirty.len() < 512 {
                self.ix_dirty.push(slot as u32);
            } else {
                self.ix_dirty_full = true;
            }
        }
        self.ix_len += 1;
        self.lf.push(NONE);
        if op == T_ADD || op == T_SUB || op == T_NEG || mul_const {
            self.store_form(n);
        }
        return n;
    }

    @always_inline
    const fn probe_ix_k_flat(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cs = self.ix_ctrl.as_slice();
        let vs = self.ix_vals.as_slice();
        let ts = self.ts.as_slice();
        let ns = self.nums.as_slice();
        let kw = k.raw;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = simd::load::<u8, 16>(cs, base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = vs[slot];
                let xr = &ts[id as usize];
                if xr.a == a && xr.b == b && xr.op == op && xr.w == w && xr.sg == sg && (!has_k(op) || ns[xr.k_ix as usize].raw == kw) {
                    return id, slot;
                }
                m &= m.wrapping_sub(1);
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base.wrapping_add(emp.trailing_zeros());
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return NONE, 0;
    }

    @always_inline
    const fn probe_ix_kix_flat(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cs = self.ix_ctrl.as_slice();
        let vs = self.ix_vals.as_slice();
        let tp = self.ts.as_ptr();
        let w0 = a as u64 | b as u64 << 32;
        let w1 = k_ix as u64 | w as u64 << 32 | op as u64 << 48 | sg as u64 << 56;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = simd::load::<u8, 16>(cs, base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = vs[slot];
                let xp = (unsafe (tp + id as usize)) as *const u64;
                let d0 = unsafe xp[0] ^ w0;
                let d1 = unsafe xp[1] ^ w1;
                if (d0 | d1) == 0 {
                    return id, slot;
                }
                if unlikely(k_ix > 1 && d0 == 0) {
                    let xr = unsafe &*(tp + id as usize);
                    if xr.w == w && xr.op == op && xr.sg == sg && xr.k_ix > 1 && has_k(op) && self.nums[xr.k_ix as usize].raw == self.nums[k_ix as usize].raw {
                        return id, slot;
                    }
                }
                m &= m.wrapping_sub(1);
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base.wrapping_add(emp.trailing_zeros());
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return NONE, 0;
    }

    @noinline
    fn make_kix_pooled(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) u32 {
        let h = self.key_parts(op, a, b, w, sg, self.nums.at(k_ix as usize));
        let (hit, slot) = self.probe_ix_kix(op, a, b, w, sg, k_ix, h);
        if hit != NONE {
            self.args.truncate_copy(a as usize);
            return hit;
        }
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    @noinline
    fn make_k_pooled(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: Num) u32 {
        let h = self.key_parts(op, a, b, w, sg, &k);
        let (hit, slot) = self.probe_ix_k(op, a, b, w, sg, &k, h);
        if hit != NONE {
            self.args.truncate_copy(a as usize);
            return hit;
        }
        let k_ix = if op == T_CALL && unlikely(k.is_seq_tag()) {
            let l0 = k.limb(0);
            if l0 == 2 {
                if self.seq_len_kix == NONE {
                    self.seq_len_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_len_kix
            } else if l0 == 3 {
                if self.seq_at_kix == NONE {
                    self.seq_at_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_at_kix
            } else if l0 == 10 {
                if self.seq_viewa_kix == NONE {
                    self.seq_viewa_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_viewa_kix
            } else {
                let ix = self.nums.len() as u32;
                self.nums.push(k);
                ix
            }
        } else {
            let ix = self.nums.len() as u32;
            self.nums.push(k);
            ix
        };
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    @cold
    @noinline
    fn make_kix_slow(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) u32 {
        if pooled(op) {
            return self.make_kix_pooled(op, a, b, w, sg, k_ix);
        }
        let h = self.key_parts(op, a, b, w, sg, self.nums.at(k_ix as usize));
        let (hit, slot) = self.probe_ix_kix_flat(op, a, b, w, sg, k_ix, h);
        if hit != NONE {
            return hit;
        }
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    pub(package) fn make_kix(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) u32 {
        if unlikely((HAS_K_OR_POOLED_MASK >> (op & 63) as u64 & 1u64) != 0) {
            return self.make_kix_slow(op, a, b, w, sg, k_ix);
        }
        let head = (op as u64 << 24 | w as u64 << 1 | sg as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let mut h = head ^ (a as u64 << 32 | b as u64);
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        h = h ^ h >> 27;
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, 0);
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag_v = Simd::<u8, 16>::splat((h >> 57) as u8);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let w0 = a as u64 | b as u64 << 32;
        let w1 = k_ix as u64 | w as u64 << 32 | op as u64 << 48 | sg as u64 << 56;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = unsafe vp[slot];
                let xp = (unsafe (tp + id as usize)) as *const u64;
                if (unsafe xp[0] ^ w0 | unsafe xp[1] ^ w1) == 0 {
                    return id;
                }
                m &= m.wrapping_sub(1);
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return self.insert_new(
                    Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg },
                    h,
                    base.wrapping_add(emp.trailing_zeros()),
                );
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, 0);
    }

    @always_inline
    pub(package) fn make0(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool) u32 {
        return self.make_kix(op, a, b, w, sg, 0);
    }

    pub(package) const fn find0(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool) u32 {
        let cap = self.ix_ctrl.len();
        if cap == 0 {
            return NONE;
        }
        let head = (op as u64 << 24 | w as u64 << 1 | sg as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let mut h = head ^ (a as u64 << 32 | b as u64);
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        h = h ^ h >> 27;
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag_v = Simd::<u8, 16>::splat((h >> 57) as u8);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cs = self.ix_ctrl.as_slice();
        let vs = self.ix_vals.as_slice();
        let tp = self.ts.as_ptr();
        let w0 = a as u64 | b as u64 << 32;
        let w1 = w as u64 << 32 | op as u64 << 48 | sg as u64 << 56;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = simd::load::<u8, 16>(cs, base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = vs[slot];
                let xp = (unsafe (tp + id as usize)) as *const u64;
                if (unsafe xp[0] ^ w0 | unsafe xp[1] ^ w1) == 0 {
                    return id;
                }
                m &= m.wrapping_sub(1);
            }
            if grp.equal(empty_v).to_bits() != 0 {
                return NONE;
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return NONE;
    }

    pub(package) fn make_k(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: Num) u32 {
        if k.is_zero() {
            return self.make_kix(op, a, b, w, sg, 0);
        }
        if k == Num::one() {
            return self.make_kix(op, a, b, w, sg, 1);
        }
        if unlikely(pooled(op)) {
            return self.make_k_pooled(op, a, b, w, sg, k);
        }
        let h = self.key_parts(op, a, b, w, sg, &k);
        let (hit, slot) = self.probe_ix_k_flat(op, a, b, w, sg, &k, h);
        if hit != NONE {
            return hit;
        }
        let k_ix = self.nums.len() as u32;
        self.nums.push(k);
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    @always_inline
    pub(package) fn make(self: &mut Self, t: Term) u32 {
        return self.make_kix(t.op, t.a, t.b, t.w, t.sg, t.k_ix);
    }

    fn store_form(self: &mut Self, n: u32) {
        let xr = self.ref_at(n);
        let (op, a, b) = (xr.op, xr.a, xr.b);
        let mut k = Num::zero();
        let mut fa = replace(&mut self.fa, Vector::<LinTerm>::new());
        let mut fb = replace(&mut self.fb, Vector::<LinTerm>::new());
        fa.clear_copy();
        fb.clear_copy();
        let ok = if op == T_MUL {
            let (kc, other) = if self.ref_at(a).op == T_INT {
                (self.num_at(a), b)
            } else {
                (self.num_at(b), a)
            };
            self.scaled(other, kc, &mut k, &mut fa)
        } else if op == T_NEG {
            self.scaled(a, wide(-1), &mut k, &mut fa)
        } else {
            self.scaled(a, Num::one(), &mut k, &mut fa) && self.scaled(
                b,
                pick(op == T_ADD, Num::one(), wide(-1)),
                &mut k,
                &mut fb,
            )
        };
        if ok {
            let start = self.forms.len();
            self.forms.push(LinTerm { c: k, atom: NONE });
            let (mut i, mut j) = (0usize, 0usize);
            let mut fits = true;
            while i < fa.len() || j < fb.len() {
                let mut e = LinTerm { c: Num::zero(), atom: NONE };
                if j == fb.len() || i < fa.len() && fa[i].atom < fb[j].atom {
                    e = fa[i];
                    i += 1;
                } else if i == fa.len() || fb[j].atom < fa[i].atom {
                    e = fb[j];
                    j += 1;
                } else {
                    e = fa[i];
                    switch ck(e.c.checked_add(&fb[j].c)) {
                        Some(c) => e.c = c,
                        None => {
                            fits = false;
                            break;
                        },
                    }
                    i += 1;
                    j += 1;
                }
                if !e.c.is_zero() {
                    self.forms.push(e);
                    if self.forms.len() - start > FORM_MAX + 1 {
                        fits = false;
                        break;
                    }
                }
            }
            if fits {
                let cnt = (self.forms.len() - start) as u64;
                self.lf.set(n as usize, start as u64 | cnt << 32);
            } else {
                self.forms.truncate_copy(start);
            }
        }
        self.fa = fa;
        self.fb = fb;
    }

    fn scaled(self: &Self, t: u32, c: Num, k: &mut Num, out: &mut Vector<LinTerm>) bool {
        let y = self.ref_at(t);
        if y.op == T_INT {
            return add_product(k, c, self.num(y));
        }
        let span = self.lf[t as usize];
        let at = span as u32;
        if at != NONE {
            if !add_product(k, c, self.forms[at as usize].c) {
                return false;
            }
            let end = at + (span >> 32) as u32;
            let cnt = (end - at - 1) as usize;
            out.reserve(cnt);
            let fs = self.forms.as_slice();
            if c.raw == 2u64 {
                for j in at + 1..end {
                    out.push(fs[j as usize]);
                }
                return true;
            }
            if c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                for j in at + 1..end {
                    let e = fs[j as usize];
                    if likely((e.c.raw & 1) == 0 && e.c.raw != 1u64 << 63) {
                        out.push(LinTerm { c: Num { raw: 0u64.wrapping_sub(e.c.raw) }, atom: e.atom });
                    } else {
                        switch ck(Num::zero().checked_sub(&e.c)) {
                            Some(v) => out.push(LinTerm { c: v, atom: e.atom }),
                            None => {
                                return false;
                            },
                        }
                    }
                }
                return true;
            }
            for j in at + 1..end {
                let e = fs[j as usize];
                switch ck(c.checked_mul(&e.c)) {
                    Some(v) => out.push(LinTerm { c: v, atom: e.atom }),
                    None => {
                        return false;
                    },
                }
            }
            return true;
        }
        if y.op == T_ADD || y.op == T_SUB || y.op == T_NEG || y.op == T_MUL && (self.ref_at(y.a).op == T_INT || self.ref_at(
            y.b,
        ).op == T_INT) {
            return false;
        }
        out.push(LinTerm { c: c, atom: t });
        return true;
    }

    pub(package) fn same_lin(self: &Self, a: u32, b: u32, sa: &mut Vector<LinTerm>, sb: &mut Vector<LinTerm>) Option<
        bool
    > {
        let sa_span = self.lf[a as usize];
        let sb_span = self.lf[b as usize];
        let aa = sa_span as u32;
        let ba = sb_span as u32;
        if aa != NONE && ba != NONE {
            let an = (sa_span >> 32) as u32;
            if an != (sb_span >> 32) as u32 {
                return Some(false);
            }
            for j in 0..an {
                let ea = self.forms[(aa + j) as usize];
                let eb = self.forms[(ba + j) as usize];
                if ea.atom != eb.atom || ea.c != eb.c {
                    return Some(false);
                }
            }
            return Some(true);
        }
        sa.clear();
        sb.clear();
        let mut ka = Num::zero();
        let mut kb = Num::zero();
        if !self.scaled(a, Num::one(), &mut ka, sa) || !self.scaled(b, Num::one(), &mut kb, sb) {
            return None;
        }
        if ka != kb || sa.len() != sb.len() {
            return Some(false);
        }
        for j in 0..sa.len() {
            if sa[j].atom != sb[j].atom || sa[j].c != sb[j].c {
                return Some(false);
            }
        }
        return Some(true);
    }

    pub(package) fn int(self: &mut Self, k: Num, w: u16, sg: bool) u32 {
        if !self.big_seen && is_big_120(&k) {
            self.big_seen = true;
        }
        if ck(Some(k)).is_none() {
            return self.var(w, sg);
        }
        return self.make_k(T_INT, 0, 0, w, sg, k);
    }

    pub(package) fn boolean(self: &mut Self, v: bool) u32 {
        if v {
            if self.true_id != NONE {
                return self.true_id;
            }
            let id = self.make_kix(T_BOOL, 0, 0, W_BOOL, false, 1);
            self.true_id = id;
            return id;
        }
        if self.false_id != NONE {
            return self.false_id;
        }
        let id = self.make0(T_BOOL, 0, 0, W_BOOL, false);
        self.false_id = id;
        return id;
    }

    pub(package) fn var(self: &mut Self, w: u16, sg: bool) u32 {
        if !self.big_seen && !exact_w(w) && w >= 128 {
            self.big_seen = true;
        }
        let n = self.nvars;
        self.nvars += 1;
        return self.make0(T_VAR, n, 0, w, sg);
    }

    @always_inline
    pub(package) const fn is_true(self: &Self, t: u32) bool {
        return t == self.true_id;
    }

    @always_inline
    pub(package) const fn is_false(self: &Self, t: u32) bool {
        return t == self.false_id;
    }

    @always_inline
    pub(package) const fn is_int(self: &Self, t: u32) bool {
        return self.ref_at(t).w > W_BOOL;
    }

    @always_inline
    pub(package) const fn is_bool(self: &Self, t: u32) bool {
        return self.ref_at(t).w == W_BOOL;
    }

    /// Builds and canonicalizes arithmetic/bit ops. Soundness constraints: shift-count casts strip only
    /// when widening/preserving `[0, w)` (narrowing casts stay); `-x / y` and `x / -y` rewrites apply
    /// only to `W_INT` (never fixed-width `MIN / -1` or `W_NAT`).
    pub(package) fn arith(self: &mut Self, op: u8, a: u32, b0: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        let mut b = b0;
        if op == T_SHL || op == T_SHR {
            for _k in 0..4 {
                let c = self.ts[b as usize];
                if c.op != T_CAST || !self.is_int(c.a) {
                    break;
                }
                let src = self.ts[c.a as usize];
                if exact_w(src.w) || exact_w(c.w) || c.w < src.w {
                    break;
                }
                b = c.a;
            }
            let c = self.ts[b as usize];
            if c.op == T_INT && !self.num_ref(&c).is_negative() && c.w != 64 {
                b = self.int(self.num(&c), 64, false);
            }
        }
        let y = self.ts[b as usize];
        if (op == T_DIV || op == T_REM) && w == W_INT && y.op == T_NEG && exact_w(y.w) {
            let q = self.arith(op, a, y.a, w, sg);
            return pick(op == T_DIV, self.neg(q, w, sg), q);
        }
        if (op == T_DIV || op == T_REM) && w == W_INT && x.op == T_NEG && exact_w(x.w) {
            let q = self.arith(op, x.a, b, w, sg);
            return self.neg(q, w, sg);
        }
        if x.op == T_INT && y.op == T_INT {
            let xk = self.num(&x);
            let yk = self.num(&y);
            let r = if op == T_ADD {
                ck(xk.checked_add(&yk))
            } else if op == T_SUB {
                ck(xk.checked_sub(&yk))
            } else if op == T_MUL {
                ck(xk.checked_mul(&yk))
            } else if (op == T_DIV || op == T_REM) && y.k_ix != 0 {
                let z = Num::zero();
                let ya = yk.abs();
                let q0 = xk.abs().div_euclid(&ya);
                let q = pick(xk.is_negative() != yk.is_negative(), z - q0, q0);
                let (lo, hi) = Terms::range(w, sg);
                if !exact_w(w) && (q < lo || hi < q) {
                    Option::<Num>::None
                } else if op == T_DIV {
                    Some(q)
                } else {
                    Some(xk - yk * q)
                }
            } else if (op == T_BAND || op == T_BOR || op == T_BXOR) && w > W_BOOL && w <= 64 {
                let p = bits_of(xk, w);
                let q = bits_of(yk, w);
                let r = if op == T_BAND {
                    p & q
                } else if op == T_BOR {
                    p | q
                } else {
                    p ^ q
                };
                Some(val_of(r, w, sg))
            } else if (op == T_SHL || op == T_SHR) && w > W_BOOL && w <= 64 && !yk.is_negative() && yk < wide(w) {
                let c = yk.to_i64() as u64;
                if op == T_SHL {
                    Some(val_of(bits_of(u64_val(bits_of(xk, w) << c), w), w, sg))
                } else if sg && xk.is_negative() {
                    let d = Num::one().shl(c as usize);
                    Some(xk.div_euclid(&d))
                } else {
                    Some(val_of(bits_of(xk, w) >> c, w, sg))
                }
            } else {
                Option::<Num>::None
            };
            if let Some(v) = r {
                return self.int(v, w, sg);
            }
        }
        if (op == T_ADD || op == T_SUB || op == T_SHL || op == T_SHR) && y.op == T_INT && y.k_ix == 0 {
            return a;
        }
        if (op == T_ADD || op == T_SUB) && (x.op == T_INT || y.op == T_INT) && !(x.op == T_INT && y.op == T_INT) {
            let (bx, cx) = self.off_split(a, w, sg);
            let (by, cy) = self.off_split(b, w, sg);
            let folds = bx != a || by != b;
            if folds && (op == T_ADD && bx == NONE != (by == NONE) || op == T_SUB && by == NONE && bx != NONE) {
                let base = pick(bx == NONE, by, bx);
                let sum = if op == T_ADD {
                    ck(cx.checked_add(&cy))
                } else {
                    ck(cx.checked_sub(&cy))
                };
                if let Some(c) = sum {
                    if c.is_zero() {
                        return base;
                    }
                    let neg = c.is_negative();
                    let kv = self.int(pick(neg, Num::zero() - c, c), w, sg);
                    if neg {
                        return self.make0(T_SUB, base, kv, w, sg);
                    }
                    return self.make0(T_ADD, pick(base < kv, base, kv), pick(base < kv, kv, base), w, sg);
                }
            }
        }
        if (op == T_ADD || op == T_BOR || op == T_BXOR) && x.op == T_INT && x.k_ix == 0 {
            return b;
        }
        if (op == T_BOR || op == T_BXOR) && y.op == T_INT && y.k_ix == 0 {
            return a;
        }
        if (op == T_BAND || op == T_BOR) && w > W_BOOL && w <= 64 && (x.op == T_INT || y.op == T_INT) {
            let (c, o) = pick(y.op == T_INT, (y, a), (x, b));
            let bits = bits_of(self.num(&c), w);
            if op == T_BAND && bits == width_mask(w) {
                return o;
            }
            if op == T_BAND && bits == 0 || op == T_BOR && bits == width_mask(w) {
                return self.int(val_of(bits, w, sg), w, sg);
            }
        }
        if op == T_MUL && x.op != T_INT && y.op != T_INT && (compound(x.op) || compound(y.op)) {
            let r = self.product(a, b, w, sg);
            if r != NONE {
                return r;
            }
        }
        if a > b && (op == T_ADD || op == T_MUL || op == T_BAND || op == T_BOR || op == T_BXOR) {
            return self.make0(op, b, a, w, sg);
        }
        return self.make0(op, a, b, w, sg);
    }

    pub(package) const fn off_split(self: &Self, t: u32, w: u16, sg: bool) (u32, Num) {
        let x = self.ts[t as usize];
        if x.op == T_INT {
            return NONE, self.num(&x);
        }
        if (x.op == T_ADD || x.op == T_SUB) && x.w == w && x.sg == sg {
            let xa = self.ts[x.a as usize];
            let xb = self.ts[x.b as usize];
            if xb.op == T_INT && xa.op != T_INT {
                let xbk = self.num(&xb);
                return x.a, pick(x.op == T_ADD, xbk, Num::zero() - xbk);
            }
            if x.op == T_ADD && xa.op == T_INT && xb.op != T_INT {
                return x.b, self.num(&xa);
            }
        }
        return t, Num::zero();
    }

    fn product(self: &mut Self, a: u32, b: u32, w: u16, sg: bool) u32 {
        let mut la = replace(&mut self.pa, Vector::<LinTerm>::new());
        let mut lb = replace(&mut self.pb, Vector::<LinTerm>::new());
        let mut st = replace(&mut self.pc, Vector::<LinTerm>::new());
        let mut out = replace(&mut self.pd, Vector::<LinTerm>::new());
        la.clear_copy();
        lb.clear_copy();
        st.clear_copy();
        out.clear_copy();
        let mut ka = Num::zero();
        let mut kb = Num::zero();
        let mut res = NONE;
        if lin_form(self, a, Num::one(), &mut ka, &mut la, &mut st) && lin_form(
            self,
            b,
            Num::one(),
            &mut kb,
            &mut lb,
            &mut st,
        ) {
            if let (Some(na), Some(nb)) = (merge_terms(&mut la, 0, la.len()), merge_terms(&mut lb, 0, lb.len())) {
                la.truncate_copy(na);
                lb.truncate_copy(nb);
                let ca = na + (!ka.is_zero()) as usize;
                let cb = nb + (!kb.is_zero()) as usize;
                if ca * cb <= MUL_TERMS_MAX {
                    out.reserve(ca * cb);
                    let mut ok = true;
                    for i in 0..na {
                        for j in 0..nb {
                            let m = self.monomial(la[i].atom, lb[j].atom, w, sg);
                            switch ck(la[i].c.checked_mul(&lb[j].c)) {
                                Some(c) => out.push(LinTerm { c: c, atom: m }),
                                None => {
                                    ok = false;
                                    break;
                                },
                            }
                        }
                        if !ok {
                            break;
                        }
                        if !kb.is_zero() {
                            switch ck(la[i].c.checked_mul(&kb)) {
                                Some(c) => out.push(LinTerm { c: c, atom: la[i].atom }),
                                None => {
                                    ok = false;
                                    break;
                                },
                            }
                        }
                    }
                    if ok && !ka.is_zero() {
                        for j in 0..nb {
                            switch ck(lb[j].c.checked_mul(&ka)) {
                                Some(c) => out.push(LinTerm { c: c, atom: lb[j].atom }),
                                None => {
                                    ok = false;
                                    break;
                                },
                            }
                        }
                    }
                    if ok {
                        if let Some(k) = ck(ka.checked_mul(&kb)) {
                            if let Some(n) = merge_terms(&mut out, 0, out.len()) {
                                let mut r = self.int(k, w, sg);
                                let mut built = true;
                                for j in 0..n {
                                    let e = out[j];
                                    let neg = e.c.is_negative();
                                    let m = switch mag(e.c) {
                                        Some(v) => v,
                                        None => {
                                            built = false;
                                            break;
                                        },
                                    };
                                    let t = if m == Num::one() {
                                        e.atom
                                    } else {
                                        let c = self.int(m, w, sg);
                                        self.arith(T_MUL, c, e.atom, w, sg)
                                    };
                                    r = self.arith(pick(neg, T_SUB, T_ADD), r, t, w, sg);
                                }
                                if built {
                                    res = r;
                                }
                            }
                        }
                    }
                }
            }
        }
        self.pa = la;
        self.pb = lb;
        self.pc = st;
        self.pd = out;
        return res;
    }

    fn monomial(self: &mut Self, x: u32, y: u32, w: u16, sg: bool) u32 {
        let mut fs = replace(&mut self.mfs, Vector::<u32>::new());
        let mut st = replace(&mut self.mst, Vector::<u32>::new());
        fs.clear_copy();
        st.clear_copy();
        st.push(x);
        st.push(y);
        for _s in 0..LIN_MAX {
            if st.len() == 0 {
                break;
            }
            let t = st.pop().unwrap();
            let v = self.ts[t as usize];
            if v.op == T_MUL && self.ts[v.a as usize].op != T_INT && self.ts[v.b as usize].op != T_INT {
                st.push(v.a);
                st.push(v.b);
            } else {
                fs.push(t);
            }
        }
        fs.sort_stable_in_place();
        let mut p = fs[0];
        for j in 1..fs.len() {
            let (l, r) = if p < fs[j] {
                (p, fs[j])
            } else {
                (fs[j], p)
            };
            p = self.make0(T_MUL, l, r, w, sg);
        }
        self.mfs = fs;
        self.mst = st;
        return p;
    }

    pub(package) fn neg(self: &mut Self, a: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT {
            if let Some(v) = ck(Num::zero().checked_sub(self.num_ref(&x))) {
                return self.int(v, w, sg);
            }
        }
        return self.make0(T_NEG, a, 0, w, sg);
    }

    pub(package) fn unary(self: &mut Self, op: u8, a: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        if op == T_CAST && x.op == T_INT && w > W_BOOL && (!exact_w(w) || w == W_INT || !self.num_ref(&x).is_negative()) {
            let xk = self.num(&x);
            let v = if exact_w(w) {
                xk
            } else {
                Terms::wrap(xk, w, sg)
            };
            return self.int(v, w, sg);
        }
        if op == T_CAST && x.op == T_BOOL && w > W_BOOL {
            return self.int(self.num(&x), w, sg);
        }
        if op == T_BNOT && x.op == T_INT && w > W_BOOL && w <= 64 {
            let xk = self.num(&x);
            let r = if sg {
                Num::zero() - xk - Num::one()
            } else {
                let (_lo, hi) = Terms::range(w, false);
                hi - xk
            };
            return self.int(r, w, sg);
        }
        return self.make0(op, a, 0, w, sg);
    }

    pub(package) fn farith(self: &mut Self, op: u8, a: u32, b: u32, w: u16, fd: u64) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        if x.op == T_INT && y.op == T_INT {
            if let Some(v) = fold_float(op, w, false, fd, w, self.num(&x), self.num(&y)) {
                return self.int(v, w, false);
            }
        }
        if op == T_FDIV && y.op == T_INT && (fd == FD32 && w == 32 || fd == FD64 && w == 64) {
            let c = self.k0(&y);
            let (frac, ex, one) = pick(
                w == 32,
                (0x7FFFFFu64, 0x7F800000u64, 0x3F800000u64),
                (0xFFFFFFFFFFFFFu64, 0x7FF0000000000000u64, 0x3FF0000000000000u64),
            );
            let normal = (c & ex) != 0 && (c & ex) != ex;
            if (c & frac) == 0 && normal {
                if let Some(r) = fold_float(T_FDIV, w, false, fd, w, u64_val(one), self.num(&y)) {
                    let rb = r.limb(0);
                    if (rb & ex) != 0 && (rb & ex) != ex {
                        let rt = self.int(r, w, false);
                        return self.farith(T_FMUL, a, rt, w, fd);
                    }
                }
            }
        }
        if (op == T_FADD || op == T_FMUL) && a > b {
            return self.make_k(op, b, a, w, false, u64_val(fd));
        }
        return self.make_k(op, a, b, w, false, u64_val(fd));
    }

    pub(package) const fn fsign_num(w: u16) (Num, Num) {
        let s = Num::one() << (w - 1) as usize;
        return s, s - Num::one();
    }

    pub(package) fn fneg(self: &mut Self, a: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let (sb, _mg) = Terms::fsign_num(w);
        if x.op == T_INT {
            return self.int(self.num(&x) ^ sb, w, false);
        }
        let m = self.int(sb, w, false);
        return self.arith(T_BXOR, a, m, w, false);
    }

    pub(package) fn fabs(self: &mut Self, a: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let (_sb, mg) = Terms::fsign_num(w);
        if x.op == T_INT {
            return self.int(self.num(&x) & mg, w, false);
        }
        let m = self.int(mg, w, false);
        return self.arith(T_BAND, a, m, w, false);
    }

    pub(package) fn fcopysign(self: &mut Self, a: u32, b: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        let (sb, mg) = Terms::fsign_num(w);
        if x.op == T_INT && y.op == T_INT {
            return self.int(self.num(&x) & mg | self.num(&y) & sb, w, false);
        }
        let ma = self.fabs(a, w);
        let sm = self.int(sb, w, false);
        let bs = self.arith(T_BAND, b, sm, w, false);
        return self.arith(T_BOR, ma, bs, w, false);
    }

    pub(package) fn fconv(self: &mut Self, op: u8, a: u32, w: u16, sg: bool, k: u64) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT && (op != T_ITOF || x.w <= 64) {
            if let Some(v) = fold_float(op, w, sg, k, x.w, self.num(&x), Num::zero()) {
                return self.int(v, w, sg);
            }
        }
        if op == T_FCVT && x.w == w && k >> 32 == (k & 0xFFFFFFFF) {
            return a;
        }
        return self.make_k(op, a, 0, w, sg, u64_val(k));
    }

    pub(package) fn frint(self: &mut Self, a: u32, md: u16, w: u16, fd: u64) u32 {
        return self.make_k(T_FRINT, a, 0, w, false, u64_val(fd | md as u64 << 32));
    }

    pub(package) fn fmid(self: &mut Self, a: u32, b: u32, up: bool, w: u16, fd: u64) u32 {
        return self.make_k(T_FMID, a, b, w, false, u64_val(fd | up as u64 << 32));
    }

    pub(package) fn fkey(self: &mut Self, a: u32, w: u16, fd: u64) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT {
            return self.int(Terms::key_of(self.num(&x), w), w, false);
        }
        return self.make_k(T_FKEY, a, 0, w, false, u64_val(fd));
    }

    pub(package) const fn key_of(v: Num, w: u16) Num {
        let (sb, mg) = Terms::fsign_num(w);
        return if (v & sb).is_zero() {
            v | sb
        } else {
            (v ^ mg) & mg
        };
    }

    pub(package) fn ffma(self: &mut Self, xs: &Vector<u32>, w: u16, fd: u64) u32 {
        let a = self.args.len() as u32;
        self.args.extend_copy(xs);
        return self.make_k(T_FFMA, a, xs.len() as u32, w, false, u64_val(fd));
    }

    pub(package) fn fcmp(self: &mut Self, op: u8, a: u32, b: u32, fd: u64) u32 {
        for side in 0..2 {
            let t = pick(side == 0, a, b);
            if let Some(ch) = self.choices.get(&t) {
                let (c, p, q) = *ch;
                let (l, r) = if side == 0 {
                    (self.fcmp(op, p, b, fd), self.fcmp(op, q, b, fd))
                } else {
                    (self.fcmp(op, a, p, fd), self.fcmp(op, a, q, fd))
                };
                let cl = self.and(c, l);
                let nc = self.not(c);
                let cr = self.and(nc, r);
                return self.or(cl, cr);
            }
        }
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        if x.op == T_INT && y.op == T_INT && x.w <= 64 {
            if let Some(v) = fold_fcmp(op, x.w, fd, self.k0(&x), self.k0(&y)) {
                return self.boolean(v);
            }
        }
        if op == T_FEQ && a > b {
            return self.make_k(op, b, a, W_BOOL, false, u64_val(fd));
        }
        return self.make_k(op, a, b, W_BOOL, false, u64_val(fd));
    }

    pub(package) fn choose(self: &mut Self, c: u32, a: u32, b: u32, w: u16) u32 {
        if self.is_true(c) || a == b {
            return a;
        }
        if self.is_false(c) {
            return b;
        }
        let c1 = self.unary(T_CAST, c, w, false);
        let m = self.unary(T_NEG, c1, w, false);
        let nm = self.unary(T_BNOT, m, w, false);
        let x = self.arith(T_BAND, a, m, w, false);
        let y = self.arith(T_BAND, b, nm, w, false);
        let r = self.arith(T_BOR, x, y, w, false);
        self.choices.insert(r, (c, a, b));
        return r;
    }

    pub(package) fn set_shape(self: &mut Self, r: u32, e: u32) {
        if r != e {
            self.shapes.insert(r, e);
        }
    }

    pub(package) const fn shape(self: &Self, t: u32) u32 {
        return switch self.shapes.get(&t) {
            Some(e) => *e,
            None => t,
        };
    }

    pub(package) fn is_choice(self: &Self, t: u32) bool {
        return self.choices.contains_key(&t);
    }

    pub(package) fn choice_of(self: &Self, t: u32) Option<(u32, u32, u32)> {
        return switch self.choices.get(&t) {
            Some(c) => Some(*c),
            None => None,
        };
    }

    fn sum_terms(self: &Self, a: u32, w: u16, sg: bool, out: &mut Vector<u32>) Option<Num> {
        let x = self.ts[a as usize];
        if x.op != T_CAST || self.ts[x.a as usize].op != T_ADD {
            return None;
        }
        let mut work = Vector::<u32>::new();
        let mut c = Num::zero();
        work.push(x.a);
        while let Some(t) = work.pop() {
            let y = self.ts[t as usize];
            if y.op == T_ADD && y.w == w && y.sg == sg {
                work.push(y.b);
                work.push(y.a);
            } else if y.op == T_CAST && y.w == w && y.sg == sg && self.ts[y.a as usize].op == T_ADD {
                work.push(y.a);
            } else if y.op == T_INT {
                c = c + self.num(&y);
            } else {
                out.push(t);
            }
            if out.len() + work.len() > SUM_TERMS {
                return None;
            }
        }
        return Some(Terms::wrap(c, w, sg));
    }

    /// Decides whether `g` is an equality (or conjunction of equalities) of same-type wrapping sums with
    /// identical term multisets and constants, bypassing exponential 64-bit adder equivalence in SAT.
    pub(package) fn sums_equal(self: &Self, g: u32) bool {
        let t = self.ts[g as usize];
        if t.op == T_AND {
            return self.sums_equal(t.a) && self.sums_equal(t.b);
        }
        if t.op != T_EQ {
            return false;
        }
        let x = self.ts[t.a as usize];
        let y = self.ts[t.b as usize];
        if x.op != T_CAST || y.op != T_CAST || x.w != y.w || x.sg != y.sg || x.w <= W_BOOL || exact_w(x.w) {
            return false;
        }
        let mut lx = Vector::<u32>::new();
        let mut ly = Vector::<u32>::new();
        let cx = self.sum_terms(t.a, x.w, x.sg, &mut lx);
        let cy = self.sum_terms(t.b, x.w, x.sg, &mut ly);
        if cx.is_none() || cy.is_none() || cx.unwrap() != cy.unwrap() || lx.len() != ly.len() {
            return false;
        }
        lx.sort();
        ly.sort();
        return lx.as_slice() == ly.as_slice();
    }

    pub(package) fn cmp(self: &mut Self, op: u8, a: u32, b: u32) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        if x.op == T_INT && y.op == T_INT || x.op == T_BOOL && y.op == T_BOOL {
            let xk = self.num(&x);
            let yk = self.num(&y);
            let r = if op == T_LT {
                xk < yk
            } else if op == T_LE {
                xk <= yk
            } else if op == T_EQ {
                xk == yk
            } else {
                xk != yk
            };
            return self.boolean(r);
        }
        if a == b {
            return self.boolean(op == T_LE || op == T_EQ);
        }
        if x.op == T_INT != (y.op == T_INT) {
            let (c, v) = pick(x.op == T_INT, (x, y), (y, x));
            if v.w > W_BOOL && (c.w != v.w || c.sg != v.sg) {
                let ck_v = self.num(&c);
                let fits = if exact_w(v.w) {
                    v.w != W_NAT || !ck_v.is_negative()
                } else if likely((ck_v.raw & 1) == 0) {
                    let iv = ck_v.to_i64_inline();
                    if v.sg {
                        if v.w >= 63 {
                            true
                        } else {
                            let h = 1i64 << (v.w - 1) as i64;
                            iv >= -h && iv < h
                        }
                    } else if iv < 0 {
                        false
                    } else if v.w >= 62 {
                        true
                    } else {
                        iv < 1i64 << v.w as i64
                    }
                } else {
                    let (lo, hi) = Terms::range(v.w, v.sg);
                    lo <= ck_v && ck_v <= hi
                };
                if fits {
                    let k = self.int(ck_v, v.w, v.sg);
                    if x.op == T_INT {
                        return self.cmp(op, k, b);
                    }
                    return self.cmp(op, a, k);
                }
            }
        }
        if (op == T_EQ || op == T_NE) && x.op == T_AGG && y.op == T_AGG && x.k_ix != y.k_ix && *self.num_ref(&x) != *self.num_ref(
            &y,
        ) && x.w == W_OTHER && y.w == W_OTHER {
            return self.boolean(op == T_NE);
        }
        if (op == T_EQ || op == T_NE) && (x.op == T_AGG && x.k_ix != 0 || y.op == T_AGG && y.k_ix != 0) && !(x.op == T_AGG && y.op == T_AGG) {
            return self.make0(op, pick(a < b, a, b), pick(a < b, b, a), W_BOOL, false);
        }
        if (op == T_EQ || op == T_NE) && (x.op == T_AGG || y.op == T_AGG) && (x.op != T_AGG || y.op != T_AGG || x.b == y.b) && x.w == W_OTHER && y.w == W_OTHER {
            let (ag, other) = pick(x.op == T_AGG, (x, b), (y, a));
            let both = x.op == T_AGG && y.op == T_AGG;
            let mut r = self.boolean(true);
            for j in 0..ag.b {
                let m = self.args[(ag.a + j) as usize];
                let o = if both {
                    self.args[(pick(x.op == T_AGG && ag.a == x.a, y.a, x.a) + j) as usize]
                } else {
                    let key = self.int(wide(j), 64, false);
                    let mt = self.ts[m as usize];
                    self.sel(other, key, mt.w, mt.sg)
                };
                let e = self.cmp(T_EQ, m, o);
                r = self.and(r, e);
            }
            return if op == T_EQ {
                r
            } else {
                self.not(r)
            };
        }
        if x.op == T_ORD && y.op == T_INT {
            return self.ord_vs(op, x, self.num(&y), false);
        }
        if y.op == T_ORD && x.op == T_INT {
            return self.ord_vs(op, y, self.num(&x), true);
        }
        if a > b && (op == T_EQ || op == T_NE) {
            return self.make0(op, b, a, W_BOOL, false);
        }
        return self.make0(op, a, b, W_BOOL, false);
    }

    fn ord_vs(self: &mut Self, op: u8, o: Term, c: Num, flip: bool) u32 {
        let m1 = wide(-1);
        let one = Num::one();
        if flip && (op == T_LT || op == T_LE) {
            let r = self.ord_vs(pick(op == T_LT, T_LE, T_LT), o, c, false);
            return self.not(r);
        }
        if op == T_NE {
            let r = self.ord_vs(T_EQ, o, c, false);
            return self.not(r);
        }
        let lt = op == T_LT;
        if op == T_EQ {
            if c == m1 {
                return self.cmp(T_LT, o.a, o.b);
            }
            if c.is_zero() {
                return self.cmp(T_EQ, o.a, o.b);
            }
            if c == one {
                return self.cmp(T_LT, o.b, o.a);
            }
            return self.boolean(false);
        }
        let d = if lt {
            c - one
        } else {
            c
        };
        if d < m1 {
            return self.boolean(false);
        }
        if d == m1 {
            return self.cmp(T_LT, o.a, o.b);
        }
        if d.is_zero() {
            return self.cmp(T_LE, o.a, o.b);
        }
        return self.boolean(true);
    }

    pub(package) fn ord(self: &mut Self, a: u32, b: u32, w: u16, sg: bool) u32 {
        return self.make0(T_ORD, a, b, w, sg);
    }

    pub(package) fn not(self: &mut Self, a: u32) u32 {
        let x = self.ts[a as usize];
        if x.op == T_BOOL {
            return self.boolean(x.k_ix == 0);
        }
        if x.op == T_NOT {
            return x.a;
        }
        if x.op == T_LT {
            return self.cmp(T_LE, x.b, x.a);
        }
        if x.op == T_LE {
            return self.cmp(T_LT, x.b, x.a);
        }
        if x.op == T_EQ {
            return self.cmp(T_NE, x.a, x.b);
        }
        if x.op == T_NE {
            return self.cmp(T_EQ, x.a, x.b);
        }
        return self.make0(T_NOT, a, 0, W_BOOL, false);
    }

    pub(package) const fn find_not(self: &Self, a: u32) u32 {
        let x = self.ts[a as usize];
        if x.op == T_BOOL {
            return pick(x.k_ix == 0, self.true_id, self.false_id);
        }
        if x.op == T_NOT {
            return x.a;
        }
        if x.op == T_LT {
            return self.find0(T_LE, x.b, x.a, W_BOOL, false);
        }
        if x.op == T_LE {
            return self.find0(T_LT, x.b, x.a, W_BOOL, false);
        }
        if x.op == T_EQ {
            return self.find0(T_NE, pick(x.a < x.b, x.a, x.b), pick(x.a < x.b, x.b, x.a), W_BOOL, false);
        }
        if x.op == T_NE {
            return self.find0(T_EQ, pick(x.a < x.b, x.a, x.b), pick(x.a < x.b, x.b, x.a), W_BOOL, false);
        }
        return self.find0(T_NOT, a, 0, W_BOOL, false);
    }

    pub(package) fn and(self: &mut Self, a: u32, b: u32) u32 {
        if self.is_true(a) || a == b {
            return b;
        }
        if self.is_true(b) {
            return a;
        }
        if self.is_false(a) || self.is_false(b) {
            return self.boolean(false);
        }
        return self.make0(T_AND, pick(a < b, a, b), pick(a < b, b, a), W_BOOL, false);
    }

    pub(package) fn or(self: &mut Self, a: u32, b: u32) u32 {
        if self.is_false(a) || a == b {
            return b;
        }
        if self.is_false(b) {
            return a;
        }
        if self.is_true(a) || self.is_true(b) {
            return self.boolean(true);
        }
        return self.make0(T_OR, pick(a < b, a, b), pick(a < b, b, a), W_BOOL, false);
    }

    pub(package) fn call(self: &mut Self, key: u64, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        return self.call_s(key, xs.as_slice(), w, sg);
    }

    pub(package) fn call_s(self: &mut Self, key: u64, xs: []u32, w: u16, sg: bool) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len {
            self.args.push(xs[j]);
        }
        return self.make_k(T_CALL, a, xs.len as u32, w, sg, u64_val(key));
    }

    pub(package) fn call_k(self: &mut Self, k: Num, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        return self.call_ks(k, xs.as_slice(), w, sg);
    }

    pub(package) fn call_ks(self: &mut Self, k: Num, xs: []u32, w: u16, sg: bool) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len {
            self.args.push(xs[j]);
        }
        return self.make_k(T_CALL, a, xs.len as u32, w, sg, k);
    }

    pub(package) fn pool(self: &mut Self, op: u8, xs: &Vector<u32>, k: Num) u32 {
        return self.pool_s(op, xs.as_slice(), k);
    }

    pub(package) fn pool_s(self: &mut Self, op: u8, xs: []u32, k: Num) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len {
            self.args.push(xs[j]);
        }
        return self.make_k(op, a, xs.len as u32, W_OTHER, false, k);
    }

    pub(package) fn upd(self: &mut Self, v0: u32, key: u32, x: u32) u32 {
        let xt = self.ref_at(x);
        if xt.op == T_SEL && xt.a == v0 && xt.b == key {
            return v0;
        }
        let mut v = v0;
        let vt = self.ref_at(v);
        if vt.op == T_UPD && self.args[vt.a as usize + 1] == key {
            v = self.args[vt.a as usize];
        }
        let a = self.args.len() as u32;
        self.args.push(v);
        self.args.push(key);
        self.args.push(x);
        return self.make0(T_UPD, a, 3, W_OTHER, false);
    }

    pub(package) const fn find_sel(self: &Self, v: u32, key: u32, w: u16, sg: bool) u32 {
        if unlikely(self.ix_ctrl.len() == 0) {
            return NONE;
        }
        let h = self.key_parts(T_SEL, v, key, w, sg, self.nums.at(0));
        let (hit, _) = self.probe_ix_kix(T_SEL, v, key, w, sg, 0, h);
        return hit;
    }

    pub(package) fn sel(self: &mut Self, v0: u32, key: u32, w: u16, sg: bool) u32 {
        let mut v = v0;
        let tp = self.ts.as_ptr();
        let ap = self.args.as_ptr();
        let kop = unsafe tp[key as usize].op;
        let has_kv = kop == T_INT;
        let kv = if has_kv {
            self.num_at(key)
        } else {
            Num::zero()
        };
        for _s in 0..LIN_MAX {
            let x = unsafe tp[v as usize];
            if x.op == T_AGG && has_kv {
                if !kv.is_negative() && kv < wide(x.b) {
                    return unsafe ap[(x.a + kv.to_i64() as u32) as usize];
                }
            }
            if x.op != T_UPD {
                break;
            }
            let xa = x.a as usize;
            let k2 = unsafe ap[xa + 1];
            if k2 == key {
                return unsafe ap[xa + 2];
            }
            if !has_kv || unsafe tp[k2 as usize].op != T_INT {
                break;
            }
            if kv == self.num_at(k2) {
                return unsafe ap[xa + 2];
            }
            v = unsafe ap[xa];
        }
        return self.make0(T_SEL, v, key, w, sg);
    }

    pub(package) fn range(w: u16, sg: bool) (Num, Num) {
        if sg {
            if w <= 63 {
                let h = 1i64 << (w - 1) as i64;
                return Num::from_i64(0 - h), Num::from_i64(h - 1);
            }
            if w == 64 {
                return cached_range_num(0, true, make_i64_min), cached_range_num(1, false, make_i64_max);
            }
            if w == 128 {
                return cached_range_num(3, true, make_i128_min), cached_range_num(4, false, make_i128_max);
            }
            let h = BigInt::one().shl((w - 1) as usize);
            return Num::from_big(BigInt::zero() - h), Num::from_big(h - BigInt::one());
        }
        if w <= 62 {
            return Num::zero(), Num::from_i64((1i64 << w as i64) - 1);
        }
        if w == 64 {
            return Num::zero(), cached_range_num(2, false, make_u64_max);
        }
        if w < 64 {
            return Num::zero(), u64_val(width_mask(w));
        }
        if w == 128 {
            return Num::zero(), cached_range_num(5, false, make_u128_max);
        }
        return Num::zero(), Num::from_big(BigInt::one().shl(w as usize) - BigInt::one());
    }

    pub(package) fn wrap(v: Num, w: u16, sg: bool) Num {
        if w == 0 {
            return Num::zero();
        }
        if w <= 64 {
            return val_of(bits_of(v, w), w, sg);
        }
        return Num::from_big(wrap_w::<NUM_BITS>(v.to_big(), w, sg));
    }

    pub(package) fn in_type(self: &mut Self, t: u32, w: u16, sg: bool) u32 {
        if w == W_INT {
            return self.boolean(true);
        }
        if w == W_NAT {
            let z = self.int(Num::zero(), w, sg);
            return self.cmp(T_LE, z, t);
        }
        let (lo, hi) = Terms::range(w, sg);
        let l = self.int(lo, w, sg);
        let h = self.int(hi, w, sg);
        let c1 = self.cmp(T_LE, l, t);
        let c2 = self.cmp(T_LE, t, h);
        return self.and(c1, c2);
    }

    pub(package) fn in_range(self: &mut Self, t: u32) u32 {
        let x = self.ts[t as usize];
        return self.in_type(t, x.w, x.sg);
    }

    pub(package) fn clz(self: &mut Self, a: u32, mode: i64, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        let aw = x.w as usize;
        if x.op == T_INT && aw > W_BOOL as usize && !exact_w(x.w) {
            let xk = self.num(&x);
            let mut top: i64 = -1;
            let mut low: i64 = -1;
            for i in 0..aw {
                if xk.bit(i) {
                    top = i as i64;
                    if low < 0 {
                        low = i as i64;
                    }
                }
            }
            let res: i64 = if mode == 1 {
                top + 1
            } else if mode == 2 {
                pick(low < 0, aw as i64, low)
            } else {
                pick(top < 0, aw as i64, aw as i64 - 1 - top)
            };
            return self.int(wide(res), w, sg);
        }
        return self.make_k(T_CLZ, a, 0, w, sg, wide(mode));
    }

    pub(package) fn bounds(self: &Self, t: u32) Option<(Num, Num)> {
        let x = self.ref_at(t);
        if x.w <= W_BOOL {
            return None;
        }
        if x.op == T_CLZ {
            let aw = self.ref_at(x.a).w;
            if aw > W_BOOL && !exact_w(aw) {
                return Some((Num::zero(), wide(aw)));
            }
            return None;
        }
        if x.op == T_ORD {
            return Some((wide(-1), Num::one()));
        }
        if x.op == T_MUL {
            let p = self.ref_at(x.a);
            let q = self.ref_at(x.b);
            if p.w <= W_BOOL || q.w <= W_BOOL || exact_w(p.w) || exact_w(q.w) || p.op == T_MUL || q.op == T_MUL {
                return None;
            }
            let (pl, ph) = Terms::range(p.w, p.sg);
            let (ql, qh) = Terms::range(q.w, q.sg);
            let ends: [Num; 4] = [pl, ph, ql, qh];
            let mut lo = Num::zero();
            let mut hi = Num::zero();
            for j in 0..4 {
                switch ck(ends[j / 2].checked_mul(&ends[2 + j % 2])) {
                    Some(v) => {
                        if j == 0 || v < lo {
                            lo = v;
                        }
                        if j == 0 || hi < v {
                            hi = v;
                        }
                    },
                    None => {
                        return None;
                    },
                }
            }
            return Some((lo, hi));
        }
        if exact_w(x.w) {
            return None;
        }
        let (lo, hi) = Terms::range(x.w, x.sg);
        if !x.sg && (x.op == T_REM || x.op == T_BAND) {
            let y = self.ref_at(x.b);
            if y.op == T_INT && y.k_ix != 0 && !self.num_ref(y).is_negative() {
                let yk = self.num(y);
                let top = if x.op == T_REM {
                    yk - Num::one()
                } else {
                    yk
                };
                return Some((lo, top));
            }
        }
        return Some((lo, hi));
    }

    pub(package) fn low(self: &Self, t: u32) Option<Num> {
        if self.ref_at(t).w == W_NAT && self.nat_valued(t, 0) {
            return Some(Num::zero());
        }
        return switch self.bounds(t) {
            Some((l, _h)) => Some(l),
            None => None,
        };
    }

    /// Reports whether `nat` term `t` is unconditionally `>= 0` by construction (not path-dependent).
    /// An operation typed `nat` over `int` is excluded because `x as nat` retains `x`, whose `x >= 0`
    /// proof may hold only on another branch.
    pub(package) fn nat_valued(self: &Self, t: u32, depth: u32) bool {
        let x = self.ref_at(t);
        if x.op == T_INT {
            return !self.num_ref(x).is_negative();
        }
        if x.w == W_NAT && (x.op == T_VAR || x.op == T_CALL || x.op == T_SEL || x.op == T_LOAD) {
            return true;
        }
        if depth >= 4 || x.op != T_MUL && x.op != T_DIV && x.op != T_REM {
            return false;
        }
        for side in 0..2u32 {
            let u = pick(side == 0, x.a, x.b);
            let ut = self.ref_at(u);
            let fixed = !exact_w(ut.w) && ut.w > W_BOOL && !ut.sg;
            if !fixed && !(ut.w == W_NAT && self.nat_valued(u, depth + 1)) && !(ut.op == T_INT && !self.num_ref(ut).is_negative()) {
                return false;
            }
        }
        return true;
    }

    pub(package) fn atom_bounds(self: &Self, t: u32) (Option<Num>, Option<Num>) {
        let lo_nat = self.ref_at(t).w == W_NAT && self.nat_valued(t, 0);
        if let Some((l, h)) = self.bounds(t) {
            return Some(
                if lo_nat {
                    Num::zero()
                } else {
                    l
                },
            ), Some(h);
        }
        let lo: Option<Num> = if lo_nat {
            Some(Num::zero())
        } else {
            None
        };
        return lo, None;
    }

    pub(package) fn high(self: &Self, t: u32) Option<Num> {
        return switch self.bounds(t) {
            Some((_l, h)) => Some(h),
            None => None,
        };
    }

    pub(package) fn operands(self: &Self, t: u32, out: &mut Vector<u32>) {
        out.clear();
        self.push_ops(t, out);
    }

    @always_inline
    pub(package) fn push_ops(self: &Self, t: u32, out: &mut Vector<u32>) {
        const LEAF_OP_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
        let x = self.ref_at(t);
        let op = x.op;
        if unlikely(pooled(op)) {
            self.push_ops_pooled(x.a, x.b, out);
            return;
        }
        if (LEAF_OP_MASK >> (op & 63) as u64 & 1u64) != 0 {
            return;
        }
        out.push(x.a);
        if !unary_op(op) {
            out.push(x.b);
        }
    }

    @noinline
    fn push_ops_pooled(self: &Self, a: u32, b: u32, out: &mut Vector<u32>) {
        let nb = b as usize;
        if nb != 0 {
            out.reserve(nb);
            let ap = self.args.as_slice();
            let s = a as usize;
            if likely(s <= ap.len() && ap.len() - s >= nb) {
                let sub = ap[s..s + nb];
                for j in 0..nb {
                    out.push(sub[j]);
                }
            }
        }
    }
}

pub(package) fn lin_form(
    tm: &Terms,
    t: u32,
    c: Num,
    k: &mut Num,
    out: &mut Vector<LinTerm>,
    stack: &mut Vector<LinTerm>,
) bool {
    let x0 = tm.ref_at(t);
    let op0 = x0.op;
    if op0 == T_INT {
        return add_product(k, c, tm.num(x0));
    }
    if op0 != T_ADD && op0 != T_SUB && op0 != T_NEG && !(op0 == T_MUL && (tm.ref_at(x0.a).op == T_INT || tm.ref_at(x0.b).op == T_INT)) {
        out.push(LinTerm { c: c, atom: t });
        return true;
    }
    if tm.lf[t as usize] as u32 != NONE {
        return tm.scaled(t, c, k, out);
    }
    stack.clear_copy();
    stack.push(LinTerm { c: c, atom: t });
    for _s in 0..LIN_MAX {
        if stack.len() == 0 {
            return true;
        }
        let e = stack.pop().unwrap();
        let x = tm.ref_at(e.atom);
        let xop = x.op;
        if xop == T_INT {
            if !add_product(k, e.c, tm.num(x)) {
                return false;
            }
        } else if xop != T_ADD && xop != T_SUB && xop != T_NEG && xop != T_MUL {
            out.push(e);
        } else if tm.lf[e.atom as usize] as u32 != NONE {
            if !tm.scaled(e.atom, e.c, k, out) {
                return false;
            }
        } else if xop == T_ADD || xop == T_SUB {
            stack.push(LinTerm { c: e.c, atom: x.a });
            let cb = if xop == T_ADD {
                Some(e.c)
            } else {
                ck(Num::zero().checked_sub(&e.c))
            };
            switch cb {
                Some(v) => stack.push(LinTerm { c: v, atom: x.b }),
                None => {
                    return false;
                },
            }
        } else if x.op == T_NEG {
            switch ck(Num::zero().checked_sub(&e.c)) {
                Some(v) => stack.push(LinTerm { c: v, atom: x.a }),
                None => {
                    return false;
                },
            }
        } else if x.op == T_MUL && (tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT) {
            let (kc, other) = if tm.ref_at(x.a).op == T_INT {
                (tm.num_at(x.a), x.b)
            } else {
                (tm.num_at(x.b), x.a)
            };
            switch scale(e.c, kc) {
                Some(v) => stack.push(LinTerm { c: v, atom: other }),
                None => {
                    return false;
                },
            }
        } else {
            out.push(e);
        }
    }
    return false;
}
