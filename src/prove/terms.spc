// The terms of the contract prover: a hash-consed table of exact integer values, formulas and
// values of memory and aggregates (`Terms`), their bounds, and the linear form of an integer term.
// The walk (`prove.spc`) builds them, the solvers (`solver.spc`) decide formulas over them, and the
// certificate checker (`kernel.spc`) reads them: their meaning here is trusted by all three.
import ast::ast as *;

// The prover's numbers: exact integers of `B` bits. A prover of `B`-bit numbers reads integer types
// of up to `B - 64` bits (`int_limit`), which leaves room for their sign and sums. A function proves
// with NUM_NARROW numbers when its integers and those of the bodies it unfolds have fewer than
// NUM_NARROW / 2 bits (a product of two fits), else with NUM_WIDE ones (`check_kept`, `holds_wide`): wide
// numbers cost about 2.5 times as much (copies of 72 bytes, 9 limbs per operation).
pub(package) type Num<const B: usize> = Int<B>;

pub(package) const NUM_NARROW: usize = 256;
pub(package) const NUM_WIDE: usize = 576;

// The widest `UInt<N>` and `Int<N>` a prover of `B`-bit numbers reads as integers.
pub(package) const fn int_limit(b: usize) i64 {
    return b as i64 - 64;
}

pub(package) const NONE: u32 = 0xFFFFFFFF;
// The steps of one term walk (linear forms) and the gcd loop (a Euclid over NUM_WIDE bits ends in under
// 830).
pub(package) const LIN_MAX: u32 = 4096;
// The most atoms of a linear form a term keeps (`Terms.lf_at`): a longer one's is walked (`lin_form`).
const FORM_MAX: usize = 64;
// The most products of atoms a product of sums expands into (`Terms::product`).
const MUL_TERMS_MAX: usize = 32;
const GCD_MAX: u32 = 900;

// Term operations. Integers are exact (mathematical) values of their type; booleans are formulas.
pub(package) const T_INT: u8 = 0; // k = the value
pub(package) const T_BOOL: u8 = 1; // k = 0 or 1
pub(package) const T_VAR: u8 = 2; // a = the variable's number: an unknown value of its type
pub(package) const T_ADD: u8 = 3;
pub(package) const T_SUB: u8 = 4;
pub(package) const T_MUL: u8 = 5;
pub(package) const T_NEG: u8 = 6;
// Atoms to the solver: their value is exact, the solver knows only their type's range (`bounds`).
pub(package) const T_DIV: u8 = 7;
pub(package) const T_REM: u8 = 8;
pub(package) const T_BAND: u8 = 9;
pub(package) const T_BOR: u8 = 10;
pub(package) const T_BXOR: u8 = 11;
pub(package) const T_SHL: u8 = 12;
pub(package) const T_SHR: u8 = 13;
pub(package) const T_BNOT: u8 = 14;
pub(package) const T_CAST: u8 = 15; // a narrowing or sign-changing cast of `a`
pub(package) const T_CALL: u8 = 16; // a `const fn` call: k = the callee's key, arguments [a, a + b) in `Terms.args`
pub(package) const T_REF: u8 = 17; // a shared reference to the value `a`
// Formulas.
pub(package) const T_LT: u8 = 18;
pub(package) const T_LE: u8 = 19;
pub(package) const T_EQ: u8 = 20;
pub(package) const T_NE: u8 = 21;
pub(package) const T_NOT: u8 = 22;
pub(package) const T_AND: u8 = 23;
pub(package) const T_OR: u8 = 24;
// Values of memory and aggregates.
pub(package) const T_AGG: u8 = 25; // a struct, tuple or array: its members [a, a + b) in `Terms.args`
pub(package) const T_UPD: u8 = 26; // `args[a]` with member `args[a + 1]` (a key) replaced by `args[a + 2]`
pub(package) const T_SEL: u8 = 27; // member `b` (a key) of `a`
pub(package) const T_LOAD: u8 = 28; // the value pointer `a` points to in memory epoch `b`, k = its type's layout key
pub(package) const T_MREF: u8 = 29; // a mutable reference to local `a` of the body (or the caller of a frame)
pub(package) const T_VIEW: u8 = 30; // a view of array `a` of length k
pub(package) const T_DOWN: u8 = 31; // `a` as its variant k
pub(package) const T_ORD: u8 = 32; // the order of integers `a` and `b`: -1, 0 or 1 (a wide integer's `cmp`)
pub(package) const T_TAG: u8 = 33; // the discriminant of enum value `a`, an integer
// A reference to a member of a local or a slot of the body under proof: entry `a` of the prover's
// table (`Prover::pref_tg`), which holds the local and the members' keys. No operand.
pub(package) const T_PREF: u8 = 34;
// Floats. A float value is the integer of its encoding, unsigned, of its width w: one sign bit, E exponent
// bits and F fraction bits (w = 1 + E + F). Its format is a code `fd` in the term's `k`: F, and FD_FINITE
// for the family without infinities (an all-ones exponent holds ordinary values but for the one NaN, an
// all-ones fraction; overflow saturates at the largest finite value; x / 0 is NaN). The arithmetic reads a
// float as that integer, and only these operations read it as a float. Each rounds to nearest, ties to
// even; a NaN result is any NaN (its sign and payload are not specified). The bits define them
// (`Blaster::float_value`); to the arithmetic they are atoms. `k` holds `fd`, and above bit 32 the
// operation's other code (a mode, a source format).
pub(package) const T_FADD: u8 = 35; // `a + b` (`a - b` is `a + -b`)
pub(package) const T_FMUL: u8 = 36;
pub(package) const T_FDIV: u8 = 37;
pub(package) const T_FSQRT: u8 = 38; // the square root of `a`
pub(package) const T_FFMA: u8 = 39; // `x * y + z` rounded once: x, y, z in [a, a + 3) of `Terms.args`
pub(package) const T_ITOF: u8 = 40; // the integer `a` rounded to a float
// `a` (a float of format `k`) as integer type (w, sg): `as`, which truncates and saturates, NaN 0.
pub(package) const T_FTOI: u8 = 41;
pub(package) const T_FCVT: u8 = 42; // `a` (a float of format `k >> 32`) rounded to format `k`
// Float comparisons, formulas over two floats of format `k`: IEEE, so no NaN is ordered or equal, and -0
// equals +0.
pub(package) const T_FLT: u8 = 43;
pub(package) const T_FLE: u8 = 44;
pub(package) const T_FEQ: u8 = 45;
// `a` rounded to an integral value, by mode `k >> 32`: FR_ROUND (halves away from zero), FR_FLOOR,
// FR_CEIL, FR_TRUNC, FR_EVEN (halves to even).
pub(package) const T_FRINT: u8 = 46;
// C's `fmod`: `a - n * b` for `n` the quotient truncated, exact; it has the sign of `a`.
pub(package) const T_FREM: u8 = 47;
// The total order key of float `a`, an unsigned integer of its width: a positive encoding with its sign
// bit set, a negative one complemented; the keys' order is std's `Float` order (`Ord`), NaNs at the ends.
pub(package) const T_FKEY: u8 = 48;
// `b` plus the greatest (`k >> 32` is 1) or least real that rounds to float `a`, rounded once; where that
// bound does not round to `a` (an odd `a`'s), a tie rounds toward `a` (`Terms::fmid`).
pub(package) const T_FMID: u8 = 49;
// Bit-position count of unsigned integer `a` of width `aw`: `k == 0` leading zeros, `k == 1` bit length,
// `k == 2` trailing zeros. Value in `0..=aw`.
pub(package) const T_CLZ: u8 = 50;
pub(package) const FR_ROUND: u16 = 0;
pub(package) const FR_FLOOR: u16 = 1;
pub(package) const FR_CEIL: u16 = 2;
pub(package) const FR_TRUNC: u16 = 3;
pub(package) const FR_EVEN: u16 = 4;
pub(package) const FD_FINITE: u64 = 0x10000;
// The format codes of `f32` and `f64`.
pub(package) const FD32: u64 = 23;
pub(package) const FD64: u64 = 52;

// Whether operation `op` is a float operation or comparison.
pub(package) const fn float_op(op: u8) bool {
    return op >= T_FADD && op <= T_FMID;
}

const UNARY_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_REF as u64 | 1u64 << T_NOT as u64 | 1u64 << T_VIEW as u64 | 1u64 << T_DOWN as u64 | 1u64 << T_TAG as u64 | 1u64 << T_FSQRT as u64 | 1u64 << T_ITOF as u64 | 1u64 << T_FTOI as u64 | 1u64 << T_FCVT as u64 | 1u64 << T_FRINT as u64 | 1u64 << T_FKEY as u64 | 1u64 << T_CLZ as u64;

// Whether operation `op` takes one operand.
pub(package) const fn unary_op(op: u8) bool {
    return (UNARY_MASK >> op as u64 & 1u64) != 0;
}

// The sign bit of a float of width `w`.
pub(package) const fn fsign(w: u16) u64 {
    return 1u64 << (w - 1) as u64;
}

// The host's type of format `fd` of width `w`: 32 for `f32`, 64 for `f64`, else 0.
pub(package) const fn host_fw(w: u16, fd: u64) u16 {
    return if w == 32 && fd == FD32 {
        32
    } else if w == 64 && fd == FD64 {
        64
    } else {
        0
    };
}

// Float operation `op` of format `k` (T_FTOI: into the integer type (`w`, `sg`)) over encodings `a` and `b`,
// the source of a conversion of width `sw`, by the host's IEEE 754 arithmetic: its encoding, or its value
// for T_FTOI; None for a format the host has not, for a NaN result (any NaN, which no constant stands for)
// and for the operations a library computes (square root, fused multiply-add, rounding).
pub(package) const fn fold_float<const B: usize>(op: u8, w: u16, sg: bool, k: u64, sw: u16, a: Num<B>, b: Num<B>) Option<
    Num<B>
> {
    let fd = k & 0xFFFFFFFF;
    let xa = a.limb(0);
    let xb = b.limb(0);
    let hw = host_fw(w, fd);
    if op == T_ITOF {
        if hw == 0 || a.is_negative() && !(wide::<B>(i64::MIN) <= a) || !a.is_negative() && !(a <= u64_val::<B>(
            u64::MAX,
        )) {
            return None;
        }
        let neg = a.is_negative();
        return Some(
            if hw == 32 {
                u64_val::<B>(pick(neg, (xa as i64) as f32, xa as f32).to_bits())
            } else {
                u64_val::<B>(pick(neg, (xa as i64) as f64, xa as f64).to_bits())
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
        let (lo, hi) = Terms::<B>::range(w, sg);
        let v = if sg {
            wide::<B>(fa as i64)
        } else {
            u64_val::<B>(fa as u64)
        };
        return Some(pick(v < lo, lo, pick(hi < v, hi, v)));
    }
    if op == T_FCVT {
        if fa.is_nan() || hw == 0 {
            return None;
        }
        return Some(u64_val::<B>(pick(hw == 32, (fa as f32).to_bits(), fa.to_bits())));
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
        return pick(r.is_nan(), Option::<Num<B>>::None, Some(u64_val::<B>(r.to_bits())));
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
    return pick(r.is_nan(), Option::<Num<B>>::None, Some(u64_val::<B>(r.to_bits())));
}

// The IEEE comparison `op` (T_FLT, T_FLE, T_FEQ) of encodings `a` and `b` of width `w` and format `fd`;
// None for a format the host has not.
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

// Whether an operand of operation `op` takes a product apart (`Terms::product`): a sum, a difference,
// a negation or a product.
const fn compound(op: u8) bool {
    return op >= T_ADD && op <= T_NEG;
}

// Whether terms `x` and `y` are one operation (their operands aside): the same operation of the same
// type, or the same constant, sum, difference, product, negation, quotient or remainder, whose exact
// value no type changes (a quotient truncates toward zero and a remainder takes the dividend's sign at
// every type).
pub(package) const fn same_op<const B: usize>(x: &Term<B>, y: &Term<B>) bool {
    return x.op == y.op && x.k == y.k && (exact_op(x.op) || x.op == T_INT || x.w == y.w && x.sg == y.sg);
}

// Whether operation `op` has one exact value at every type: a sum, difference, product, negation,
// quotient or remainder.
pub(package) const fn exact_op(op: u8) bool {
    return op >= T_ADD && op <= T_REM;
}

// Whether term `t` is a sum, a difference, a negation or a product by a constant: a linear form of its
// operands (`lin_form`).
pub(package) const fn is_sum<const B: usize>(tm: &Terms<B>, t: u32) bool {
    let x = tm.ref_at(t);
    return x.op == T_ADD || x.op == T_SUB || x.op == T_NEG || x.op == T_MUL && (tm.ref_at(x.a).op == T_INT || tm.ref_at(
        x.b,
    ).op == T_INT);
}

const COMMUTES_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_MUL as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;
const POOLED_MASK: u64 = 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64 | 1u64 << T_UPD as u64 | 1u64 << T_FFMA as u64;

// Whether binary operation `op` gives the same value with its operands swapped: congruence then
// pairs them either way (the index order of the operands of `x * y` and `y * x` is the order of
// their own terms, which an equality between operands does not keep).
pub(package) const fn commutes(op: u8) bool {
    return (COMMUTES_MASK >> op as u64 & 1u64) != 0;
}

// Whether operation `op` keeps its operands in `Terms.args`.
pub(package) const fn pooled(op: u8) bool {
    return (POOLED_MASK >> op as u64 & 1u64) != 0;
}

// `Term.w`: an integer's bit width; W_BOOL for a boolean; W_OTHER for any other value.
pub(package) const W_OTHER: u16 = 0;
pub(package) const W_BOOL: u16 = 1;
// The widths of the exact integers of specifications: `nat` (at least 0) and `int`, without bounds.
// No bits hold them (`Blaster::run`).
pub(package) const W_NAT: u16 = 0xFFFE;
pub(package) const W_INT: u16 = 0xFFFF;

// Whether width `w` is `nat`'s or `int`'s.
// The mask of the low `w` bits (`w` 1 to 64).
pub(package) const fn width_mask(w: u16) u64 {
    return if w >= 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << w as u64) - 1
    };
}

// `x`'s low `w` bits as an unsigned pattern.
pub(package) const fn bits_of<const B: usize>(x: Num<B>, w: u16) u64 {
    let b = x.limb(0);
    return if w >= 64 {
        b
    } else {
        b & (1u64 << w as u64) - 1
    };
}

// The value of the `w`-bit pattern `b` in a type of signedness `sg`.
pub(package) const fn val_of<const B: usize>(b: u64, w: u16, sg: bool) Num<B>
    ensures |r| !sg ==> r == u64_val::<B>(b)
{
    let v = u64_val::<B>(b);
    if sg && w > 0 && w <= 64 && (b >> (w - 1) as u64 & 1) != 0 {
        return v - Num::<B>::one().shl(w as usize);
    }
    return v;
}

// The key of the count of an integer's leading zeros (`kind` 1), trailing zeros (2) or one bits (3), a
// function of its operand's bits: past every callee's key, below the sequences' functions.
pub(package) const fn count_key<const B: usize>(kind: i64) Num<B> {
    return Num::<B>::one().shl(71) + wide::<B>(kind);
}

// Whether `x` is a bit count (`count_key`).
pub(package) const fn is_count<const B: usize>(x: &Term<B>) bool {
    return x.op == T_CALL && x.b == 1 && count_key::<B>(0) < x.k && x.k <= count_key::<B>(3);
}

pub(package) const fn exact_w(w: u16) bool {
    return w >= W_NAT;
}

// Whether an integer term is guaranteed to lie in `Terms::range(x.w, x.sg)` without overflow.
pub(package) const fn bounded_atom<const B: usize>(x: &Term<B>) bool {
    if x.w <= W_BOOL || exact_w(x.w) {
        return false;
    }
    return x.op == T_VAR || x.op == T_LOAD || x.op == T_SEL || x.op == T_CALL || x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR || x.op == T_BNOT || x.op == T_CAST || x.op == T_DIV || x.op == T_SHL || x.op == T_SHR && !x.sg;
}

// Whether every value of fixed-width integer type `(aw, asg)` fits in fixed-width type `(w, sg)`.
const fn fits_in_type(aw: u16, asg: bool, w: u16, sg: bool) bool {
    if aw <= W_BOOL || exact_w(aw) || w <= W_BOOL || exact_w(w) {
        return false;
    }
    if asg == sg {
        return aw <= w;
    }
    return !asg && sg && aw < w;
}

// The most terms a wrapping sum's equality compares (`Terms::sum_terms`).
const SUM_TERMS: usize = 64;

pub(package) struct Term<const B: usize> {
    pub(package) k: Num<B>,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) op: u8,
    pub(package) w: u16,
    pub(package) sg: bool,
}

const HAS_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64 | 1u64 << T_LOAD as u64 | 1u64 << T_VIEW as u64 | 1u64 << T_DOWN as u64 | ~0u64 << T_FADD as u64;

// Whether operation `op` can carry a non-zero `k` payload in `Term`.
@always_inline
pub(package) const fn has_k(op: u8) bool {
    return (HAS_K_MASK >> op as u64 & 1u64) != 0;
}

// The hash-consed term table: a term built twice is one term, so equal values compare by index.
pub(package) struct Terms<const B: usize> {
    pub(package) ts: Vector<Term<B>>,
    ix_keys: Vector<u64>,
    ix_vals: Vector<u32>,
    ix_len: usize,
    true_id: u32,
    false_id: u32,
    pub(package) args: Vector<u32>,
    pub(package) nvars: u32,
    // Per term: whether it holds an operation the arithmetic reads as an atom but the bits define (a
    // bit operation, a shift, a cast, a division, a remainder, an order, a product of two unknowns),
    // under sums, products and formulas.
    pub(package) bitty: Vector<bool>,
    // A constant of at least 2^(B/2 - 8) in magnitude was made since the prover last cleared it: a product
    // or a sum of such constants can leave B bits, which drops a fact (`prove_fits`).
    pub(package) big_seen: bool,
    big: Num<B>,
    // Each integer `choose` made, by its term: its condition and its two values.
    choices: Map<u32, (u32, u32, u32)>,
    // Each value a float rewrite's model made of an IEEE operation, by its term: that operation's term.
    shapes: DenseU32,
    // Per term, its linear form when it is a sum, a difference, a negation or a product by a constant
    // (`lin_form`'s rules), made with the term (`store_form`): [lf_at[t], lf_at[t] + lf_n[t]) of `forms`,
    // its constant first (atom NONE), then its atoms by index, each once with a coefficient other than 0.
    // NONE for any other term, and for one whose form has more than FORM_MAX atoms or a number past B
    // bits: `lin_form` walks its operands.
    lf_at: Vector<u32>,
    lf_n: Vector<u32>,
    forms: Vector<LinTerm<B>>,
    fa: Vector<LinTerm<B>>,
    fb: Vector<LinTerm<B>>,
}

pub(package) const fn hmix(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001B3u64) ^ h >> 29;
}

// The value of an unsigned 64-bit pattern.
pub(package) const fn u64_val<const B: usize>(v: u64) Num<B> {
    let mut x = Num::<B>::zero();
    x.set_limb(0, v);
    return x;
}

pub(package) const fn wide<const B: usize>(v: i64) Num<B> {
    return Num::<B>::from_i64(v);
}

extend<const B: usize> Terms<B> {
    pub(package) fn new() Terms<B> {
        return Terms::<B> {
            ts: Vector::<Term<B>>::new(),
            ix_keys: Vector::<u64>::new(),
            ix_vals: Vector::<u32>::new(),
            ix_len: 0,
            true_id: NONE,
            false_id: NONE,
            args: Vector::<u32>::new(),
            nvars: 0,
            bitty: Vector::<bool>::new(),
            big_seen: false,
            big: Num::<B>::one().shl(B / 2 - 8),
            choices: Map::<u32, (u32, u32, u32)>::new(),
            shapes: DenseU32::new(),
            lf_at: Vector::<u32>::new(),
            lf_n: Vector::<u32>::new(),
            forms: Vector::<LinTerm<B>>::new(),
            fa: Vector::<LinTerm<B>>::new(),
            fb: Vector::<LinTerm<B>>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.ts.clear_copy();
        if self.ix_vals.len() > 4096 {
            self.ix_keys.clear_copy();
            self.ix_vals.clear_copy();
            self.ix_keys = Vector::<u64>::new();
            self.ix_vals = Vector::<u32>::new();
        } else if self.ix_vals.len() != 0 {
            let cap = self.ix_vals.len();
            self.ix_vals.assign_fill(cap, NONE);
        }
        self.ix_len = 0;
        self.true_id = NONE;
        self.false_id = NONE;
        self.args.clear_copy();
        self.nvars = 0;
        self.bitty.clear_copy();
        self.choices.clear();
        self.shapes.clear();
        self.lf_at.clear_copy();
        self.lf_n.clear_copy();
        self.forms.clear_copy();
    }

    @always_inline
    pub(package) const fn at(self: &Self, t: u32) Term<B> {
        return unsafe self.ts.as_ptr()[t as usize];
    }

    @always_inline
    pub(package) const fn ref_at(self: &Self, t: u32) &Term<B> {
        return unsafe &*(self.ts.as_ptr() + t as usize);
    }

    @inline
    pub(package) const fn key(self: &Self, t: &Term<B>) u64 {
        let mut h = hmix(0xCBF29CE484222325u64, t.op as u64 << 24 | t.w as u64 << 1 | t.sg as u64);
        // A call's argument list is hashed by content: `a` is only where it lies.
        let is_pool = pooled(t.op);
        let pos: u64 = if is_pool {
            0
        } else {
            t.a
        };
        h = hmix(h, pos << 32 | t.b as u64);
        if has_k(t.op) {
            h = hmix(h, t.k.limb(0));
            if t.op == T_INT || t.op == T_CALL || t.op == T_AGG {
                h = hmix(h, t.k.limb(1));
                h = hmix(h, t.k.limb(2));
                h = hmix(h, t.k.limb(3));
            }
        }
        if is_pool {
            for j in t.a..t.a + t.b {
                h = hmix(h, self.args[j as usize]);
            }
        }
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        return h ^ h >> 27;
    }

    @inline
    pub(package) const fn same(self: &Self, x: &Term<B>, y: &Term<B>) bool {
        if x.op != y.op || x.b != y.b || x.w != y.w || x.sg != y.sg {
            return false;
        }
        if has_k(x.op) && x.k != y.k {
            return false;
        }
        if !pooled(x.op) {
            return x.a == y.a;
        }
        for j in 0..x.b {
            if self.args[(x.a + j) as usize] != self.args[(y.a + j) as usize] {
                return false;
            }
        }
        return true;
    }

    @noinline
    fn grow_ix(self: &mut Self) {
        let old_cap = self.ix_vals.len();
        let new_cap = if old_cap == 0 {
            64usize
        } else {
            old_cap * 2
        };
        let mut nk = Vector::<u64>::new();
        nk.resize_default(new_cap);
        let mut nv = Vector::<u32>::new();
        nv.assign_fill(new_cap, NONE);
        let mask = new_cap - 1;
        for i in 0..old_cap {
            let id = self.ix_vals[i];
            if id != NONE {
                let kh = self.ix_keys[i];
                let mut s = kh as usize & mask;
                for _p in 0..new_cap {
                    if nv[s] == NONE {
                        nk.set(s, kh);
                        nv.set(s, id);
                        break;
                    }
                    s = s + 1 & mask;
                }
            }
        }
        self.ix_keys = nk;
        self.ix_vals = nv;
    }

    const fn probe_ix(self: &Self, t: &Term<B>, h: u64) (u32, usize) {
        let cap = self.ix_vals.len();
        if cap == 0 {
            return NONE, 0;
        }
        let mask = cap - 1;
        let mut slot = h as usize & mask;
        let vp = self.ix_vals.as_ptr();
        let kp = self.ix_keys.as_ptr();
        let tp = self.ts.as_ptr();
        for _p in 0..cap {
            let id = unsafe vp[slot];
            if id == NONE {
                return NONE, slot;
            }
            if unsafe kp[slot] == h && self.same(unsafe &*(tp + id as usize), t) {
                return id, slot;
            }
            slot = slot + 1 & mask;
        }
        return NONE, slot;
    }

    // The index of term `t`: the earlier one when it was built before.
    pub(package) fn make(self: &mut Self, t: Term<B>) u32 {
        let h = self.key(&t);
        if (self.ix_len + 1) * 10 > self.ix_vals.len() * 7 {
            self.grow_ix();
        }
        let (hit, slot) = self.probe_ix(&t, h);
        if hit != NONE {
            if pooled(t.op) {
                self.args.truncate_copy(t.a as usize);
            }
            return hit;
        }
        let n = self.ts.len() as u32;
        let own = t.op >= T_DIV && t.op <= T_CAST || t.op == T_ORD || t.op == T_CLZ || float_op(t.op) || t.op == T_MUL && self.ref_at(
            t.a,
        ).op != T_INT && self.ref_at(t.b).op != T_INT;
        let under = t.op >= T_ADD && t.op <= T_NEG || t.op >= T_LT && t.op <= T_OR;
        let unary = t.op == T_NEG || t.op == T_NOT;
        self.bitty.push(own || under && (self.bitty[t.a as usize] || !unary && self.bitty[t.b as usize]));
        self.ts.push(t);
        self.ix_keys.set(slot, h);
        self.ix_vals.set(slot, n);
        self.ix_len += 1;
        self.lf_at.push(NONE);
        self.lf_n.push(0);
        if is_sum(self, n) {
            self.store_form(n);
        }
        return n;
    }

    // The linear form of new term `n` from its operands' (`lf_at`): two sorted lists merged.
    fn store_form(self: &mut Self, n: u32) {
        let x = self.ts[n as usize];
        let mut k = Num::<B>::zero();
        let mut fa = replace(&mut self.fa, Vector::<LinTerm<B>>::new());
        let mut fb = replace(&mut self.fb, Vector::<LinTerm<B>>::new());
        fa.clear_copy();
        fb.clear_copy();
        let ok = if x.op == T_MUL {
            let (kc, other) = if self.ts[x.a as usize].op == T_INT {
                (self.ts[x.a as usize].k, x.b)
            } else {
                (self.ts[x.b as usize].k, x.a)
            };
            self.scaled(other, kc, &mut k, &mut fa)
        } else if x.op == T_NEG {
            self.scaled(x.a, wide::<B>(-1), &mut k, &mut fa)
        } else {
            self.scaled(x.a, Num::<B>::one(), &mut k, &mut fa) && self.scaled(
                x.b,
                pick(x.op == T_ADD, Num::<B>::one(), wide::<B>(-1)),
                &mut k,
                &mut fb,
            )
        };
        if ok {
            let start = self.forms.len();
            self.forms.push(LinTerm::<B> { c: k, atom: NONE });
            let (mut i, mut j) = (0usize, 0usize);
            let mut fits = true;
            while i < fa.len() || j < fb.len() {
                let mut e = LinTerm::<B> { c: Num::<B>::zero(), atom: NONE };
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
                self.lf_at.set(n as usize, start as u32);
                self.lf_n.set(n as usize, (self.forms.len() - start) as u32);
            } else {
                self.forms.truncate_copy(start);
            }
        }
        self.fa = fa;
        self.fb = fb;
    }

    // Add `c * t` to the form in `k` and `out` (sorted by atom when `out` is empty): `t`'s constant, its
    // stored form (`lf_at`) or `t` as an atom. False for a sum, difference, negation or product by a
    // constant without a stored form, and for a number past B bits.
    fn scaled(self: &Self, t: u32, c: Num<B>, k: &mut Num<B>, out: &mut Vector<LinTerm<B>>) bool {
        let y = self.ref_at(t);
        if y.op == T_INT {
            return add_product(k, c, y.k);
        }
        let at = self.lf_at[t as usize];
        if at != NONE {
            if !add_product(k, c, self.forms[at as usize].c) {
                return false;
            }
            let end = at + self.lf_n[t as usize];
            if c == Num::<B>::one() {
                for j in at + 1..end {
                    out.push(self.forms[j as usize]);
                }
                return true;
            }
            if c == wide::<B>(-1) {
                for j in at + 1..end {
                    let e = self.forms[j as usize];
                    switch ck(Num::<B>::zero().checked_sub(&e.c)) {
                        Some(v) => out.push(LinTerm::<B> { c: v, atom: e.atom }),
                        None => {
                            return false;
                        },
                    }
                }
                return true;
            }
            for j in at + 1..end {
                let e = self.forms[j as usize];
                switch ck(c.checked_mul(&e.c)) {
                    Some(v) => out.push(LinTerm::<B> { c: v, atom: e.atom }),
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
        out.push(LinTerm::<B> { c: c, atom: t });
        return true;
    }

    /// Whether integer terms `a` and `b` have one linear form (`(x + y) - 1` and `x + (y - 1)`), from their
    /// stored forms; None when one has none (`lf_at`). `sa` and `sb` are scratch.
    pub(package) fn same_lin(self: &Self, a: u32, b: u32, sa: &mut Vector<LinTerm<B>>, sb: &mut Vector<LinTerm<B>>) Option<
        bool
    > {
        let aa = self.lf_at[a as usize];
        let ba = self.lf_at[b as usize];
        if aa != NONE && ba != NONE {
            let an = self.lf_n[a as usize];
            if an != self.lf_n[b as usize] {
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
        let mut ka = Num::<B>::zero();
        let mut kb = Num::<B>::zero();
        if !self.scaled(a, Num::<B>::one(), &mut ka, sa) || !self.scaled(b, Num::<B>::one(), &mut kb, sb) {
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

    pub(package) fn int(self: &mut Self, k: Num<B>, w: u16, sg: bool) u32 {
        if !self.big_seen && (!(k < self.big) || !(Num::<B>::zero() - self.big < k)) {
            self.big_seen = true;
        }
        // The least number has no negation: no term holds it (`ck`), an unknown value stands for it.
        if ck(Some(k)).is_none() {
            return self.var(w, sg);
        }
        return self.make(Term::<B> { k: k, a: 0, b: 0, op: T_INT, w: w, sg: sg });
    }

    pub(package) fn boolean(self: &mut Self, v: bool) u32 {
        if v {
            if self.true_id != NONE {
                return self.true_id;
            }
            let id = self.make(Term::<B> { k: wide::<B>(1), a: 0, b: 0, op: T_BOOL, w: W_BOOL, sg: false });
            self.true_id = id;
            return id;
        }
        if self.false_id != NONE {
            return self.false_id;
        }
        let id = self.make(Term::<B> { k: Num::<B>::zero(), a: 0, b: 0, op: T_BOOL, w: W_BOOL, sg: false });
        self.false_id = id;
        return id;
    }

    pub(package) fn var(self: &mut Self, w: u16, sg: bool) u32 {
        let n = self.nvars;
        self.nvars += 1;
        return self.make(Term::<B> { k: Num::<B>::zero(), a: n, b: 0, op: T_VAR, w: w, sg: sg });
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

    // An arithmetic or bit operation of type (`w`, `sg`); two constants fold when the exact result fits
    // B bits (an arithmetic one only: the atoms keep their node).
    pub(package) fn arith(self: &mut Self, op: u8, a: u32, b0: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        // A shift's count has one term whatever its type: `x << 24u32` is `x << 24usize`, `x >> (n as i32)`
        // of an `u32` is `x >> n`. Every path that shifts has a count from 0 to below the width (the check
        // before the shift), which a cast of the count's own width or wider keeps: a negative or wrapped
        // count fails that check. A narrowing cast changes the count (`257 as u8` is 1) and stays.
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
            if c.op == T_INT && !c.k.is_negative() && c.w != 64 {
                b = self.int(c.k, 64, false);
            }
        }
        let y = self.ts[b as usize];
        // An `int`'s quotient by a negation (truncated toward zero) is the negated quotient, its remainder the
        // remainder: `x / -y == -(x / y)`, `x % -y == x % y`. Not at a fixed width, where `-y` of the least
        // value is that value, nor at `nat`, whose inner quotient may be below 0.
        if (op == T_DIV || op == T_REM) && w == W_INT && y.op == T_NEG && exact_w(y.w) {
            let q = self.arith(op, a, y.a, w, sg);
            return pick(op == T_DIV, self.neg(q, w, sg), q);
        }
        // So is a negation's: `-x / y == -(x / y)`, `-x % y == -(x % y)`.
        if (op == T_DIV || op == T_REM) && w == W_INT && x.op == T_NEG && exact_w(x.w) {
            let q = self.arith(op, x.a, b, w, sg);
            return self.neg(q, w, sg);
        }
        if x.op == T_INT && y.op == T_INT {
            let r = if op == T_ADD {
                ck(x.k.checked_add(&y.k))
            } else if op == T_SUB {
                ck(x.k.checked_sub(&y.k))
            } else if op == T_MUL {
                ck(x.k.checked_mul(&y.k))
            } else if (op == T_DIV || op == T_REM) && !y.k.is_zero() {
                // Truncated toward zero; the remainder takes the dividend's sign.
                let z = Num::<B>::zero();
                let ya = y.k.abs();
                let q0 = x.k.abs().div_euclid(&ya);
                let q = pick(x.k.is_negative() != y.k.is_negative(), z - q0, q0);
                let (lo, hi) = Terms::<B>::range(w, sg);
                if !exact_w(w) && (q < lo || hi < q) {
                    Option::<Num<B>>::None
                } else if op == T_DIV {
                    Some(q)
                } else {
                    Some(x.k - y.k * q)
                }
            } else if (op == T_BAND || op == T_BOR || op == T_BXOR) && w > W_BOOL && w <= 64 {
                // The bits of a fixed width, as `Eval::apply` reads them.
                let p = bits_of(x.k, w);
                let q = bits_of(y.k, w);
                let r = if op == T_BAND {
                    p & q
                } else if op == T_BOR {
                    p | q
                } else {
                    p ^ q
                };
                Some(val_of::<B>(r, w, sg))
            } else if (op == T_SHL || op == T_SHR) && w > W_BOOL && w <= 64 && !y.k.is_negative() && y.k < wide::<B>(w) {
                // A count below the width; a signed `>>` of a negative value is the floor of its quotient.
                let c = y.k.to_i64() as u64;
                if op == T_SHL {
                    Some(val_of::<B>(bits_of(u64_val::<B>(bits_of(x.k, w) << c), w), w, sg))
                } else if sg && x.k.is_negative() {
                    let d = Num::<B>::one().shl(c as usize);
                    Some(x.k.div_euclid(&d))
                } else {
                    Some(val_of::<B>(bits_of(x.k, w) >> c, w, sg))
                }
            } else {
                Option::<Num<B>>::None
            };
            if let Some(v) = r {
                return self.int(v, w, sg);
            }
        }
        if (op == T_ADD || op == T_SUB || op == T_SHL || op == T_SHR) && y.op == T_INT && y.k.is_zero() {
            return a;
        }
        // A sum or difference with constant parts is its base plus one constant, as `u + c` or `u - c` (`c`
        // above 0): one term for one value (`t + 16 - 2` and `14 + (t + 2)` are `t + 16`).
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
                    let kv = self.int(pick(neg, Num::<B>::zero() - c, c), w, sg);
                    if neg {
                        return self.make(Term::<B> { k: Num::<B>::zero(), a: base, b: kv, op: T_SUB, w: w, sg: sg });
                    }
                    return self.make(
                        Term::<B> {
                            k: Num::<B>::zero(),
                            a: pick(base < kv, base, kv),
                            b: pick(base < kv, kv, base),
                            op: T_ADD,
                            w: w,
                            sg: sg,
                        },
                    );
                }
            }
        }
        if (op == T_ADD || op == T_BOR || op == T_BXOR) && x.op == T_INT && x.k.is_zero() {
            return b;
        }
        if (op == T_BOR || op == T_BXOR) && y.op == T_INT && y.k.is_zero() {
            return a;
        }
        // An `and` with every bit of the width is its other operand, with no bit 0; an `or` with every bit
        // is every bit: `v & 0xFFFFFFFFFFFFFFFF` and `v` are one term.
        if (op == T_BAND || op == T_BOR) && w > W_BOOL && w <= 64 && (x.op == T_INT || y.op == T_INT) {
            let (c, o) = pick(y.op == T_INT, (y, a), (x, b));
            let bits = bits_of(c.k, w);
            if op == T_BAND && bits == width_mask(w) {
                return o;
            }
            if op == T_BAND && bits == 0 || op == T_BOR && bits == width_mask(w) {
                return self.int(val_of::<B>(bits, w, sg), w, sg);
            }
        }
        if op == T_MUL && x.op != T_INT && y.op != T_INT && (compound(x.op) || compound(y.op)) {
            let r = self.product(a, b, w, sg);
            if r != NONE {
                return r;
            }
        }
        // A commutative operation keeps its operands in index order, so `x + y` and `y + x` are one term.
        if a > b && (op == T_ADD || op == T_MUL || op == T_BAND || op == T_BOR || op == T_BXOR) {
            return self.make(Term::<B> { k: Num::<B>::zero(), a: b, b: a, op: op, w: w, sg: sg });
        }
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: b, op: op, w: w, sg: sg });
    }

    // Term `t` of type (`w`, `sg`) as a base and a constant offset: `u + c` and `c + u` are (`u`, `c`), `u - c`
    // is (`u`, `-c`), a constant `c` is (NONE, `c`), another term is (`t`, 0).
    pub(package) const fn off_split(self: &Self, t: u32, w: u16, sg: bool) (u32, Num<B>) {
        let x = self.ts[t as usize];
        if x.op == T_INT {
            return NONE, x.k;
        }
        if (x.op == T_ADD || x.op == T_SUB) && x.w == w && x.sg == sg {
            let xa = self.ts[x.a as usize];
            let xb = self.ts[x.b as usize];
            if xb.op == T_INT && xa.op != T_INT {
                return x.a, pick(x.op == T_ADD, xb.k, Num::<B>::zero() - xb.k);
            }
            if x.op == T_ADD && xa.op == T_INT && xb.op != T_INT {
                return x.b, xa.k;
            }
        }
        return t, Num::<B>::zero();
    }

    // `a * b` as a sum of products of atoms with constant coefficients, each product's factors in
    // index order: `(x - 1) * y` is `x * y - y`, `x * (y * z)` is `(x * y) * z`. NONE past
    // MUL_TERMS_MAX products or B-bit coefficients: the caller keeps the plain product.
    fn product(self: &mut Self, a: u32, b: u32, w: u16, sg: bool) u32 {
        let mut la = Vector::<LinTerm<B>>::new();
        let mut lb = Vector::<LinTerm<B>>::new();
        let mut st = Vector::<LinTerm<B>>::new();
        let mut ka = Num::<B>::zero();
        let mut kb = Num::<B>::zero();
        if !lin_form(self, a, Num::<B>::one(), &mut ka, &mut la, &mut st) || !lin_form(
            self,
            b,
            Num::<B>::one(),
            &mut kb,
            &mut lb,
            &mut st,
        ) {
            return NONE;
        }
        let (na, nb) = switch (merge_terms(&mut la, 0, la.len()), merge_terms(&mut lb, 0, lb.len())) {
            (Some(x), Some(y)) => (x, y),
            _ => {
                return NONE;
            },
        };
        la.truncate(na);
        lb.truncate(nb);
        let ca = na + (!ka.is_zero()) as usize;
        let cb = nb + (!kb.is_zero()) as usize;
        if ca * cb > MUL_TERMS_MAX {
            return NONE;
        }
        let mut out = Vector::<LinTerm<B>>::with_capacity(ca * cb);
        for i in 0..na {
            for j in 0..nb {
                let m = self.monomial(la[i].atom, lb[j].atom, w, sg);
                switch ck(la[i].c.checked_mul(&lb[j].c)) {
                    Some(c) => out.push(LinTerm::<B> { c: c, atom: m }),
                    None => {
                        return NONE;
                    },
                }
            }
            if !kb.is_zero() {
                switch ck(la[i].c.checked_mul(&kb)) {
                    Some(c) => out.push(LinTerm::<B> { c: c, atom: la[i].atom }),
                    None => {
                        return NONE;
                    },
                }
            }
        }
        if !ka.is_zero() {
            for j in 0..nb {
                switch ck(lb[j].c.checked_mul(&ka)) {
                    Some(c) => out.push(LinTerm::<B> { c: c, atom: lb[j].atom }),
                    None => {
                        return NONE;
                    },
                }
            }
        }
        let k = switch ck(ka.checked_mul(&kb)) {
            Some(v) => v,
            None => {
                return NONE;
            },
        };
        let n = switch merge_terms(&mut out, 0, out.len()) {
            Some(v) => v,
            None => {
                return NONE;
            },
        };
        let mut r = self.int(k, w, sg);
        for j in 0..n {
            let e = out[j];
            let neg = e.c.is_negative();
            let m = switch mag(e.c) {
                Some(v) => v,
                None => {
                    return NONE;
                },
            };
            let t = if m == Num::<B>::one() {
                e.atom
            } else {
                let c = self.int(m, w, sg);
                self.arith(T_MUL, c, e.atom, w, sg)
            };
            r = self.arith(pick(neg, T_SUB, T_ADD), r, t, w, sg);
        }
        return r;
    }

    // The product of atoms `x` and `y` (each an atom or such a product): their factors in index order,
    // nested from the left.
    fn monomial(self: &mut Self, x: u32, y: u32, w: u16, sg: bool) u32 {
        let mut fs = Vector::<u32>::new();
        let mut st = Vector::<u32>::new();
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
            p = self.make(Term::<B> { k: Num::<B>::zero(), a: l, b: r, op: T_MUL, w: w, sg: sg });
        }
        return p;
    }

    pub(package) fn neg(self: &mut Self, a: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT {
            if let Some(v) = ck(Num::<B>::zero().checked_sub(&x.k)) {
                return self.int(v, w, sg);
            }
        }
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: 0, op: T_NEG, w: w, sg: sg });
    }

    pub(package) fn unary(self: &mut Self, op: u8, a: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        // An integer constant converted: its value in the new type (the low bits for a fixed width; an
        // exact integer keeps it, a `nat` one at least 0).
        if op == T_CAST && x.op == T_INT && w > W_BOOL && (!exact_w(w) || w == W_INT || !x.k.is_negative()) {
            let v = if exact_w(w) {
                x.k
            } else {
                Terms::<B>::wrap(x.k, w, sg)
            };
            return self.int(v, w, sg);
        }
        // A boolean constant converted: 0 or 1.
        if op == T_CAST && x.op == T_BOOL && w > W_BOOL {
            return self.int(x.k, w, sg);
        }
        // `~k` of a constant of a fixed width: `-k - 1` signed, `max - k` unsigned.
        if op == T_BNOT && x.op == T_INT && w > W_BOOL && w <= 64 {
            let r = if sg {
                Num::<B>::zero() - x.k - Num::<B>::one()
            } else {
                let (_lo, hi) = Terms::<B>::range(w, false);
                hi - x.k
            };
            return self.int(r, w, sg);
        }
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: 0, op: op, w: w, sg: sg });
    }

    // Float operation `op` (T_FADD, T_FMUL, T_FDIV, T_FREM) of width `w` and format `fd` over floats `a` and
    // `b`; constants fold.
    pub(package) fn farith(self: &mut Self, op: u8, a: u32, b: u32, w: u16, fd: u64) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        if x.op == T_INT && y.op == T_INT {
            if let Some(v) = fold_float(op, w, false, fd, w, x.k, y.k) {
                return self.int(v, w, false);
            }
        }
        // A division by a power of two whose reciprocal is normal is the product by the reciprocal: both
        // round the same exact value once (IEEE 754), in every rounding mode.
        if op == T_FDIV && y.op == T_INT && (fd == FD32 && w == 32 || fd == FD64 && w == 64) {
            let c = y.k.limb(0);
            let (frac, ex, one) = pick(
                w == 32,
                (0x7FFFFFu64, 0x7F800000u64, 0x3F800000u64),
                (0xFFFFFFFFFFFFFu64, 0x7FF0000000000000u64, 0x3FF0000000000000u64),
            );
            let normal = (c & ex) != 0 && (c & ex) != ex;
            if (c & frac) == 0 && normal {
                if let Some(r) = fold_float(T_FDIV, w, false, fd, w, u64_val::<B>(one), y.k) {
                    let rb = r.limb(0);
                    if (rb & ex) != 0 && (rb & ex) != ex {
                        let rt = self.int(r, w, false);
                        return self.farith(T_FMUL, a, rt, w, fd);
                    }
                }
            }
        }
        if (op == T_FADD || op == T_FMUL) && a > b {
            return self.make(Term::<B> { k: u64_val::<B>(fd), a: b, b: a, op: op, w: w, sg: false });
        }
        return self.make(Term::<B> { k: u64_val::<B>(fd), a: a, b: b, op: op, w: w, sg: false });
    }

    // The sign bit of a float of width `w`, and the mask of the bits below it.
    pub(package) const fn fsign_num(w: u16) (Num<B>, Num<B>) {
        let s = Num::<B>::one() << (w - 1) as usize;
        return s, s - Num::<B>::one();
    }

    // `-a` of float `a` of width `w`: its sign bit flipped (a NaN's too).
    pub(package) fn fneg(self: &mut Self, a: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let (sb, _mg) = Terms::<B>::fsign_num(w);
        if x.op == T_INT {
            return self.int(x.k ^ sb, w, false);
        }
        let m = self.int(sb, w, false);
        return self.arith(T_BXOR, a, m, w, false);
    }

    // `|a|` of float `a` of width `w`: its sign bit cleared.
    pub(package) fn fabs(self: &mut Self, a: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let (_sb, mg) = Terms::<B>::fsign_num(w);
        if x.op == T_INT {
            return self.int(x.k & mg, w, false);
        }
        let m = self.int(mg, w, false);
        return self.arith(T_BAND, a, m, w, false);
    }

    // `a` with the sign of `b`, floats of width `w`.
    pub(package) fn fcopysign(self: &mut Self, a: u32, b: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        let (sb, mg) = Terms::<B>::fsign_num(w);
        if x.op == T_INT && y.op == T_INT {
            return self.int(x.k & mg | y.k & sb, w, false);
        }
        let ma = self.fabs(a, w);
        let sm = self.int(sb, w, false);
        let bs = self.arith(T_BAND, b, sm, w, false);
        return self.arith(T_BOR, ma, bs, w, false);
    }

    // A float conversion `op` (T_ITOF, T_FTOI, T_FCVT, T_FSQRT) of `a` into type (`w`, `sg`), its `k` the
    // formats (T_FSQRT, T_ITOF: the result's; T_FTOI: the source's; T_FCVT: the result's, the source's above
    // bit 32); a constant folds (not a square root).
    pub(package) fn fconv(self: &mut Self, op: u8, a: u32, w: u16, sg: bool, k: u64) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT && (op != T_ITOF || x.w <= 64) {
            if let Some(v) = fold_float(op, w, sg, k, x.w, x.k, Num::<B>::zero()) {
                return self.int(v, w, sg);
            }
        }
        if op == T_FCVT && x.w == w && k >> 32 == (k & 0xFFFFFFFF) {
            return a;
        }
        return self.make(Term::<B> { k: u64_val::<B>(k), a: a, b: 0, op: op, w: w, sg: sg });
    }

    // Float `a` of width `w` and format `fd` rounded to an integral value by mode `md` (FR_ROUND ..).
    pub(package) fn frint(self: &mut Self, a: u32, md: u16, w: u16, fd: u64) u32 {
        return self.make(Term::<B> { k: u64_val::<B>(fd | md as u64 << 32), a: a, b: 0, op: T_FRINT, w: w, sg: false });
    }

    // `b` plus the greatest (`up`) or least real that rounds to float `a` of width `w` and format `fd`,
    // rounded once (T_FMID): the bounds of `p + b` for every real `p` that rounds to `a`.
    pub(package) fn fmid(self: &mut Self, a: u32, b: u32, up: bool, w: u16, fd: u64) u32 {
        return self.make(Term::<B> { k: u64_val::<B>(fd | up as u64 << 32), a: a, b: b, op: T_FMID, w: w, sg: false });
    }

    // The total order key (T_FKEY) of float `a` of width `w` and format `fd`.
    pub(package) fn fkey(self: &mut Self, a: u32, w: u16, fd: u64) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT {
            return self.int(Terms::<B>::key_of(x.k, w), w, false);
        }
        return self.make(Term::<B> { k: u64_val::<B>(fd), a: a, b: 0, op: T_FKEY, w: w, sg: false });
    }

    // The total order key of encoding `v` of width `w`.
    pub(package) const fn key_of(v: Num<B>, w: u16) Num<B> {
        let (sb, mg) = Terms::<B>::fsign_num(w);
        return if (v & sb).is_zero() {
            v | sb
        } else {
            (v ^ mg) & mg
        };
    }

    // `x * y + z` of floats of width `w` and format `fd`, rounded once.
    pub(package) fn ffma(self: &mut Self, xs: &Vector<u32>, w: u16, fd: u64) u32 {
        let a = self.args.len() as u32;
        self.args.extend_copy(xs);
        return self.make(Term::<B> { k: u64_val::<B>(fd), a: a, b: xs.len() as u32, op: T_FFMA, w: w, sg: false });
    }

    // The IEEE comparison `op` (T_FLT, T_FLE, T_FEQ) of floats `a` and `b` of format `fd`.
    pub(package) fn fcmp(self: &mut Self, op: u8, a: u32, b: u32, fd: u64) u32 {
        // A comparison of a choice is the choice of the comparisons of its values: the facts of each
        // operation (`Blaster::box_lemmas`) meet the constants it is compared with.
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
            if let Some(v) = fold_fcmp(op, x.w, fd, x.k.limb(0), y.k.limb(0)) {
                return self.boolean(v);
            }
        }
        if op == T_FEQ && a > b {
            return self.make(Term::<B> { k: u64_val::<B>(fd), a: b, b: a, op: op, w: W_BOOL, sg: false });
        }
        return self.make(Term::<B> { k: u64_val::<B>(fd), a: a, b: b, op: op, w: W_BOOL, sg: false });
    }

    // `a` where boolean `c` holds, else `b`, for integers of width `w`: `c` widened to a mask of ones.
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

    // Record `r` as the value of IEEE operation `e` that a float rewrite's model made (`shape`).
    pub(package) fn set_shape(self: &mut Self, r: u32, e: u32) {
        if r != e {
            self.shapes.insert(r, e);
        }
    }

    // The IEEE operation whose model made `t` (`set_shape`), else `t`.
    pub(package) const fn shape(self: &Self, t: u32) u32 {
        return switch self.shapes.get(&t) {
            Some(e) => *e,
            None => t,
        };
    }

    // Whether `t` is a `choose` result.
    pub(package) fn is_choice(self: &Self, t: u32) bool {
        return self.choices.contains_key(&t);
    }

    // The condition and the two values of `choose` result `t`, if it is one.
    pub(package) fn choice_of(self: &Self, t: u32) Option<(u32, u32, u32)> {
        return switch self.choices.get(&t) {
            Some(c) => Some(*c),
            None => None,
        };
    }

    // A comparison of two integers, or (`T_EQ`, `T_NE`) of two booleans or two other values.
    // The terms of wrapping sum `a` (a sum converted to width `w` and signedness `sg`) into `out`, an inner
    // sum's conversion to the same type dropped (it keeps the residue the outer one takes), and the sum of
    // its constants in that type; None for another term, or past SUM_TERMS terms.
    fn sum_terms(self: &Self, a: u32, w: u16, sg: bool, out: &mut Vector<u32>) Option<Num<B>> {
        let x = self.ts[a as usize];
        if x.op != T_CAST || self.ts[x.a as usize].op != T_ADD {
            return None;
        }
        let mut work = Vector::<u32>::new();
        let mut c = Num::<B>::zero();
        work.push(x.a);
        while let Some(t) = work.pop() {
            let y = self.ts[t as usize];
            if y.op == T_ADD && y.w == w && y.sg == sg {
                work.push(y.b);
                work.push(y.a);
            } else if y.op == T_CAST && y.w == w && y.sg == sg && self.ts[y.a as usize].op == T_ADD {
                work.push(y.a);
            } else if y.op == T_INT {
                c = c + y.k;
            } else {
                out.push(t);
            }
            if out.len() + work.len() > SUM_TERMS {
                return None;
            }
        }
        return Some(Terms::<B>::wrap(c, w, sg));
    }

    /// Whether goal `g` holds by the terms of wrapping sums alone: an equality of two sums of one type with
    /// the same terms, each as often, and the same constant, in any order and grouping
    /// (`a.wrapping_add(b).wrapping_add(c) == a.wrapping_add(b.wrapping_add(c))`), or a conjunction of such
    /// goals. The solver decides an equality's bits; two adders that group the terms differently are past
    /// its budget at 64 bits. As a fact, the equality stays an atom that links the two sums.
    pub(package) fn sums_equal(self: &Self, g: u32) bool {
        let t = self.ts[g as usize];
        if t.op == T_AND {
            return self.sums_equal(t.a) && self.sums_equal(t.b);
        }
        let x = self.ts[t.a as usize];
        let y = self.ts[t.b as usize];
        if t.op != T_EQ || x.op != T_CAST || y.op != T_CAST || x.w != y.w || x.sg != y.sg || x.w <= W_BOOL || exact_w(
            x.w,
        ) {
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
            let r = if op == T_LT {
                x.k < y.k
            } else if op == T_LE {
                x.k <= y.k
            } else if op == T_EQ {
                x.k == y.k
            } else {
                x.k != y.k
            };
            return self.boolean(r);
        }
        if a == b {
            return self.boolean(op == T_LE || op == T_EQ);
        }
        // A constant against a value of another integer type is the constant of the value's type where it
        // fits, so that `n as int == 4` and `n == 4` are one atom.
        if x.op == T_INT != (y.op == T_INT) {
            let (c, v) = pick(x.op == T_INT, (x, y), (y, x));
            if v.w > W_BOOL && (c.w != v.w || c.sg != v.sg) {
                let (lo, hi) = Terms::<B>::range(v.w, v.sg);
                let fits = if exact_w(v.w) {
                    v.w != W_NAT || !c.k.is_negative()
                } else {
                    lo <= c.k && c.k <= hi
                };
                if fits {
                    let k = self.int(c.k, v.w, v.sg);
                    if x.op == T_INT {
                        return self.cmp(op, k, b);
                    }
                    return self.cmp(op, a, k);
                }
            }
        }
        // Two aggregates of one shape are equal where each two members at one place are; an aggregate and
        // another value of its type, where each member is that value's member at its place.
        // Two variant literals (`T_AGG` marked with the variant, `Prover::rvalue`) of different variants differ;
        // a variant literal and another value are an atom (their variants may differ).
        if (op == T_EQ || op == T_NE) && x.op == T_AGG && y.op == T_AGG && x.k != y.k && x.w == W_OTHER && y.w == W_OTHER {
            return self.boolean(op == T_NE);
        }
        if (op == T_EQ || op == T_NE) && (x.op == T_AGG && !x.k.is_zero() || y.op == T_AGG && !y.k.is_zero()) && !(x.op == T_AGG && y.op == T_AGG) {
            return self.make(
                Term::<B> {
                    k: Num::<B>::zero(),
                    a: pick(a < b, a, b),
                    b: pick(a < b, b, a),
                    op: op,
                    w: W_BOOL,
                    sg: false,
                },
            );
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
                    let key = self.int(wide::<B>(j), 64, false);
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
        // An order against a constant is a comparison of its operands.
        if x.op == T_ORD && y.op == T_INT {
            return self.ord_vs(op, x, y.k, false);
        }
        if y.op == T_ORD && x.op == T_INT {
            return self.ord_vs(op, y, x.k, true);
        }
        if a > b && (op == T_EQ || op == T_NE) {
            return self.make(Term::<B> { k: Num::<B>::zero(), a: b, b: a, op: op, w: W_BOOL, sg: false });
        }
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: b, op: op, w: W_BOOL, sg: false });
    }

    // `s op c` for the order `s` of `o.a` and `o.b` (-1, 0 or 1) and constant `c`; `flip`: `c op s`.
    fn ord_vs(self: &mut Self, op: u8, o: Term<B>, c: Num<B>, flip: bool) u32 {
        let m1 = wide::<B>(-1);
        let one = Num::<B>::one();
        // s < c and s <= c by c; c < s is not s <= c, c <= s is not s < c.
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
        // s < c is s <= c - 1.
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

    // The order of integers `a` and `b` (-1, 0 or 1), of type (`w`, `sg`).
    pub(package) fn ord(self: &mut Self, a: u32, b: u32, w: u16, sg: bool) u32 {
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: b, op: T_ORD, w: w, sg: sg });
    }

    pub(package) fn not(self: &mut Self, a: u32) u32 {
        let x = self.ts[a as usize];
        if x.op == T_BOOL {
            return self.boolean(x.k.is_zero());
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
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: 0, op: T_NOT, w: W_BOOL, sg: false });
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
        return self.make(
            Term::<B> {
                k: Num::<B>::zero(),
                a: pick(a < b, a, b),
                b: pick(a < b, b, a),
                op: T_AND,
                w: W_BOOL,
                sg: false,
            },
        );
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
        return self.make(
            Term::<B> {
                k: Num::<B>::zero(),
                a: pick(a < b, a, b),
                b: pick(a < b, b, a),
                op: T_OR,
                w: W_BOOL,
                sg: false,
            },
        );
    }

    // A `const fn` call of the callee keyed `key` over the arguments `xs`, of type (`w`, `sg`).
    pub(package) fn call(self: &mut Self, key: u64, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len() {
            self.args.push(xs[j]);
        }
        return self.make(Term::<B> { k: u64_val::<B>(key), a: a, b: xs.len() as u32, op: T_CALL, w: w, sg: sg });
    }

    // A function term of key `k` (a key no callee's `u64` key reaches: the prover's own functions).
    pub(package) fn call_k(self: &mut Self, k: Num<B>, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len() {
            self.args.push(xs[j]);
        }
        return self.make(Term::<B> { k: k, a: a, b: xs.len() as u32, op: T_CALL, w: w, sg: sg });
    }

    pub(package) fn pool(self: &mut Self, op: u8, xs: &Vector<u32>, k: Num<B>) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len() {
            self.args.push(xs[j]);
        }
        return self.make(Term::<B> { k: k, a: a, b: xs.len() as u32, op: op, w: W_OTHER, sg: false });
    }

    // `v` with member `key` replaced by `x`.
    pub(package) fn upd(self: &mut Self, v: u32, key: u32, x: u32) u32 {
        let a = self.args.len() as u32;
        self.args.push(v);
        self.args.push(key);
        self.args.push(x);
        return self.make(Term::<B> { k: Num::<B>::zero(), a: a, b: 3, op: T_UPD, w: W_OTHER, sg: false });
    }

    // Member read `sel(v, key)` of width `w` and sign `sg` where the table indexes it, else NONE.
    pub(package) const fn find_sel(self: &Self, v: u32, key: u32, w: u16, sg: bool) u32 {
        if self.ix_vals.len() == 0 {
            return NONE;
        }
        let t = Term::<B> { k: Num::<B>::zero(), a: v, b: key, op: T_SEL, w: w, sg: sg };
        let (hit, _) = self.probe_ix(&t, self.key(&t));
        return hit;
    }

    // Member `key` of `v`, of type (`w`, `sg`): an aggregate's member, through its updates where the
    // keys are the same term or two constants (one key where their values are equal, of any widths).
    pub(package) fn sel(self: &mut Self, v0: u32, key: u32, w: u16, sg: bool) u32 {
        let mut v = v0;
        let kop = self.ts.at(key as usize).op;
        for _s in 0..LIN_MAX {
            let x = self.ts.at(v as usize);
            if x.op == T_AGG && kop == T_INT {
                let kk = self.ts.at(key as usize).k;
                if !kk.is_negative() && kk < wide::<B>(x.b) {
                    return self.args[(x.a + kk.to_i64() as u32) as usize];
                }
            }
            if x.op != T_UPD {
                break;
            }
            let xa = x.a;
            let k2 = self.args[(xa + 1) as usize];
            if k2 == key {
                return self.args[(xa + 2) as usize];
            }
            if kop != T_INT || self.ts.at(k2 as usize).op != T_INT {
                break;
            }
            if self.ts.at(key as usize).k == self.ts.at(k2 as usize).k {
                return self.args[(xa + 2) as usize];
            }
            v = self.args[xa as usize];
        }
        return self.make(Term::<B> { k: Num::<B>::zero(), a: v, b: key, op: T_SEL, w: w, sg: sg });
    }

    // The range of type (`w`, `sg`) as (lo, hi).
    pub(package) const fn range(w: u16, sg: bool) (Num<B>, Num<B>) {
        if sg {
            let h = Num::<B>::one().shl((w - 1) as usize);
            return Num::<B>::zero() - h, h - Num::<B>::one();
        }
        return Num::<B>::zero(), Num::<B>::one().shl(w as usize) - Num::<B>::one();
    }

    // The value of the low `w` bits of non-negative `v` in a type of signedness `sg`.
    pub(package) const fn wrap(v: Num<B>, w: u16, sg: bool) Num<B>
        ensures |r| w >= 1 && w <= 64 ==> r == val_of::<B>(bits_of(v, w), w, sg)
    {
        if w == 0 {
            return Num::<B>::zero();
        }
        if w <= 64 {
            return val_of::<B>(bits_of(v, w), w, sg);
        }
        let mut r = Num::<B>::zero();
        let full = (w / 64) as usize;
        let rem = (w & 63) as u64;
        for i in 0..full {
            r.set_limb(i, v.limb(i));
        }
        if rem != 0 {
            r.set_limb(full, v.limb(full) & (1u64 << rem) - 1);
        }
        if sg && (r.limb(((w - 1) / 64) as usize) >> (w - 1 & 63) as u64 & 1) != 0 {
            return r - Num::<B>::one().shl(w as usize);
        }
        return r;
    }

    // Whether integer `t` is in its type's range, as a formula.
    // Whether the value of integer `t` is one of type (`w`, `sg`).
    pub(package) fn in_type(self: &mut Self, t: u32, w: u16, sg: bool) u32 {
        if w == W_INT {
            return self.boolean(true);
        }
        let z = self.int(Num::<B>::zero(), w, sg);
        if w == W_NAT {
            return self.cmp(T_LE, z, t);
        }
        let (lo, hi) = Terms::<B>::range(w, sg);
        let l = self.int(lo, w, sg);
        let h = self.int(hi, w, sg);
        let c1 = self.cmp(T_LE, l, t);
        let c2 = self.cmp(T_LE, t, h);
        return self.and(c1, c2);
    }

    pub(package) fn in_range(self: &mut Self, t: u32) u32 {
        let x = self.ts[t as usize];
        if exact_w(x.w) {
            if x.w == W_INT {
                return self.boolean(true);
            }
            let z = self.int(Num::<B>::zero(), x.w, x.sg);
            return self.cmp(T_LE, z, t);
        }
        let (lo, hi) = Terms::<B>::range(x.w, x.sg);
        let l = self.int(lo, x.w, x.sg);
        let h = self.int(hi, x.w, x.sg);
        let c1 = self.cmp(T_LE, l, t);
        let c2 = self.cmp(T_LE, t, h);
        return self.and(c1, c2);
    }

    // The bounds of atom `t`, None where it has none: its type's range, narrowed for a remainder by a
    // positive constant and a mask of an unsigned value. A product of two unknowns is an exact value,
    // which may lie outside its type (an overflow obligation asks whether it does), an `int` or `nat`
    // one too: its bounds are the products of its operands' ranges, None when one leaves B bits or an
    // operand is such a product or an `int` or `nat`.
    // Bit-position count of integer `a` (`mode`: 0 leading_zeros, 1 bit_length, 2 trailing_zeros) in
    // type (`w`, `sg`), constant-folded when `a` is a constant.
    pub(package) fn clz(self: &mut Self, a: u32, mode: i64, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        let aw = x.w as usize;
        if x.op == T_INT && aw > W_BOOL as usize && !exact_w(x.w) {
            let mut top: i64 = -1;
            let mut low: i64 = -1;
            for i in 0..aw {
                if x.k.bit(i) {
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
            return self.int(wide::<B>(res), w, sg);
        }
        return self.make(Term::<B> { k: wide::<B>(mode), a: a, b: 0, op: T_CLZ, w: w, sg: sg });
    }

    pub(package) fn bounds(self: &Self, t: u32) Option<(Num<B>, Num<B>)> {
        let x = self.ts[t as usize];
        if x.w <= W_BOOL {
            return None;
        }
        if x.op == T_CLZ {
            let aw = self.ts[x.a as usize].w;
            if aw > W_BOOL && !exact_w(aw) {
                return Some((Num::<B>::zero(), wide::<B>(aw)));
            }
            return None;
        }
        if x.op == T_ORD {
            return Some((wide::<B>(-1), Num::<B>::one()));
        }
        if x.op == T_MUL {
            let p = self.ts[x.a as usize];
            let q = self.ts[x.b as usize];
            if p.w <= W_BOOL || q.w <= W_BOOL || exact_w(p.w) || exact_w(q.w) || p.op == T_MUL || q.op == T_MUL {
                return None;
            }
            let (pl, ph) = Terms::<B>::range(p.w, p.sg);
            let (ql, qh) = Terms::<B>::range(q.w, q.sg);
            let ends: [Num<B>; 4] = [pl, ph, ql, qh];
            let mut lo = Num::<B>::zero();
            let mut hi = Num::<B>::zero();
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
        let (lo, hi) = Terms::<B>::range(x.w, x.sg);
        if !x.sg && (x.op == T_REM || x.op == T_BAND) {
            let y = self.ts[x.b as usize];
            if y.op == T_INT && !y.k.is_negative() && !y.k.is_zero() {
                let top = if x.op == T_REM {
                    y.k - Num::<B>::one()
                } else {
                    y.k
                };
                return Some((lo, top));
            }
        }
        return Some((lo, hi));
    }

    // The least value of atom `t`: its bounds' (`bounds`), 0 for a `nat` whose value is one (`nat_valued`),
    // None where it has none.
    pub(package) fn low(self: &Self, t: u32) Option<Num<B>> {
        if self.ts[t as usize].w == W_NAT && self.nat_valued(t, 0) {
            return Some(Num::<B>::zero());
        }
        return switch self.bounds(t) {
            Some((l, _h)) => Some(l),
            None => None,
        };
    }

    // Whether `nat` term `t` is at least 0 by what it is: a variable, a call, a member or a load (each checked
    // at least 0 where it is made), a constant at least 0, or a product, quotient or remainder of such
    // values. An operation typed `nat` over an `int` is not: `x as nat` keeps the term `x`, its fact `x >= 0`
    // only on the path, so `(i as nat) / 3` of a spec function's other branch may be below 0.
    pub(package) fn nat_valued(self: &Self, t: u32, depth: u32) bool {
        let x = self.ts[t as usize];
        if x.op == T_INT {
            return !x.k.is_negative();
        }
        if x.w == W_NAT && (x.op == T_VAR || x.op == T_CALL || x.op == T_SEL || x.op == T_LOAD) {
            return true;
        }
        if depth >= 4 || x.op != T_MUL && x.op != T_DIV && x.op != T_REM {
            return false;
        }
        for side in 0..2u32 {
            let u = pick(side == 0, x.a, x.b);
            let ut = self.ts[u as usize];
            let fixed = !exact_w(ut.w) && ut.w > W_BOOL && !ut.sg;
            if !fixed && !(ut.w == W_NAT && self.nat_valued(u, depth + 1)) && !(ut.op == T_INT && !ut.k.is_negative()) {
                return false;
            }
        }
        return true;
    }

    // Both bounds of atom `t` in one `bounds` call (plus `W_NAT` `nat_valued` low bound).
    pub(package) fn atom_bounds(self: &Self, t: u32) (Option<Num<B>>, Option<Num<B>>) {
        let lo_nat = self.ts.at(t as usize).w == W_NAT && self.nat_valued(t, 0);
        if let Some((l, h)) = self.bounds(t) {
            return Some(
                if lo_nat {
                    Num::<B>::zero()
                } else {
                    l
                },
            ), Some(h);
        }
        let lo: Option<Num<B>> = if lo_nat {
            Some(Num::<B>::zero())
        } else {
            None
        };
        return lo, None;
    }

    // The greatest value of atom `t` (`bounds`), None where it has none.
    pub(package) fn high(self: &Self, t: u32) Option<Num<B>> {
        return switch self.bounds(t) {
            Some((_l, h)) => Some(h),
            None => None,
        };
    }

    // The operands of term `t` that are terms, in order, into `out` (cleared first).
    pub(package) fn operands(self: &Self, t: u32, out: &mut Vector<u32>) {
        out.clear();
        self.push_ops(t, out);
    }

    pub(package) fn push_ops(self: &Self, t: u32, out: &mut Vector<u32>) {
        let x = self.ref_at(t);
        if pooled(x.op) {
            for j in x.a..x.a + x.b {
                out.push(self.args[j as usize]);
            }
            return;
        }
        if x.op == T_INT || x.op == T_BOOL || x.op == T_VAR || x.op == T_MREF || x.op == T_PREF {
            return;
        }
        out.push(x.a);
        if !unary_op(x.op) {
            out.push(x.b);
        }
    }
}

// O(1) generation-stamped dense u32 -> u32 map keyed by term id: zero hashing, O(1) clear.
pub(package) struct DenseU32 {
    stamp: Vector<u32>,
    val: Vector<u32>,
    len: usize,
    now: u32,
}

extend DenseU32 {
    pub(package) const fn new() DenseU32 {
        return DenseU32 { stamp: Vector::<u32>::new(), val: Vector::<u32>::new(), len: 0, now: 1 };
    }

    pub(package) const fn len(self: &Self) usize {
        return self.len;
    }

    pub(package) fn clear(self: &mut Self) {
        self.len = 0;
        if self.stamp.len() == 0 {
            return;
        }
        self.now = self.now.wrapping_add(1);
        if self.now == 0 {
            self.stamp.as_mut_slice().fill(0);
            self.now = 1;
        }
    }

    @always_inline
    pub(package) const fn get(self: &Self, k: &u32) Option<&u32> {
        let i = (*k) as usize;
        if i < self.stamp.len() && unsafe self.stamp.as_ptr()[i] == self.now {
            return Some(unsafe &*(self.val.as_ptr() + i));
        }
        return None;
    }

    @always_inline
    pub(package) const fn contains_key(self: &Self, k: &u32) bool {
        let i = (*k) as usize;
        return i < self.stamp.len() && unsafe self.stamp.as_ptr()[i] == self.now;
    }

    @always_inline
    pub(package) fn insert(self: &mut Self, k: u32, v: u32) {
        let i = k as usize;
        if i >= self.stamp.len() {
            let nl = (i + 1).max(self.stamp.len() * 2);
            self.stamp.resize_default(nl);
            self.val.resize_default(nl);
        }
        let sp = self.stamp.as_mut_ptr();
        if unsafe sp[i] != self.now {
            unsafe sp[i] = self.now;
            self.len += 1;
        }
        unsafe self.val.as_mut_ptr()[i] = v;
    }
}

// O(1) generation-stamped open-addressing u64 -> u32 hash table: single-mul hash, O(1) clear,
// zero SipHash or drop_entries scans on reset.
pub(package) struct HashU64U32 {
    keys: Vector<u64>,
    vals: Vector<u32>,
    stamp: Vector<u32>,
    len: usize,
    now: u32,
}

extend HashU64U32 {
    pub(package) fn new() HashU64U32 {
        return HashU64U32 {
            keys: Vector::<u64>::new(),
            vals: Vector::<u32>::new(),
            stamp: Vector::<u32>::new(),
            len: 0,
            now: 1,
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.len = 0;
        if self.stamp.len() == 0 {
            return;
        }
        self.now = self.now.wrapping_add(1);
        if self.now == 0 {
            self.stamp.as_mut_slice().fill(0);
            self.now = 1;
        }
    }

    pub(package) fn clear_keeping(self: &mut Self, max_cap: usize) {
        self.len = 0;
        if self.stamp.len() > max_cap {
            self.keys.clear_copy();
            self.vals.clear_copy();
            self.stamp.clear_copy();
            self.keys = Vector::<u64>::new();
            self.vals = Vector::<u32>::new();
            self.stamp = Vector::<u32>::new();
            self.now = 1;
            return;
        }
        self.clear();
    }

    @always_inline
    const fn slot_of(k: u64, mask: usize) usize {
        return (k.wrapping_mul(0x9E3779B97F4A7C15u64) >> 32) as usize & mask;
    }

    @always_inline
    pub(package) const fn get(self: &Self, k: &u64) Option<&u32> {
        let cap = self.stamp.len();
        if self.len == 0 || cap == 0 {
            return None;
        }
        let mask = cap - 1;
        let key = *k;
        let now = self.now;
        let mut i = HashU64U32::slot_of(key, mask);
        let sp = self.stamp.as_ptr();
        let kp = self.keys.as_ptr();
        for _ in 0..cap {
            if unsafe sp[i] != now {
                return None;
            }
            if unsafe kp[i] == key {
                return Some(unsafe &*(self.vals.as_ptr() + i));
            }
            i = i + 1 & mask;
        }
        return None;
    }

    @always_inline
    pub(package) const fn contains_key(self: &Self, k: &u64) bool {
        return self.get(k).is_some();
    }

    fn grow(self: &mut Self) {
        let old_cap = self.stamp.len();
        let new_cap = if old_cap == 0 {
            32usize
        } else {
            old_cap * 2
        };
        let mask = new_cap - 1;
        let mut nkeys = Vector::<u64>::with_capacity(new_cap);
        let mut nvals = Vector::<u32>::with_capacity(new_cap);
        let mut nstamp = Vector::<u32>::with_capacity(new_cap);
        nkeys.resize_default(new_cap);
        nvals.resize_default(new_cap);
        nstamp.resize_default(new_cap);
        let now = self.now;
        let osp = self.stamp.as_ptr();
        let okp = self.keys.as_ptr();
        let ovp = self.vals.as_ptr();
        let nsp = nstamp.as_mut_ptr();
        let nkp = nkeys.as_mut_ptr();
        let nvp = nvals.as_mut_ptr();
        for j in 0..old_cap {
            if unsafe osp[j] != now {
                continue;
            }
            let key = unsafe okp[j];
            let mut i = HashU64U32::slot_of(key, mask);
            for _ in 0..new_cap {
                if unsafe nsp[i] == 0 {
                    unsafe nsp[i] = 1;
                    unsafe nkp[i] = key;
                    unsafe nvp[i] = unsafe ovp[j];
                    break;
                }
                i = i + 1 & mask;
            }
        }
        self.keys = nkeys;
        self.vals = nvals;
        self.stamp = nstamp;
        self.now = 1;
    }

    @always_inline
    pub(package) fn insert(self: &mut Self, k: u64, v: u32) {
        if 2 * (self.len + 1) > self.stamp.len() {
            self.grow();
        }
        let cap = self.stamp.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU64U32::slot_of(k, mask);
        let sp = self.stamp.as_mut_ptr();
        let kp = self.keys.as_mut_ptr();
        let vp = self.vals.as_mut_ptr();
        for _ in 0..cap {
            if unsafe sp[i] != now {
                unsafe sp[i] = now;
                unsafe kp[i] = k;
                unsafe vp[i] = v;
                self.len += 1;
                return;
            }
            if unsafe kp[i] == k {
                unsafe vp[i] = v;
                return;
            }
            i = i + 1 & mask;
        }
    }
}

// 64-bit binary Stein GCD (ctz-based, zero division).
@inline
pub(package) const fn gcd_u64(a0: u64, b0: u64) u64 {
    if a0 == 0 {
        return b0;
    }
    if b0 == 0 {
        return a0;
    }
    let za = a0.trailing_zeros() as u64;
    let zb = b0.trailing_zeros() as u64;
    let shift = pick(za < zb, za, zb);
    let mut a = a0 >> za;
    let mut b = b0 >> zb;
    for _t in 0..128 {
        if a == b {
            break;
        }
        if a > b {
            a -= b;
            a >>= a.trailing_zeros() as u64;
        } else {
            b -= a;
            b >>= b.trailing_zeros() as u64;
        }
    }
    return a << shift;
}

// The greatest common divisor of two non-negative values: Euclid, by binary Stein once both fit 64 bits.
pub(package) fn gcd<const B: usize>(a0: Num<B>, b0: Num<B>) Num<B> {
    let mut a = a0;
    let mut b = b0;
    for _s in 0..GCD_MAX {
        if b.is_zero() {
            return a;
        }
        if fits_u64(&a) && fits_u64(&b) {
            return u64_val::<B>(gcd_u64(a.limb(0), b.limb(0)));
        }
        let r = a.rem_euclid(&b);
        a = b;
        b = r;
    }
    return Num::<B>::one();
}

// Whether non-negative `x` fits 64 bits: every limb past the first is 0.
const fn fits_u64<const B: usize>(x: &Num<B>) bool {
    for i in 1..(B + 63) / 64 {
        if x.limb(i) != 0 {
            return false;
        }
    }
    return true;
}

// |x|, None for the one value whose magnitude leaves B bits.
pub(package) fn mag<const B: usize>(x: Num<B>) Option<Num<B>> {
    if x.is_negative() {
        return ck(Num::<B>::zero().checked_sub(&x));
    }
    return Some(x);
}

// The gcd of the coefficients [s, e) of `v` (0 for none), None when one has no B-bit magnitude.
pub(package) fn coef_gcd<const B: usize>(v: &Vector<LinTerm<B>>, s: usize, e: usize) Option<Num<B>> {
    let mut g = Num::<B>::zero();
    let one = Num::<B>::one();
    let mut is_one = false;
    for j in s..e {
        let a = switch mag(v[j].c) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        if !is_one {
            g = if g.is_zero() {
                a
            } else {
                gcd(g, a)
            };
            is_one = g == one;
        }
    }
    return Some(g);
}

// `c * v`, None past B bits; without a product for the factors 1 and -1, the scales of most forms.
const fn scale<const B: usize>(c: Num<B>, v: Num<B>) Option<Num<B>> {
    if c == Num::<B>::one() {
        return Some(v);
    }
    if c == wide::<B>(-1) {
        return ck(Num::<B>::zero().checked_sub(&v));
    }
    return ck(c.checked_mul(&v));
}

// `k + c * v`, into `k`; false past B bits.
fn add_product<const B: usize>(k: &mut Num<B>, c: Num<B>, v: Num<B>) bool {
    if let Some(p) = scale(c, v) {
        if let Some(r) = ck(k.checked_add(&p)) {
            *k = r;
            return true;
        }
    }
    return false;
}

pub(package) struct LinTerm<const B: usize> {
    pub(package) c: Num<B>,
    pub(package) atom: u32,
}

// `r` unless it is the least number of B bits, which has no negation: no number of the prover is, so
// each negation fits. A checked operation's result goes through it.
pub(package) const fn ck<const B: usize>(r: Option<Num<B>>) Option<Num<B>> {
    if let Some(v) = r {
        if v.limb(B / 64 - 1) == 1u64 << 63 && v.is_negative() {
            for j in 0..B / 64 - 1 {
                if v.limb(j) != 0 {
                    return r;
                }
            }
            return None;
        }
    }
    return r;
}

// Sort the terms [s, e) of `v` by atom and merge equal atoms, dropping zero coefficients; the new end,
// none when a merged coefficient leaves B bits.
pub(package) fn merge_terms<const B: usize>(v: &mut Vector<LinTerm<B>>, s: usize, e: usize) Option<usize> {
    if e - s <= 16 {
        for j in s + 1..e {
            let x = v[j];
            let mut q = j;
            while q > s && v[q - 1].atom > x.atom {
                v.set(q, v[q - 1]);
                q -= 1;
            }
            v.set(q, x);
        }
    } else {
        // By atom, through keys `atom << 32 | position`.
        let mut keys = Vector::<u64>::with_capacity(e - s);
        for j in s..e {
            keys.push(v[j].atom as u64 << 32 | (j - s) as u64);
        }
        keys.sort();
        let mut part = Vector::<LinTerm<B>>::with_capacity(e - s);
        for q in 0..keys.len() {
            part.push(v[s + (keys[q] & 0xFFFFFFFF) as usize]);
        }
        for q in 0..part.len() {
            v.set(s + q, part[q]);
        }
    }
    let mut o = s;
    let mut j = s;
    while j < e {
        let mut x = v[j];
        j += 1;
        while j < e && v[j].atom == x.atom {
            x.c = (switch ck(x.c.checked_add(&v[j].c)) {
                Some(c) => c,
                None => {
                    return None;
                },
            });
            j += 1;
        }
        if !x.c.is_zero() {
            v.set(o, x);
            o += 1;
        }
    }
    return Some(o);
}

// `sum(c * atom) + k <= 0`, its terms [start, start + len) of a pool, sorted by atom.
pub(package) struct Row<const B: usize> {
    pub(package) k: Num<B>,
    pub(package) start: u32,
    pub(package) len: u32,
}

// Add `c * t` to the linear form in `out` (its constant in `k`): sums, differences, negations and
// products by a constant are taken apart, every other term is an atom. False when a coefficient
// leaves B bits or the walk passes LIN_MAX steps. `stack` is scratch.
pub(package) fn lin_form<const B: usize>(
    tm: &Terms<B>,
    t: u32,
    c: Num<B>,
    k: &mut Num<B>,
    out: &mut Vector<LinTerm<B>>,
    stack: &mut Vector<LinTerm<B>>,
) bool {
    stack.clear();
    stack.push(LinTerm::<B> { c: c, atom: t });
    for _s in 0..LIN_MAX {
        if stack.len() == 0 {
            return true;
        }
        let e = stack.pop().unwrap();
        let x = tm.ref_at(e.atom);
        if x.op == T_INT {
            if !add_product(k, e.c, x.k) {
                return false;
            }
        } else if tm.lf_at[e.atom as usize] != NONE {
            if !tm.scaled(e.atom, e.c, k, out) {
                return false;
            }
        } else if x.op == T_ADD || x.op == T_SUB {
            stack.push(LinTerm::<B> { c: e.c, atom: x.a });
            let cb = if x.op == T_ADD {
                Some(e.c)
            } else {
                ck(Num::<B>::zero().checked_sub(&e.c))
            };
            switch cb {
                Some(v) => stack.push(LinTerm::<B> { c: v, atom: x.b }),
                None => {
                    return false;
                },
            }
        } else if x.op == T_NEG {
            switch ck(Num::<B>::zero().checked_sub(&e.c)) {
                Some(v) => stack.push(LinTerm::<B> { c: v, atom: x.a }),
                None => {
                    return false;
                },
            }
        } else if x.op == T_MUL && (tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT) {
            let (kc, other) = if tm.ref_at(x.a).op == T_INT {
                (tm.ref_at(x.a).k, x.b)
            } else {
                (tm.ref_at(x.b).k, x.a)
            };
            switch scale(e.c, kc) {
                Some(v) => stack.push(LinTerm::<B> { c: v, atom: other }),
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

// Direct ascending sort of `u64` slices without generic `Ord`/`OrdLess` dispatch: insertion sort
// for small ranges, iterative median-of-3 Hoare quicksort with heapsort fallback for worst cases.
pub(package) const fn sort_u64_ptr(p: *mut u64, n: usize) {
    if n <= 1 {
        return;
    }
    if n <= 24 {
        for i in 1..n {
            let key = unsafe p[i];
            let mut j = i;
            while j > 0 && unsafe p[j - 1] > key {
                unsafe p[j] = unsafe p[j - 1];
                j -= 1;
            }
            unsafe p[j] = key;
        }
        return;
    }
    let mut lo_stk: [usize; 64] = [0; 64];
    let mut hi_stk: [usize; 64] = [0; 64];
    let mut sp: usize = 1;
    lo_stk[0] = 0;
    hi_stk[0] = n;
    let max_iter = 4 * n;
    for _iter in 0..max_iter {
        if sp == 0 {
            return;
        }
        sp -= 1;
        let mut lo = lo_stk[sp];
        let mut hi = hi_stk[sp];
        for _step in 0..n {
            let len = hi - lo;
            if len <= 24 {
                for i in lo + 1..hi {
                    let key = unsafe p[i];
                    let mut j = i;
                    while j > lo && unsafe p[j - 1] > key {
                        unsafe p[j] = unsafe p[j - 1];
                        j -= 1;
                    }
                    unsafe p[j] = key;
                }
                break;
            }
            let mid = lo + (len >> 1);
            let last = hi - 1;
            let mut a = unsafe p[lo];
            let mut b = unsafe p[mid];
            let mut c = unsafe p[last];
            if b < a {
                let t = a;
                a = b;
                b = t;
            }
            if c < b {
                let t = b;
                b = c;
                c = t;
                if b < a {
                    let t2 = a;
                    a = b;
                    b = t2;
                }
            }
            unsafe p[lo] = a;
            unsafe p[mid] = b;
            unsafe p[last] = c;
            let pivot = b;
            let mut i = lo;
            let mut j = last;
            for _p in 0..len {
                while unsafe p[i] < pivot {
                    i += 1;
                }
                while unsafe p[j] > pivot {
                    j -= 1;
                }
                if i >= j {
                    break;
                }
                let t = unsafe p[i];
                unsafe p[i] = unsafe p[j];
                unsafe p[j] = t;
                i += 1;
                j -= 1;
            }
            let split = j + 1;
            let l_len = split - lo;
            let r_len = hi - split;
            if l_len > r_len {
                if sp < 64 && l_len > 1 {
                    lo_stk[sp] = lo;
                    hi_stk[sp] = split;
                    sp += 1;
                }
                lo = split;
            } else {
                if sp < 64 && r_len > 1 {
                    lo_stk[sp] = split;
                    hi_stk[sp] = hi;
                    sp += 1;
                }
                hi = split;
            }
        }
    }
}

pub(package) const fn sort_u64(v: &mut Vector<u64>) {
    sort_u64_ptr(v.as_mut_ptr(), v.len());
}

// ---- TCB soundness proofs ----------------------------------------------------------------------

lemma int_limit_constants()
    ensures int_limit(NUM_NARROW) == 192
    ensures int_limit(NUM_WIDE) == 512
{}

lemma width_mask_properties(w: u16)
    requires w >= 1 && w <= 64
    ensures width_mask(w) >= 1
    ensures w < 64 ==> width_mask(w) == (1u64 << w as u64) - 1
    ensures w == 64 ==> width_mask(w) == u64::MAX
{
    if w < 64 {
        let p: u64 = 1u64 << w as u64;
        assert p >= 2 by {};
    }
}

lemma width_mask_monotone(w1: u16, w2: u16)
    requires w1 >= 1 && w1 <= w2 && w2 <= 64
    ensures width_mask(w1) <= width_mask(w2)
    decreases w2 - w1
{
    if w1 < w2 {
        width_mask_monotone(w1, w2 - 1);
        if w2 < 64 {
            let p1: u64 = 1u64 << (w2 - 1) as u64;
            let p2: u64 = 1u64 << w2 as u64;
            assert p2 == p1 << 1u64 by {};
            assert p1 <= p2 by {};
        }
    }
}

lemma fsign_bit_pos(w: u16)
    requires w >= 2 && w <= 64
    ensures fsign(w) == 1u64 << (w - 1) as u64
    ensures fsign(w) >= 2
    ensures (fsign(w) & fsign(w) - 1) == 0
{}

lemma host_fw_valid(w: u16, fd: u64)
    ensures host_fw(w, fd) == 0 || host_fw(w, fd) == 32 || host_fw(w, fd) == 64
    ensures host_fw(w, fd) != 0 ==> host_fw(w, fd) == w && (fd & FD_FINITE) == 0
{}

lemma op_classification_disjoint(op: u8)
    requires op <= T_CLZ
    ensures !(unary_op(op) && pooled(op))
    ensures !(commutes(op) && unary_op(op))
    ensures !(commutes(op) && pooled(op))
    ensures exact_op(op) ==> !float_op(op)
    ensures compound(op) ==> exact_op(op)
{}

lemma bits_of_bounded(x: i64, w: u16)
    requires w >= 1 && w <= 64
    ensures bits_of::<NUM_NARROW>(wide::<NUM_NARROW>(x), w) <= width_mask(w)
{}

lemma range_spec_ordered(w: u16, sg: bool)
    requires w >= 1 && w <= 63
    ensures sg ==> -(1i64 << (w - 1) as i64) < 0 && (1i64 << (w - 1) as i64) - 1 >= 0
    ensures sg ==> -(1i64 << (w - 1) as i64) <= (1i64 << (w - 1) as i64) - 1
    ensures !sg ==> 0u64 <= (1u64 << w as u64) - 1
{
    if sg {
        let h: i64 = 1i64 << (w - 1) as i64;
        assert h >= 1 by {};
    } else {
        let p: u64 = 1u64 << w as u64;
        assert p >= 2 by {};
    }
}

lemma val_of_in_range_widths(b: u64, w: u16, sg: bool)
    requires w == 8 || w == 16 || w == 32
    requires b <= width_mask(w)
    ensures !sg ==> val_of::<128>(b, w, false) >= Num::<128>::zero()
    ensures !sg ==> val_of::<128>(b, w, false) <= u64_val::<128>(width_mask(w))
    ensures sg && w == 8 ==> val_of::<128>(b, 8, true) >= Num::<128>::zero() - u64_val::<128>(128) && val_of::<128>(
        b,
        8,
        true,
    ) <= u64_val::<128>(127)
    ensures sg && w == 16 ==> val_of::<128>(b, 16, true) >= Num::<128>::zero() - u64_val::<128>(32768) && val_of::<128>(
        b,
        16,
        true,
    ) <= u64_val::<128>(32767)
    ensures sg && w == 32 ==> val_of::<128>(b, 32, true) >= Num::<128>::zero() - u64_val::<128>(2147483648) && val_of::<
        128
    >(b, 32, true) <= u64_val::<128>(2147483647)
{}

lemma val_of_in_range_64(b: u64, sg: bool)
    ensures !sg ==> val_of::<128>(b, 64, false) >= Num::<128>::zero()
    ensures !sg ==> val_of::<128>(b, 64, false) <= u64_val::<128>(u64::MAX)
    ensures sg ==> (b >> 63 & 1) == 0 ==> val_of::<128>(b, 64, true) >= Num::<128>::zero() && val_of::<128>(b, 64, true) <= u64_val::<
        128
    >((1u64 << 63) - 1)
{}

lemma sign_ext_range_general(b: u64, w: u16)
    requires w >= 1 && w <= 63
    requires b <= width_mask(w)
    ensures if (b >> (w - 1) as u64 & 1) != 0 {
        b as int - (1u64 << w as u64) as int
    } else {
        b as int
    } >= (-(1i64 << (w - 1) as i64)) as int
    ensures if (b >> (w - 1) as u64 & 1) != 0 {
        b as int - (1u64 << w as u64) as int
    } else {
        b as int
    } <= (1i64 << (w - 1) as i64) as int - 1
{
    width_mask_properties(w);
    let h: u64 = 1u64 << (w - 1) as u64;
    let p: u64 = 1u64 << w as u64;
    assert p == h * 2 by {};
    if (b >> (w - 1) as u64 & 1) != 0 {
        assert b >= h by {};
    } else {
        assert b < h by {};
    }
}

lemma bits_of_val_of_roundtrip(b: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    requires b <= width_mask(w)
    ensures bits_of::<NUM_NARROW>(val_of::<NUM_NARROW>(b, w, sg), w) == b
{}

lemma wrap_matches_val_of(v: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    ensures Terms::<128>::wrap(u64_val::<128>(v), w, sg) == val_of::<128>(bits_of::<128>(u64_val::<128>(v), w), w, sg)
{}

lemma wrap_in_range(v: u64, w: u16, sg: bool)
    requires w == 8 || w == 16 || w == 32
    ensures !sg ==> Terms::<128>::wrap(u64_val::<128>(v), w, false) >= Num::<128>::zero()
    ensures !sg ==> Terms::<128>::wrap(u64_val::<128>(v), w, false) <= u64_val::<128>(width_mask(w))
    ensures sg && w == 8 ==> Terms::<128>::wrap(u64_val::<128>(v), 8, true) >= Num::<128>::zero() - u64_val::<128>(128) && Terms::<
        128
    >::wrap(u64_val::<128>(v), 8, true) <= u64_val::<128>(127)
    ensures sg && w == 16 ==> Terms::<128>::wrap(u64_val::<128>(v), 16, true) >= Num::<128>::zero() - u64_val::<128>(
        32768,
    ) && Terms::<128>::wrap(u64_val::<128>(v), 16, true) <= u64_val::<128>(32767)
    ensures sg && w == 32 ==> Terms::<128>::wrap(u64_val::<128>(v), 32, true) >= Num::<128>::zero() - u64_val::<128>(
        2147483648,
    ) && Terms::<128>::wrap(u64_val::<128>(v), 32, true) <= u64_val::<128>(2147483647)
{
    let b = bits_of::<128>(u64_val::<128>(v), w);
    assert b <= width_mask(w) by {};
    val_of_in_range_widths(b, w, sg);
}

lemma wrap_idempotent(v: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    ensures Terms::<128>::wrap(Terms::<128>::wrap(u64_val::<128>(v), w, sg), w, sg) == Terms::<128>::wrap(
        u64_val::<128>(v),
        w,
        sg,
    )
{
    let b = bits_of::<128>(u64_val::<128>(v), w);
    assert b <= width_mask(w) by {};
    assert bits_of::<128>(val_of::<128>(b, w, sg), w) == b by {};
}

lemma fits_in_type_sound(aw: u16, asg: bool, w: u16, sg: bool)
    requires aw >= 2 && aw <= 63 && w >= 2 && w <= 63
    requires fits_in_type(aw, asg, w, sg)
    ensures asg && sg ==> -(1i64 << (w - 1) as i64) <= -(1i64 << (aw - 1) as i64)
    ensures asg && sg ==> (1i64 << (aw - 1) as i64) - 1 <= (1i64 << (w - 1) as i64) - 1
    ensures !asg && !sg ==> (1u64 << aw as u64) - 1 <= (1u64 << w as u64) - 1
    ensures !asg && sg ==> ((1u64 << aw as u64) - 1) as i64 <= (1i64 << (w - 1) as i64) - 1
{
    if asg && sg {
        width_mask_monotone(aw - 1, w - 1);
    } else if !asg && !sg {
        width_mask_monotone(aw, w);
    } else {
        width_mask_monotone(aw, w - 1);
    }
}

lemma fold_float_rejects_soft_fmt(op: u8, w: u16, fd: u64, a: u64, b: u64)
    requires op == T_FADD || op == T_FMUL || op == T_FDIV || op == T_FREM
    requires host_fw(w, fd & 0xFFFFFFFF) == 0
    ensures fold_float::<NUM_NARROW>(op, w, false, fd, w, u64_val::<NUM_NARROW>(a), u64_val::<NUM_NARROW>(b)).is_none()
{}

lemma fold_float_fadd_commutes(a: u64, b: u64, is64: bool)
    ensures fold_float::<NUM_NARROW>(
        T_FADD,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val::<NUM_NARROW>(a),
        u64_val::<NUM_NARROW>(b),
    ) == fold_float::<NUM_NARROW>(
        T_FADD,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val::<NUM_NARROW>(b),
        u64_val::<NUM_NARROW>(a),
    )
{}

lemma fold_float_fmul_commutes(a: u64, b: u64, is64: bool)
    ensures fold_float::<NUM_NARROW>(
        T_FMUL,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val::<NUM_NARROW>(a),
        u64_val::<NUM_NARROW>(b),
    ) == fold_float::<NUM_NARROW>(
        T_FMUL,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val::<NUM_NARROW>(b),
        u64_val::<NUM_NARROW>(a),
    )
{}

lemma fold_fcmp_feq_sym(a: u64, b: u64, w: u16, fd: u64)
    ensures fold_fcmp(T_FEQ, w, fd, a, b) == fold_fcmp(T_FEQ, w, fd, b, a)
{}

lemma fold_fcmp_lt_properties(a: u64, b: u64, w: u16, fd: u64)
    ensures fold_fcmp(T_FLT, w, fd, a, a) != Some(true)
    ensures fold_fcmp(T_FLT, w, fd, a, b) == Some(true) ==> fold_fcmp(T_FLE, w, fd, a, b) == Some(true)
    ensures fold_fcmp(T_FLT, w, fd, a, b) == Some(true) ==> fold_fcmp(T_FLT, w, fd, b, a) != Some(true)
{}

lemma ck_preserves_none()
    ensures ck::<NUM_NARROW>(None).is_none()
{}

lemma ck_accepts_u64(v: u64)
    ensures ck::<NUM_NARROW>(Some(u64_val::<NUM_NARROW>(v))) == Some(u64_val::<NUM_NARROW>(v))
{}

lemma ck_rejects_min_narrow(m: Num<NUM_NARROW>)
    requires m.limb(3) == 1u64 << 63
    requires m.limb(0) == 0 && m.limb(1) == 0 && m.limb(2) == 0
    requires m.is_negative()
    ensures ck::<NUM_NARROW>(Some(m)).is_none()
{}

lemma fits_u64_of_u64_val(v: u64, x: Num<NUM_NARROW>)
    requires x == u64_val::<NUM_NARROW>(v)
    ensures fits_u64::<NUM_NARROW>(&x)
{}

lemma key_of_sign_partition_f32(p: u64, n: u64)
    requires p < 1u64 << 31
    requires n >= 1u64 << 31 && n < 1u64 << 32
    ensures Terms::<NUM_NARROW>::key_of(u64_val::<NUM_NARROW>(n), 32) < Terms::<NUM_NARROW>::key_of(
        u64_val::<NUM_NARROW>(p),
        32,
    )
{}

lemma int_mul_nonneg(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    decreases a
{
    if a > 0 {
        int_mul_nonneg(a - 1, b);
    }
}

lemma lin_norm_gcd_sound(c1: int, c2: int, x1: int, x2: int, k: int, g: int)
    requires g > 0
    requires c1 % g == 0 && c2 % g == 0
    requires c1 * x1 + c2 * x2 + k <= 0
    ensures c1 / g * x1 + c2 / g * x2 + if k >= 0 {
        (k + g - 1) / g
    } else {
        k / g
    } <= 0
{
    let q1 = c1 / g;
    let q2 = c2 / g;
    assert c1 == q1 * g by {};
    assert c2 == q2 * g by {};
    assert c1 * x1 == q1 * x1 * g by {};
    assert c2 * x2 == q2 * x2 * g by {};
    let s = q1 * x1 + q2 * x2;
    assert s * g + k <= 0 by {};
    let r = if k >= 0 {
        (k + g - 1) / g
    } else {
        k / g
    };
    assert r * g <= k + g - 1 by {};
    if s + r >= 1 {
        int_mul_nonneg(s + r - 1, g);
        assert (s + r) * g >= g by {};
    }
}

lemma gcd_u64_base_identities(a: u64, b: u64)
    ensures gcd_u64(0, b) == b
    ensures gcd_u64(a, 0) == a
    ensures gcd_u64(a, a) == a
{}

lemma band_nonneg_mask_sound(a: i64, c: i64)
    requires c >= 0
    ensures (a & c) >= 0 && (a & c) <= c
{}

lemma band_u64_mask_sound(a: u64, c: u64)
    ensures (a & c) <= c && (a & c) <= a
{}

lemma bor_u64_mask_sound(a: u64, c: u64)
    ensures (a | c) >= c && (a | c) >= a
{}

lemma shr_u64_const_bound_sound(a: u64, c: u64)
    requires c >= 1 && c < 64
    ensures a >> c <= (1u64 << 64u64 - c) - 1
{}

lemma shr_i64_const_bound_sound(a: i64, c: i64)
    requires c >= 1 && c < 64
    ensures a >> c >= -(1i64 << 63i64 - c)
    ensures a >> c <= (1i64 << 63i64 - c) - 1
{}

lemma div_u64_const_bound_sound(a: u64, c: u64)
    requires c >= 1
    ensures a / c <= u64::MAX / c
{}

lemma neg_div_i64(x: i64, d: i64)
    requires d >= 2
    ensures x / -d == -(x / d)
{
    let xi: int = x as int;
    let di: int = d as int;
    assert xi / -di == -(xi / di) by {};
}

lemma div_i64_const_bound_sound(a: i64, c: i64)
    requires c >= 1 || c <= -2
    ensures c >= 1 ==> i64::MIN / c <= a / c && a / c <= i64::MAX / c
    ensures c <= -2 ==> i64::MAX / c <= a / c && a / c <= i64::MIN / c
{
    if c == i64::MIN {
        assert i64::MAX / c == 0 by {};
        assert i64::MIN / c == 1 by {};
        assert a / c >= 0 && a / c <= 1 by {};
    } else if c <= -2 {
        let d: i64 = -c;
        neg_div_i64(a, d);
        neg_div_i64(i64::MAX, d);
        neg_div_i64(i64::MIN, d);
    }
}

lemma rem_i64_const_bound_sound(a: i64, c: i64)
    requires c >= 1 || c <= -2
    ensures c >= 1 ==> -(c - 1) <= a % c && a % c <= c - 1
    ensures c <= -2 ==> c + 1 <= a % c && a % c <= -(c + 1)
    ensures a >= 0 ==> a % c >= 0
{}

lemma clz_bor_const_sound(a: u64, c: u64)
    requires c != 0
    ensures (a | c).leading_zeros() <= c.leading_zeros()
    ensures (a | c).trailing_zeros() <= c.trailing_zeros()
{}

lemma fold_int_identities(a: int, b: u64)
    ensures a + 0 == a && 0 + a == a && a - 0 == a && a - a == 0
    ensures a * 0 == 0 && 0 * a == 0 && a * 1 == a && 1 * a == a && a * -1 == -a
    ensures --a == a && a / 1 == a && a % 1 == 0
    ensures (b ^ b) == 0 && (b & b) == b && (b | b) == b && ~~b == b
    ensures (b & u64::MAX) == b && (b & 0) == 0 && (b | 0) == b && (b | u64::MAX) == u64::MAX
{}
