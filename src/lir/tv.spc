// Alive2-style bounded translation validation for acyclic pure LIR bodies: symbolically encodes
// pre- and post-pass LIR into exact bit-vectors (`prove::terms`, `prove::blast`), solves for a
// refinement counterexample (`prove::sat`), and checks UNSAT verdicts via `prove::kernel::Lrat`.
// Gated by `SC_LIR_TV=1` in `lir::run` with zero cost when disabled.
import lir::ir as *;
import lir::eval as leval;
import ir::core as core;
import prove::terms as pt;
import prove::blast as pb;
import prove::sat as ps;
import prove::kernel as pk;
import ast::ast as ast;
import stdlib;

/// Validation verdict for a `(before, after)` LIR body pair.
pub(package) const TV_SKIP: u8 = 0;
pub(package) const TV_PROVED: u8 = 1;
pub(package) const TV_MISMATCH: u8 = 2;
pub(package) const TV_TIMEOUT: u8 = 3;

/// Reason for a `TV_MISMATCH` counterexample.
pub(package) const MIS_NONE: u8 = 0;
pub(package) const MIS_VALUE: u8 = 1;
pub(package) const MIS_UB: u8 = 2;
pub(package) const MIS_PANIC: u8 = 3;

const MAX_BLOCKS: usize = 64;
const MAX_INSTS: usize = 512;
const SAT_BUDGET: u32 = 100000;

/// Result of validating one `(before, after)` body pair.
pub(package) struct Verdict {
    pub(package) status: u8,
    pub(package) kind: u8,
    /// Concrete entry-parameter values on `TV_MISMATCH` (`lo`, `hi` for 128-bit values).
    pub(package) arg_lo: Vector<u64>,
    pub(package) arg_hi: Vector<u64>,
    pub(package) before_ret: u64,
    pub(package) after_ret: u64,
}

extend Verdict {
    fn of(status: u8) Verdict {
        return Verdict {
            status: status,
            kind: MIS_NONE,
            arg_lo: Vector::<u64>::new(),
            arg_hi: Vector::<u64>::new(),
            before_ret: 0,
            after_ret: 0,
        };
    }
}

/// Whether runtime LIR translation validation (`SC_LIR_TV=1`) is enabled.
pub(package) fn enabled() bool {
    return stdlib::env_is("SC_LIR_TV", "1");
}

const fn supported_int(t: u8) bool {
    return t >= T_I8 && t <= T_I128;
}

const fn int_bits(t: u8) u16 {
    return 8u16 << (t - T_I8) as u16;
}

const fn op_supported(b: &Body, t: Inst) bool {
    let op = t.op;
    if op == O_ICONST {
        return supported_int(t.ty);
    }
    if op == O_WCONST {
        return t.ty == T_I128 && t.b == 2;
    }
    if op >= O_ADD && op <= O_NOT {
        return supported_int(t.ty);
    }
    if op >= O_ADDO && op <= O_MULO {
        return supported_int(t.ty);
    }
    if op == O_ICMP {
        return t.aux <= C_UGE && supported_int(val_type(b, t.a));
    }
    if op == O_SELECT {
        return supported_int(t.ty) && val_type(b, t.a) == T_I8;
    }
    if op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op == O_BITCAST {
        let st = val_type(b, t.a);
        return supported_int(t.ty) && supported_int(st) && (op != O_BITCAST || t.ty == st);
    }
    if op == O_CLZ || op == O_CTZ || op == O_POPCNT || op == O_BSWAP || op == O_BITREV {
        return supported_int(t.ty) && int_bits(t.ty) <= 64;
    }
    if op == O_MULHU || op == O_MULHS {
        return supported_int(t.ty) && int_bits(t.ty) <= 64;
    }
    if op == O_SECRET || op == O_PUBLIC {
        return supported_int(t.ty);
    }
    if op == O_ASSUME {
        return (t.aux & AK_MASK) == AK_COND && val_type(b, t.a) == T_I8;
    }
    if op == O_JMP || op == O_BR || op == O_SWITCH || op == O_PANIC || op == O_UNREACHABLE {
        return true;
    }
    if op == O_RET {
        return t.a == VNONE || supported_int(val_type(b, t.a));
    }
    return false;
}

const fn val_type(b: &Body, v: Value) u8 {
    if v == VNONE {
        return T_NONE;
    }
    if (v & VPARAM) != 0 {
        return b.params[(v & ~VPARAM) as usize];
    }
    if (v & VFLAG) != 0 {
        return T_I8;
    }
    return b.insts[v as usize].ty;
}

// Topological sort of blocks reachable from block 0; returns false if any cycle exists or bounds fail.
fn topo_reachable(b: &Body, topo: &mut Vector<u32>, reach_flag: &mut Vector<u8>) bool {
    let nb = b.blocks.len();
    if nb == 0 || nb > MAX_BLOCKS || b.insts.len() > MAX_INSTS {
        return false;
    }
    reach_flag.clear();
    reach_flag.resize_default(nb);
    let mut stack = Vector::<u32>::new();
    stack.push(0);
    reach_flag[0] = 1;
    let mut nreach: usize = 0;
    for _step in 0..MAX_BLOCKS * 4 {
        if stack.len() == 0 {
            break;
        }
        let bi = stack.pop().unwrap();
        nreach += 1;
        let blk = b.blocks[bi as usize];
        if blk.len == 0 {
            return false;
        }
        for pk in 0..blk.param_len as usize {
            if !supported_int(b.params[blk.param_start as usize + pk]) {
                return false;
            }
        }
        let end = blk.start + blk.len;
        for ii in blk.start..end {
            if !op_supported(b, b.insts[ii as usize]) {
                return false;
            }
        }
        let term = b.insts[(end - 1) as usize];
        let ne = edge_count(term);
        for k in 0..ne {
            let dst = b.edge_target(edge_of(b, term, k));
            if dst as usize >= nb {
                return false;
            }
            if reach_flag[dst as usize] == 0 {
                reach_flag[dst as usize] = 1;
                stack.push(dst);
            }
        }
    }
    if stack.len() != 0 {
        return false;
    }
    let mut indeg = Vector::<u32>::new();
    indeg.resize_default(nb);
    for bi in 0..nb {
        if reach_flag[bi] == 0 {
            continue;
        }
        let blk = b.blocks[bi];
        let term = b.insts[(blk.start + blk.len - 1) as usize];
        let ne = edge_count(term);
        for k in 0..ne {
            let dst = b.edge_target(edge_of(b, term, k)) as usize;
            indeg[dst] += 1;
        }
    }
    if indeg[0] != 0 {
        return false;
    }
    topo.clear();
    let mut q = Vector::<u32>::new();
    q.push(0);
    let mut qh: usize = 0;
    for _step in 0..MAX_BLOCKS {
        if qh >= q.len() {
            break;
        }
        let bi = q[qh];
        qh += 1;
        topo.push(bi);
        let blk = b.blocks[bi as usize];
        let term = b.insts[(blk.start + blk.len - 1) as usize];
        let ne = edge_count(term);
        for k in 0..ne {
            let dst = b.edge_target(edge_of(b, term, k)) as usize;
            indeg[dst] -= 1;
            if indeg[dst] == 0 {
                q.push(dst as u32);
            }
        }
    }
    return topo.len() == nreach;
}

/// Whether `b` is a bounded, pure scalar-integer (acyclic or cyclic for FastCheck) or wide-SIMD
/// body eligible for translation validation.
pub(package) fn eligible(b: &Body) bool {
    if b.blocks.len() == 0 || b.blocks.len() > MAX_BLOCKS || b.insts.len() > MAX_INSTS {
        return false;
    }
    let mut topo = Vector::<u32>::new();
    let mut rf = Vector::<u8>::new();
    if topo_reachable(b, &mut topo, &mut rf) {
        return true;
    }
    if scalar_fast_eligible(b) {
        return true;
    }
    return is_f2_linear_body(b) || is_lane_uniform_body(b);
}

fn u64_term(tm: &mut pt::Terms, v: u64, w: u16) u32 {
    let masked = if w >= 64 {
        v
    } else {
        v & (1u64 << w as u64) - 1
    };
    return tm.int(pt::u64_val(masked), w, false);
}

fn u128_term(tm: &mut pt::Terms, lo: u64, hi: u64) u32 {
    return tm.int(pt::Num::from_u128_limbs(lo, hi), 128, false);
}

fn as_signed(tm: &mut pt::Terms, x: u32, w: u16) u32 {
    return tm.unary(pt::T_CAST, x, w, true);
}

fn as_unsigned(tm: &mut pt::Terms, x: u32, w: u16) u32 {
    return tm.unary(pt::T_CAST, x, w, false);
}

fn swar_popcnt(tm: &mut pt::Terms, x0: u32, w: u16) u32 {
    let mut x = x0;
    let m1 = u64_term(tm, 0x5555555555555555u64, w);
    let m2 = u64_term(tm, 0x3333333333333333u64, w);
    let m4 = u64_term(tm, 0x0F0F0F0F0F0F0F0Fu64, w);
    let s1 = u64_term(tm, 1, w);
    let s2 = u64_term(tm, 2, w);
    let s4 = u64_term(tm, 4, w);
    let a1 = tm.arith(pt::T_BAND, x, m1, w, false);
    let b1 = tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, s1, w, false), m1, w, false);
    x = tm.unary(pt::T_CAST, tm.arith(pt::T_ADD, a1, b1, pt::W_INT, true), w, false);
    let a2 = tm.arith(pt::T_BAND, x, m2, w, false);
    let b2 = tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, s2, w, false), m2, w, false);
    x = tm.unary(pt::T_CAST, tm.arith(pt::T_ADD, a2, b2, pt::W_INT, true), w, false);
    let a4 = tm.arith(pt::T_BAND, x, m4, w, false);
    let b4 = tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, s4, w, false), m4, w, false);
    x = tm.unary(pt::T_CAST, tm.arith(pt::T_ADD, a4, b4, pt::W_INT, true), w, false);
    if w >= 16 {
        let s8 = u64_term(tm, 8, w);
        x = tm.unary(
            pt::T_CAST,
            tm.arith(pt::T_ADD, x, tm.arith(pt::T_SHR, x, s8, w, false), pt::W_INT, true),
            w,
            false,
        );
    }
    if w >= 32 {
        let s16 = u64_term(tm, 16, w);
        x = tm.unary(
            pt::T_CAST,
            tm.arith(pt::T_ADD, x, tm.arith(pt::T_SHR, x, s16, w, false), pt::W_INT, true),
            w,
            false,
        );
    }
    if w >= 64 {
        let s32 = u64_term(tm, 32, w);
        x = tm.unary(
            pt::T_CAST,
            tm.arith(pt::T_ADD, x, tm.arith(pt::T_SHR, x, s32, w, false), pt::W_INT, true),
            w,
            false,
        );
    }
    let mfin = u64_term(tm, 0x7Fu64, w);
    return tm.arith(pt::T_BAND, x, mfin, w, false);
}

fn encode_bswap(tm: &mut pt::Terms, x: u32, w: u16) u32 {
    if w == 8 {
        return x;
    }
    let nbytes = (w / 8) as u64;
    let mask = u64_term(tm, 0xFF, w);
    let mut acc = u64_term(tm, 0, w);
    for i in 0..nbytes {
        let sh_r = u64_term(tm, i * 8, w);
        let sh_l = u64_term(tm, (nbytes - 1 - i) * 8, w);
        let byte = tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, sh_r, w, false), mask, w, false);
        let placed = tm.arith(pt::T_SHL, byte, sh_l, w, false);
        acc = tm.arith(pt::T_BOR, acc, placed, w, false);
    }
    return acc;
}

fn encode_bitrev(tm: &mut pt::Terms, x0: u32, w: u16) u32 {
    let mut x = x0;
    let m1 = u64_term(tm, 0x5555555555555555u64, w);
    let m2 = u64_term(tm, 0x3333333333333333u64, w);
    let m4 = u64_term(tm, 0x0F0F0F0F0F0F0F0Fu64, w);
    let s1 = u64_term(tm, 1, w);
    let s2 = u64_term(tm, 2, w);
    let s4 = u64_term(tm, 4, w);
    x = tm.arith(
        pt::T_BOR,
        tm.arith(pt::T_SHL, tm.arith(pt::T_BAND, x, m1, w, false), s1, w, false),
        tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, s1, w, false), m1, w, false),
        w,
        false,
    );
    x = tm.arith(
        pt::T_BOR,
        tm.arith(pt::T_SHL, tm.arith(pt::T_BAND, x, m2, w, false), s2, w, false),
        tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, s2, w, false), m2, w, false),
        w,
        false,
    );
    x = tm.arith(
        pt::T_BOR,
        tm.arith(pt::T_SHL, tm.arith(pt::T_BAND, x, m4, w, false), s4, w, false),
        tm.arith(pt::T_BAND, tm.arith(pt::T_SHR, x, s4, w, false), m4, w, false),
        w,
        false,
    );
    return encode_bswap(tm, x, w);
}

struct Encoded {
    ub: u32, // bool term: body hit UB
    panicked: u32, // bool term: body hit O_PANIC
    has_ret: bool,
    ret_ty: u8,
    ret: u32, // return value term (valid when !ub && !panicked)
}

fn encode_body(tm: &mut pt::Terms, b: &Body, topo: &Vector<u32>, entry_args: &Vector<u32>) Option<Encoded> {
    let nb = b.blocks.len();
    let ni = b.insts.len();
    let np = b.params.len();
    let f_false = tm.boolean(false);
    let f_true = tm.boolean(true);

    let mut reach = Vector::<u32>::new();
    reach.resize_default(nb);
    for i in 0..nb {
        reach[i] = f_false;
    }
    reach[0] = f_true;

    let mut pval = Vector::<u32>::new();
    pval.resize_default(np);
    let mut phas = Vector::<bool>::new();
    phas.resize_default(np);
    let entry = b.blocks[0];
    if entry.param_len as usize != entry_args.len() {
        return None;
    }
    for k in 0..entry.param_len as usize {
        let pi = entry.param_start as usize + k;
        pval[pi] = entry_args[k];
        phas[pi] = true;
    }

    let mut ival = Vector::<u32>::new();
    ival.resize_default(ni);
    let mut fval = Vector::<u32>::new();
    fval.resize_default(ni);

    let mut any_ub = f_false;
    let mut any_panic = f_false;
    let mut has_ret = false;
    let mut ret_ty: u8 = T_NONE;
    let mut ret_val: u32 = pt::NONE;

    for ti in 0..topo.len() {
        let bi = topo[ti] as usize;
        let blk = b.blocks[bi];
        let rc = reach[bi];
        // Initialize any unseeded block parameters (should not happen for reachable blocks).
        for pk in 0..blk.param_len as usize {
            let pi = blk.param_start as usize + pk;
            if !phas[pi] {
                pval[pi] = u64_term(tm, 0, int_bits(b.params[pi]));
                phas[pi] = true;
            }
        }
        let end = blk.start + blk.len;
        for ii in blk.start..end {
            let t = b.insts[ii as usize];
            let op = t.op;
            if op == O_ICONST {
                let v = t.b as u64 << 32 | t.a as u64;
                ival[ii as usize] = u64_term(tm, v, int_bits(t.ty));
                continue;
            }
            if op == O_WCONST {
                let lo = b.words[t.a as usize];
                let hi = b.words[t.a as usize + 1];
                ival[ii as usize] = u128_term(tm, lo, hi);
                continue;
            }
            if op == O_SECRET || op == O_PUBLIC {
                ival[ii as usize] = lookup(t.a, &ival, &fval, &pval);
                continue;
            }
            if op == O_ASSUME {
                let av = lookup(t.a, &ival, &fval, &pval);
                let z = u64_term(tm, 0, 8);
                let cond = tm.cmp(pt::T_NE, av, z);
                let bad = tm.and(rc, tm.not(cond));
                any_ub = tm.or(any_ub, bad);
                continue;
            }
            if op == O_ADD || op == O_SUB || op == O_MUL {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                let top = if op == O_ADD {
                    pt::T_ADD
                } else if op == O_SUB {
                    pt::T_SUB
                } else {
                    pt::T_MUL
                };
                let exact_u = tm.arith(top, a, bv, pt::W_INT, true);
                ival[ii as usize] = tm.unary(pt::T_CAST, exact_u, w, false);
                if (t.aux & ARITH_NUW) != 0 {
                    let ok = tm.in_type(exact_u, w, false);
                    any_ub = tm.or(any_ub, tm.and(rc, tm.not(ok)));
                }
                if (t.aux & ARITH_NSW) != 0 {
                    let sa = as_signed(tm, a, w);
                    let sb = as_signed(tm, bv, w);
                    let exact_s = tm.arith(top, sa, sb, pt::W_INT, true);
                    let ok = tm.in_type(exact_s, w, true);
                    any_ub = tm.or(any_ub, tm.and(rc, tm.not(ok)));
                }
                continue;
            }
            if op == O_NEG {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                let exact_u = tm.unary(pt::T_NEG, a, pt::W_INT, true);
                ival[ii as usize] = tm.unary(pt::T_CAST, exact_u, w, false);
                if (t.aux & ARITH_NUW) != 0 {
                    let z = u64_term(tm, 0, w);
                    any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_NE, a, z)));
                }
                if (t.aux & ARITH_NSW) != 0 {
                    let sa = as_signed(tm, a, w);
                    let exact_s = tm.unary(pt::T_NEG, sa, pt::W_INT, true);
                    let ok = tm.in_type(exact_s, w, true);
                    any_ub = tm.or(any_ub, tm.and(rc, tm.not(ok)));
                }
                continue;
            }
            if op == O_NOT {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                ival[ii as usize] = tm.unary(pt::T_BNOT, a, w, false);
                continue;
            }
            if op == O_AND || op == O_OR || op == O_XOR {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                let top = if op == O_AND {
                    pt::T_BAND
                } else if op == O_OR {
                    pt::T_BOR
                } else {
                    pt::T_BXOR
                };
                ival[ii as usize] = tm.arith(top, a, bv, w, false);
                continue;
            }
            if op == O_UDIV || op == O_UREM {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                let z = u64_term(tm, 0, w);
                let div0 = tm.cmp(pt::T_EQ, bv, z);
                any_ub = tm.or(any_ub, tm.and(rc, div0));
                if op == O_UDIV {
                    ival[ii as usize] = tm.arith(pt::T_DIV, a, bv, w, false);
                    if (t.aux & DIV_EXACT) != 0 {
                        let rem = tm.arith(pt::T_REM, a, bv, w, false);
                        any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_NE, rem, z)));
                    }
                } else {
                    ival[ii as usize] = tm.arith(pt::T_REM, a, bv, w, false);
                }
                continue;
            }
            if op == O_SDIV || op == O_SREM {
                let w = int_bits(t.ty);
                let sa = as_signed(tm, lookup(t.a, &ival, &fval, &pval), w);
                let sb = as_signed(tm, lookup(t.b, &ival, &fval, &pval), w);
                let sz = tm.int(pt::Num::zero(), w, true);
                let sm1 = tm.int(pt::wide(-1), w, true);
                let (smin_n, _) = pt::Terms::range(w, true);
                let smin = tm.int(smin_n, w, true);
                let div0 = tm.cmp(pt::T_EQ, sb, sz);
                let ovf = tm.and(tm.cmp(pt::T_EQ, sa, smin), tm.cmp(pt::T_EQ, sb, sm1));
                any_ub = tm.or(any_ub, tm.and(rc, tm.or(div0, ovf)));
                if op == O_SDIV {
                    let q = tm.arith(pt::T_DIV, sa, sb, w, true);
                    ival[ii as usize] = as_unsigned(tm, q, w);
                    if (t.aux & DIV_EXACT) != 0 {
                        let rem = tm.arith(pt::T_REM, sa, sb, w, true);
                        any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_NE, rem, sz)));
                    }
                } else {
                    let r = tm.arith(pt::T_REM, sa, sb, w, true);
                    ival[ii as usize] = as_unsigned(tm, r, w);
                }
                continue;
            }
            if op == O_SHL || op == O_LSHR || op == O_ASHR {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                let bw = int_bits(val_type(b, t.b));
                let b_w = if bw == w {
                    bv
                } else if bw < w {
                    tm.unary(pt::T_CAST, bv, w, false)
                } else {
                    bv
                };
                let wlim = tm.int(
                    pt::wide(w),
                    if bw > w {
                        bw
                    } else {
                        w
                    },
                    false,
                );
                let oob = tm.cmp(pt::T_LE, wlim, b_w);
                any_ub = tm.or(any_ub, tm.and(rc, oob));
                let sh_amt = if bw == w {
                    bv
                } else {
                    tm.unary(pt::T_CAST, bv, w, false)
                };
                if op == O_SHL {
                    let r = tm.arith(pt::T_SHL, a, sh_amt, w, false);
                    ival[ii as usize] = r;
                    if (t.aux & ARITH_NUW) != 0 {
                        let back = tm.arith(pt::T_SHR, r, sh_amt, w, false);
                        any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_NE, back, a)));
                    }
                    if (t.aux & ARITH_NSW) != 0 {
                        let sr = as_signed(tm, r, w);
                        let sa = as_signed(tm, a, w);
                        let back = tm.arith(pt::T_SHR, sr, sh_amt, w, true);
                        any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_NE, back, sa)));
                    }
                } else if op == O_LSHR {
                    let r = tm.arith(pt::T_SHR, a, sh_amt, w, false);
                    ival[ii as usize] = r;
                    if (t.aux & SH_EXACT) != 0 {
                        let back = tm.arith(pt::T_SHL, r, sh_amt, w, false);
                        any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_NE, back, a)));
                    }
                } else {
                    let sa = as_signed(tm, a, w);
                    let r = tm.arith(pt::T_SHR, sa, sh_amt, w, true);
                    ival[ii as usize] = as_unsigned(tm, r, w);
                }
                continue;
            }
            if op == O_ADDO || op == O_SUBO || op == O_MULO {
                let w = int_bits(t.ty);
                let sg = (t.aux & OV_SIGNED) != 0;
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                let top = if op == O_ADDO {
                    pt::T_ADD
                } else if op == O_SUBO {
                    pt::T_SUB
                } else {
                    pt::T_MUL
                };
                let (xa, xb) = if sg {
                    (as_signed(tm, a, w), as_signed(tm, bv, w))
                } else {
                    (a, bv)
                };
                let exact = tm.arith(top, xa, xb, pt::W_INT, true);
                ival[ii as usize] = tm.unary(pt::T_CAST, exact, w, false);
                let fits = tm.in_type(exact, w, sg);
                fval[ii as usize] = tm.unary(pt::T_CAST, tm.not(fits), 8, false);
                continue;
            }
            if op == O_ICMP {
                let w = int_bits(val_type(b, t.a));
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                let cc = t.aux;
                let sg = cc >= C_SLT && cc <= C_SGE;
                let (xa, xb) = if sg {
                    (as_signed(tm, a, w), as_signed(tm, bv, w))
                } else {
                    (a, bv)
                };
                let cb = if cc == C_EQ {
                    tm.cmp(pt::T_EQ, xa, xb)
                } else if cc == C_NE {
                    tm.cmp(pt::T_NE, xa, xb)
                } else if cc == C_SLT || cc == C_ULT {
                    tm.cmp(pt::T_LT, xa, xb)
                } else if cc == C_SLE || cc == C_ULE {
                    tm.cmp(pt::T_LE, xa, xb)
                } else if cc == C_SGT || cc == C_UGT {
                    tm.cmp(pt::T_LT, xb, xa)
                } else {
                    tm.cmp(pt::T_LE, xb, xa)
                };
                ival[ii as usize] = tm.unary(pt::T_CAST, cb, 8, false);
                continue;
            }
            if op == O_SELECT {
                let w = int_bits(t.ty);
                let cond = lookup(t.a, &ival, &fval, &pval);
                let tb = lookup(t.b, &ival, &fval, &pval);
                let fb = lookup(t.c, &ival, &fval, &pval);
                let cb = tm.cmp(pt::T_NE, cond, u64_term(tm, 0, 8));
                ival[ii as usize] = tm.choose(cb, tb, fb, w);
                continue;
            }
            if op == O_ZEXT || op == O_TRUNC || op == O_BITCAST {
                let dw = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                ival[ii as usize] = if int_bits(val_type(b, t.a)) == dw {
                    a
                } else {
                    tm.unary(pt::T_CAST, a, dw, false)
                };
                continue;
            }
            if op == O_SEXT {
                let sw = int_bits(val_type(b, t.a));
                let dw = int_bits(t.ty);
                let sa = as_signed(tm, lookup(t.a, &ival, &fval, &pval), sw);
                let se = tm.unary(pt::T_CAST, sa, dw, true);
                ival[ii as usize] = as_unsigned(tm, se, dw);
                continue;
            }
            if op == O_CLZ || op == O_CTZ {
                let w = int_bits(t.ty);
                let a = lookup(t.a, &ival, &fval, &pval);
                if (t.aux & CNT_NONZERO) != 0 {
                    let z = u64_term(tm, 0, w);
                    any_ub = tm.or(any_ub, tm.and(rc, tm.cmp(pt::T_EQ, a, z)));
                }
                let mode: i64 = ast::pick(op == O_CLZ, 0i64, 2i64);
                ival[ii as usize] = tm.clz(a, mode, w, false);
                continue;
            }
            if op == O_POPCNT {
                let w = int_bits(t.ty);
                ival[ii as usize] = swar_popcnt(tm, lookup(t.a, &ival, &fval, &pval), w);
                continue;
            }
            if op == O_BSWAP {
                let w = int_bits(t.ty);
                ival[ii as usize] = encode_bswap(tm, lookup(t.a, &ival, &fval, &pval), w);
                continue;
            }
            if op == O_BITREV {
                let w = int_bits(t.ty);
                ival[ii as usize] = encode_bitrev(tm, lookup(t.a, &ival, &fval, &pval), w);
                continue;
            }
            if op == O_MULHU || op == O_MULHS {
                let w = int_bits(t.ty);
                let dw = w * 2;
                let a = lookup(t.a, &ival, &fval, &pval);
                let bv = lookup(t.b, &ival, &fval, &pval);
                if op == O_MULHU {
                    let a2 = tm.unary(pt::T_CAST, a, dw, false);
                    let b2 = tm.unary(pt::T_CAST, bv, dw, false);
                    let p2 = tm.unary(pt::T_CAST, tm.arith(pt::T_MUL, a2, b2, pt::W_INT, true), dw, false);
                    let sh = tm.int(pt::wide(w), dw, false);
                    let hi = tm.arith(pt::T_SHR, p2, sh, dw, false);
                    ival[ii as usize] = tm.unary(pt::T_CAST, hi, w, false);
                } else {
                    let a2 = tm.unary(pt::T_CAST, as_signed(tm, a, w), dw, true);
                    let b2 = tm.unary(pt::T_CAST, as_signed(tm, bv, w), dw, true);
                    let p2 = tm.unary(pt::T_CAST, tm.arith(pt::T_MUL, a2, b2, pt::W_INT, true), dw, true);
                    let sh = tm.int(pt::wide(w), dw, false);
                    let hi = tm.arith(pt::T_SHR, p2, sh, dw, true);
                    ival[ii as usize] = as_unsigned(tm, tm.unary(pt::T_CAST, hi, w, true), w);
                }
                continue;
            }
            if op == O_JMP {
                apply_edge(tm, b, t.a, rc, &ival, &fval, &mut pval, &mut phas, &mut reach);
                continue;
            }
            if op == O_BR {
                let cond = lookup(t.a, &ival, &fval, &pval);
                let cb = tm.cmp(pt::T_NE, cond, u64_term(tm, 0, 8));
                let tc = tm.and(rc, cb);
                let fc = tm.and(rc, tm.not(cb));
                apply_edge(tm, b, t.b, tc, &ival, &fval, &mut pval, &mut phas, &mut reach);
                apply_edge(tm, b, t.c, fc, &ival, &fval, &mut pval, &mut phas, &mut reach);
                continue;
            }
            if op == O_SWITCH {
                let swv = lookup(t.a, &ival, &fval, &pval);
                let sw_w = int_bits(val_type(b, t.a));
                let nc = t.aux as usize;
                let mut rem = rc;
                for k in 0..nc {
                    let cv = u64_term(tm, b.words[t.b as usize + k], sw_w);
                    let hit = tm.cmp(pt::T_EQ, swv, cv);
                    let taken = tm.and(rem, hit);
                    let edge = b.pool[t.c as usize + k];
                    apply_edge(tm, b, edge, taken, &ival, &fval, &mut pval, &mut phas, &mut reach);
                    rem = tm.and(rem, tm.not(hit));
                }
                let def_edge = b.pool[t.c as usize + nc];
                apply_edge(tm, b, def_edge, rem, &ival, &fval, &mut pval, &mut phas, &mut reach);
                continue;
            }
            if op == O_PANIC {
                any_panic = tm.or(any_panic, rc);
                continue;
            }
            if op == O_UNREACHABLE {
                any_ub = tm.or(any_ub, rc);
                continue;
            }
            if op == O_RET {
                if t.a != VNONE {
                    let rv = lookup(t.a, &ival, &fval, &pval);
                    let rt = val_type(b, t.a);
                    if !has_ret {
                        has_ret = true;
                        ret_ty = rt;
                        ret_val = rv;
                    } else {
                        ret_val = tm.choose(rc, rv, ret_val, int_bits(rt));
                    }
                }
                continue;
            }
            return None;
        }
    }
    return Some(Encoded { ub: any_ub, panicked: any_panic, has_ret: has_ret, ret_ty: ret_ty, ret: ret_val });
}

const fn lookup(v: Value, ival: &Vector<u32>, fval: &Vector<u32>, pval: &Vector<u32>) u32 {
    if (v & VPARAM) != 0 {
        return pval[(v & ~VPARAM) as usize];
    }
    if (v & VFLAG) != 0 {
        return fval[(v & ~VFLAG) as usize];
    }
    return ival[v as usize];
}

fn apply_edge(
    tm: &mut pt::Terms,
    b: &Body,
    edge: u32,
    cond: u32,
    ival: &Vector<u32>,
    fval: &Vector<u32>,
    pval: &mut Vector<u32>,
    phas: &mut Vector<bool>,
    reach: &mut Vector<u32>,
) {
    let dst = b.edge_target(edge) as usize;
    let blk = b.blocks[dst];
    reach[dst] = tm.or(reach[dst], cond);
    for k in 0..blk.param_len as u32 {
        let pi = (blk.param_start + k) as usize;
        let arg = lookup(b.edge_arg(edge, k), ival, fval, pval);
        if !phas[pi] {
            pval[pi] = arg;
            phas[pi] = true;
        } else {
            pval[pi] = tm.choose(cond, arg, pval[pi], int_bits(b.params[pi]));
        }
    }
}

fn encode_preconditions(tm: &mut pt::Terms, b: &Body, args: &Vector<u32>) u32 {
    let mut pre = tm.boolean(true);
    let entry = b.blocks[0];
    let n = args.len();
    for k in 0..n {
        if k < 64 && (b.bools >> k as u64 & 1) != 0 {
            let w = int_bits(b.params[entry.param_start as usize + k]);
            let one = u64_term(tm, 1, w);
            pre = tm.and(pre, tm.cmp(pt::T_LE, args[k], one));
        }
    }
    let mut i: usize = 0;
    while i + 2 < b.ranges.len() {
        let tag = b.ranges[i];
        let lo_w = b.ranges[i + 1];
        let hi_w = b.ranges[i + 2];
        i += 3;
        let param = (tag >> 1) as usize;
        let sg = (tag & 1) != 0;
        if param < n {
            let w = int_bits(b.params[entry.param_start as usize + param]);
            if w <= 64 {
                if sg {
                    let xv = as_signed(tm, args[param], w);
                    let lov = tm.int(pt::wide(lo_w as i64), w, true);
                    let hiv = tm.int(pt::wide(hi_w as i64), w, true);
                    pre = tm.and(pre, tm.cmp(pt::T_LE, lov, xv));
                    pre = tm.and(pre, tm.cmp(pt::T_LE, xv, hiv));
                } else {
                    let lov = u64_term(tm, lo_w, w);
                    let hiv = u64_term(tm, hi_w, w);
                    pre = tm.and(pre, tm.cmp(pt::T_LE, lov, args[param]));
                    pre = tm.and(pre, tm.cmp(pt::T_LE, args[param], hiv));
                }
            }
        }
    }
    for j in 0..b.rels.len() {
        let rw = b.rels[j];
        let k1 = (rw >> 36) as usize;
        let k2 = (rw >> 12 & 0xFFFFFF) as usize;
        let sg = (rw >> 8 & 1) != 0;
        let rk = rw & 0xFF;
        if k1 < n && k2 < n {
            let w1 = int_bits(b.params[entry.param_start as usize + k1]);
            let w2 = int_bits(b.params[entry.param_start as usize + k2]);
            if w1 == w2 {
                let (xa, xb) = if sg {
                    (as_signed(tm, args[k1], w1), as_signed(tm, args[k2], w2))
                } else {
                    (args[k1], args[k2])
                };
                let c = if rk == REL_EQ {
                    tm.cmp(pt::T_EQ, xa, xb)
                } else if rk == REL_NE {
                    tm.cmp(pt::T_NE, xa, xb)
                } else if rk == REL_LT {
                    tm.cmp(pt::T_LT, xa, xb)
                } else {
                    tm.cmp(pt::T_LE, xa, xb)
                };
                pre = tm.and(pre, c);
            }
        }
    }
    return pre;
}

const fn has_leaf(bl: &pb::Blaster, t: u32) bool {
    for i in 0..bl.leaves.len() {
        if bl.leaves[i] == t {
            return true;
        }
    }
    return false;
}

const fn bits_to_u128(bits: &Vector<u32>, sat: &ps::Sat, w: u16) (u64, u64) {
    let mut lo: u64 = 0;
    let mut hi: u64 = 0;
    let lim = (w as usize).min(bits.len());
    for i in 0..lim {
        let l = bits[i];
        let on = sat.holds(l >> 1) != ((l & 1) != 0);
        if on {
            if i < 64 {
                lo |= 1u64 << i as u64;
            } else if i < 128 {
                hi |= 1u64 << (i - 64) as u64;
            }
        }
    }
    return lo, hi;
}

fn read_leaf_val(bl: &pb::Blaster, sat: &ps::Sat, t: u32, w: u16) (u64, u64) {
    if !has_leaf(bl, t) {
        return 0, 0;
    }
    let mut bits = Vector::<u32>::new();
    bl.leaf_bits(t, &mut bits);
    return bits_to_u128(&bits, sat, w);
}

fn read_expr_val(bl: &mut pb::Blaster, tm: &pt::Terms, sat: &ps::Sat, t: u32, w: u16) u64 {
    let x = tm.at(t);
    if x.op == pt::T_INT {
        return pt::bits_of(tm.num(&x), w);
    }
    let mut bits = Vector::<u32>::new();
    if bl.term_bits(tm, t, w, &mut bits) {
        let (lo, _) = bits_to_u128(&bits, sat, w);
        return lo;
    }
    if has_leaf(bl, t) {
        let (lo, _) = read_leaf_val(bl, sat, t, w);
        return lo;
    }
    return 0;
}

/// Validate that `after` refines `before` for all inputs satisfying `before`'s preconditions and
/// definedness: `after` cannot introduce UB, add/drop a panic, or return a different value.
pub(package) fn validate(before: &Body, after: &Body) Verdict {
    if before.blocks.len() == 0 || after.blocks.len() == 0 {
        return Verdict::of(TV_SKIP);
    }
    let eb = before.blocks[0];
    let ea = after.blocks[0];
    if eb.param_len != ea.param_len {
        return Verdict::of(TV_SKIP);
    }
    let np = eb.param_len as usize;
    let mut any_vec = false;
    for k in 0..np {
        let tb = before.params[eb.param_start as usize + k];
        let ta = after.params[ea.param_start as usize + k];
        if tb != ta {
            return Verdict::of(TV_SKIP);
        }
        if is_vec(tb) {
            any_vec = true;
        }
    }
    // Wide-SIMD algebraic equivalence checkers (F2-linear, F2-bilinear, lane-uniform): exact
    // exhaustive verification without SAT bit-blast blowup.
    if any_vec {
        let f2 = check_f2_linear(before, after);
        if f2.status != TV_SKIP {
            return f2;
        }
        let lu = check_lane_uniform(before, after);
        if lu.status != TV_SKIP {
            return lu;
        }
        return Verdict::of(TV_SKIP);
    }
    // FastCheck pre-filter: sub-millisecond concrete differential evaluation (boundary words +
    // ordered triples + SplitMix64) covering both acyclic and bounded cyclic scalar bodies.
    let fc = fast_check(before, after);
    if fc.status == TV_MISMATCH {
        return fc;
    }
    let mut topo_b = Vector::<u32>::new();
    let mut rf_b = Vector::<u8>::new();
    if !topo_reachable(before, &mut topo_b, &mut rf_b) {
        return Verdict::of(TV_SKIP);
    }
    let mut topo_a = Vector::<u32>::new();
    let mut rf_a = Vector::<u8>::new();
    if !topo_reachable(after, &mut topo_a, &mut rf_a) {
        return Verdict::of(TV_SKIP);
    }
    // Try F2-linear / F2-bilinear exact checkers on wide scalar bit-twiddling / clmul bodies
    // before falling back to full SAT bit-blasting.
    let sf2 = check_f2_linear(before, after);
    if sf2.status != TV_SKIP {
        return sf2;
    }
    if np == 2 {
        let bi = check_f2_bilinear(before, after);
        if bi.status != TV_SKIP {
            return bi;
        }
    }
    let mut tm = pt::Terms::new();
    let mut args = Vector::<u32>::with_capacity(np);
    for k in 0..np {
        let ty = before.params[eb.param_start as usize + k];
        args.push(tm.var(int_bits(ty), false));
    }
    let eb_enc = switch encode_body(&mut tm, before, &topo_b, &args) {
        Some(e) => e,
        None => {
            return Verdict::of(TV_SKIP);
        },
    };
    let ea_enc = switch encode_body(&mut tm, after, &topo_a, &args) {
        Some(e) => e,
        None => {
            return Verdict::of(TV_SKIP);
        },
    };
    if eb_enc.has_ret && ea_enc.has_ret && eb_enc.ret_ty != ea_enc.ret_ty {
        return Verdict::of(TV_SKIP);
    }
    let pre = encode_preconditions(&mut tm, before, &args);
    let before_def = tm.and(pre, tm.not(eb_enc.ub));
    let panic_diff = tm.cmp(pt::T_NE, eb_enc.panicked, ea_enc.panicked);
    let both_ret = tm.and(tm.not(eb_enc.panicked), tm.not(ea_enc.panicked));
    let val_diff = if eb_enc.has_ret && ea_enc.has_ret {
        tm.and(both_ret, tm.cmp(pt::T_NE, eb_enc.ret, ea_enc.ret))
    } else if eb_enc.has_ret != ea_enc.has_ret {
        both_ret
    } else {
        tm.boolean(false)
    };
    let bad = tm.or(ea_enc.ub, tm.or(panic_diff, val_diff));
    let query = tm.and(before_def, bad);

    if tm.is_false(query) {
        return Verdict::of(TV_PROVED);
    }

    let mut bl = pb::Blaster::new();
    bl.reset(true);
    if !bl.assert(&tm, query, true) || !bl.refine_all_abst(&tm) {
        return Verdict::of(TV_SKIP);
    }
    let ub_lit = bl.lit_for(&tm, pb::tlit(ea_enc.ub, pb::SEL_ATOM, true));
    let pan_lit = bl.lit_for(&tm, pb::tlit(panic_diff, pb::SEL_ATOM, true));
    if !bl.refine_all_abst(&tm) {
        return Verdict::of(TV_SKIP);
    }
    let mut sat = ps::Sat::new();
    let mut lr = pk::Lrat::new();
    lr.begin(&bl.cnf);
    let ans = sat.solve_checked(&mut lr, SAT_BUDGET, true);
    if ans == ps::SAT_REFUTED {
        if lr.proved() {
            return Verdict::of(TV_PROVED);
        }
        return Verdict::of(TV_SKIP);
    }
    if ans == ps::SAT_ABORT {
        return Verdict::of(TV_TIMEOUT);
    }
    let mut res = Verdict::of(TV_MISMATCH);
    let ub_hit = ub_lit != pt::NONE && sat.holds(ub_lit >> 1) != ((ub_lit & 1) != 0);
    let pan_hit = pan_lit != pt::NONE && sat.holds(pan_lit >> 1) != ((pan_lit & 1) != 0);
    res.kind = if ub_hit {
        MIS_UB
    } else if pan_hit {
        MIS_PANIC
    } else {
        MIS_VALUE
    };
    for k in 0..np {
        let w = int_bits(before.params[eb.param_start as usize + k]);
        let (lo, hi) = read_leaf_val(&bl, &sat, args[k], w);
        res.arg_lo.push(lo);
        res.arg_hi.push(hi);
    }
    if eb_enc.has_ret && ea_enc.has_ret && int_bits(eb_enc.ret_ty) <= 64 {
        let rw = int_bits(eb_enc.ret_ty);
        res.before_ret = read_expr_val(&mut bl, &tm, &sat, eb_enc.ret, rw);
        res.after_ret = read_expr_val(&mut bl, &tm, &sat, ea_enc.ret, rw);
    }
    return res;
}

// ---- FastCheck: sub-millisecond concrete differential pre-filter (acyclic + cyclic scalar) ----

const FC_RET: u8 = 0;
const FC_PANIC: u8 = 1;
const FC_UB: u8 = 2;
const FC_ASSUME_FALSE: u8 = 3;
const FC_FUEL: u8 = 4;
const FC_UNSUP: u8 = 5;

const FAST_STEPS: u32 = 2048;

struct FastRes {
    status: u8,
    has_ret: bool,
    ret_lo: u64,
    ret_hi: u64,
}

const fn width_mask64(w: u16) u64 {
    if w >= 64 {
        return ~0u64;
    }
    return (1u64 << w as u64) - 1;
}

const fn splitmix64(state: &mut u64) u64 {
    *state = state.wrapping_add(0x9E3779B97F4A7C15u64);
    let mut z = *state;
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

const fn scalar_fast_eligible(b: &Body) bool {
    let nb = b.blocks.len();
    if nb == 0 || nb > MAX_BLOCKS || b.insts.len() > MAX_INSTS {
        return false;
    }
    for bi in 0..nb {
        let blk = b.blocks[bi];
        if blk.len == 0 {
            return false;
        }
        for pk in 0..blk.param_len as usize {
            if !supported_int(b.params[blk.param_start as usize + pk]) {
                return false;
            }
        }
        for ii in blk.start..blk.start + blk.len {
            if !op_supported(b, b.insts[ii as usize]) {
                return false;
            }
        }
    }
    return true;
}

const fn check_ranges(b: &Body, args_lo: []u64, args_hi: []u64) bool {
    let eb = b.blocks[0];
    let n = eb.param_len as usize;
    for k in 0..n {
        if k < 64 && (b.bools >> k as u64 & 1) != 0 {
            let w = int_bits(b.params[eb.param_start as usize + k]);
            if (args_lo[k] & width_mask64(w)) > 1 || w == 128 && args_hi[k] != 0 {
                return false;
            }
        }
    }
    let mut i: usize = 0;
    while i + 2 < b.ranges.len() {
        let tag = b.ranges[i];
        let lo_w = b.ranges[i + 1];
        let hi_w = b.ranges[i + 2];
        i += 3;
        let pi = (tag >> 1) as usize;
        let sg = (tag & 1) != 0;
        if pi >= n {
            continue;
        }
        let ty = b.params[eb.param_start as usize + pi];
        let w = int_bits(ty);
        if w > 64 {
            continue;
        }
        let lo = args_lo[pi] & width_mask64(w);
        if sg {
            let sx = sign_extend(lo, w);
            if sx < lo_w as i64 || sx > hi_w as i64 {
                return false;
            }
        } else {
            if lo < lo_w || lo > hi_w {
                return false;
            }
        }
    }
    return true;
}

const fn read_fast(v: Value, ilo: []u64, ihi: []u64, plo: []u64, phi: []u64, iflag: []u8) (u64, u64) {
    if (v & VPARAM) != 0 {
        let p = (v & ~VPARAM) as usize;
        return plo[p], phi[p];
    }
    if (v & VFLAG) != 0 {
        let i = (v & ~VFLAG) as usize;
        return iflag[i] as u64, 0u64;
    }
    return ilo[v as usize], ihi[v as usize];
}

fn eval_scalar_concrete(b: &Body, args_lo: []u64, args_hi: []u64) FastRes {
    let ni = b.insts.len();
    let np = b.params.len();
    let mut ilo = Vector::<u64>::new();
    let mut ihi = Vector::<u64>::new();
    let mut iflag = Vector::<u8>::new();
    let mut plo = Vector::<u64>::new();
    let mut phi = Vector::<u64>::new();
    let mut tmp_lo = Vector::<u64>::new();
    let mut tmp_hi = Vector::<u64>::new();
    ilo.resize_default(ni);
    ihi.resize_default(ni);
    iflag.resize_default(ni);
    plo.resize_default(np);
    phi.resize_default(np);
    let b0 = b.blocks[0];
    for k in 0..b0.param_len as usize {
        let ty = b.params[b0.param_start as usize + k];
        let w = int_bits(ty);
        plo[b0.param_start as usize + k] = args_lo[k] & width_mask64(w);
        phi[b0.param_start as usize + k] = ast::pick(w == 128, args_hi[k], 0u64);
    }
    let mut cur: u32 = 0;
    let mut steps: u32 = 0;
    while steps < FAST_STEPS {
        let blk = b.blocks[cur as usize];
        let end = blk.start + blk.len;
        let mut ii = blk.start;
        while ii < end {
            steps += 1;
            if steps >= FAST_STEPS {
                return FastRes { status: FC_FUEL, has_ret: false, ret_lo: 0, ret_hi: 0 };
            }
            let t = b.insts[ii as usize];
            let op = t.op;
            if op == O_ICONST {
                let w = int_bits(t.ty);
                ilo[ii as usize] = (t.b as u64 << 32 | t.a as u64) & width_mask64(w);
                ihi[ii as usize] = 0;
            } else if op == O_WCONST {
                ilo[ii as usize] = b.words[t.a as usize];
                ihi[ii as usize] = b.words[t.a as usize + 1];
            } else if op == O_SECRET || op == O_PUBLIC || op == O_BITCAST {
                let (al, ah) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                ilo[ii as usize] = al;
                ihi[ii as usize] = ah;
            } else if op == O_ZEXT || op == O_SEXT || op == O_TRUNC {
                let st = val_type(b, t.a);
                let (al, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let sw = int_bits(st);
                let dw = int_bits(t.ty);
                if dw <= 64 && sw <= 64 {
                    ilo[ii as usize] = leval::int_convert(op, st, t.ty, 8, al);
                    ihi[ii as usize] = 0;
                } else if op == O_TRUNC {
                    ilo[ii as usize] = al & width_mask64(dw);
                    ihi[ii as usize] = 0;
                } else if op == O_ZEXT {
                    ilo[ii as usize] = al & width_mask64(sw);
                    ihi[ii as usize] = 0;
                } else {
                    let s = sign_extend(al & width_mask64(sw), sw);
                    ilo[ii as usize] = s as u64;
                    ihi[ii as usize] = ast::pick(s < 0, ~0u64, 0u64);
                }
            } else if op >= O_ADD && op <= O_NOT {
                let (al, ah) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let (bl, bh) = if op == O_NEG || op == O_NOT {
                    (0u64, 0u64)
                } else {
                    read_fast(t.b, &ilo, &ihi, &plo, &phi, &iflag)
                };
                let w = int_bits(t.ty);
                if w <= 64 {
                    // Check `.nsw` / `.nuw` poison-to-UB flags on `add`/`sub`/`mul`.
                    if (op == O_ADD || op == O_SUB || op == O_MUL) && (t.aux & (ARITH_NSW | ARITH_NUW)) != 0 {
                        let chk_op = if op == O_ADD {
                            O_ADDO
                        } else if op == O_SUB {
                            O_SUBO
                        } else {
                            O_MULO
                        };
                        if (t.aux & ARITH_NSW) != 0 && leval::overflows(chk_op, t.ty, 8, true, al, bl) {
                            return FastRes { status: FC_UB, has_ret: false, ret_lo: 0, ret_hi: 0 };
                        }
                        if (t.aux & ARITH_NUW) != 0 && leval::overflows(chk_op, t.ty, 8, false, al, bl) {
                            return FastRes { status: FC_UB, has_ret: false, ret_lo: 0, ret_hi: 0 };
                        }
                    }
                    let mut out: u64 = 0;
                    let fc = leval::int_fold(op, t.ty, 8, al, bl, &mut out);
                    if fc != leval::FOLD_OK {
                        return FastRes { status: FC_UB, has_ret: false, ret_lo: 0, ret_hi: 0 };
                    }
                    ilo[ii as usize] = out;
                    ihi[ii as usize] = 0;
                } else {
                    if (op == O_ADD || op == O_SUB || op == O_MUL) && (t.aux & (ARITH_NSW | ARITH_NUW)) != 0 {
                        return FastRes { status: FC_UNSUP, has_ret: false, ret_lo: 0, ret_hi: 0 };
                    }
                    let (fc, rl, rh) = leval::int128_fold(op, al, ah, bl, bh);
                    if fc != leval::FOLD_OK {
                        return FastRes { status: FC_UB, has_ret: false, ret_lo: 0, ret_hi: 0 };
                    }
                    ilo[ii as usize] = rl;
                    ihi[ii as usize] = rh;
                }
            } else if op >= O_ADDO && op <= O_MULO {
                let (al, ah) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let (bl, bh) = read_fast(t.b, &ilo, &ihi, &plo, &phi, &iflag);
                let plain = if op == O_ADDO {
                    O_ADD
                } else if op == O_SUBO {
                    O_SUB
                } else {
                    O_MUL
                };
                let w = int_bits(t.ty);
                if w <= 64 {
                    let mut out: u64 = 0;
                    let _ = leval::int_fold(plain, t.ty, 8, al, bl, &mut out);
                    ilo[ii as usize] = out;
                    ihi[ii as usize] = 0;
                    iflag[ii as usize] = leval::overflows(op, t.ty, 8, t.aux != 0, al, bl) as u8;
                } else {
                    let (_, rl, rh) = leval::int128_fold(plain, al, ah, bl, bh);
                    ilo[ii as usize] = rl;
                    ihi[ii as usize] = rh;
                    iflag[ii as usize] = if op == O_ADDO && t.aux == 0 {
                        (rh < ah || rh == ah && rl < al) as u8
                    } else {
                        return FastRes { status: FC_UNSUP, has_ret: false, ret_lo: 0, ret_hi: 0 };
                    };
                }
            } else if op == O_ICMP {
                let at = val_type(b, t.a);
                let (al, ah) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let (bl, bh) = read_fast(t.b, &ilo, &ihi, &plo, &phi, &iflag);
                let hit = if at == T_I128 {
                    leval::icmp128(t.aux, al, ah, bl, bh)
                } else {
                    leval::icmp(t.aux, at, 8, al, bl)
                };
                ilo[ii as usize] = hit as u64;
                ihi[ii as usize] = 0;
            } else if op == O_SELECT {
                let (cl, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let (xl, xh) = read_fast(t.b, &ilo, &ihi, &plo, &phi, &iflag);
                let (yl, yh) = read_fast(t.c, &ilo, &ihi, &plo, &phi, &iflag);
                ilo[ii as usize] = ast::pick((cl & 0xFF) != 0, xl, yl);
                ihi[ii as usize] = ast::pick((cl & 0xFF) != 0, xh, yh);
            } else if op == O_CLZ || op == O_CTZ || op == O_POPCNT || op == O_BSWAP || op == O_BITREV {
                let (al, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let w = int_bits(t.ty);
                let v = al & width_mask64(w);
                let r: u64 = if op == O_CLZ {
                    if v == 0 {
                        w
                    } else {
                        (v << (64 - w) as u64).leading_zeros() as u64
                    }
                } else if op == O_CTZ {
                    if v == 0 {
                        w
                    } else {
                        v.trailing_zeros() as u64
                    }
                } else if op == O_POPCNT {
                    v.count_ones() as u64
                } else if op == O_BSWAP {
                    let nb = (w / 8) as u64;
                    let mut acc: u64 = 0;
                    for bj in 0..nb {
                        acc |= (v >> bj * 8 & 0xFF) << (nb - 1 - bj) * 8;
                    }
                    acc
                } else {
                    let mut acc: u64 = 0;
                    for bj in 0..w as u64 {
                        acc |= (v >> bj & 1) << w as u64 - 1 - bj;
                    }
                    acc
                };
                ilo[ii as usize] = r & width_mask64(w);
                ihi[ii as usize] = 0;
            } else if op == O_MULHU || op == O_MULHS {
                let (al, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                let (bl, _) = read_fast(t.b, &ilo, &ihi, &plo, &phi, &iflag);
                ilo[ii as usize] = leval::mul_high(op == O_MULHS, al, bl, int_bits(t.ty));
                ihi[ii as usize] = 0;
            } else if op == O_ASSUME {
                let (cl, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                if (cl & 0xFF) == 0 {
                    return FastRes { status: FC_ASSUME_FALSE, has_ret: false, ret_lo: 0, ret_hi: 0 };
                }
            } else if op == O_PANIC {
                return FastRes { status: FC_PANIC, has_ret: false, ret_lo: 0, ret_hi: 0 };
            } else if op == O_UNREACHABLE {
                return FastRes { status: FC_UB, has_ret: false, ret_lo: 0, ret_hi: 0 };
            } else if op == O_RET {
                if t.a == VNONE {
                    return FastRes { status: FC_RET, has_ret: false, ret_lo: 0, ret_hi: 0 };
                }
                let rt = val_type(b, t.a);
                let rw = int_bits(rt);
                let (rl, rh) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                return FastRes {
                    status: FC_RET,
                    has_ret: true,
                    ret_lo: rl & width_mask64(rw),
                    ret_hi: ast::pick(rw == 128, rh, 0u64),
                };
            } else if op == O_JMP || op == O_BR || op == O_SWITCH {
                let ei = if op == O_JMP {
                    t.a
                } else if op == O_BR {
                    let (cl, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                    ast::pick((cl & 0xFF) != 0, t.b, t.c)
                } else {
                    let (sl, _) = read_fast(t.a, &ilo, &ihi, &plo, &phi, &iflag);
                    let sw = int_bits(val_type(b, t.a));
                    let sv = sl & width_mask64(sw);
                    let mut chosen = t.c;
                    let ncases = b.pool[t.b as usize];
                    for ci in 0..ncases {
                        let base = t.b as usize + 1 + ci as usize * 3;
                        let kv = (b.pool[base + 1] as u64 << 32 | b.pool[base] as u64) & width_mask64(sw);
                        if sv == kv {
                            chosen = b.pool[base + 2];
                            break;
                        }
                    }
                    chosen
                };
                let dst = b.edge_target(ei);
                let dblk = b.blocks[dst as usize];
                let na = dblk.param_len as u32;
                tmp_lo.truncate(0);
                tmp_hi.truncate(0);
                for k in 0..na {
                    let av = b.edge_arg(ei, k);
                    let (al, ah) = read_fast(av, &ilo, &ihi, &plo, &phi, &iflag);
                    tmp_lo.push(al);
                    tmp_hi.push(ah);
                }
                for k in 0..na as usize {
                    plo[dblk.param_start as usize + k] = tmp_lo[k];
                    phi[dblk.param_start as usize + k] = tmp_hi[k];
                }
                cur = dst;
                break;
            } else {
                return FastRes { status: FC_UNSUP, has_ret: false, ret_lo: 0, ret_hi: 0 };
            }
            ii += 1;
        }
    }
    return FastRes { status: FC_FUEL, has_ret: false, ret_lo: 0, ret_hi: 0 };
}

fn check_sample(before: &Body, after: &Body, args_lo: []u64, args_hi: []u64) Option<Verdict> {
    if !check_ranges(before, args_lo, args_hi) {
        return None;
    }
    let rb = eval_scalar_concrete(before, args_lo, args_hi);
    if rb.status == FC_ASSUME_FALSE || rb.status == FC_UB || rb.status == FC_FUEL || rb.status == FC_UNSUP {
        return None;
    }
    let ra = eval_scalar_concrete(after, args_lo, args_hi);
    if ra.status == FC_UNSUP {
        return None;
    }
    let mut bad_kind: u8 = MIS_NONE;
    if ra.status == FC_UB {
        bad_kind = MIS_UB;
    } else if rb.status == FC_PANIC != (ra.status == FC_PANIC) {
        bad_kind = MIS_PANIC;
    } else if ra.status == FC_FUEL {
        bad_kind = MIS_VALUE;
    } else if rb.status == FC_RET && ra.status == FC_RET && (rb.has_ret != ra.has_ret || rb.has_ret && (rb.ret_lo != ra.ret_lo || rb.ret_hi != ra.ret_hi)) {
        bad_kind = MIS_VALUE;
    }
    if bad_kind == MIS_NONE {
        return None;
    }
    let mut v = Verdict::of(TV_MISMATCH);
    v.kind = bad_kind;
    for k in 0..args_lo.len() {
        v.arg_lo.push(args_lo[k]);
        v.arg_hi.push(args_hi[k]);
    }
    v.before_ret = rb.ret_lo;
    v.after_ret = ra.ret_lo;
    return Some(v);
}

/// Deterministic `< 1 ms` differential FastCheck pre-filter over boundary words, ordered triples,
/// and SplitMix64 samples. Returns `TV_MISMATCH` with concrete counterexample on any divergence,
/// or `TV_SKIP` when no counterexample is found (never claims `TV_PROVED`).
pub(package) fn fast_check(before: &Body, after: &Body) Verdict {
    if !scalar_fast_eligible(before) || !scalar_fast_eligible(after) {
        return Verdict::of(TV_SKIP);
    }
    let eb = before.blocks[0];
    let ea = after.blocks[0];
    if eb.param_len != ea.param_len {
        return Verdict::of(TV_SKIP);
    }
    let np = eb.param_len as usize;
    for k in 0..np {
        if before.params[eb.param_start as usize + k] != after.params[ea.param_start as usize + k] {
            return Verdict::of(TV_SKIP);
        }
    }
    let mut alo = Vector::<u64>::new();
    let mut ahi = Vector::<u64>::new();
    alo.resize_default(np);
    ahi.resize_default(np);
    if np == 0 {
        if let Some(v) = check_sample(before, after, &alo, &ahi) {
            return v;
        }
        return Verdict::of(TV_SKIP);
    }
    let bounds: [u64; 24] = [
        0,
        1,
        2,
        3,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        127,
        128,
        255,
        256,
        0xFFFF,
        0x7FFF_FFFF,
        0x8000_0000,
        0xFFFF_FFFF,
        0x7FFF_FFFF_FFFF_FFFF,
        0x8000_0000_0000_0000,
        ~1u64,
        ~0u64,
    ];
    // 1. Uniform boundary words + single-axis boundary sweeps.
    for bi in 0..24usize {
        let w = bounds[bi];
        for k in 0..np {
            let bw = int_bits(before.params[eb.param_start as usize + k]);
            alo[k] = w & width_mask64(bw);
            ahi[k] = ast::pick(bw == 128 && w >= 0x8000_0000_0000_0000, ~0u64, 0u64);
        }
        if let Some(v) = check_sample(before, after, &alo, &ahi) {
            return v;
        }
        if np >= 2 && bi < 16 {
            for k in 0..np {
                alo[k] = 0;
                ahi[k] = 0;
            }
            let bw0 = int_bits(before.params[eb.param_start as usize]);
            alo[0] = w & width_mask64(bw0);
            if let Some(v) = check_sample(before, after, &alo, &ahi) {
                return v;
            }
            alo[0] = 0;
            let bw1 = int_bits(before.params[eb.param_start as usize + 1]);
            alo[1] = w & width_mask64(bw1);
            if let Some(v) = check_sample(before, after, &alo, &ahi) {
                return v;
            }
        }
    }
    // 2. Ordered triples (covers strict ordering / min-max / select arm permutations).
    if np >= 2 {
        let triples: [[u64; 3]; 6] = [
            [0, 1, 2],
            [2, 1, 0],
            [1, 0, 2],
            [~0u64, 0, 1],
            [0x7FFF_FFFF, 0x8000_0000, 1],
            [0x8000_0000, 0x7FFF_FFFF, ~0u64],
        ];
        for ti in 0..6usize {
            for k in 0..np {
                let bw = int_bits(before.params[eb.param_start as usize + k]);
                alo[k] = triples[ti][k % 3] & width_mask64(bw);
                ahi[k] = 0;
            }
            if let Some(v) = check_sample(before, after, &alo, &ahi) {
                return v;
            }
        }
    }
    // 3. Deterministic SplitMix64 sampling (mix of full-width and small-loop-friendly values).
    let mut rng: u64 = 0x517CC1B727220A95u64;
    for s in 0..48usize {
        for k in 0..np {
            let bw = int_bits(before.params[eb.param_start as usize + k]);
            let r0 = splitmix64(&mut rng);
            let r1 = splitmix64(&mut rng);
            alo[k] = ast::pick(s < 16, r0 & 31, r0) & width_mask64(bw);
            ahi[k] = ast::pick(bw == 128, r1, 0u64);
        }
        if let Some(v) = check_sample(before, after, &alo, &ahi) {
            return v;
        }
    }
    return Verdict::of(TV_SKIP);
}

// ---- Wide-SIMD & GF(2) algebraic equivalence checkers (F2-linear, F2-bilinear, lane-uniform) ----

const fn vec_total_bits(ty: u8) u32 {
    if is_vec(ty) {
        return type_bytes(ty, 8) * 8;
    }
    if supported_int(ty) {
        return int_bits(ty);
    }
    return 0;
}

const fn vec_get_lane(w: [u64; 4], idx: u32, lbits: u32) u64 {
    let bit = idx * lbits;
    let wi = (bit / 64) as usize;
    let sh = (bit % 64) as u64;
    let m = width_mask64(lbits as u16);
    return w[wi] >> sh & m;
}

const fn vec_set_lane(w: &mut [u64; 4], idx: u32, lbits: u32, val: u64) {
    let bit = idx * lbits;
    let wi = (bit / 64) as usize;
    let sh = (bit % 64) as u64;
    let m = width_mask64(lbits as u16);
    w[wi] = w[wi] & ~(m << sh) | (val & m) << sh;
}

const fn vec_eq(a: [u64; 4], b: [u64; 4]) bool {
    return a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3];
}

const fn vec_zero() [u64; 4] {
    return [0u64, 0u64, 0u64, 0u64];
}

const fn vec_mask_width(mut v: [u64; 4], bits: u32) [u64; 4] {
    for wi in 0..4usize {
        let lo = wi as u32 * 64;
        if bits <= lo {
            v[wi] = 0;
        } else if bits < lo + 64 {
            v[wi] &= width_mask64((bits - lo) as u16);
        }
    }
    return v;
}

const fn vec_basis(bit: u32) [u64; 4] {
    let mut v = vec_zero();
    v[(bit / 64) as usize] = 1u64 << (bit % 64) as u64;
    return v;
}

const fn vec_splat_val(ty: u8, lane_val: u64) [u64; 4] {
    let mut out = vec_zero();
    let lt = lane_type(ty);
    let lb = type_bits(lt, 8);
    let nl = lanes(ty);
    for l in 0..nl {
        vec_set_lane(&mut out, l, lb, lane_val);
    }
    return out;
}

const fn is_const_vec_or_int(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST || t.op == O_WCONST {
        return true;
    }
    if t.op == O_SPLAT {
        return is_const_vec_or_int(b, t.a);
    }
    return false;
}

// Single-block / acyclic concrete evaluator for 8..256-bit scalar & SIMD bodies.
fn eval_vec_body(b: &Body, args: [][u64; 4]) Option<[u64; 4]> {
    if b.blocks.len() == 0 || b.blocks.len() > MAX_BLOCKS {
        return None;
    }
    let ni = b.insts.len();
    let np = b.params.len();
    let mut iv = Vector::<[u64; 4]>::new();
    let mut pv = Vector::<[u64; 4]>::new();
    let mut tmp = Vector::<[u64; 4]>::new();
    for _ in 0..ni {
        iv.push(vec_zero());
    }
    for _ in 0..np {
        pv.push(vec_zero());
    }
    let b0 = b.blocks[0];
    for k in 0..b0.param_len as usize {
        let ty = b.params[b0.param_start as usize + k];
        pv[b0.param_start as usize + k] = vec_mask_width(args[k], vec_total_bits(ty));
    }
    let mut cur: u32 = 0;
    let mut steps: u32 = 0;
    while steps < FAST_STEPS {
        let blk = b.blocks[cur as usize];
        let end = blk.start + blk.len;
        for ii in blk.start..end {
            steps += 1;
            if steps >= FAST_STEPS {
                return None;
            }
            let t = b.insts[ii as usize];
            let op = t.op;
            if op == O_ICONST {
                let mut v = vec_zero();
                v[0] = t.b as u64 << 32 | t.a as u64;
                iv[ii as usize] = vec_mask_width(v, vec_total_bits(t.ty));
            } else if op == O_WCONST {
                let mut v = vec_zero();
                let nw = (t.b as usize).min(4);
                for wi in 0..nw {
                    v[wi] = b.words[t.a as usize + wi];
                }
                iv[ii as usize] = vec_mask_width(v, vec_total_bits(t.ty));
            } else if op == O_SPLAT {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                iv[ii as usize] = vec_splat_val(t.ty, av[0]);
            } else if op == O_BITCAST || op == O_SECRET || op == O_PUBLIC {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                iv[ii as usize] = vec_mask_width(av, vec_total_bits(t.ty));
            } else if op == O_ZEXT || op == O_SEXT || op == O_TRUNC {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let st = val_type(b, t.a);
                if !is_vec(t.ty) && !is_vec(st) {
                    let sw = int_bits(st);
                    let dw = int_bits(t.ty);
                    let mut out = vec_zero();
                    if dw <= 64 && sw <= 64 {
                        out[0] = leval::int_convert(op, st, t.ty, 8, av[0]);
                    } else if op == O_TRUNC {
                        out[0] = av[0] & width_mask64(dw);
                    } else if op == O_ZEXT {
                        out[0] = av[0] & width_mask64(sw);
                    } else {
                        let s = sign_extend(av[0] & width_mask64(sw), sw);
                        out[0] = s as u64;
                        out[1] = ast::pick(s < 0, ~0u64, 0u64);
                    }
                    iv[ii as usize] = out;
                } else if is_vec(t.ty) && is_vec(st) && lanes(t.ty) == lanes(st) {
                    let slt = lane_type(st);
                    let dlt = lane_type(t.ty);
                    let slb = type_bits(slt, 8);
                    let dlb = type_bits(dlt, 8);
                    let mut out = vec_zero();
                    for l in 0..lanes(t.ty) {
                        let lv = vec_get_lane(av, l, slb);
                        let nv = leval::int_convert(op, slt, dlt, 8, lv);
                        vec_set_lane(&mut out, l, dlb, nv);
                    }
                    iv[ii as usize] = out;
                } else {
                    return None;
                }
            } else if op == O_XOR || op == O_AND || op == O_OR || op == O_NOT {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let bv = if op == O_NOT {
                    vec_zero()
                } else if (t.b & VPARAM) != 0 {
                    pv[(t.b & ~VPARAM) as usize]
                } else {
                    iv[t.b as usize]
                };
                let mut out = vec_zero();
                for wi in 0..4usize {
                    out[wi] = if op == O_XOR {
                        av[wi] ^ bv[wi]
                    } else if op == O_AND {
                        av[wi] & bv[wi]
                    } else if op == O_OR {
                        av[wi] | bv[wi]
                    } else {
                        ~av[wi]
                    };
                }
                iv[ii as usize] = vec_mask_width(out, vec_total_bits(t.ty));
            } else if op == O_ADD || op == O_SUB || op == O_MUL || op == O_SHL || op == O_LSHR || op == O_ASHR {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let bv = if (t.b & VPARAM) != 0 {
                    pv[(t.b & ~VPARAM) as usize]
                } else {
                    iv[t.b as usize]
                };
                if is_vec(t.ty) {
                    let lt = lane_type(t.ty);
                    let lb = type_bits(lt, 8);
                    let nl = lanes(t.ty);
                    let b_is_vec = is_vec(val_type(b, t.b));
                    let mut out = vec_zero();
                    for l in 0..nl {
                        let al = vec_get_lane(av, l, lb);
                        let bl = ast::pick(b_is_vec, vec_get_lane(bv, l, lb), bv[0]);
                        let mut ro: u64 = 0;
                        let fc = leval::int_fold(op, lt, 8, al, bl, &mut ro);
                        if fc != leval::FOLD_OK {
                            return None;
                        }
                        vec_set_lane(&mut out, l, lb, ro);
                    }
                    iv[ii as usize] = out;
                } else if t.ty == T_I128 {
                    let (fc, rl, rh) = leval::int128_fold(op, av[0], av[1], bv[0], bv[1]);
                    if fc != leval::FOLD_OK {
                        return None;
                    }
                    iv[ii as usize] = [rl, rh, 0, 0];
                } else {
                    let mut ro: u64 = 0;
                    let fc = leval::int_fold(op, t.ty, 8, av[0], bv[0], &mut ro);
                    if fc != leval::FOLD_OK {
                        return None;
                    }
                    iv[ii as usize] = [ro, 0, 0, 0];
                }
            } else if op == O_ICMP || op == O_VCMP {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let bv = if (t.b & VPARAM) != 0 {
                    pv[(t.b & ~VPARAM) as usize]
                } else {
                    iv[t.b as usize]
                };
                let at = val_type(b, t.a);
                if op == O_ICMP && !is_vec(at) {
                    let hit = if at == T_I128 {
                        leval::icmp128(t.aux, av[0], av[1], bv[0], bv[1])
                    } else {
                        leval::icmp(t.aux, at, 8, av[0], bv[0])
                    };
                    iv[ii as usize] = [hit as u64, 0, 0, 0];
                } else if op == O_VCMP && is_vec(at) {
                    let lt = lane_type(at);
                    let lb = type_bits(lt, 8);
                    let nl = lanes(at);
                    let mut out = vec_zero();
                    for l in 0..nl {
                        let al = vec_get_lane(av, l, lb);
                        let bl = vec_get_lane(bv, l, lb);
                        let hit = leval::icmp(t.aux, lt, 8, al, bl);
                        vec_set_lane(&mut out, l, lb, ast::pick(hit, width_mask64(lb as u16), 0u64));
                    }
                    iv[ii as usize] = out;
                } else {
                    return None;
                }
            } else if op == O_SELECT || op == O_VSEL {
                let cv = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let xv = if (t.b & VPARAM) != 0 {
                    pv[(t.b & ~VPARAM) as usize]
                } else {
                    iv[t.b as usize]
                };
                let yv = if (t.c & VPARAM) != 0 {
                    pv[(t.c & ~VPARAM) as usize]
                } else {
                    iv[t.c as usize]
                };
                if op == O_SELECT {
                    iv[ii as usize] = if (cv[0] & 0xFF) != 0 {
                        xv
                    } else {
                        yv
                    };
                } else {
                    let lt = lane_type(t.ty);
                    let lb = type_bits(lt, 8);
                    let nl = lanes(t.ty);
                    let mut out = vec_zero();
                    for l in 0..nl {
                        let mv = vec_get_lane(cv, l, lb);
                        let lv = ast::pick(mv != 0, vec_get_lane(xv, l, lb), vec_get_lane(yv, l, lb));
                        vec_set_lane(&mut out, l, lb, lv);
                    }
                    iv[ii as usize] = out;
                }
            } else if op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let bv = if (t.b & VPARAM) != 0 {
                    pv[(t.b & ~VPARAM) as usize]
                } else {
                    iv[t.b as usize]
                };
                let lt = lane_type(t.ty);
                let lb = type_bits(lt, 8);
                let nl = lanes(t.ty);
                let half = nl / 2;
                let mut out = vec_zero();
                if op == O_VZIPLO || op == O_VZIPHI {
                    let base = ast::pick(op == O_VZIPHI, half, 0u32);
                    for l in 0..half {
                        vec_set_lane(&mut out, 2 * l, lb, vec_get_lane(av, base + l, lb));
                        vec_set_lane(&mut out, 2 * l + 1, lb, vec_get_lane(bv, base + l, lb));
                    }
                } else {
                    let odd = t.aux as u32 & 1;
                    for l in 0..half {
                        vec_set_lane(&mut out, l, lb, vec_get_lane(av, 2 * l + odd, lb));
                        vec_set_lane(&mut out, half + l, lb, vec_get_lane(bv, 2 * l + odd, lb));
                    }
                }
                iv[ii as usize] = out;
            } else if op == O_VEXTRACT {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let lb = type_bits(lane_type(val_type(b, t.a)), 8);
                iv[ii as usize] = [vec_get_lane(av, t.aux, lb), 0, 0, 0];
            } else if op == O_VINSERT {
                let mut av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let bv = if (t.b & VPARAM) != 0 {
                    pv[(t.b & ~VPARAM) as usize]
                } else {
                    iv[t.b as usize]
                };
                let lb = type_bits(lane_type(t.ty), 8);
                vec_set_lane(&mut av, t.aux, lb, bv[0]);
                iv[ii as usize] = av;
            } else if op == O_BSWAP || op == O_BITREV {
                let av = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                let w = int_bits(t.ty) as u64;
                let v = av[0] & width_mask64(w as u16);
                let mut acc: u64 = 0;
                if op == O_BSWAP {
                    let nb = w / 8;
                    for bj in 0..nb {
                        acc |= (v >> bj * 8 & 0xFF) << (nb - 1 - bj) * 8;
                    }
                } else {
                    for bj in 0..w {
                        acc |= (v >> bj & 1) << w - 1 - bj;
                    }
                }
                iv[ii as usize] = [acc, 0, 0, 0];
            } else if op == O_VOP {
                let c = (t.aux as u32 - core::OP_SIMD) as u8;
                let nops = t.b as usize;
                if nops == 0 || nops > 3 {
                    return None;
                }
                let o0 = b.pool[t.a as usize];
                let a0 = if (o0 & VPARAM) != 0 {
                    pv[(o0 & ~VPARAM) as usize]
                } else {
                    iv[o0 as usize]
                };
                let t0 = val_type(b, o0);
                let lb = type_bits(lane_type(t0), 8);
                let nl = lanes(t0);
                let mut out = vec_zero();
                if c == core::SIMD_SWIZZLE || c == core::SIMD_SHUFFLE {
                    let a1 = if nops >= 2 {
                        let o1 = b.pool[t.a as usize + 1];
                        if (o1 & VPARAM) != 0 {
                            pv[(o1 & ~VPARAM) as usize]
                        } else {
                            iv[o1 as usize]
                        }
                    } else {
                        vec_zero()
                    };
                    let cnt = b.pool[t.c as usize];
                    for l in 0..cnt {
                        let k = b.pool[(t.c + 1 + l) as usize];
                        let lv = if k < nl {
                            vec_get_lane(a0, k, lb)
                        } else if c == core::SIMD_SHUFFLE && k < 2 * nl {
                            vec_get_lane(a1, k - nl, lb)
                        } else {
                            0
                        };
                        vec_set_lane(&mut out, l, lb, lv);
                    }
                    iv[ii as usize] = out;
                } else if c == core::SIMD_SWIZZLE_ZERO && nops == 2 {
                    let o1 = b.pool[t.a as usize + 1];
                    let idxv = if (o1 & VPARAM) != 0 {
                        pv[(o1 & ~VPARAM) as usize]
                    } else {
                        iv[o1 as usize]
                    };
                    let ib = type_bits(lane_type(val_type(b, o1)), 8);
                    let cnt = lanes(val_type(b, o1));
                    for l in 0..cnt {
                        let k = vec_get_lane(idxv, l, ib);
                        let lv = if k < nl as u64 {
                            vec_get_lane(a0, k as u32, lb)
                        } else {
                            0
                        };
                        vec_set_lane(&mut out, l, lb, lv);
                    }
                    iv[ii as usize] = out;
                } else if c == core::SIMD_BSWAP || c == core::SIMD_BITREV {
                    for l in 0..nl {
                        let lv = vec_get_lane(a0, l, lb);
                        let mut acc: u64 = 0;
                        if c == core::SIMD_BSWAP {
                            let nb = (lb / 8) as u64;
                            for bj in 0..nb {
                                acc |= (lv >> bj * 8 & 0xFF) << (nb - 1 - bj) * 8;
                            }
                        } else {
                            for bj in 0..lb as u64 {
                                acc |= (lv >> bj & 1) << lb as u64 - 1 - bj;
                            }
                        }
                        vec_set_lane(&mut out, l, lb, acc);
                    }
                    iv[ii as usize] = out;
                } else {
                    return None;
                }
            } else if op == O_RET {
                if t.a == VNONE {
                    return None;
                }
                let rv = if (t.a & VPARAM) != 0 {
                    pv[(t.a & ~VPARAM) as usize]
                } else {
                    iv[t.a as usize]
                };
                return Some(vec_mask_width(rv, vec_total_bits(val_type(b, t.a))));
            } else if op == O_JMP {
                let dst = b.edge_target(t.a);
                let dblk = b.blocks[dst as usize];
                tmp.truncate(0);
                for k in 0..dblk.param_len as u32 {
                    let av = b.edge_arg(t.a, k);
                    tmp.push(
                        if (av & VPARAM) != 0 {
                            pv[(av & ~VPARAM) as usize]
                        } else {
                            iv[av as usize]
                        },
                    );
                }
                for k in 0..dblk.param_len as usize {
                    pv[dblk.param_start as usize + k] = tmp[k];
                }
                cur = dst;
                break;
            } else {
                return None;
            }
        }
    }
    return None;
}

// Whether `b` is a pure single-entry acyclic F2-affine function over bits (XOR/NOT/const-mask AND/
// const-shift/shuffle/zip/swizzle/bitcast/zext/trunc/bswap/bitrev).
fn is_f2_linear_body(b: &Body) bool {
    if b.blocks.len() == 0 || b.blocks.len() > MAX_BLOCKS || b.insts.len() > MAX_INSTS || b.ranges.len() != 0 {
        return false;
    }
    let b0 = b.blocks[0];
    let mut tot_bits: u32 = 0;
    for k in 0..b0.param_len as usize {
        let bits = vec_total_bits(b.params[b0.param_start as usize + k]);
        if bits == 0 || bits > 256 {
            return false;
        }
        tot_bits += bits;
    }
    if tot_bits == 0 || tot_bits > 512 {
        return false;
    }
    let mut has_ret = false;
    for bi in 0..b.blocks.len() {
        let blk = b.blocks[bi];
        if blk.len == 0 {
            return false;
        }
        for ii in blk.start..blk.start + blk.len {
            let t = b.insts[ii as usize];
            let op = t.op;
            if op == O_ICONST || op == O_WCONST || op == O_SPLAT || op == O_XOR || op == O_NOT || op == O_BITCAST || op == O_ZEXT || op == O_TRUNC || op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP || op == O_VEXTRACT || op == O_VINSERT || op == O_BSWAP || op == O_BITREV || op == O_SECRET || op == O_PUBLIC {
                continue;
            }
            if op == O_AND && (is_const_vec_or_int(b, t.a) || is_const_vec_or_int(b, t.b)) {
                continue;
            }
            if (op == O_SHL || op == O_LSHR) && is_const_vec_or_int(b, t.b) {
                continue;
            }
            if op == O_VOP {
                let c = (t.aux as u32 - core::OP_SIMD) as u8;
                if c == core::SIMD_SWIZZLE || c == core::SIMD_SHUFFLE || c == core::SIMD_BSWAP || c == core::SIMD_BITREV {
                    continue;
                }
                if c == core::SIMD_SWIZZLE_ZERO && t.b == 2 && is_const_vec_or_int(b, b.pool[t.a as usize + 1]) {
                    continue;
                }
                return false;
            }
            if op == O_JMP {
                if b.edge_target(t.a) <= bi as u32 {
                    return false;
                }
                continue;
            }
            if op == O_RET && t.a != VNONE && vec_total_bits(val_type(b, t.a)) != 0 {
                has_ret = true;
                continue;
            }
            return false;
        }
    }
    return has_ret;
}

/// Complete F2-affine equivalence checker: proves equivalence of wide SIMD/scalar XOR/shuffle/
/// swizzle/shift/bit-permutation maps across all `2^N` inputs using `N + 1` basis evaluations.
pub(package) fn check_f2_linear(before: &Body, after: &Body) Verdict {
    if !is_f2_linear_body(before) || !is_f2_linear_body(after) {
        return Verdict::of(TV_SKIP);
    }
    let eb = before.blocks[0];
    let ea = after.blocks[0];
    if eb.param_len != ea.param_len {
        return Verdict::of(TV_SKIP);
    }
    let np = eb.param_len as usize;
    for k in 0..np {
        if before.params[eb.param_start as usize + k] != after.params[ea.param_start as usize + k] {
            return Verdict::of(TV_SKIP);
        }
    }
    let mut args = Vector::<[u64; 4]>::new();
    for _ in 0..np {
        args.push(vec_zero());
    }
    // Check constant offset `f(0) == g(0)`.
    let rb0 = switch eval_vec_body(before, &args) {
        Some(v) => v,
        None => {
            return Verdict::of(TV_SKIP);
        },
    };
    let ra0 = switch eval_vec_body(after, &args) {
        Some(v) => v,
        None => {
            return Verdict::of(TV_SKIP);
        },
    };
    if !vec_eq(rb0, ra0) {
        let mut res = Verdict::of(TV_MISMATCH);
        res.kind = MIS_VALUE;
        for k in 0..np {
            res.arg_lo.push(0);
            res.arg_hi.push(0);
        }
        res.before_ret = rb0[0];
        res.after_ret = ra0[0];
        return res;
    }
    // Check every unit basis vector `e_k = 1 << bit` across all input parameters.
    for p in 0..np {
        let bits = vec_total_bits(before.params[eb.param_start as usize + p]);
        for bit in 0..bits {
            args[p] = vec_basis(bit);
            let rb = switch eval_vec_body(before, &args) {
                Some(v) => v,
                None => {
                    return Verdict::of(TV_SKIP);
                },
            };
            let ra = switch eval_vec_body(after, &args) {
                Some(v) => v,
                None => {
                    return Verdict::of(TV_SKIP);
                },
            };
            if !vec_eq(rb, ra) {
                let mut res = Verdict::of(TV_MISMATCH);
                res.kind = MIS_VALUE;
                for k in 0..np {
                    res.arg_lo.push(args[k][0]);
                    res.arg_hi.push(args[k][1]);
                }
                res.before_ret = rb[0];
                res.after_ret = ra[0];
                return res;
            }
        }
        args[p] = vec_zero();
    }
    return Verdict::of(TV_PROVED);
}

// Whether `b` is an F2-bilinear 2-parameter map (degree <= 1 in param 0, degree <= 1 in param 1),
// such as carryless multiplication (`clmul64` / `pmull` / Karatsuba GF(2) product).
fn is_f2_bilinear_body(b: &Body) bool {
    if b.blocks.len() != 1 || b.insts.len() > MAX_INSTS || b.ranges.len() != 0 {
        return false;
    }
    let blk = b.blocks[0];
    if blk.param_len != 2 {
        return false;
    }
    let w0 = vec_total_bits(b.params[blk.param_start as usize]);
    let w1 = vec_total_bits(b.params[blk.param_start as usize + 1]);
    if w0 == 0 || w1 == 0 || w0 > 64 || w1 > 64 {
        return false;
    }
    // Degree bitmask per value: bit 0 = linear in p0, bit 1 = linear in p1.
    let mut deg = Vector::<u8>::new();
    deg.resize_default(b.insts.len());
    let mut has_ret = false;
    for ii in blk.start..blk.start + blk.len {
        let t = b.insts[ii as usize];
        let op = t.op;
        if op == O_ICONST || op == O_WCONST {
            deg[ii as usize] = 0;
            continue;
        }
        if op == O_RET && t.a != VNONE && vec_total_bits(val_type(b, t.a)) != 0 {
            has_ret = true;
            continue;
        }
        let da = if t.a == VNONE {
            0u8
        } else if (t.a & VPARAM) != 0 {
            let pi = (t.a & ~VPARAM) - blk.param_start;
            ast::pick(pi == 0, 1u8, 2u8)
        } else {
            deg[t.a as usize]
        };
        if op == O_NOT || op == O_BITCAST || op == O_ZEXT || op == O_TRUNC || op == O_BSWAP || op == O_BITREV || op == O_SPLAT || op == O_SECRET || op == O_PUBLIC {
            deg[ii as usize] = da;
            continue;
        }
        if (op == O_SHL || op == O_LSHR) && is_const_vec_or_int(b, t.b) {
            deg[ii as usize] = da;
            continue;
        }
        let db = if t.b == VNONE {
            0u8
        } else if (t.b & VPARAM) != 0 {
            let pi = (t.b & ~VPARAM) - blk.param_start;
            ast::pick(pi == 0, 1u8, 2u8)
        } else {
            deg[t.b as usize]
        };
        if op == O_XOR {
            deg[ii as usize] = da | db;
            continue;
        }
        if op == O_AND {
            // Bilinear product: no variable appears on both sides (`(da & db) == 0`).
            if (da & db) != 0 {
                return false;
            }
            deg[ii as usize] = da | db;
            continue;
        }
        if op == O_ICMP && t.aux == C_NE && is_const_vec_or_int(b, t.b) && b.insts[t.b as usize].op == O_ICONST && b.insts[t.b as usize].a == 0 && b.insts[t.b as usize].b == 0 {
            // Single-bit test `(v & 1) != 0` or `((p >> k) & 1) != 0` stays degree-1 in its variable.
            if (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_AND && is_const_vec_or_int(
                b,
                b.insts[t.a as usize].b,
            ) {
                let mlo = b.insts[b.insts[t.a as usize].b as usize].a as u64;
                let mhi = b.insts[b.insts[t.a as usize].b as usize].b as u64;
                let mk = mhi << 32 | mlo;
                if mk != 0 && (mk & mk - 1) == 0 && (da == 1 || da == 2) {
                    deg[ii as usize] = da;
                    continue;
                }
            }
            return false;
        }
        if op == O_SELECT {
            // `select(bit_of_p0, linear_in_p1, 0)` (or mirrored): bilinear product of `cond` and arm.
            let dc = if (t.c & VPARAM) != 0 {
                let pi = (t.c & ~VPARAM) - blk.param_start;
                ast::pick(pi == 0, 1u8, 2u8)
            } else {
                deg[t.c as usize]
            };
            let bz = is_const_vec_or_int(b, t.b) && b.insts[t.b as usize].op == O_ICONST && b.insts[t.b as usize].a == 0 && b.insts[t.b as usize].b == 0;
            let cz = is_const_vec_or_int(b, t.c) && b.insts[t.c as usize].op == O_ICONST && b.insts[t.c as usize].a == 0 && b.insts[t.c as usize].b == 0;
            if cz && (da & db) == 0 {
                deg[ii as usize] = da | db;
                continue;
            }
            if bz && (da & dc) == 0 {
                deg[ii as usize] = da | dc;
                continue;
            }
            return false;
        }
        return false;
    }
    return has_ret;
}

/// Complete F2-bilinear equivalence checker: proves equivalence of 2-input GF(2) bilinear maps
/// (e.g., `clmul64` / `pmull` / Karatsuba GF(2) products) across all `2^(Wa + Wb)` input pairs
/// via `(Wa + 1) * (Wb + 1)` basis-pair evaluations.
pub(package) fn check_f2_bilinear(before: &Body, after: &Body) Verdict {
    if !is_f2_bilinear_body(before) || !is_f2_bilinear_body(after) {
        return Verdict::of(TV_SKIP);
    }
    let eb = before.blocks[0];
    let ea = after.blocks[0];
    if before.params[eb.param_start as usize] != after.params[ea.param_start as usize] || before.params[eb.param_start as usize + 1] != after.params[ea.param_start as usize + 1] {
        return Verdict::of(TV_SKIP);
    }
    let w0 = vec_total_bits(before.params[eb.param_start as usize]);
    let w1 = vec_total_bits(before.params[eb.param_start as usize + 1]);
    let mut args = [vec_zero(), vec_zero()];
    for i in 0..w0 + 1 {
        args[0] = if i == 0 {
            vec_zero()
        } else {
            vec_basis(i - 1)
        };
        for j in 0..w1 + 1 {
            args[1] = if j == 0 {
                vec_zero()
            } else {
                vec_basis(j - 1)
            };
            let rb = switch eval_vec_body(before, args[0..2]) {
                Some(v) => v,
                None => {
                    return Verdict::of(TV_SKIP);
                },
            };
            let ra = switch eval_vec_body(after, args[0..2]) {
                Some(v) => v,
                None => {
                    return Verdict::of(TV_SKIP);
                },
            };
            if !vec_eq(rb, ra) {
                let mut res = Verdict::of(TV_MISMATCH);
                res.kind = MIS_VALUE;
                res.arg_lo.push(args[0][0]);
                res.arg_lo.push(args[1][0]);
                res.arg_hi.push(0);
                res.arg_hi.push(0);
                res.before_ret = rb[0];
                res.after_ret = ra[0];
                return res;
            }
        }
    }
    return Verdict::of(TV_PROVED);
}

// Whether `b` is a single-input lane-uniform 8-bit SIMD map (`v16i8` or `v32i8` -> `v16i8`/`v32i8`),
// where every lane executes the identical independent function `h: u8 -> u8` (including constant-table
// `SIMD_SWIZZLE_ZERO` such as `vpshufb` / GF(2^8) split-nibble transforms).
fn is_lane_uniform_body(b: &Body) bool {
    if b.blocks.len() != 1 || b.insts.len() > MAX_INSTS || b.ranges.len() != 0 {
        return false;
    }
    let blk = b.blocks[0];
    if blk.param_len != 1 {
        return false;
    }
    let pt = b.params[blk.param_start as usize];
    if !is_vec(pt) || lane_type(pt) != T_I8 || lanes(pt) > 32 {
        return false;
    }
    let mut has_ret = false;
    for ii in blk.start..blk.start + blk.len {
        let t = b.insts[ii as usize];
        let op = t.op;
        if op == O_ICONST || op == O_WCONST || op == O_SPLAT || op == O_SECRET || op == O_PUBLIC {
            continue;
        }
        if op == O_XOR || op == O_AND || op == O_OR || op == O_NOT || op == O_ADD || op == O_SUB || op == O_MUL || op == O_VSEL || op == O_VCMP {
            if is_vec(t.ty) && lane_type(t.ty) == T_I8 && lanes(t.ty) == lanes(pt) {
                continue;
            }
            return false;
        }
        if (op == O_SHL || op == O_LSHR || op == O_ASHR) && is_vec(t.ty) && lane_type(t.ty) == T_I8 && lanes(t.ty) == lanes(
            pt,
        ) {
            if is_const_vec_or_int(b, t.b) {
                continue;
            }
            return false;
        }
        if op == O_VOP {
            let c = (t.aux as u32 - core::OP_SIMD) as u8;
            if c == core::SIMD_SWIZZLE_ZERO && t.b == 2 {
                // Table lookup `vpshufb(const_table, lane_indices)`: each output lane depends only on
                // the corresponding index lane and the constant lookup table.
                let tbl = b.pool[t.a as usize];
                if is_const_vec_or_int(b, tbl) && val_type(b, tbl) == pt {
                    continue;
                }
            }
            if c == core::SIMD_BITREV && is_vec(t.ty) && lane_type(t.ty) == T_I8 && lanes(t.ty) == lanes(pt) {
                continue;
            }
            return false;
        }
        if op == O_RET && t.a != VNONE && val_type(b, t.a) == pt {
            has_ret = true;
            continue;
        }
        return false;
    }
    return has_ret;
}

/// Complete lane-uniform wide-SIMD equivalence checker: proves equivalence of lane-independent
/// byte-SIMD maps (e.g., `vpshufb` GF(2^8) split-nibble multiply, bytewise S-boxes) across all
/// `2^128` or `2^256` inputs using 256 splatted evaluations.
pub(package) fn check_lane_uniform(before: &Body, after: &Body) Verdict {
    if !is_lane_uniform_body(before) || !is_lane_uniform_body(after) {
        return Verdict::of(TV_SKIP);
    }
    let pt = before.params[before.blocks[0].param_start as usize];
    if pt != after.params[after.blocks[0].param_start as usize] {
        return Verdict::of(TV_SKIP);
    }
    // Verify uniform constant lookup tables (if any `wconst` appears as a data operand, it is
    // checked lane-by-lane since we compare all `lanes(pt)` output lanes of `splat(x)`).
    let mut args = [vec_zero()];
    for x in 0..256u64 {
        args[0] = vec_splat_val(pt, x);
        let rb = switch eval_vec_body(before, args[0..1]) {
            Some(v) => v,
            None => {
                return Verdict::of(TV_SKIP);
            },
        };
        let ra = switch eval_vec_body(after, args[0..1]) {
            Some(v) => v,
            None => {
                return Verdict::of(TV_SKIP);
            },
        };
        if !vec_eq(rb, ra) {
            let mut res = Verdict::of(TV_MISMATCH);
            res.kind = MIS_VALUE;
            res.arg_lo.push(x);
            res.arg_hi.push(0);
            res.before_ret = rb[0];
            res.after_ret = ra[0];
            return res;
        }
    }
    return Verdict::of(TV_PROVED);
}
