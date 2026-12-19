// Alive2-style bounded translation validation for acyclic pure LIR bodies: symbolically encodes
// pre- and post-pass LIR into exact bit-vectors (`prove::terms`, `prove::blast`), solves for a
// refinement counterexample (`prove::sat`), and checks UNSAT verdicts via `prove::kernel::Lrat`.
// Gated by `SC_LIR_TV=1` in `lir::run` with zero cost when disabled.
import lir::ir as *;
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

/// Whether `b` is a bounded, acyclic, pure scalar-integer body eligible for translation validation.
pub(package) fn eligible(b: &Body) bool {
    if b.blocks.len() == 0 || b.blocks.len() > MAX_BLOCKS || b.insts.len() > MAX_INSTS {
        return false;
    }
    let mut topo = Vector::<u32>::new();
    let mut rf = Vector::<u8>::new();
    return topo_reachable(b, &mut topo, &mut rf);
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
