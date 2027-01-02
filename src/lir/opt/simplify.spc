// LIR standalone algebraic, comparison, float, cast, pointer, and demanded-bits simplifier.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::ranges as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::heap_alloc as *;
import lir::opt::mem_hoist as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::verify as lv;
import ir::core as core;
import lir::eval as le;
import ast::ast as ast;
import utils::par as par;

pub(module) fn simplify(pk: &Package, b: &mut Body, i: u32) Value {
    let mut t = b.insts[i as usize];
    if t.op == O_SECRET && marked(b, t.a, MARK_DEPTH) {
        return t.a;
    }
    if t.op == O_VEXTRACT || t.op == O_VINSERT {
        return lane_fold(pk, b, i);
    }
    if t.ty == T_I128 {
        return simplify_wide(b, i);
    }
    if is_vec(t.ty) {
        if t.op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_IOTA as u32 && fold_iota_wconst(
            b,
            i,
        ) {
            return VNONE;
        }
        if t.op == O_BITCAST && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_BITCAST && b.type_of(
            b.insts[t.a as usize].a,
        ) == t.ty {
            return b.insts[t.a as usize].a;
        }
        if t.op == O_SELECT && (int_bits(b, t.a).is_some() || t.b == t.c) {
            return ast::pick(t.b == t.c || int_bits(b, t.a).unwrap() != 0, t.b, t.c);
        }
        if t.op == O_VSEL {
            if t.b == t.c {
                return t.b;
            }
            let mt = b.type_of(t.a);
            if is_vec(mt) && is_int(lane_type(mt)) {
                let mbits = 8 * type_bytes(lane_type(mt), 8);
                let mm = if mbits == 64 {
                    ~0u64
                } else {
                    (1u64 << mbits as u64) - 1
                };
                if lanes_are(b, t.a, mt, 0) {
                    return t.c;
                }
                if lanes_are(b, t.a, mt, mm) {
                    return t.b;
                }
            }
            if is_int(lane_type(t.ty)) && b.type_of(t.a) == t.ty && lane_mask(b, t.a, 4) {
                let bits = 8 * type_bytes(lane_type(t.ty), 8);
                let lm = if bits == 64 {
                    ~0u64
                } else {
                    (1u64 << bits as u64) - 1
                };
                let kb = splat_of(b, t.b);
                let kc = splat_of(b, t.c);
                if kb == Some(lm) && kc == Some(0) {
                    return t.a;
                }
                if kb.is_some() && kb == kc {
                    return t.b;
                }
            }
        }
        if t.op == O_AND && is_int(lane_type(t.ty)) {
            if t.a == t.b {
                return t.a;
            }
            let kb = splat_of(b, t.b);
            if is_op(b, t.a, O_AND) {
                let ia = b.insts[t.a as usize];
                if ia.b == t.b || ia.a == t.b || kb.is_some() && (splat_of(b, ia.b) == kb || splat_of(b, ia.a) == kb) {
                    return t.a;
                }
            }
            let ka = splat_of(b, t.a);
            if is_op(b, t.b, O_AND) {
                let ib = b.insts[t.b as usize];
                if ib.b == t.a || ib.a == t.a || ka.is_some() && (splat_of(b, ib.b) == ka || splat_of(b, ib.a) == ka) {
                    return t.b;
                }
            }
        }
        if t.op == O_VCMP && (t.aux == C_NE || t.aux == C_EQ) && is_int(lane_type(t.ty)) && b.type_of(t.a) == t.ty {
            let mut src = VNONE;
            if splat_of(b, t.b) == Some(0) {
                src = t.a;
            } else if splat_of(b, t.a) == Some(0) {
                src = t.b;
            }
            if src != VNONE {
                let mut mk = VNONE;
                if lane_mask(b, src, 4) {
                    mk = src;
                } else if is_op(b, src, O_AND) {
                    let an = b.insts[src as usize];
                    let kb = splat_of(b, an.b);
                    let ka = splat_of(b, an.a);
                    if kb.is_some() && kb.unwrap() != 0 && lane_mask(b, an.a, 4) {
                        mk = an.a;
                    } else if ka.is_some() && ka.unwrap() != 0 && lane_mask(b, an.b, 4) {
                        mk = an.b;
                    }
                }
                if mk != VNONE && b.type_of(mk) == t.ty {
                    if t.aux == C_NE {
                        return mk;
                    }
                    b.insts[i as usize] = Inst { op: O_NOT, ty: t.ty, aux: 0, a: mk, b: VNONE, c: VNONE };
                    return VNONE;
                }
            }
        }
        if is_int(lane_type(t.ty)) && (t.op == O_ADD || t.op == O_SUB || t.op == O_OR || t.op == O_XOR) {
            if splat_of(b, t.b) == Some(0) {
                return t.a;
            }
            if t.op != O_SUB && splat_of(b, t.a) == Some(0) {
                return t.b;
            }
        }
        if t.op == O_VOP && t.b == 2 && t.c == VNONE && is_int(lane_type(t.ty)) {
            let code = (t.aux & VOP_CODE) as u32;
            let sg = (t.aux & VOP_SIGNED) != 0;
            let a0 = b.pool[t.a as usize];
            let a1 = b.pool[t.a as usize + 1];
            let bits = 8 * type_bytes(lane_type(t.ty), 8);
            let lm = if bits == 64 {
                ~0u64
            } else {
                (1u64 << bits as u64) - 1
            };
            let (lo, hi) = if sg {
                (1u64 << (bits - 1) as u64, (1u64 << (bits - 1) as u64) - 1)
            } else {
                (0u64, lm)
            };
            if code == core::OP_SIMD + core::SIMD_MIN as u32 {
                if a0 == a1 || lanes_are(b, a1, t.ty, hi) || lanes_are(b, a0, t.ty, lo) {
                    return a0;
                }
                if lanes_are(b, a0, t.ty, hi) || lanes_are(b, a1, t.ty, lo) {
                    return a1;
                }
            } else if code == core::OP_SIMD + core::SIMD_MAX as u32 {
                if a0 == a1 || lanes_are(b, a1, t.ty, lo) || lanes_are(b, a0, t.ty, hi) {
                    return a0;
                }
                if lanes_are(b, a0, t.ty, lo) || lanes_are(b, a1, t.ty, hi) {
                    return a1;
                }
            } else if code == core::OP_SIMD + core::SIMD_SAT_ADD as u32 || code == core::OP_SIMD + core::SIMD_SAT_SUB as u32 {
                if lanes_are(b, a1, t.ty, 0) {
                    return a0;
                }
                if code == core::OP_SIMD + core::SIMD_SAT_ADD as u32 && lanes_are(b, a0, t.ty, 0) {
                    return a1;
                }
            }
        }
        simplify_vec(b, i);
        return VNONE;
    }
    let ptr = pk.ptr_bytes;
    if (t.op == O_BSWAP || t.op == O_BITREV || t.op >= O_CLZ && t.op <= O_POPCNT) && is_int(t.ty) && t.ty != T_PTR {
        let c = int_bits(b, t.a);
        if c.is_some() {
            let bits = type_bits(t.ty, ptr);
            let x = trunc_bits(c.unwrap(), bits);
            let r = if t.op == O_BSWAP {
                x.swap_bytes() >> (64 - bits) as u64
            } else if t.op == O_BITREV {
                x.reverse_bits() >> (64 - bits) as u64
            } else if t.op == O_POPCNT {
                x.count_ones() as u64
            } else if x == 0 {
                bits as u64
            } else if t.op == O_CLZ {
                (x.leading_zeros() - (64 - bits as usize)) as u64
            } else {
                x.trailing_zeros() as u64
            };
            b.insts[i as usize] = iconst(t.ty, r);
            return VNONE;
        }
    }
    if t.op == O_VOP && t.b == 1 && is_int(t.ty) && t.ty != T_I128 {
        let sc = core::op_simd_code(t.aux & VOP_CODE);
        if sc == core::SIMD_REDUCE_AND as i32 || sc == core::SIMD_REDUCE_OR as i32 || sc == core::SIMD_REDUCE_XOR as i32 || sc == core::SIMD_REDUCE_ADD as i32 {
            let av = b.pool[t.a as usize];
            let vt = b.type_of(av);
            let lt = lane_type(vt);
            let nb = type_bytes(vt, 8);
            let mut xw: [u64; 8] = [0; 8];
            if is_vec(vt) && is_int(lt) && lt == t.ty && nb % 8 == 0 && nb <= 64 && vec_words(b, av, vt, &mut xw) {
                let bits = 8 * type_bytes(lt, 8);
                let nl = lanes(vt);
                let lm = if bits == 64 {
                    ~0u64
                } else {
                    (1u64 << bits as u64) - 1
                };
                let mut acc: u64 = if sc == core::SIMD_REDUCE_AND as i32 {
                    lm
                } else {
                    0
                };
                for q in 0..nl {
                    let bit = (q * bits) as u64;
                    let lv = xw[(bit / 64) as usize] >> bit % 64 & lm;
                    if sc == core::SIMD_REDUCE_AND as i32 {
                        acc &= lv;
                    } else if sc == core::SIMD_REDUCE_OR as i32 {
                        acc |= lv;
                    } else if sc == core::SIMD_REDUCE_XOR as i32 {
                        acc ^= lv;
                    } else {
                        acc = acc.wrapping_add(lv) & lm;
                    }
                }
                b.insts[i as usize] = iconst(t.ty, acc & lm);
                return VNONE;
            }
        }
    }
    if t.op == O_AND && is_int(t.ty) && t.ty != T_I128 {
        for side in 0..2 {
            let (va_id, vk_id) = if side == 0 {
                (t.a, t.b)
            } else {
                (t.b, t.a)
            };
            if (va_id & (VPARAM | VFLAG)) == 0 && b.insts[va_id as usize].op == O_VOP {
                let va = b.insts[va_id as usize];
                let sc = core::op_simd_code(va.aux & VOP_CODE);
                if sc >= core::SIMD_CMP_EQ as i32 && sc <= core::SIMD_CMP_GE as i32 && va.b == 2 {
                    let nl = lanes(b.type_of(b.pool[va.a as usize]));
                    if nl > 0 && nl <= 64 {
                        let full_m = ~0u64 >> (64 - nl) as u64;
                        if let Some(kv) = int_bits(b, vk_id) {
                            if (kv & full_m) == full_m {
                                return va_id;
                            }
                        }
                    }
                }
            }
        }
    }
    if t.op == O_ICMP && t.ty == T_I8 && t.aux == C_NE && int_bits(b, t.b) == Some(0u64) && is_op(b, t.a, O_LSHR) {
        let sh = b.insts[t.a as usize];
        if is_int(sh.ty) && sh.ty != T_I128 && sh.ty != T_PTR {
            let w = type_bits(sh.ty, ptr) as u64;
            if w > 0 && int_bits(b, sh.b) == Some(w - 1) {
                if sh.ty == T_I8 {
                    return t.a;
                }
                b.insts[i as usize] = Inst { op: O_TRUNC, ty: T_I8, aux: 0, a: t.a, b: VNONE, c: VNONE };
                return VNONE;
            }
        }
    }
    if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && int_bits(b, t.b) == Some(0u64) && is_op(b, t.a, O_SELECT) {
        let s = b.insts[t.a as usize];
        let (p, when) = if int_bits(b, s.b) == Some(0u64) {
            (s.c, false)
        } else if int_bits(b, s.c) == Some(0u64) {
            (s.b, true)
        } else {
            (VNONE, false)
        };
        let sl = slice_of(b, p);
        let set = p != VNONE && sl != VNONE && len_set(b, ptr, sl, s.a, when);
        if set || p != VNONE && nonnull(b, p, ptr) && (t.aux == C_NE == when || is_op(b, s.a, O_ICMP)) {
            if t.aux == C_NE == when {
                return s.a;
            }
            let c = b.insts[s.a as usize];
            b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: opposite(c.aux), a: c.a, b: c.b, c: VNONE };
            return VNONE;
        }
    }
    if t.op == O_ICMP && t.aux <= C_UGE {
        let f = order_test(b, t, ptr);
        if f.is_some() {
            b.insts[i as usize] = f.unwrap();
            return VNONE;
        }
        let g = in_bounds_test(b, t);
        if g.is_some() {
            b.insts[i as usize] = g.unwrap();
            return VNONE;
        }
        let h = self_bound(b, t);
        if h.is_some() {
            b.insts[i as usize] = h.unwrap();
            return VNONE;
        }
    }
    if is_int(t.ty) && t.ty != T_PTR && (t.op == O_TRUNC || t.op == O_LSHR || t.op == O_SHL || t.op == O_AND || t.op == O_OR) {
        let r = demanded_fold(b, i, ptr);
        if r != VNONE {
            return r;
        }
        t = b.insts[i as usize];
    }
    // Select, address arithmetic (`O_PTRADD`), and integer comparison (`O_ICMP`) folds.
    if t.op == O_SELECT {
        let c = int_bits(b, t.a);
        if c.is_some() {
            return ast::pick(c.unwrap() != 0, t.b, t.c);
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
            let c = b.insts[t.a as usize];
            if c.op == O_ZEXT && b.type_of(c.a) == T_I8 {
                b.insts.index_mut(i as usize).a = c.a;
                t = b.insts[i as usize];
            }
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
            let c = b.insts[t.a as usize];
            let not = c.op == O_XOR && int_bits(b, c.b) == Some(1u64) && zero_one(b, c.a, ZO_DEPTH);
            if not || c.op == O_ICMP && (c.aux == C_EQ || c.aux == C_NE) && int_bits(b, c.b) == Some(0u64) && b.type_of(
                c.a,
            ) == T_I8 && zero_one(b, c.a, ZO_DEPTH) {
                b.insts[i as usize] = if not || c.aux == C_EQ {
                    Inst { op: O_SELECT, ty: t.ty, aux: 0, a: c.a, b: t.c, c: t.b }
                } else {
                    Inst { op: O_SELECT, ty: t.ty, aux: 0, a: c.a, b: t.b, c: t.c }
                };
                t = b.insts[i as usize];
            }
        }
        let tb = decided_arm(b, t.a, t.b, true);
        let tc = decided_arm(b, t.a, t.c, false);
        if tb != t.b || tc != t.c {
            if tb == tc {
                return tb;
            }
            b.insts.index_mut(i as usize).b = tb;
            b.insts.index_mut(i as usize).c = tc;
            t = b.insts[i as usize];
        }
        let x = int_bits(b, t.b);
        let y = int_bits(b, t.c);
        let zc = zero_one(b, t.a, ZO_DEPTH);
        let ct = b.type_of(t.a);
        let f = zc && ct == t.ty && x.is_some() && y.is_some();
        if f && x.unwrap() == 1 && y.unwrap() == 0 {
            return t.a;
        }
        let g = zc && is_int(t.ty) && x.is_some() && y.is_some();
        if g && !f && x.unwrap() == 1 && y.unwrap() == 0 {
            let wide = type_bits(t.ty, ptr) > type_bits(ct, ptr);
            b.insts[i as usize] = Inst {
                op: ast::pick(wide, O_ZEXT, O_TRUNC),
                ty: t.ty,
                aux: 0,
                a: t.a,
                b: VNONE,
                c: VNONE,
            };
            return VNONE;
        }
        if f && x.unwrap() == 0 && y.unwrap() == 1 {
            let icmp = (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP;
            let ci = if icmp {
                b.insts[t.a as usize]
            } else {
                Inst { op: O_ICMP, ty: t.ty, aux: C_NE, a: t.a, b: t.b, c: VNONE }
            };
            b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: opposite(ci.aux), a: ci.a, b: ci.b, c: VNONE };
            return VNONE;
        }
        let fc = zc && ct == t.ty;
        let flag_b = zero_one(b, t.b, ZO_DEPTH) && b.type_of(t.b) == t.ty;
        let flag_c = zero_one(b, t.c, ZO_DEPTH) && b.type_of(t.c) == t.ty;
        if fc && x.is_some() && x.unwrap() <= 1 && flag_c {
            b.insts[i as usize] = if x.unwrap() == 0 {
                Inst { op: O_ICMP, ty: t.ty, aux: C_UGT, a: t.c, b: t.a, c: VNONE }
            } else {
                Inst { op: O_OR, ty: t.ty, aux: 0, a: t.a, b: t.c, c: VNONE }
            };
            return VNONE;
        }
        if fc && y.is_some() && y.unwrap() <= 1 && flag_b {
            b.insts[i as usize] = if y.unwrap() == 0 {
                Inst { op: O_AND, ty: t.ty, aux: 0, a: t.a, b: t.b, c: VNONE }
            } else {
                Inst { op: O_ICMP, ty: t.ty, aux: C_UGE, a: t.b, b: t.a, c: VNONE }
            };
            return VNONE;
        }
        if fc && (t.c == t.a && flag_b || t.b == t.a && flag_c) {
            let op = ast::pick(t.c == t.a, O_AND, O_OR);
            let f = ast::pick(t.c == t.a, t.b, t.c);
            b.insts[i as usize] = Inst { op: op, ty: t.ty, aux: 0, a: t.a, b: f, c: VNONE };
            return VNONE;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP {
            let ci = b.insts[t.a as usize];
            if (ci.aux == C_EQ || ci.aux == C_NE) && (t.b == ci.a && t.c == ci.b || t.b == ci.b && t.c == ci.a) {
                return ast::pick(ci.aux == C_NE, t.b, t.c);
            }
        }
        return ast::pick(t.b == t.c, t.b, VNONE);
    }
    if t.op == O_PTRADD {
        let ix = int_bits(b, t.b);
        if ix == Some(0) {
            t.b = VNONE;
        } else if ix.is_some() && !slot_based(b, t.a) {
            let off = (t.c as i32) as i128 + sign_extend(ix.unwrap(), type_bits(b.type_of(t.b), ptr)) as i128 * scale_of(
                t,
            );
            if off >= -0x80000000 && off <= 0x7FFFFFFF {
                t.b = VNONE;
                t.c = off as u32;
            }
        }
        if t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && type_bits(b.type_of(t.b), ptr) == ptr * 8 && !slot_based(
            b,
            t.a,
        ) {
            let x = b.insts[t.b as usize];
            let low = if x.op == O_OR && (x.a & (VPARAM | VFLAG)) == 0 && b.insts[x.a as usize].op == O_SHL {
                int_bits(b, b.insts[x.a as usize].b)
            } else {
                Option::<u64>::None
            };
            let k = if x.op == O_ADD || x.op == O_SUB {
                int_bits(b, x.b)
            } else if low.is_some() && low.unwrap() < 64 && int_bits(b, x.b).is_some() && int_bits(b, x.b).unwrap() < 1u64 << low.unwrap() {
                int_bits(b, x.b)
            } else {
                Option::<u64>::None
            };
            if k.is_some() {
                let kv = sign_extend(k.unwrap(), ptr * 8);
                let d = if x.op == O_SUB {
                    0i128 - kv
                } else {
                    kv as i128
                };
                let off = (t.c as i32) as i128 + d * scale_of(t);
                if kv > -0x80000000 && kv < 0x80000000 && off >= -0x80000000 && off <= 0x7FFFFFFF {
                    t.b = x.a;
                    t.c = off as u32;
                    t.aux &= ~PTR_INBOUNDS;
                }
            }
            let x2 = if (t.b & (VPARAM | VFLAG)) == 0 {
                b.insts[t.b as usize]
            } else {
                Inst { op: 0, ty: 0, aux: 0, a: VNONE, b: VNONE, c: VNONE }
            };
            let f = if x2.op == O_MUL && (x2.b & (VPARAM | VFLAG)) == 0 && b.insts[x2.b as usize].op == O_ICONST {
                int_bits(b, x2.b)
            } else if x2.op == O_SHL && (x2.b & (VPARAM | VFLAG)) == 0 && b.insts[x2.b as usize].op == O_ICONST && int_bits(
                b,
                x2.b,
            ).unwrap() < 16 {
                Option::<u64>::Some(1u64 << int_bits(b, x2.b).unwrap())
            } else {
                Option::<u64>::None
            };
            if f.is_some() && f.unwrap() != 0 && f.unwrap() <= PTR_SCALE as u64 && scale_of(t) as u64 * f.unwrap() <= PTR_SCALE as u64 {
                t.aux = (scale_of(t) as u64 * f.unwrap()) as u16 | t.aux & PTR_NONNULL;
                t.b = x2.a;
            }
        }
        if t.b == VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b == VNONE {
            let off = (t.c as i32) as i64 + (b.insts[t.a as usize].c as i32) as i64;
            if off >= -0x80000000 && off <= 0x7FFFFFFF {
                if (b.insts[t.a as usize].aux & PTR_INBOUNDS) == 0 {
                    t.aux &= ~PTR_INBOUNDS;
                }
                t.a = b.insts[t.a as usize].a;
                t.c = off as u32;
            }
        }
        b.insts[i as usize] = t;
        let fact = (t.aux & PTR_NONNULL) != 0 && !nonnull(b, t.a, pk.ptr_bytes);
        return ast::pick(t.b == VNONE && t.c == 0 && !fact, t.a, VNONE);
    }
    if t.op == O_ICMP {
        let ca = int_bits(b, t.a);
        let cb = int_bits(b, t.b);
        if ca.is_some() && cb.is_some() {
            b.insts[i as usize] = iconst(t.ty, le::icmp(t.aux, b.type_of(t.a), ptr, ca.unwrap(), cb.unwrap()) as u64);
        } else if ca.is_some() || cb.is_some() {
            let (k, r) = sel_cmp(b, t, ptr, ca.is_none(), SEL_CMP_DEPTH);
            if k == SC_VALUE && b.type_of(r) == t.ty {
                return r;
            }
            if k <= 1 {
                b.insts[i as usize] = iconst(t.ty, k);
                return VNONE;
            }
            let mut c = t;
            if ca.is_some() {
                c = Inst { op: O_ICMP, ty: t.ty, aux: mirror(t.aux), a: t.b, b: t.a, c: VNONE };
            }
            let kk = int_bits(b, c.b).unwrap();
            let mut fl = c.a;
            if (fl & (VPARAM | VFLAG)) == 0 && b.insts[fl as usize].op == O_ZEXT && zero_one(
                b,
                b.insts[fl as usize].a,
                ZO_DEPTH,
            ) {
                fl = b.insts[fl as usize].a;
            }
            if (c.aux == C_EQ || c.aux == C_NE) && kk <= 1 && c.aux == C_NE == (kk == 0) && zero_one(b, fl, ZO_DEPTH) {
                let ft = b.type_of(fl);
                if ft == t.ty {
                    return fl;
                }
                if is_int(ft) && ft != T_I128 && is_int(t.ty) && t.ty != T_I128 && type_bits(ft, pk.ptr_bytes) > type_bits(
                    t.ty,
                    pk.ptr_bytes,
                ) {
                    b.insts[i as usize] = Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: fl, b: VNONE, c: VNONE };
                    return VNONE;
                }
            }
            if (c.aux == C_EQ || c.aux == C_NE) && kk <= 1 && (fl & (VPARAM | VFLAG)) == 0 && b.insts[fl as usize].op == O_ICMP {
                let f = b.insts[fl as usize];
                let same_dir = c.aux == C_NE == (kk == 0);
                b.insts[i as usize] = Inst {
                    op: O_ICMP,
                    ty: t.ty,
                    aux: if same_dir {
                        f.aux
                    } else {
                        opposite(f.aux)
                    },
                    a: f.a,
                    b: f.b,
                    c: VNONE,
                };
                return VNONE;
            }
            if int_bits(b, c.b).unwrap() == 0 && (c.aux == C_ULT || c.aux == C_UGE) {
                b.insts[i as usize] = iconst(t.ty, (c.aux == C_UGE) as u64);
                return VNONE;
            }
            if int_bits(b, c.b).unwrap() == 0 && (c.aux == C_UGT || c.aux == C_ULE) {
                c.aux = ast::pick(c.aux == C_UGT, C_NE, C_EQ);
            }
            if (c.aux == C_EQ || c.aux == C_NE) && (c.a & (VPARAM | VFLAG)) == 0 && c.a != VNONE {
                let lhs = b.insts[c.a as usize];
                let lm = if lhs.op == O_AND || lhs.op == O_OR {
                    int_bits(b, lhs.b)
                } else {
                    Option::<u64>::None
                };
                if lm.is_some() {
                    let wm = width_mask(b.type_of(c.a), ptr);
                    let mv = lm.unwrap() & wm;
                    let kv = kk & wm;
                    if lhs.op == O_AND && (kv & ~mv & wm) != 0 || lhs.op == O_OR && (kv & mv) != mv {
                        b.insts[i as usize] = iconst(t.ty, (c.aux == C_NE) as u64);
                        return VNONE;
                    }
                }
            }
            b.insts[i as usize] = c;
        } else if t.a == t.b {
            let c = t.aux;
            b.insts[i as usize] = iconst(
                t.ty,
                (c == C_EQ || c == C_SLE || c == C_SGE || c == C_ULE || c == C_UGE) as u64,
            );
        } else if (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.b != VNONE {
            let la = b.insts[t.a as usize];
            let lb = b.insts[t.b as usize];
            if (t.aux == C_EQ || t.aux == C_NE) && la.op == lb.op && (la.op == O_NOT || la.op == O_NEG) {
                b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: la.a, b: lb.a, c: VNONE };
            } else if la.op == O_ICMP && lb.op == O_ICMP && t.aux <= C_UGE && la.aux <= C_UGE && lb.aux <= C_UGE && b.type_of(
                la.a,
            ) == b.type_of(lb.a) && (la.a == lb.a && la.b == lb.b || la.a == lb.b && la.b == lb.a) {
                let ab = if la.a == lb.a && la.b == lb.b {
                    lb.aux
                } else {
                    mirror(lb.aux)
                };
                let sa = la.aux >= C_SLT && la.aux <= C_SGE;
                let ua = la.aux >= C_ULT;
                let sb = ab >= C_SLT && ab <= C_SGE;
                let ub = ab >= C_ULT;
                if !(sa && ub || ua && sb) {
                    let oa = outcomes(la.aux);
                    let ob = outcomes(ab);
                    let mut holds: u32 = 0;
                    for o in 0..3 {
                        let va = oa >> o as u32 & 1;
                        let vb = ob >> o as u32 & 1;
                        let ok = if t.aux == C_EQ {
                            va == vb
                        } else if t.aux == C_NE {
                            va != vb
                        } else if t.aux == C_SLT || t.aux == C_ULT {
                            va < vb
                        } else if t.aux == C_SLE || t.aux == C_ULE {
                            va <= vb
                        } else if t.aux == C_SGT || t.aux == C_UGT {
                            va > vb
                        } else {
                            va >= vb
                        };
                        holds |= ok as u32 << o as u32;
                    }
                    if holds == 0 || holds == 7 {
                        b.insts[i as usize] = iconst(t.ty, (holds == 7) as u64);
                        return VNONE;
                    }
                    let base = ast::pick(sa || sb, C_SLT, C_ULT);
                    let codes: [u16; 6] = [C_EQ, C_NE, base, base + 1, base + 2, base + 3];
                    for q in 0..6 {
                        if outcomes(codes[q]) == holds {
                            b.insts[i as usize] = Inst {
                                op: O_ICMP,
                                ty: t.ty,
                                aux: codes[q],
                                a: la.a,
                                b: la.b,
                                c: VNONE,
                            };
                            return VNONE;
                        }
                    }
                }
            } else if t.aux == C_EQ || t.aux == C_NE {
                let (sa, oa) = sym_addr_off(b, t.a);
                let (sb, ob) = sym_addr_off(b, t.b);
                if sa != NONE && sb != NONE {
                    if sa == sb {
                        if oa == ob {
                            b.insts[i as usize] = iconst(t.ty, (t.aux == C_EQ) as u64);
                        } else {
                            let d = if oa > ob {
                                oa - ob
                            } else {
                                ob - oa
                            };
                            if d < 1i64 << 31 {
                                b.insts[i as usize] = iconst(t.ty, (t.aux == C_NE) as u64);
                            }
                        }
                    } else if distinct_sym_addrs(pk, sa, oa, sb, ob) {
                        b.insts[i as usize] = iconst(t.ty, (t.aux == C_NE) as u64);
                    }
                }
            }
        }
        return VNONE;
    }
    // Float, cast, and scalar integer arithmetic/bitwise identities and constant folding.
    if t.op >= O_FCMP {
        if t.op == O_MULHU || t.op == O_MULHS {
            if is_int(t.ty) && !is_vec(t.ty) && t.ty != T_I128 {
                let ca = int_bits(b, t.a);
                let cb = int_bits(b, t.b);
                let m = width_mask(t.ty, ptr);
                if ca.is_some() && cb.is_some() {
                    let r = le::mul_high(t.op == O_MULHS, ca.unwrap(), cb.unwrap(), type_bits(t.ty, ptr));
                    b.insts[i as usize] = iconst(t.ty, r);
                } else if ca.is_some() && ((ca.unwrap() & m) == 0 || t.op == O_MULHU && (ca.unwrap() & m) == 1) || cb.is_some() && ((cb.unwrap() & m) == 0 || t.op == O_MULHU && (cb.unwrap() & m) == 1) {
                    b.insts[i as usize] = iconst(t.ty, 0);
                }
            }
            return VNONE;
        }
        if t.op > O_INTTOPTR && t.op != O_FMA && t.op != O_FSQRT {
            return VNONE;
        }
        return simplify_float_cast(b, i, t, ptr);
    }
    if !is_int(t.ty) || t.op < O_ADD || t.op > O_NOT {
        return VNONE;
    }
    let op = t.op;
    if (op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR) && int_bits(b, t.a).is_some() && int_bits(
        b,
        t.b,
    ).is_none() {
        let x = t.a;
        t.a = t.b;
        t.b = x;
        b.insts[i as usize] = t;
    }
    let ca = int_bits(b, t.a);
    let cb = if op == O_NEG || op == O_NOT {
        Option::<u64>::Some(0)
    } else {
        int_bits(b, t.b)
    };
    let mut r: u64 = 0;
    if ca.is_some() && cb.is_some() {
        if le::int_fold(op, t.ty, ptr, ca.unwrap(), cb.unwrap(), &mut r) == le::FOLD_OK {
            b.insts[i as usize] = iconst(t.ty, r);
        }
        return VNONE;
    }
    if op == O_NEG || op == O_NOT {
        if is_op(b, t.a, op) {
            return b.insts[t.a as usize].a;
        }
        if op == O_NEG && is_op(b, t.a, O_SUB) {
            let s = b.insts[t.a as usize];
            b.insts[i as usize] = Inst { op: O_SUB, ty: t.ty, aux: 0, a: s.b, b: s.a, c: VNONE };
        }
        return VNONE;
    }
    let ones = trunc_bits(0xFFFFFFFFFFFFFFFF, type_bits(t.ty, ptr));
    if cb.is_some() {
        let y = cb.unwrap();
        if (op == O_SUB && y == 1 || op == O_ADD && y == ones) && t.ty != T_I128 {
            if is_op(b, t.a, O_NEG) {
                b.insts[i as usize] = Inst {
                    op: O_NOT,
                    ty: t.ty,
                    aux: 0,
                    a: b.insts[t.a as usize].a,
                    b: VNONE,
                    c: VNONE,
                };
                return VNONE;
            }
            if is_op(b, t.a, O_SUB) && int_bits(b, b.insts[t.a as usize].a) == Some(0) {
                b.insts[i as usize] = Inst {
                    op: O_NOT,
                    ty: t.ty,
                    aux: 0,
                    a: b.insts[t.a as usize].b,
                    b: VNONE,
                    c: VNONE,
                };
                return VNONE;
            }
        }
        if op == O_XOR && y == 1 && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP && b.insts[t.a as usize].ty == t.ty {
            let c = b.insts[t.a as usize];
            b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: opposite(c.aux), a: c.a, b: c.b, c: VNONE };
            return VNONE;
        }
        if y == 0 && (op == O_ADD || op == O_SUB || op == O_OR || op == O_XOR || op == O_SHL || op == O_LSHR || op == O_ASHR) || y == 1 && (op == O_MUL || op == O_SDIV || op == O_UDIV) || y == ones && op == O_AND {
            return t.a;
        }
        if y == 0 && (op == O_MUL || op == O_AND) || y == ones && op == O_OR {
            b.insts[i as usize] = iconst(t.ty, y);
            return VNONE;
        }
        if y == ones && op == O_MUL && t.ty != T_I128 {
            b.insts[i as usize] = Inst { op: O_NEG, ty: t.ty, aux: 0, a: t.a, b: VNONE, c: VNONE };
            return VNONE;
        }
        if y == ones && op == O_XOR && t.ty != T_I128 {
            b.insts[i as usize] = Inst { op: O_NOT, ty: t.ty, aux: 0, a: t.a, b: VNONE, c: VNONE };
            return VNONE;
        }
        let cr = cancel(b, t);
        if cr != VNONE {
            return cr;
        }
        if (op == O_ADD || op == O_SUB) && y == (ones ^ ones >> 1) && t.ty != T_I128 {
            b.insts[i as usize] = Inst { op: O_XOR, ty: t.ty, aux: 0, a: t.a, b: t.b, c: VNONE };
        }
        return VNONE;
    }
    if op == O_MUL && t.ty != T_I128 && (zero_unless_zero(b, t.a, t.b) || zero_unless_zero(b, t.b, t.a)) {
        b.insts[i as usize] = iconst(t.ty, 0);
        return VNONE;
    }
    if (op == O_ADD || op == O_SUB) && t.ty != T_I128 {
        if is_op(b, t.b, O_NEG) {
            let o = ast::pick(op == O_ADD, O_SUB, O_ADD);
            b.insts[i as usize] = Inst { op: o, ty: t.ty, aux: 0, a: t.a, b: b.insts[t.b as usize].a, c: VNONE };
            return VNONE;
        }
        if op == O_ADD && is_op(b, t.a, O_NEG) {
            b.insts[i as usize] = Inst { op: O_SUB, ty: t.ty, aux: 0, a: t.b, b: b.insts[t.a as usize].a, c: VNONE };
            return VNONE;
        }
    }
    if (op == O_OR || op == O_AND) && t.ty != T_I128 {
        let eq_c = ast::pick(op == O_OR, C_EQ, C_NE);
        let mask_c = ast::pick(op == O_OR, C_NE, C_EQ);
        for side in 0..2 {
            let ea = ast::pick(side == 0, t.a, t.b);
            let ma = ast::pick(side == 0, t.b, t.a);
            if (ea & (VPARAM | VFLAG)) != 0 || (ma & (VPARAM | VFLAG)) != 0 || ea == VNONE || ma == VNONE {
                continue;
            }
            let ei = b.insts[ea as usize];
            let mi = b.insts[ma as usize];
            if ei.op != O_ICMP || ei.aux != eq_c || mi.op != O_ICMP || mi.aux != mask_c || int_bits(b, mi.b) != Some(0) {
                continue;
            }
            let kv = int_bits(b, ei.b);
            if kv.is_none() || (mi.a & (VPARAM | VFLAG)) != 0 || mi.a == VNONE {
                continue;
            }
            let ai = b.insts[mi.a as usize];
            if ai.op != O_AND || ai.a != ei.a {
                continue;
            }
            let mv = int_bits(b, ai.b);
            if mv.is_some() && (kv.unwrap() & mv.unwrap() & width_mask(ai.ty, ptr)) != 0 {
                return ma;
            }
        }
    }
    if t.a == t.b {
        if op == O_AND || op == O_OR {
            return t.a;
        }
        if op == O_SUB || op == O_XOR {
            b.insts[i as usize] = iconst(t.ty, 0);
        }
    }
    if (op == O_OR || op == O_AND || op == O_XOR) && t.ty != T_I128 && t.a != VNONE && t.b != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
        let ia = b.insts[t.a as usize];
        let ib = b.insts[t.b as usize];
        if ia.op == O_ICMP && ib.op == O_ICMP && ia.ty == t.ty && ib.ty == t.ty && ia.aux <= C_UGE && ib.aux <= C_UGE && b.type_of(
            ia.a,
        ) == b.type_of(ib.a) {
            let ca = ia.aux;
            let cb = if ib.a == ia.a && ib.b == ia.b {
                ib.aux
            } else if ib.a == ia.b && ib.b == ia.a {
                mirror(ib.aux)
            } else {
                0xFFFFu16
            };
            if cb != 0xFFFFu16 && !(ca >= C_SLT && cb >= C_SLT && ca >= C_ULT != cb >= C_ULT) {
                let oa = outcomes(ca);
                let ob = outcomes(cb);
                let m = if op == O_OR {
                    oa | ob
                } else if op == O_AND {
                    oa & ob
                } else {
                    oa ^ ob
                };
                if m == 0 || m == 7 {
                    b.insts[i as usize] = iconst(t.ty, (m == 7) as u64);
                    return VNONE;
                }
                let base = ast::pick(ca >= C_ULT || cb >= C_ULT, C_ULT, C_SLT);
                let codes: [u16; 6] = [C_EQ, C_NE, base, base + 1, base + 2, base + 3];
                for q in 0..6 {
                    if outcomes(codes[q]) == m {
                        b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: codes[q], a: ia.a, b: ia.b, c: VNONE };
                        return VNONE;
                    }
                }
            } else if op == O_AND || op == O_OR {
                let mut xa = VNONE;
                let mut ca_n: u16 = 0;
                let mut va_c = VNONE;
                let mut ka_u: u64 = 0;
                if let Some(v) = int_bits(b, ia.b) {
                    xa = ia.a;
                    ca_n = ia.aux;
                    va_c = ia.b;
                    ka_u = v;
                } else if let Some(v) = int_bits(b, ia.a) {
                    xa = ia.b;
                    ca_n = mirror(ia.aux);
                    va_c = ia.a;
                    ka_u = v;
                }
                let mut xb = VNONE;
                let mut cb_n: u16 = 0;
                let mut vb_c = VNONE;
                let mut kb_u: u64 = 0;
                if xa != VNONE {
                    if let Some(v) = int_bits(b, ib.b) {
                        xb = ib.a;
                        cb_n = ib.aux;
                        vb_c = ib.b;
                        kb_u = v;
                    } else if let Some(v) = int_bits(b, ib.a) {
                        xb = ib.b;
                        cb_n = mirror(ib.aux);
                        vb_c = ib.a;
                        kb_u = v;
                    }
                }
                if xa != VNONE && xa == xb {
                    let cmpty = b.type_of(xa);
                    let (tag, rc, rk, max_u) = fold_icmp_const_pair(op, cmpty, ca_n, ka_u, cb_n, kb_u);
                    if tag == 1 || tag == 2 {
                        b.insts[i as usize] = iconst(t.ty, (tag == 2) as u64);
                        return VNONE;
                    }
                    if tag == 3 {
                        if cmp_same_pred(cmpty, rc, rk, ca_n, ka_u) {
                            return t.a;
                        }
                        if cmp_same_pred(cmpty, rc, rk, cb_n, kb_u) {
                            return t.b;
                        }
                        let mut cv = VNONE;
                        if (ka_u & max_u) == rk {
                            cv = va_c;
                        } else if (kb_u & max_u) == rk {
                            cv = vb_c;
                        }
                        if cv != VNONE {
                            b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: rc, a: xa, b: cv, c: VNONE };
                            return VNONE;
                        }
                    }
                }
            }
        }
    }
    if (op == O_AND || op == O_OR || op == O_XOR) && (is_op(b, t.a, O_NOT) && b.insts[t.a as usize].a == t.b || is_op(
        b,
        t.b,
        O_NOT,
    ) && b.insts[t.b as usize].a == t.a) {
        b.insts[i as usize] = iconst(t.ty, ast::pick(op == O_AND, 0u64, ones));
        return VNONE;
    }
    if op == O_SUB && t.ty != T_I128 {
        let none = Inst { op: 0, ty: 0, aux: 0, a: VNONE, b: VNONE, c: VNONE };
        let c = if (t.b & (VPARAM | VFLAG)) == 0 {
            b.insts[t.b as usize]
        } else {
            none
        };
        if c.op == O_SUB && same_term(b, c.a, t.a) {
            return c.b;
        }
        let a = if (t.a & (VPARAM | VFLAG)) == 0 {
            b.insts[t.a as usize]
        } else {
            none
        };
        let y = if a.op == O_SUB && same_term(b, a.a, t.b) {
            a.b
        } else if c.op == O_ADD && same_term(b, c.a, t.a) {
            c.b
        } else if c.op == O_ADD && same_term(b, c.b, t.a) {
            c.a
        } else {
            VNONE
        };
        if y != VNONE {
            let k = int_bits(b, y);
            b.insts[i as usize] = if k.is_some() {
                iconst(t.ty, trunc_bits(k.unwrap().wrapping_neg(), type_bits(t.ty, ptr)))
            } else {
                Inst { op: O_NEG, ty: t.ty, aux: 0, a: y, b: VNONE, c: VNONE }
            };
            return VNONE;
        }
    }
    if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
        return cancel(b, t);
    }
    return VNONE;
}

// Constant-folds and simplifies IEEE-strict floating-point ops (`O_FNEG`, `O_FMA`, `O_FCMP`,
// `O_FADD`..`O_FDIV`, `O_FSQRT`) and scalar bitcast/int-ptr/int-float casts for instruction `i`.
// Preserves NaN propagation, `-0.0` sign semantics (requiring `quiet` before dropping identities),
// and exact bit patterns on constant folds; returns a replacement `Value` or `VNONE` if mutated.
const fn simplify_float_cast(b: &mut Body, i: u32, t: Inst, ptr: u32) Value {
    if t.op == O_FNEG && !is_vec(t.ty) && is_op(b, t.a, O_FNEG) {
        return b.insts[t.a as usize].a;
    }
    if t.op == O_FMA && !is_vec(t.ty) && is_op(b, t.a, O_FNEG) && is_op(b, t.b, O_FNEG) {
        b.insts[i as usize] = Inst {
            op: O_FMA,
            ty: t.ty,
            aux: t.aux,
            a: b.insts[t.a as usize].a,
            b: b.insts[t.b as usize].a,
            c: t.c,
        };
        return VNONE;
    }
    if (t.op == O_BITCAST || t.op == O_FNEG) && !is_vec(t.ty) && t.ty != T_I128 && t.ty != T_PTR && (t.a & (VPARAM | VFLAG)) == 0 {
        let x = b.insts[t.a as usize];
        if (x.op == O_FCONST || x.op == O_ICONST && t.op == O_BITCAST) && type_bits(x.ty, 8) == type_bits(t.ty, 8) {
            let w = type_bits(t.ty, 8);
            let flip = ast::pick(t.op == O_FNEG, 1u64 << (w - 1) as u64, 0u64);
            let r = trunc_bits(x.b as u64 << 32 | x.a as u64, w) ^ flip;
            b.insts[i as usize] = Inst {
                op: ast::pick(is_float(t.ty), O_FCONST, O_ICONST),
                ty: t.ty,
                aux: 0,
                a: r as u32,
                b: (r >> 32) as u32,
                c: VNONE,
            };
            return VNONE;
        }
    }
    if t.op == O_FCMP && is_op(b, t.a, O_BITCAST) {
        let (x, neg) = sign_test(b, i);
        if x != VNONE {
            let (ya, k) = sign_or(b, b.insts[t.a as usize].a, type_bits(b.type_of(t.a), 8));
            b.insts[i as usize] = Inst {
                op: O_ICMP,
                ty: t.ty,
                aux: ast::pick(neg, C_UGT, C_ULT),
                a: ya,
                b: k,
                c: VNONE,
            };
            return VNONE;
        }
    }
    if t.op == O_FCMP && !is_vec(b.type_of(t.a)) {
        let ft = b.type_of(t.a);
        if ft == T_F32 || ft == T_F64 {
            let fa = float_const(b, t.a);
            let fb = float_const(b, t.b);
            if fa.is_some() && fb.is_some() {
                b.insts[i as usize] = iconst(t.ty, le::fcmp_bits(t.aux, ft, fa.unwrap(), fb.unwrap()) as u64);
                return VNONE;
            }
            if fa.is_some() && is_nan(ft, fa.unwrap()) || fb.is_some() && is_nan(ft, fb.unwrap()) {
                let res = t.aux == C_UNO || t.aux == C_UEQ || t.aux == C_UNE;
                b.insts[i as usize] = iconst(t.ty, res as u64);
                return VNONE;
            }
            let pinf = ast::pick(ft == T_F64, 0x7FF0000000000000u64, 0x7F800000u64);
            let ninf = ast::pick(ft == T_F64, 0xFFF0000000000000u64, 0xFF800000u64);
            if fb == Some(pinf) && t.aux == C_OGT || fb == Some(ninf) && t.aux == C_OLT || fa == Some(pinf) && t.aux == C_OLT || fa == Some(
                ninf,
            ) && t.aux == C_OGT {
                b.insts[i as usize] = iconst(t.ty, 0);
                return VNONE;
            }
            if t.a == t.b {
                if t.aux == C_OLT || t.aux == C_OGT || t.aux == C_ONE {
                    b.insts[i as usize] = iconst(t.ty, 0);
                    return VNONE;
                }
                if t.aux == C_UEQ || t.aux == C_ULE || t.aux == C_UGE {
                    b.insts[i as usize] = iconst(t.ty, 1);
                    return VNONE;
                }
                if t.aux == C_UNE || t.aux == C_ULT || t.aux == C_UGT {
                    b.insts.index_mut(i as usize).aux = C_UNO;
                    return VNONE;
                }
                if t.aux == C_OLE || t.aux == C_OGE {
                    b.insts.index_mut(i as usize).aux = C_OEQ;
                    return VNONE;
                }
            }
            if is_op(b, t.a, O_FNEG) && is_op(b, t.b, O_FNEG) {
                b.insts[i as usize] = Inst {
                    op: O_FCMP,
                    ty: t.ty,
                    aux: t.aux,
                    a: b.insts[t.b as usize].a,
                    b: b.insts[t.a as usize].a,
                    c: VNONE,
                };
                return VNONE;
            }
        }
        return VNONE;
    }
    if (t.op >= O_FADD && t.op <= O_FDIV || t.op == O_FSQRT) && (t.ty == T_F32 || t.ty == T_F64) {
        let x = float_const(b, t.a);
        if t.op == O_FSQRT {
            if x.is_some() {
                let r = le::float_op(O_FSQRT, t.ty, x.unwrap(), 0);
                if !is_nan(t.ty, r) {
                    b.insts[i as usize] = Inst {
                        op: O_FCONST,
                        ty: t.ty,
                        aux: 0,
                        a: r as u32,
                        b: (r >> 32) as u32,
                        c: VNONE,
                    };
                }
            }
            return VNONE;
        }
        let y = float_const(b, t.b);
        let neg0 = 1u64 << (type_bits(t.ty, 8) - 1) as u64;
        if t.op == O_FADD && x.is_some() && x.unwrap() == neg0 && quiet(b, t.b) {
            return t.b;
        }
        if t.op == O_FADD && y.is_some() && y.unwrap() == neg0 && quiet(b, t.a) {
            return t.a;
        }
        if t.op == O_FSUB && y.is_some() && y.unwrap() == 0 && quiet(b, t.a) {
            return t.a;
        }
        let one: u64 = ast::pick(t.ty == T_F32, 0x3F800000, 0x3FF0000000000000);
        if t.op == O_FMUL && x.is_some() && x.unwrap() == one && quiet(b, t.b) {
            return t.b;
        }
        if (t.op == O_FMUL || t.op == O_FDIV) && y.is_some() && y.unwrap() == one && quiet(b, t.a) {
            return t.a;
        }
        if x.is_some() && y.is_some() {
            let r = le::float_op(t.op, t.ty, x.unwrap(), y.unwrap());
            if !is_nan(t.ty, r) {
                b.insts[i as usize] = Inst {
                    op: O_FCONST,
                    ty: t.ty,
                    aux: 0,
                    a: r as u32,
                    b: (r >> 32) as u32,
                    c: VNONE,
                };
            }
        }
        return VNONE;
    }
    if t.op == O_BITCAST && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_BITCAST && b.type_of(
        b.insts[t.a as usize].a,
    ) == t.ty {
        return b.insts[t.a as usize].a;
    }
    if (t.op == O_INTTOPTR || t.op == O_PTRTOINT) && (t.a & (VPARAM | VFLAG)) == 0 {
        let x = b.insts[t.a as usize];
        if (x.op == O_PTRTOINT && t.op == O_INTTOPTR || x.op == O_INTTOPTR && t.op == O_PTRTOINT) && b.type_of(x.a) == t.ty && type_bits(
            b.type_of(t.a),
            ptr,
        ) == ptr * 8 {
            return x.a;
        }
    }
    if t.op == O_TRUNC && b.type_of(t.a) == T_I128 {
        let x = wide_of(b, t.a);
        if x.is_some() {
            b.insts[i as usize] = iconst(t.ty, x.unwrap().0);
        }
        return VNONE;
    }
    if (t.op == O_TRUNC || t.op == O_ZEXT || t.op == O_SEXT) && is_int(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
        let w = b.insts[t.a as usize];
        let ft = if w.op == O_ZEXT || w.op == O_SEXT || w.op == O_TRUNC {
            b.type_of(w.a)
        } else {
            T_NONE
        };
        if t.op == O_TRUNC && (w.op == O_ZEXT || w.op == O_SEXT || w.op == O_TRUNC) && is_int(ft) {
            if ft == t.ty {
                return w.a;
            }
            let wider = type_bits(ft, ptr) > type_bits(t.ty, ptr);
            b.insts[i as usize] = Inst {
                op: ast::pick(wider, O_TRUNC, w.op),
                ty: t.ty,
                aux: 0,
                a: w.a,
                b: VNONE,
                c: VNONE,
            };
            return VNONE;
        }
        if t.op == O_ZEXT && w.op == O_TRUNC && ft == t.ty && type_bits(w.ty, ptr) >= 8 && (w.a & VPARAM) == 0 && b.insts[w.a as usize].op >= O_CLZ && b.insts[w.a as usize].op <= O_POPCNT {
            return w.a;
        }
        if t.op == O_ZEXT && w.op == O_ZEXT {
            b.insts[i as usize] = Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: w.a, b: VNONE, c: VNONE };
            return VNONE;
        }
        if t.op == O_SEXT && (w.op == O_SEXT || w.op == O_ZEXT) {
            b.insts[i as usize] = Inst { op: w.op, ty: t.ty, aux: 0, a: w.a, b: VNONE, c: VNONE };
            return VNONE;
        }
        if t.op == O_SEXT && zero_one(b, t.a, ZO_DEPTH) {
            b.insts[i as usize] = Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: t.a, b: VNONE, c: VNONE };
            return VNONE;
        }
    }
    if (t.op == O_FPEXT || t.op == O_FPTRUNC) && (t.ty == T_F32 || t.ty == T_F64) {
        let x = float_const(b, t.a);
        let mut r: u64 = 0;
        if x.is_some() && le::scalar_convert(t.op, t.aux, b.type_of(t.a), t.ty, ptr, x.unwrap(), &mut r) && !is_nan(
            t.ty,
            r,
        ) {
            b.insts[i as usize] = Inst { op: O_FCONST, ty: t.ty, aux: 0, a: r as u32, b: (r >> 32) as u32, c: VNONE };
        }
        return VNONE;
    }
    if (t.op == O_FPTOSI || t.op == O_FPTOUI) && is_int(t.ty) && t.ty != T_I128 && t.ty != T_PTR {
        let x = float_const(b, t.a);
        let mut r: u64 = 0;
        if x.is_some() && le::scalar_convert(t.op, t.aux, b.type_of(t.a), t.ty, ptr, x.unwrap(), &mut r) {
            b.insts[i as usize] = iconst(t.ty, r);
        }
        return VNONE;
    }
    if (t.op == O_SITOFP || t.op == O_UITOFP) && (t.ty == T_F32 || t.ty == T_F64) && b.type_of(t.a) != T_I128 {
        let x = int_bits(b, t.a);
        let mut r: u64 = 0;
        if x.is_some() && le::scalar_convert(t.op, t.aux, b.type_of(t.a), t.ty, ptr, x.unwrap(), &mut r) {
            b.insts[i as usize] = Inst { op: O_FCONST, ty: t.ty, aux: 0, a: r as u32, b: (r >> 32) as u32, c: VNONE };
        }
        return VNONE;
    }
    if t.op == O_SEXT || t.op == O_ZEXT || t.op == O_TRUNC || t.op == O_INTTOPTR || t.op == O_PTRTOINT {
        let x = int_bits(b, t.a);
        let mut r: u64 = 0;
        if x.is_some() && le::scalar_convert(t.op, t.aux, b.type_of(t.a), t.ty, ptr, x.unwrap(), &mut r) {
            b.insts[i as usize] = iconst(t.ty, r);
        }
    }
    return VNONE;
}

pub(module) const fn cancel(b: &Body, t: Inst) Value {
    let a = if (t.a & (VPARAM | VFLAG)) == 0 {
        b.insts[t.a as usize]
    } else {
        Inst { op: 0, ty: 0, aux: 0, a: VNONE, b: VNONE, c: VNONE }
    };
    let c = if t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 {
        b.insts[t.b as usize]
    } else {
        Inst { op: 0, ty: 0, aux: 0, a: VNONE, b: VNONE, c: VNONE }
    };
    let (aa, as_) = (a.op == O_ADD || a.op == O_ADDO, a.op == O_SUB || a.op == O_SUBO);
    if t.op == O_SUB && aa {
        if same_term(b, a.a, t.b) {
            return a.b;
        }
        if same_term(b, a.b, t.b) {
            return a.a;
        }
    }
    if t.op == O_ADD && as_ && same_term(b, a.b, t.b) {
        return a.a;
    }
    if t.op == O_ADD && (c.op == O_SUB || c.op == O_SUBO) && same_term(b, c.b, t.a) {
        return c.a;
    }
    if t.op == O_XOR {
        if a.op == O_XOR {
            if same_term(b, a.b, t.b) {
                return a.a;
            }
            if same_term(b, a.a, t.b) {
                return a.b;
            }
        }
        if c.op == O_XOR {
            if same_term(b, c.b, t.a) {
                return c.a;
            }
            if same_term(b, c.a, t.a) {
                return c.b;
            }
        }
    }
    if t.op == O_OR {
        if a.op == O_AND && (same_term(b, a.a, t.b) || same_term(b, a.b, t.b)) {
            return t.b;
        }
        if c.op == O_AND && (same_term(b, c.a, t.a) || same_term(b, c.b, t.a)) {
            return t.a;
        }
        if a.op == O_OR && (same_term(b, a.a, t.b) || same_term(b, a.b, t.b)) {
            return t.a;
        }
        if c.op == O_OR && (same_term(b, c.a, t.a) || same_term(b, c.b, t.a)) {
            return t.b;
        }
    }
    if t.op == O_AND {
        if a.op == O_OR && (same_term(b, a.a, t.b) || same_term(b, a.b, t.b)) {
            return t.b;
        }
        if c.op == O_OR && (same_term(b, c.a, t.a) || same_term(b, c.b, t.a)) {
            return t.a;
        }
        if a.op == O_AND && (same_term(b, a.a, t.b) || same_term(b, a.b, t.b)) {
            return t.a;
        }
        if c.op == O_AND && (same_term(b, c.a, t.a) || same_term(b, c.b, t.a)) {
            return t.b;
        }
    }
    return VNONE;
}

pub(module) const fn half_of(b: &Body, h: Value, a: Value) bool {
    if !is_op(b, h, O_LSHR) && !is_op(b, h, O_UDIV) {
        return false;
    }
    let t = b.insts[h as usize];
    let k = int_bits(b, t.b);
    let w = type_bits(t.ty, 8) as u64;
    return t.a == a && k.is_some() && !is_vec(t.ty) && (t.op == O_LSHR && k.unwrap() != 0 && k.unwrap() < w || t.op == O_UDIV && k.unwrap() >= 2);
}

pub(module) const fn max_parts(b: &Body, x: Value, out: &mut [Value; 2]) u32 {
    if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || is_vec(b.type_of(x)) {
        return 0;
    }
    let t = b.insts[x as usize];
    if t.op == O_ADD && is_op(b, t.a, O_AND) && is_op(b, t.b, O_LSHR) && int_bits(b, b.insts[t.b as usize].b) == Some(
        1u64,
    ) {
        let n = b.insts[t.a as usize];
        let s = b.insts[t.b as usize].a;
        if !is_op(b, s, O_XOR) {
            return 0;
        }
        let xo = b.insts[s as usize];
        if xo.a == n.a && xo.b == n.b || xo.a == n.b && xo.b == n.a {
            out[0] = n.a;
            out[1] = n.b;
            return 2;
        }
        return 0;
    }
    if t.op != O_SELECT {
        return 0;
    }
    let mut k: u32 = 0;
    for side in 0..2u32 {
        let v = ast::pick(side == 0, t.b, t.c);
        if int_bits(b, v) == Some(0u64) {
            continue;
        }
        out[k as usize] = arm_top(b, t.a, v, side == 0);
        k += 1;
    }
    return k;
}

const fn arm_top(b: &Body, c: Value, v: Value, holds: bool) Value {
    if !is_op(b, v, O_SUB) {
        return v;
    }
    let d = b.insts[v as usize];
    let (lo, hi, neg) = Opt::as_ult(b, c);
    if lo == VNONE {
        return v;
    }
    let lt = holds != neg;
    if lt && d.a == hi && d.b == lo || !lt && d.a == lo && d.b == hi {
        return d.a;
    }
    return v;
}

pub(module) const fn mid_top(b: &Body, a: Value, lo: Value) Value {
    if !is_op(b, a, O_ADD) || is_vec(b.insts[a as usize].ty) {
        return VNONE;
    }
    let t = b.insts[a as usize];
    let s = ast::pick(t.a == lo, t.b, ast::pick(t.b == lo, t.a, VNONE));
    if s == VNONE || !is_op(b, s, O_LSHR) && !is_op(b, s, O_UDIV) {
        return VNONE;
    }
    let st = b.insts[s as usize];
    let k = int_bits(b, st.b);
    let w = type_bits(st.ty, 8) as u64;
    if k.is_none() || st.op == O_LSHR && (k.unwrap() == 0 || k.unwrap() >= w) || st.op == O_UDIV && k.unwrap() < 2 || !is_op(
        b,
        st.a,
        O_SUB,
    ) {
        return VNONE;
    }
    let d = b.insts[st.a as usize];
    return ast::pick(d.b == lo, d.a, VNONE);
}

pub(module) const fn half_sum(b: &Body, a: Value) (Value, Value) {
    let none = (VNONE, VNONE);
    if !is_op(b, a, O_LSHR) && !is_op(b, a, O_UDIV) || is_vec(b.insts[a as usize].ty) {
        return none;
    }
    let st = b.insts[a as usize];
    let k = int_bits(b, st.b);
    let w = type_bits(st.ty, 8) as u64;
    if k.is_none() || st.op == O_LSHR && (k.unwrap() == 0 || k.unwrap() >= w) || st.op == O_UDIV && k.unwrap() < 2 || !is_op(
        b,
        st.a,
        O_ADD,
    ) {
        return none;
    }
    let d = b.insts[st.a as usize];
    return (d.a, d.b);
}

pub(module) const fn midpoint(b: &Body, a: Value, lo: Value, hi: Value) bool {
    return hi != VNONE && mid_top(b, a, lo) == hi;
}

const fn same_term(b: &Body, x: Value, y: Value) bool {
    if x == y {
        return true;
    }
    let k = int_bits(b, x);
    return k.is_some() && k == int_bits(b, y);
}

pub(module) const fn regular(ty: u8, r: u64) bool {
    let e = if ty == T_F64 {
        r >> 52 & 0x7FF
    } else {
        r >> 23 & 0xFF
    };
    let top = ast::pick(ty == T_F64, 0x7FFu64, 0xFFu64);
    return e != 0 && e != top;
}

pub(module) const fn is_fmul(b: &Body, v: Value, ty: u8) bool {
    return (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_FMUL && b.insts[v as usize].ty == ty;
}

pub(module) const fn is_fneg(b: &Body, v: Value, ty: u8) bool {
    return (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_FNEG && b.insts[v as usize].ty == ty;
}

pub(module) const fn const_like(op: u8) bool {
    return op == O_ICONST || op == O_FCONST || op == O_SYMADDR || op == O_SLOTADDR;
}

// Like `const_like`, excluding thread-local symbol addresses (never cloned/sunk because TLS lookup
// runs a runtime getter on platforms like Mach-O; GVN/LICM still CSE/hoist it when `!tls_addr`).
pub(module) const fn pure_const(pk: &Package, b: &Body, t: Inst) bool {
    return const_like(t.op) && !is_tls_sym(pk, b, t);
}

pub(module) const fn same_call_sig(b: &Body, s: u32, r: u32) bool {
    if s == r {
        return true;
    }
    let n = b.pool[s as usize];
    if n != b.pool[r as usize] || b.pool[s as usize + 1] != b.pool[r as usize + 1] {
        return false;
    }
    for k in 0..n + 1 {
        let p = b.pool[(s + 2 + k) as usize];
        let q = b.pool[(r + 2 + k) as usize];
        if p != q && ((p & q & AGG) == 0 || !same_layout(b, p & ~AGG, q & ~AGG)) {
            return false;
        }
    }
    return true;
}

pub(module) const fn same_layout(b: &Body, x: u32, y: u32) bool {
    let n = b.pool[x as usize + 2];
    if n != b.pool[y as usize + 2] {
        return false;
    }
    for k in 0..3 + 2 * n {
        if b.pool[(x + k) as usize] != b.pool[(y + k) as usize] {
            return false;
        }
    }
    return true;
}

pub(module) const fn same_sig(b: &Body, s: u32, r: u32) bool {
    let n = b.pool[s as usize];
    if n != b.pool[r as usize] {
        return false;
    }
    for k in 0..n + 2 {
        if b.pool[(s + 1 + k) as usize] != b.pool[(r + 1 + k) as usize] {
            return false;
        }
    }
    return true;
}

const fn cmp_domain(cmpty: u8) (u32, u64, u64) {
    if cmpty == T_I8 {
        return (8, 0xFFu64, 0x80u64);
    }
    if cmpty == T_I16 {
        return (16, 0xFFFFu64, 0x8000u64);
    }
    if cmpty == T_I32 {
        return (32, 0xFFFFFFFFu64, 0x80000000u64);
    }
    if cmpty == T_I64 {
        return (64, ~0u64, 0x8000000000000000u64);
    }
    return (0, 0, 0);
}

const fn cmp_map_u(k: u64, max_u: u64, sign_bit: u64, signed: bool) u64 {
    let v = k & max_u;
    return if signed {
        v ^ sign_bit
    } else {
        v
    };
}

const fn cmp_intervals(cond: u16, k: u64, max_u: u64, lo: &mut [u64; 2], hi: &mut [u64; 2]) u32 {
    if cond == C_EQ {
        lo[0] = k;
        hi[0] = k;
        return 1;
    }
    if cond == C_NE {
        if k == 0 {
            lo[0] = 1;
            hi[0] = max_u;
            return 1;
        }
        if k == max_u {
            lo[0] = 0;
            hi[0] = max_u - 1;
            return 1;
        }
        lo[0] = 0;
        hi[0] = k - 1;
        lo[1] = k + 1;
        hi[1] = max_u;
        return 2;
    }
    if cond == C_ULT || cond == C_SLT {
        if k == 0 {
            return 0;
        }
        lo[0] = 0;
        hi[0] = k - 1;
        return 1;
    }
    if cond == C_ULE || cond == C_SLE {
        lo[0] = 0;
        hi[0] = k;
        return 1;
    }
    if cond == C_UGT || cond == C_SGT {
        if k == max_u {
            return 0;
        }
        lo[0] = k + 1;
        hi[0] = max_u;
        return 1;
    }
    lo[0] = k;
    hi[0] = max_u;
    return 1;
}

const fn cmp_same_pred(cmpty: u8, c1: u16, k1: u64, c2: u16, k2: u64) bool {
    let (w, max_u, sign_bit) = cmp_domain(cmpty);
    if w == 0 {
        return false;
    }
    let s1 = c1 >= C_SLT && c1 <= C_SGE;
    let u1 = c1 >= C_ULT && c1 <= C_UGE;
    let s2 = c2 >= C_SLT && c2 <= C_SGE;
    let u2 = c2 >= C_ULT && c2 <= C_UGE;
    if s1 && u2 || u1 && s2 {
        return false;
    }
    let signed = s1 || s2;
    let mut lo1: [u64; 2] = [0; 2];
    let mut hi1: [u64; 2] = [0; 2];
    let mut lo2: [u64; 2] = [0; 2];
    let mut hi2: [u64; 2] = [0; 2];
    let n1 = cmp_intervals(c1, cmp_map_u(k1, max_u, sign_bit, signed), max_u, &mut lo1, &mut hi1);
    let n2 = cmp_intervals(c2, cmp_map_u(k2, max_u, sign_bit, signed), max_u, &mut lo2, &mut hi2);
    if n1 != n2 {
        return false;
    }
    for j in 0..n1 as usize {
        if lo1[j] != lo2[j] || hi1[j] != hi2[j] {
            return false;
        }
    }
    return true;
}

// Fold `(x <ca0> ka0) &/| (x <cb0> kb0)` via exact interval intersection in shifted-unsigned
// coordinates (using De Morgan for `O_OR`). Returns `(tag, cond, k_orig, max_u)`:
// `tag == 0` no fold, `1` always false, `2` always true, `3` single `icmp(cond, x, k_orig)`.
const fn fold_icmp_const_pair(op: u8, cmpty: u8, ca0: u16, ka0: u64, cb0: u16, kb0: u64) (u8, u16, u64, u64) {
    let (w, max_u, sign_bit) = cmp_domain(cmpty);
    if w == 0 {
        return (0, 0, 0, 0);
    }
    let a_s = ca0 >= C_SLT && ca0 <= C_SGE;
    let a_u = ca0 >= C_ULT && ca0 <= C_UGE;
    let b_s = cb0 >= C_SLT && cb0 <= C_SGE;
    let b_u = cb0 >= C_ULT && cb0 <= C_UGE;
    if a_s && b_u || a_u && b_s {
        return (0, 0, 0, 0);
    }
    let signed = a_s || b_s;
    let is_or = op == O_OR;
    let ca = if is_or {
        opposite(ca0)
    } else {
        ca0
    };
    let cb = if is_or {
        opposite(cb0)
    } else {
        cb0
    };
    let ka = cmp_map_u(ka0, max_u, sign_bit, signed);
    let kb = cmp_map_u(kb0, max_u, sign_bit, signed);
    let mut alo: [u64; 2] = [0; 2];
    let mut ahi: [u64; 2] = [0; 2];
    let mut blo: [u64; 2] = [0; 2];
    let mut bhi: [u64; 2] = [0; 2];
    let na = cmp_intervals(ca, ka, max_u, &mut alo, &mut ahi);
    let nb = cmp_intervals(cb, kb, max_u, &mut blo, &mut bhi);
    let mut rlo: [u64; 4] = [0; 4];
    let mut rhi: [u64; 4] = [0; 4];
    let mut nr: u32 = 0;
    for ia in 0..na as usize {
        for ib in 0..nb as usize {
            let lo = alo[ia].max(blo[ib]);
            let hi = ahi[ia].min(bhi[ib]);
            if lo <= hi {
                rlo[nr as usize] = lo;
                rhi[nr as usize] = hi;
                nr += 1;
            }
        }
    }
    if nr == 0 {
        return (ast::pick(is_or, 2u8, 1u8), 0, 0, max_u);
    }
    let mut rc: u16 = 0;
    let mut rk: u64 = 0;
    if nr == 1 {
        let lo = rlo[0];
        let hi = rhi[0];
        if lo == 0 && hi == max_u {
            return (ast::pick(is_or, 1u8, 2u8), 0, 0, max_u);
        }
        if lo == hi {
            rc = C_EQ;
            rk = lo;
        } else if lo == 0 {
            if hi < max_u && (hi + 1 == ka || hi + 1 == kb) {
                rc = ast::pick(signed, C_SLT, C_ULT);
                rk = hi + 1;
            } else {
                rc = ast::pick(signed, C_SLE, C_ULE);
                rk = hi;
            }
        } else if hi == max_u {
            if lo > 0 && (lo - 1 == ka || lo - 1 == kb) {
                rc = ast::pick(signed, C_SGT, C_UGT);
                rk = lo - 1;
            } else {
                rc = ast::pick(signed, C_SGE, C_UGE);
                rk = lo;
            }
        } else {
            return (0, 0, 0, 0);
        }
    } else if nr == 2 && rlo[0] == 0 && rhi[1] == max_u && rhi[0] < max_u && rlo[1] > rhi[0] && rlo[1] - rhi[0] == 2 {
        rc = C_NE;
        rk = rhi[0] + 1;
    } else {
        return (0, 0, 0, 0);
    }
    if is_or {
        rc = opposite(rc);
    }
    return (3, rc, cmp_map_u(rk, max_u, sign_bit, signed), max_u);
}

pub(module) const fn outcomes(c: u16) u32 {
    let k = if c < C_SLT {
        c
    } else {
        (c - C_SLT) % 4 + 2
    };
    return if k == C_EQ {
        0b010
    } else if k == C_NE {
        0b101
    } else if k == 2 {
        0b001
    } else if k == 3 {
        0b011
    } else if k == 4 {
        0b100
    } else {
        0b110
    };
}

pub(module) const fn implied(b: &Body, p: Value, q: Value, truth: bool) u8 {
    if q == p {
        return truth as u8;
    }
    if (p & VPARAM) != 0 || (q & VPARAM) != 0 || p == VNONE || q == VNONE {
        return 2;
    }
    let x = cmp_view(b, p);
    let y = cmp_view(b, q);
    if x.op != O_ICMP || y.op != O_ICMP || x.aux > C_UGE || y.aux > C_UGE {
        return 2;
    }
    let qc = if y.a == x.a && y.b == x.b {
        y.aux
    } else if y.a == x.b && y.b == x.a {
        mirror(y.aux)
    } else {
        return 2;
    };
    let pc = if truth {
        x.aux
    } else {
        opposite(x.aux)
    };
    if pc >= C_SLT && qc >= C_SLT && pc >= C_ULT != qc >= C_ULT {
        return 2;
    }
    let ps = outcomes(pc);
    let qs = outcomes(qc);
    return if (ps & ~qs) == 0 {
        1
    } else if (ps & qs) == 0 {
        0
    } else {
        2
    };
}

const fn decided_arm(b: &Body, p: Value, v: Value, truth: bool) Value {
    let mut x = v;
    for _ in 0..ZO_DEPTH {
        if (x & (VPARAM | VFLAG)) != 0 || x == VNONE || b.insts[x as usize].op != O_SELECT {
            return x;
        }
        let s = b.insts[x as usize];
        let d = implied(b, p, s.a, truth);
        if d == 2 {
            return x;
        }
        x = ast::pick(d == 1, s.b, s.c);
    }
    return x;
}

pub(module) fn cmp_arm(pk: &Package, b: &Body, t: Inst, left: bool, v: Value, depth: u32) bool {
    if int_bits(b, v).is_some() {
        return true;
    }
    let mut u = t;
    if left {
        u.a = v;
    } else {
        u.b = v;
    }
    if order_test(b, u, pk.ptr_bytes).is_some() {
        return true;
    }
    if depth == 0 || (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_SELECT {
        return false;
    }
    let s = b.insts[v as usize];
    return is_int(s.ty) && s.ty != T_PTR && s.ty != T_I128 && cmp_arm(pk, b, t, left, s.b, depth - 1) && cmp_arm(
        pk,
        b,
        t,
        left,
        s.c,
        depth - 1,
    );
}

pub(module) const fn holds_const(c: u16, x: u64, y: u64, bits: u32) bool {
    let xu = trunc_bits(x, bits);
    let yu = trunc_bits(y, bits);
    let xs = sign_extend(x, bits);
    let ys = sign_extend(y, bits);
    return if c == C_EQ {
        xu == yu
    } else if c == C_NE {
        xu != yu
    } else if c == C_SLT {
        xs < ys
    } else if c == C_SLE {
        xs <= ys
    } else if c == C_SGT {
        xs > ys
    } else if c == C_SGE {
        xs >= ys
    } else if c == C_ULT {
        xu < yu
    } else if c == C_ULE {
        xu <= yu
    } else if c == C_UGT {
        xu > yu
    } else {
        xu >= yu
    };
}

const fn flag_cmp01(b: &Body, v: Value) (u16, Value, Value) {
    let none = (0u16, VNONE, VNONE);
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return none;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICMP {
        return (t.aux, t.a, t.b);
    }
    if t.op == O_ZEXT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP {
        let c = b.insts[t.a as usize];
        return (c.aux, c.a, c.b);
    }
    if t.op == O_SELECT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP {
        let c = b.insts[t.a as usize];
        if int_bits(b, t.b) == Some(1u64) && int_bits(b, t.c) == Some(0u64) {
            return (c.aux, c.a, c.b);
        }
        if int_bits(b, t.b) == Some(0u64) && int_bits(b, t.c) == Some(1u64) {
            return (opposite(c.aux), c.a, c.b);
        }
    }
    return none;
}

const fn flag_cmpm1(b: &Body, v: Value, m: u64) (u16, Value, Value) {
    let none = (0u16, VNONE, VNONE);
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return none;
    }
    let t = b.insts[v as usize];
    if t.op == O_SEXT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP {
        let c = b.insts[t.a as usize];
        return (c.aux, c.a, c.b);
    }
    if t.op == O_NEG {
        return flag_cmp01(b, t.a);
    }
    if t.op == O_SELECT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_ICMP {
        let c = b.insts[t.a as usize];
        if int_bits(b, t.b) == Some(m) && int_bits(b, t.c) == Some(0u64) {
            return (c.aux, c.a, c.b);
        }
        if int_bits(b, t.b) == Some(0u64) && int_bits(b, t.c) == Some(m) {
            return (opposite(c.aux), c.a, c.b);
        }
    }
    return none;
}

const fn three_way(b: &Body, v: Value) (Value, Value, bool) {
    let none = (VNONE, VNONE, false);
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return none;
    }
    let s = b.insts[v as usize];
    if s.op == O_SUB {
        let (xc, xa, xb) = flag_cmp01(b, s.a);
        let (yc, ya, yb) = flag_cmp01(b, s.b);
        if xa == VNONE || ya == VNONE {
            return none;
        }
        let gc = if ya == xa && yb == xb {
            yc
        } else if ya == xb && yb == xa {
            mirror(yc)
        } else {
            return none;
        };
        if xc == C_SGT && gc == C_SLT || xc == C_UGT && gc == C_ULT || xc == C_SGE && gc == C_SLE || xc == C_UGE && gc == C_ULE {
            return (xa, xb, xc == C_SGT || xc == C_SGE);
        }
        return none;
    }
    if s.op != O_SELECT || !is_int(s.ty) || s.ty == T_I128 || is_vec(s.ty) || s.a == VNONE || (s.a & (VPARAM | VFLAG)) != 0 {
        return none;
    }
    let c1 = b.insts[s.a as usize];
    if c1.op != O_ICMP {
        return none;
    }
    let m = width_mask(s.ty, 8);
    let kb = int_bits(b, s.b);
    let kc = int_bits(b, s.c);
    if kb == Some(m) || kc == Some(m) {
        let swap = kb != Some(m);
        let c1op = ast::pick(swap, opposite(c1.aux), c1.aux);
        let (c2raw, a2, b2) = flag_cmp01(b, ast::pick(swap, s.b, s.c));
        if a2 != VNONE {
            let c2op = if a2 == c1.a && b2 == c1.b {
                c2raw
            } else if a2 == c1.b && b2 == c1.a {
                mirror(c2raw)
            } else {
                0u16
            };
            if c1op == C_SLT && c2op == C_SGT || c1op == C_ULT && c2op == C_UGT {
                return (c1.a, c1.b, c1op == C_SLT);
            }
            if c1op == C_SGT && c2op == C_SLT || c1op == C_UGT && c2op == C_ULT {
                return (c1.b, c1.a, c1op == C_SGT);
            }
        }
    }
    if kb == Some(1u64) || kc == Some(1u64) {
        let swap = kb != Some(1u64);
        let c1op = ast::pick(swap, opposite(c1.aux), c1.aux);
        let (c2raw, a2, b2) = flag_cmpm1(b, ast::pick(swap, s.b, s.c), m);
        if a2 != VNONE {
            let c2op = if a2 == c1.a && b2 == c1.b {
                c2raw
            } else if a2 == c1.b && b2 == c1.a {
                mirror(c2raw)
            } else {
                0u16
            };
            if c1op == C_SGT && c2op == C_SLT || c1op == C_UGT && c2op == C_ULT {
                return (c1.a, c1.b, c1op == C_SGT);
            }
            if c1op == C_SLT && c2op == C_SGT || c1op == C_ULT && c2op == C_UGT {
                return (c1.b, c1.a, c1op == C_SLT);
            }
        }
    }
    if c1.aux == C_EQ && kb == Some(0u64) || c1.aux == C_NE && kc == Some(0u64) {
        let other = ast::pick(c1.aux == C_EQ, s.c, s.b);
        if other != VNONE && (other & (VPARAM | VFLAG)) == 0 && b.insts[other as usize].op == O_SELECT {
            let s2 = b.insts[other as usize];
            if s2.a != VNONE && (s2.a & (VPARAM | VFLAG)) == 0 && b.insts[s2.a as usize].op == O_ICMP {
                let c2 = b.insts[s2.a as usize];
                let k2b = int_bits(b, s2.b);
                let k2c = int_bits(b, s2.c);
                let lt_true = k2b == Some(m) && k2c == Some(1u64);
                let gt_true = k2b == Some(1u64) && k2c == Some(m);
                if lt_true || gt_true {
                    let c2op = if c2.a == c1.a && c2.b == c1.b {
                        c2.aux
                    } else if c2.a == c1.b && c2.b == c1.a {
                        mirror(c2.aux)
                    } else {
                        0u16
                    };
                    let eff = ast::pick(gt_true, opposite(c2op), c2op);
                    if eff == C_SLT || eff == C_SLE || eff == C_ULT || eff == C_ULE {
                        return (c1.a, c1.b, eff == C_SLT || eff == C_SLE);
                    }
                    if eff == C_SGT || eff == C_SGE || eff == C_UGT || eff == C_UGE {
                        return (c1.b, c1.a, eff == C_SGT || eff == C_SGE);
                    }
                }
            }
        }
    }
    return none;
}

pub(module) const fn order_test(b: &Body, t: Inst, ptr: u32) Option<Inst> {
    let (v, k, code) = if int_bits(b, t.b).is_some() {
        (t.a, int_bits(b, t.b).unwrap(), t.aux)
    } else if int_bits(b, t.a).is_some() {
        (t.b, int_bits(b, t.a).unwrap(), mirror(t.aux))
    } else {
        return None;
    };
    let mut w = v;
    if (w & (VPARAM | VFLAG)) == 0 && w != VNONE && b.insts[w as usize].op == O_SEXT {
        w = b.insts[w as usize].a;
    }
    let (x, y, signed) = three_way(b, w);
    if x == VNONE {
        return None;
    }
    let bits = type_bits(b.type_of(v), ptr);
    let m = width_mask(b.type_of(v), ptr);
    let ks = sign_extend(k, bits);
    let mut holds: u32 = 0;
    for o in 0..3 {
        let r = o as i64 - 1;
        let h = if code == C_EQ {
            (r as u64 & m) == (k & m)
        } else if code == C_NE {
            (r as u64 & m) != (k & m)
        } else if code < C_ULT {
            let d = code - C_SLT;
            d == 0 && r < ks || d == 1 && r <= ks || d == 2 && r > ks || d == 3 && r >= ks
        } else {
            let (ru, ku) = (r as u64 & m, k & m);
            let d = code - C_ULT;
            d == 0 && ru < ku || d == 1 && ru <= ku || d == 2 && ru > ku || d == 3 && ru >= ku
        };
        holds |= h as u32 << o as u32;
    }
    if holds == 0 || holds == 7 {
        return Some(iconst(t.ty, (holds == 7) as u64));
    }
    let base = ast::pick(signed, C_SLT, C_ULT);
    let codes: [u16; 6] = [C_EQ, C_NE, base, base + 1, base + 2, base + 3];
    for q in 0..6 {
        if outcomes(codes[q]) == holds {
            return Some(Inst { op: O_ICMP, ty: t.ty, aux: codes[q], a: x, b: y, c: VNONE });
        }
    }
    return None;
}

const AM_DEPTH: u32 = 4;

pub(module) fn at_most(b: &Body, v: Value, x: Value, depth: u32) bool {
    if v == x {
        return true;
    }
    if depth == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_LSHR || t.op == O_UDIV || t.op == O_UREM {
        return at_most(b, t.a, x, depth - 1);
    }
    if t.op == O_AND {
        return at_most(b, t.a, x, depth - 1) || at_most(b, t.b, x, depth - 1);
    }
    if t.op != O_SELECT {
        return false;
    }
    let (u, w, neg) = Opt::as_ult(b, t.a);
    if u == t.b && w == t.c && !neg || u == t.c && w == t.b && neg {
        return at_most(b, t.b, x, depth - 1) || at_most(b, t.c, x, depth - 1);
    }
    return at_most(b, t.b, x, depth - 1) && at_most(b, t.c, x, depth - 1);
}

fn self_bound(b: &Body, t: Inst) Option<Inst> {
    if t.aux < C_ULT || t.aux > C_UGE || is_vec(b.type_of(t.a)) {
        return None;
    }
    if at_most(b, t.a, t.b, AM_DEPTH) && (t.aux == C_ULE || t.aux == C_UGT) {
        return Some(iconst(t.ty, (t.aux == C_ULE) as u64));
    }
    if at_most(b, t.b, t.a, AM_DEPTH) && (t.aux == C_UGE || t.aux == C_ULT) {
        return Some(iconst(t.ty, (t.aux == C_UGE) as u64));
    }
    return None;
}

const fn in_bounds_parts(b: &Body, v: Value) (Value, Value, u32, i64) {
    if (v & (VPARAM | VFLAG)) == 0 && v != VNONE {
        let t = b.insts[v as usize];
        if t.op == O_PTRADD && (t.aux & PTR_INBOUNDS) != 0 {
            let s = if t.b == VNONE {
                0u32
            } else {
                scale_of(t)
            };
            return (t.a, t.b, s, (t.c as i32) as i64);
        }
    }
    return (v, VNONE, 0, 0);
}

const fn in_bounds_test(b: &Body, t: Inst) Option<Inst> {
    if b.type_of(t.a) != T_PTR || t.aux > C_UGE || t.aux >= C_SLT && t.aux <= C_SGE {
        return None;
    }
    let (p, i, s, c) = in_bounds_parts(b, t.a);
    let (q, n, r, d) = in_bounds_parts(b, t.b);
    if p != q || p == t.a && q == t.b {
        return None;
    }
    let sc = if t.aux <= C_NE {
        t.aux
    } else {
        t.aux - (C_ULT - C_SLT)
    };
    if i == n {
        let hold = if sc == C_EQ {
            c == d
        } else if sc == C_NE {
            c != d
        } else if sc == C_SLT {
            c < d
        } else if sc == C_SLE {
            c <= d
        } else if sc == C_SGT {
            c > d
        } else {
            c >= d
        };
        return Some(iconst(t.ty, hold as u64));
    }
    if i == VNONE || n == VNONE || s != r || c != d || b.type_of(i) != b.type_of(n) {
        return None;
    }
    return Some(Inst { op: O_ICMP, ty: t.ty, aux: sc, a: i, b: n, c: VNONE });
}

pub(module) const ZB_DEPTH: u32 = 6;

pub(module) fn zero_bits(b: &Body, v: Value, ptr: u32, depth: u32) u64 {
    if v == VNONE {
        return 0;
    }
    if (v & VFLAG) != 0 {
        return ~1u64;
    }
    if (v & VPARAM) != 0 {
        let k = entry_param(b, v);
        return if k < 64 && (b.bools >> k as u64 & 1) != 0 {
            ~1u64
        } else {
            0
        };
    }
    let t = b.insts[v as usize];
    if !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 {
        return 0;
    }
    let m = width_mask(t.ty, ptr);
    if t.op == O_ICONST {
        return ~int_bits(b, v).unwrap() & m;
    }
    if t.op == O_ICMP || t.op == O_FCMP {
        return ~1u64 & m;
    }
    let lb = load_bound(t, m);
    if lb.is_some() {
        let x = lb.unwrap();
        return if x == 0 {
            m
        } else {
            ~(u64::MAX >> x.leading_zeros() as u64) & m
        };
    }
    if t.op >= O_CLZ && t.op <= O_POPCNT {
        return ~(2 * type_bits(t.ty, ptr) as u64 - 1) & m;
    }
    if depth == 0 {
        return 0;
    }
    let d = depth - 1;
    let z = if t.op == O_ZEXT {
        let at = b.type_of(t.a);
        if !is_int(at) || at == T_PTR || at == T_I128 {
            return 0;
        }
        zero_bits(b, t.a, ptr, d) | ~width_mask(at, ptr)
    } else if t.op == O_TRUNC {
        if b.type_of(t.a) == T_I128 {
            return 0;
        }
        zero_bits(b, t.a, ptr, d)
    } else if t.op == O_AND {
        zero_bits(b, t.a, ptr, d) | zero_bits(b, t.b, ptr, d)
    } else if t.op == O_OR || t.op == O_XOR {
        zero_bits(b, t.a, ptr, d) & zero_bits(b, t.b, ptr, d)
    } else if t.op == O_SELECT {
        zero_bits(b, t.b, ptr, d) & zero_bits(b, t.c, ptr, d)
    } else if t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR {
        let c = int_bits(b, t.b);
        if c.is_none() || c.unwrap() >= type_bits(t.ty, ptr) as u64 {
            return 0;
        }
        let s = c.unwrap();
        if t.op == O_SHL {
            zero_bits(b, t.a, ptr, d) << s | (1u64 << s) - 1
        } else if t.op == O_LSHR {
            (zero_bits(b, t.a, ptr, d) & m) >> s | ~(m >> s)
        } else {
            let za = zero_bits(b, t.a, ptr, d) & m;
            let sign = 1u64 << (type_bits(t.ty, ptr) - 1) as u64;
            if (za & sign) != 0 {
                za >> s | ~(m >> s)
            } else {
                0
            }
        }
    } else if t.op == O_SEXT {
        let at = b.type_of(t.a);
        if !is_int(at) || at == T_PTR || at == T_I128 {
            return 0;
        }
        let za = zero_bits(b, t.a, ptr, d);
        let sign = 1u64 << (type_bits(at, ptr) - 1) as u64;
        if (za & sign) != 0 {
            za | ~width_mask(at, ptr)
        } else {
            0
        }
    } else if t.op == O_UREM || t.op == O_UDIV {
        let c = int_bits(b, t.b);
        if c.is_none() || (c.unwrap() & m) == 0 {
            return 0;
        }
        let dv = c.unwrap() & m;
        let top = if t.op == O_UREM {
            dv - 1
        } else {
            m / dv
        };
        if top == 0 {
            m
        } else {
            ~(u64::MAX >> top.leading_zeros() as u64)
        }
    } else {
        0
    };
    return z & m;
}

const REJOIN_MAX: usize = 8;

pub(module) const fn in_place(b: &Body, v: Value, ty: u8, ptr: u32) (Value, u64) {
    let m = width_mask(ty, ptr);
    let bits = type_bits(ty, ptr) as u64;
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return (v, m);
    }
    let t = b.insts[v as usize];
    if t.op == O_AND && int_bits(b, t.b).is_some() {
        return (t.a, int_bits(b, t.b).unwrap() & m);
    }
    let c = if t.op == O_SHL || t.op == O_LSHR {
        int_bits(b, t.b)
    } else {
        Option::<u64>::None
    };
    if c.is_some() && c.unwrap() < bits && (t.a & (VPARAM | VFLAG)) == 0 {
        let s = c.unwrap();
        let u = b.insts[t.a as usize];
        let back = ast::pick(t.op == O_SHL, O_LSHR, O_SHL);
        if u.op == back && int_bits(b, u.b) == c && u.ty == ty {
            return (
                u.a,
                if t.op == O_SHL {
                    m & ~((1u64 << s) - 1)
                } else {
                    m >> s
                }
            );
        }
        if t.op == O_SHL {
            let (x, lo, n) = piece_of(b, t.a, ptr);
            if x != VNONE && lo == s && b.type_of(x) == ty {
                return (x, width_mask(int_type(n), ptr) << s & m);
            }
        }
        return (VNONE, 0);
    }
    let (x, lo, n) = piece_of(b, v, ptr);
    if x != VNONE && lo == 0 && b.type_of(x) == ty {
        return (x, width_mask(int_type(n), ptr));
    }
    if t.ty == ty {
        return (v, m);
    }
    return (VNONE, 0);
}

const fn piece_of(b: &Body, v: Value, ptr: u32) (Value, u64, u32) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ZEXT {
        return (VNONE, 0, 0);
    }
    let (x, j, n) = stored_piece(b, b.insts[v as usize].a, ptr);
    return (x, 8 * j as u64, n);
}

pub(module) const fn rejoined(b: &Body, i: u32, ptr: u32) Value {
    let t = b.insts[i as usize];
    if !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 {
        return VNONE;
    }
    let mut todo = StaticVector::<Value, REJOIN_MAX>::new();
    todo.push(t.a);
    todo.push(t.b);
    let mut src = VNONE;
    let mut mask: u64 = 0;
    let mut leaves: usize = 0;
    for _ in 0..2 * REJOIN_MAX {
        if todo.len() == 0 {
            break;
        }
        let v = todo.pop().unwrap();
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_OR && b.insts[v as usize].ty == t.ty {
            if todo.len() + 2 > REJOIN_MAX {
                return VNONE;
            }
            todo.push(b.insts[v as usize].a);
            todo.push(b.insts[v as usize].b);
            continue;
        }
        let (x, km) = in_place(b, v, t.ty, ptr);
        leaves += 1;
        if x == VNONE || src != VNONE && x != src || leaves > REJOIN_MAX {
            return VNONE;
        }
        src = x;
        mask |= km;
    }
    if todo.len() != 0 || src == VNONE || leaves < 2 {
        return VNONE;
    }
    return ast::pick(mask == width_mask(t.ty, ptr), src, VNONE);
}

pub(module) fn undemanded(b: &Body, v: Value, dm: u64, ptr: u32) Value {
    let mut x = v;
    for _ in 0..ZB_DEPTH {
        if (x & (VPARAM | VFLAG)) != 0 || x == VNONE {
            return x;
        }
        let t = b.insts[x as usize];
        if !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 {
            return x;
        }
        let m = width_mask(t.ty, ptr);
        if t.op == O_AND {
            if let Some(kb) = int_bits(b, t.b) {
                if (kb & dm) == dm {
                    x = t.a;
                    continue;
                }
            }
            if let Some(ka) = int_bits(b, t.a) {
                if (ka & dm) == dm {
                    x = t.b;
                    continue;
                }
            }
            return x;
        }
        if t.op != O_OR && t.op != O_XOR {
            return x;
        }
        if (~zero_bits(b, t.b, ptr, ZB_DEPTH) & m & dm) == 0 {
            x = t.a;
        } else if (~zero_bits(b, t.a, ptr, ZB_DEPTH) & m & dm) == 0 {
            x = t.b;
        } else {
            return x;
        }
    }
    return x;
}

fn demanded_fold(b: &mut Body, i: u32, ptr: u32) Value {
    let t = b.insts[i as usize];
    let m = width_mask(t.ty, ptr);
    if t.op == O_OR {
        if (~zero_bits(b, t.b, ptr, ZB_DEPTH) & m) == 0 {
            return t.a;
        }
        if (~zero_bits(b, t.a, ptr, ZB_DEPTH) & m) == 0 {
            return t.b;
        }
        return rejoined(b, i, ptr);
    }
    let at = b.type_of(t.a);
    if !is_int(at) || at == T_PTR || at == T_I128 {
        return VNONE;
    }
    if t.op == O_TRUNC && (~zero_bits(b, t.a, ptr, ZB_DEPTH) & m) == 0 {
        b.insts[i as usize] = iconst(t.ty, 0);
        return VNONE;
    }
    let c = int_bits(b, t.b);
    let dm = if t.op == O_TRUNC {
        m
    } else if t.op == O_AND {
        if c.is_none() {
            return VNONE;
        }
        c.unwrap() & m
    } else {
        if c.is_none() || c.unwrap() >= type_bits(t.ty, ptr) as u64 {
            return VNONE;
        }
        if t.op == O_LSHR {
            m & ~((1u64 << c.unwrap()) - 1)
        } else {
            m >> c.unwrap()
        }
    };
    let x = undemanded(b, t.a, dm, ptr);
    if x != t.a {
        b.insts.index_mut(i as usize).a = x;
    }
    let u = b.insts[i as usize];
    if u.op == O_AND {
        let z = zero_bits(b, u.a, ptr, ZB_DEPTH);
        return ast::pick((~z & m & ~dm) == 0, u.a, VNONE);
    }
    if (u.op == O_LSHR || u.op == O_SHL) && (u.a & (VPARAM | VFLAG)) == 0 {
        let w = b.insts[u.a as usize];
        let inner = ast::pick(u.op == O_LSHR, O_SHL, O_LSHR);
        if w.op == inner && w.ty == u.ty && int_bits(b, w.b) == c {
            let z = zero_bits(b, w.a, ptr, ZB_DEPTH);
            let keep = if u.op == O_LSHR {
                m >> c.unwrap()
            } else {
                m & ~((1u64 << c.unwrap()) - 1)
            };
            if (~z & m & ~keep) == 0 {
                return w.a;
            }
        }
    }
    return VNONE;
}

pub(module) const ENTRY_DEPTH: u32 = 3;

pub(module) const fn slot_place(b: &Body, v: Value, off: &mut i64) u32 {
    let mut x = v;
    let mut sum: i64 = 0;
    for _ in 0..b.insts.len() {
        if (x & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let t = b.insts[x as usize];
        if t.op == O_SLOTADDR {
            *off = sum;
            return t.a;
        }
        if t.op != O_PTRADD || t.b != VNONE {
            return NONE;
        }
        sum += t.c as i32;
        x = t.a;
    }
    return NONE;
}

pub(module) const fn slot_based(b: &Body, v: Value) bool {
    let mut off: i64 = 0;
    return slot_place(b, v, &mut off) != NONE;
}

pub(module) const fn slot_place_const(b: &Body, v: Value, ptr: u32, off: &mut i64) u32 {
    let mut x = v;
    let mut sum: i128 = 0;
    for _ in 0..8 {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let t = b.insts[x as usize];
        if t.op == O_SLOTADDR {
            if sum < i64::MIN || sum > i64::MAX {
                return NONE;
            }
            *off = sum as i64;
            return t.a;
        }
        if t.op != O_PTRADD {
            return NONE;
        }
        sum += t.c as i32;
        if t.b != VNONE {
            let ix = int_bits(b, t.b);
            if ix.is_none() {
                return NONE;
            }
            let sv: i128 = sign_extend(ix.unwrap(), type_bits(b.type_of(t.b), ptr));
            sum += sv * scale_of(t);
        }
        x = t.a;
    }
    return NONE;
}

pub(module) const FX_SLOW: u8 = 32;

pub(module) const fn is_alloc_or_cold_sym(pk: &Package, sy: Sym) bool {
    if sy.alloc == ALLOC_FRESH || sy.alloc == ALLOC_FREE || sy.cold {
        return true;
    }
    let nm = pk.spell(sy.name);
    return nm.starts_with("sc_lk_") || le::is_trap(nm) || nm == "_exit" || nm == "__assert_fail";
}

pub(module) fn is_slow_body(
    p: &Package,
    b: &Body,
    fx_by_body: []u8,
    has_csum: []bool,
    csums: []BodySum,
    edges: &mut Vector<u32>,
) bool {
    let nb = b.blocks.len();
    if b.naked || nb == 0 || nb > 32 || b.insts.len() > 160 {
        return false;
    }
    let mut bflag: [u8; 32] = [0; 32];
    let mut any_slow = false;
    let mut any_panic = false;
    let mut any_ret = false;
    for k in 0..nb {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let end = b.insts[(bk.start + bk.len - 1) as usize].op;
        if end == O_PANIC || end == O_UNREACHABLE {
            bflag[k] |= 2;
            any_panic = true;
            continue;
        }
        if end == O_RET {
            bflag[k] |= 4;
            any_ret = true;
        }
        let mut slow_k = false;
        let mut write_k = false;
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_CALL {
                let sy = p.syms[b.syms[t.a as usize] as usize];
                let cfx = if fx_by_body.len() != 0 && sy.def != NONE {
                    fx_by_body[sy.def as usize]
                } else if t.a as usize < has_csum.len() && has_csum[t.a as usize] {
                    csums[t.a as usize].fx
                } else {
                    sy.fx
                };
                if is_alloc_or_cold_sym(p, sy) || (cfx & FX_SLOW) != 0 {
                    slow_k = true;
                } else if (cfx & (FX_WRITE | FX_ARG | FX_PREEMPT)) != 0 {
                    write_k = true;
                }
            } else if t.op == O_STORE {
                if (t.aux & MEM_VOLATILE) != 0 || !in_frame(b, t.a) {
                    write_k = true;
                }
            } else if t.op == O_MEMSET || t.op == O_MEMCPY {
                if !in_frame(b, t.a) {
                    write_k = true;
                }
            } else if t.op == O_SYS && sys_write_bytes(t.aux) != 0 && sys_no_escape_ptr(t.aux) {
                if !in_frame(b, t.a) {
                    write_k = true;
                }
            } else if writes_memory(t) {
                write_k = true;
            }
        }
        if slow_k {
            bflag[k] |= 1;
            any_slow = true;
        }
        if write_k {
            bflag[k] |= 8;
        }
    }
    if !any_slow {
        return any_panic && !any_ret;
    }
    if (bflag[0] & 3) != 0 {
        return true;
    }
    let mut vis: [u8; 32] = [0; 32];
    let mut q_blk: [u16; 64] = [0; 64];
    let mut q_st: [u8; 64] = [0; 64];
    let st0: u8 = if (bflag[0] & 8) != 0 {
        2
    } else {
        1
    };
    vis[0] = st0;
    q_blk[0] = 0;
    q_st[0] = st0;
    let mut head: usize = 0;
    let mut tail: usize = 1;
    for _ in 0..64 {
        if head >= tail {
            break;
        }
        let k = q_blk[head] as usize;
        let w = q_st[head];
        head += 1;
        if w == 2 && (bflag[k] & 4) != 0 {
            return false;
        }
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], edges);
        for ei in 0..edges.len() {
            let s = b.edge_target(edges[ei]) as usize;
            if s >= nb || (bflag[s] & 3) != 0 {
                continue;
            }
            let ns: u8 = if w == 2 || (bflag[s] & 8) != 0 {
                2
            } else {
                1
            };
            if (vis[s] & ns) == 0 && tail < 64 {
                vis[s] |= ns;
                q_blk[tail] = s as u16;
                q_st[tail] = ns;
                tail += 1;
            }
        }
    }
    return true;
}

const SLOW_CHUNK: usize = 256;

struct SlowInitCtx {
    p: *const Package,
    bodies: *const Vector<Body>,
    fx: *const u8,
    fx_len: usize,
    held: usize,
    pre_b: u32,
    can_b: u32,
    hit: *mut bool,
}

fn slow_init_chunk(ctx: *mut void, ci: usize) {
    let x = unsafe &*(ctx as *const SlowInitCtx);
    let p = unsafe &*x.p;
    let bodies = unsafe &*x.bodies;
    let fx = unsafe Slice::<u8> { ptr: x.fx, len: x.fx_len };
    let empty_b: []bool = [];
    let empty_s: []BodySum = [];
    let mut slow_edges = Vector::<u32>::new();
    let lo = ci * SLOW_CHUNK;
    let hi = (lo + SLOW_CHUNK).min(x.held);
    for k in lo..hi {
        if k as u32 == x.pre_b || k as u32 == x.can_b || (fx[k] & FX_SLOW) != 0 {
            continue;
        }
        if is_slow_body(p, &bodies[k], fx, empty_b, empty_s, &mut slow_edges) {
            unsafe *(x.hit + k) = true;
        }
    }
}

pub(module) fn infer_slow_fx(
    p: &Package,
    bodies: &Vector<Body>,
    fx: &mut Vector<u8>,
    rc_at: &Vector<u32>,
    rc: &Vector<u32>,
    held: usize,
    pre_b: u32,
    can_b: u32,
    jobs: u32,
) {
    let empty_b: []bool = [];
    let empty_s: []BodySum = [];
    let mut queued = Vector::<bool>::new();
    fill(&mut queued, held, false);
    let mut work = Vector::<u32>::new();
    let mut slow_edges = Vector::<u32>::new();
    let mut hit = Vector::<bool>::new();
    fill(&mut hit, held, false);
    if held != 0 {
        let nch = (held + SLOW_CHUNK - 1) / SLOW_CHUNK;
        let mut cx = SlowInitCtx {
            p: p,
            bodies: bodies,
            fx: fx.as_ptr(),
            fx_len: fx.len(),
            held: held,
            pre_b: pre_b,
            can_b: can_b,
            hit: hit.as_mut_ptr(),
        };
        par::chunks(nch, jobs, slow_init_chunk, (&mut cx) as *mut SlowInitCtx);
        for k in 0..held {
            if !hit[k] {
                continue;
            }
            fx[k] |= FX_SLOW;
            for y in rc_at[k]..rc_at[k + 1] {
                let d = rc[y as usize] as usize;
                if d < held && !queued[d] && (fx[d] & FX_SLOW) == 0 {
                    queued[d] = true;
                    work.push(d as u32);
                }
            }
        }
    }
    let bound = held + rc.len() + 1;
    for _ in 0..bound {
        if work.len() == 0 {
            return;
        }
        let k = work.pop().unwrap() as usize;
        queued[k] = false;
        if k as u32 == pre_b || k as u32 == can_b || (fx[k] & FX_SLOW) != 0 {
            continue;
        }
        if is_slow_body(p, &bodies[k], fx.as_slice(), empty_b, empty_s, &mut slow_edges) {
            fx[k] |= FX_SLOW;
            for y in rc_at[k]..rc_at[k + 1] {
                let d = rc[y as usize] as usize;
                if d < held && !queued[d] && (fx[d] & FX_SLOW) == 0 {
                    queued[d] = true;
                    work.push(d as u32);
                }
            }
        }
    }
}

pub(module) fn fold_ptr(pk: &Package, b: &mut Body, i: u32, unit: u32) bool {
    let t = b.insts[i as usize];
    if t.ty != T_PTR || (t.a & (VPARAM | VFLAG)) != 0 || b.insts[t.a as usize].op != O_SYMADDR {
        return false;
    }
    let at = b.insts[t.a as usize];
    let s = pk.syms[b.syms[at.a as usize] as usize];
    if s.kind != SK_DATA || s.def == NONE {
        return false;
    }
    let d = pk.data[s.def as usize];
    let off = (at.b as i32) as i64 + (t.c as i32) as i64;
    if !d.readonly || off < 0 || off + pk.ptr_bytes as i64 > d.size as i64 {
        return false;
    }
    for r in d.relocs..d.relocs + d.nrelocs {
        let rl = pk.relocs[r as usize];
        if rl.offset as i64 != off {
            continue;
        }
        let y = pk.syms[rl.sym as usize];
        if y.linkage != SL_GLOBAL && y.unit != unit || rl.addend < i32::MIN as i64 || rl.addend > i32::MAX as i64 {
            return false;
        }
        let bs = b.ref_sym(rl.sym);
        b.insts[i as usize] = Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: bs, b: (rl.addend as i32) as u32, c: VNONE };
        return true;
    }
    return false;
}

pub(module) const fn ro_operand(pk: &Package, b: &Body, pa: Value, pb: Value, n: i64) bool {
    let (da, _) = ro_span(pk, b, pa, 0, n);
    let (db, _) = ro_span(pk, b, pb, 0, n);
    return da != NONE || db != NONE;
}

pub(module) const fn ro_span(pk: &Package, b: &Body, p: Value, c: u32, n: i64) (u32, i64) {
    if (p & (VPARAM | VFLAG)) != 0 || b.insts[p as usize].op != O_SYMADDR {
        return NONE, 0;
    }
    let at = b.insts[p as usize];
    let s = pk.syms[b.syms[at.a as usize] as usize];
    if s.kind != SK_DATA || s.def == NONE {
        return NONE, 0;
    }
    let d = pk.data[s.def as usize];
    let off = (at.b as i32) as i64 + (c as i32) as i64;
    if !d.readonly || off < 0 || off + n > d.size as i64 {
        return NONE, 0;
    }
    for r in d.relocs..d.relocs + d.nrelocs {
        let ro = pk.relocs[r as usize].offset as i64;
        if ro < off + n && ro + pk.ptr_bytes as i64 > off {
            return NONE, 0;
        }
    }
    return s.def, off;
}

pub(module) fn fold_data(pk: &Package, b: &mut Body, i: u32) bool {
    let t = b.insts[i as usize];
    let vec = is_vec(t.ty) && type_bytes(t.ty, 8) == 16 && pk.cpu_of(b).vector >= 16;
    if is_vec(t.ty) && !vec || t.ty == T_PTR || t.ty == T_I128 {
        return false;
    }
    let n = type_bytes(t.ty, pk.ptr_bytes) as i64;
    let (di, off) = ro_span(pk, b, t.a, t.c, n);
    if di == NONE {
        return false;
    }
    let d = pk.data[di as usize];
    if vec {
        let w = b.words.len() as u32;
        for h in 0..2i64 {
            let mut v: u64 = 0;
            for q in 0..8i64 {
                let at = off + 8 * h + q;
                if at < d.nbytes as i64 {
                    v |= pk.bytes[(d.bytes as i64 + at) as usize] as u64 << (8 * q) as u64;
                }
            }
            b.words.push(v);
        }
        b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: w, b: 2, c: VNONE };
        return true;
    }
    let mut v: u64 = 0;
    for q in 0..n {
        if off + q < d.nbytes as i64 {
            v |= pk.bytes[(d.bytes as i64 + off + q) as usize] as u64 << (8 * q) as u64;
        }
    }
    b.insts[i as usize] = if is_float(t.ty) {
        Inst { op: O_FCONST, ty: t.ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE }
    } else {
        iconst(t.ty, v)
    };
    return true;
}

pub(module) const fn header_read(b: &Body, t: Inst, v: Value) bool {
    let sc = core::op_simd_code(t.aux & VOP_CODE);
    if sc < 0 || t.b == 0 || b.pool[t.a as usize] != v {
        return false;
    }
    for q in 1..t.b {
        if b.pool[(t.a + q) as usize] == v {
            return false;
        }
    }
    let c = sc as u8;
    let rule = core::simd_op(c).rule;
    return rule == core::SR_LOAD && c != core::SIMD_LOAD_RAW || rule == core::SR_STORE && c != core::SIMD_STORE_RAW || (rule == core::SR_MLOAD || rule == core::SR_MSTORE) && c < core::SIMD_GATHER_PTR;
}

pub(module) const fn grows_block(pk: &Package, b: &Body, t: Inst) bool {
    let name = pk.spell(pk.syms[b.syms[t.a as usize] as usize].name);
    return name.ends_with("realloc") && int_bits(b, b.pool[t.c as usize]) != Some(0u64);
}

pub(module) const fn named_alloc(pk: &Package, b: &Body, t: Inst) u8 {
    return if t.op == O_CALL {
        pk.syms[b.syms[t.a as usize] as usize].alloc
    } else {
        ALLOC_NONE
    };
}

pub(module) const fn call_alloc(pk: &Package, b: &Body, t: Inst) u8 {
    if t.op != O_CALL {
        return ALLOC_NONE;
    }
    let s = pk.syms[b.syms[t.a as usize] as usize];
    return ast::pick(s.def == NONE, s.alloc, ALLOC_NONE);
}

@always_inline
pub(module) const fn write_tag(pk: &Package, b: &Body, t: Inst) usize {
    if t.op == O_LOAD || t.op == O_STORE {
        return tbaa(t);
    }
    if t.op != O_CALL {
        return 0;
    }
    let a = call_alloc(pk, b, t);
    return if a == ALLOC_FRESH {
        tbaa_of(T_I32) as usize
    } else if a == ALLOC_FREE {
        TBAA_TAGS
    } else {
        0usize
    };
}

const TWIN_READS: usize = 8;

/// Replace duplicate entry-block pointer/integer loads of the same by-value parameter word with `ptrtoint`/`inttoptr`.
///
/// Must run on the final body form after pointer-aware passes so register-passed parameters keep one load per word.
pub(package) const fn param_twins(b: &mut Body, ptr: u32) bool {
    let e = b.blocks[0];
    let wide = int_type(ptr);
    let mut seen: [u32; TWIN_READS] = [NONE; TWIN_READS];
    let mut n: usize = 0;
    let mut any = false;
    for i in e.start..e.start + e.len {
        let t = b.insts[i as usize];
        if writes_memory(t) {
            n = 0;
            continue;
        }
        let k = entry_param(b, t.a);
        if t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 || t.ty != T_PTR && t.ty != wide || k == NONE || (b.pool[(b.sig + 3 + k) as usize] & AGG) == 0 {
            continue;
        }
        let mut first = NONE;
        for q in 0..n {
            let o = b.insts[seen[q] as usize];
            if o.a == t.a && o.c == t.c {
                first = seen[q];
            }
        }
        if first == NONE {
            if n < TWIN_READS {
                seen[n] = i;
                n += 1;
            }
            continue;
        }
        if b.insts[first as usize].ty != t.ty {
            let op = ast::pick(t.ty == T_PTR, O_INTTOPTR, O_PTRTOINT);
            b.insts[i as usize] = Inst { op: op, ty: t.ty, aux: 0, a: first, b: VNONE, c: VNONE };
            any = true;
        }
    }
    return any;
}

pub(module) const fn param_range(b: &Body, v: Value) Option<(bool, u64, u64)> {
    if b.ranges.len() == 0 || b.type_of(v) == T_I128 {
        return None;
    }
    let k = entry_param(b, v);
    if k == NONE {
        return None;
    }
    for x in 0..b.ranges.len() / 3 {
        if b.ranges[3 * x] >> 1 == k as u64 {
            return Some(((b.ranges[3 * x] & 1) != 0, b.ranges[3 * x + 1], b.ranges[3 * x + 2]));
        }
    }
    return None;
}

pub(module) const fn field_range_of(b: &Body, t: Inst) Option<(bool, u64, u64)> {
    if b.field_ranges.len() == 0 || b.blocks.len() == 0 || t.op != O_LOAD {
        return None;
    }
    let k = entry_param(b, t.a);
    if k == NONE {
        return None;
    }
    for x in 0..b.field_ranges.len() / 3 {
        let head = b.field_ranges[3 * x];
        if head >> 40 == k as u64 && (head >> 8 & 0xFFFFFFFF) == t.c as u64 && (head >> 1 & 0x7F) as u8 == t.ty {
            return Some(((head & 1) != 0, b.field_ranges[3 * x + 1], b.field_ranges[3 * x + 2]));
        }
    }
    return None;
}

const fn sym_addr_off(b: &Body, v0: Value) (u32, i64) {
    let mut v = v0;
    let mut off: i64 = 0;
    for _ in 0..4usize {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (NONE, 0);
        }
        let u = b.insts[v as usize];
        if u.op == O_SYMADDR {
            return (b.syms[u.a as usize], off.wrapping_add(u.b as i32));
        }
        if u.op != O_PTRADD {
            return (NONE, 0);
        }
        if u.b == VNONE {
            off = off.wrapping_add(u.c as i32);
        } else {
            let kb = int_bits(b, u.b);
            if kb.is_none() {
                return (NONE, 0);
            }
            off = off.wrapping_add((kb.unwrap() as i64).wrapping_mul(u.c as i32));
        }
        v = u.a;
    }
    return (NONE, 0);
}

const fn in_defined_data(pk: &Package, s: u32, off: i64) bool {
    let y = pk.syms[s as usize];
    return (y.kind == SK_DATA || y.kind == SK_TLS) && y.def != NONE && !y.ext && y.sect == NONE && off >= 0 && off < pk.data[y.def as usize].size as i64;
}

const fn is_defined_func_base(pk: &Package, s: u32, off: i64) bool {
    let y = pk.syms[s as usize];
    return y.kind == SK_FUNC && pk.defines(s) && !y.ext && y.sect == NONE && off == 0;
}

const fn distinct_sym_addrs(pk: &Package, sa: u32, oa: i64, sb: u32, ob: i64) bool {
    let da = in_defined_data(pk, sa, oa);
    let db = in_defined_data(pk, sb, ob);
    if da && db {
        return true;
    }
    return da && is_defined_func_base(pk, sb, ob) || db && is_defined_func_base(pk, sa, oa);
}

const CK_DIRECT: u8 = 0;
const CK_XOR1: u8 = 1;
const CK_ICMP_LHS: u8 = 2;
const CK_ICMP_RHS: u8 = 3;

const fn param_slot_in_block(v: Value, p0: u32, n: u32) u32 {
    if v == VNONE || (v & VPARAM) == 0 || (v & VFLAG) != 0 {
        return NONE;
    }
    let p = v & ~VPARAM;
    return if p >= p0 && p < p0 + n {
        p - p0
    } else {
        NONE
    };
}

extend Opt {
    const fn reloc_block_params_inst(self: &mut Self, b: &mut Body, ix: u32, old_p0: u32, cur_n: u32, new_p0: u32) {
        let mut inst = b.insts[ix as usize];
        let m = lv::op_use_mask(inst.op);
        if (m & lv::U_A) != 0 && (inst.a & VPARAM) != 0 && (inst.a & ~VPARAM) >= old_p0 && (inst.a & ~VPARAM) < old_p0 + cur_n {
            inst.a = VPARAM | new_p0 + ((inst.a & ~VPARAM) - old_p0);
        }
        if (m & lv::U_B) != 0 && (inst.b & VPARAM) != 0 && (inst.b & ~VPARAM) >= old_p0 && (inst.b & ~VPARAM) < old_p0 + cur_n {
            inst.b = VPARAM | new_p0 + ((inst.b & ~VPARAM) - old_p0);
        }
        if (m & lv::U_C) != 0 && (inst.c & VPARAM) != 0 && (inst.c & ~VPARAM) >= old_p0 && (inst.c & ~VPARAM) < old_p0 + cur_n {
            inst.c = VPARAM | new_p0 + ((inst.c & ~VPARAM) - old_p0);
        }
        b.insts[ix as usize] = inst;
        if (m & lv::U_POOL) != 0 {
            let (s, n) = if inst.op == O_CALL || inst.op == O_CALLIND {
                (inst.c as usize, inst.aux as usize)
            } else {
                (inst.a as usize, inst.b as usize)
            };
            for pq in s..s + n {
                let av = b.pool[pq];
                if (av & VPARAM) != 0 && (av & ~VPARAM) >= old_p0 && (av & ~VPARAM) < old_p0 + cur_n {
                    b.pool[pq] = VPARAM | new_p0 + ((av & ~VPARAM) - old_p0);
                }
            }
        }
        if inst.op == O_JMP || inst.op == O_BR || inst.op == O_SWITCH {
            for ei in 0..edge_count(inst) {
                let ed = edge_of(b, inst, ei);
                let na = b.edge_nargs(ed);
                for pq in 0..na {
                    let av = b.pool[(ed + 2 + pq) as usize];
                    if (av & VPARAM) != 0 && (av & ~VPARAM) >= old_p0 && (av & ~VPARAM) < old_p0 + cur_n {
                        b.pool[(ed + 2 + pq) as usize] = VPARAM | new_p0 + ((av & ~VPARAM) - old_p0);
                    }
                }
            }
        }
    }

    fn edge_bool_for_cond(
        self: &Self,
        b: &Body,
        ck: u8,
        c_slot: u32,
        cmp_aux: u16,
        cmp_k: u64,
        pty_bits: u32,
        pt: Inst,
        e: u32,
        is_br_true: bool,
        is_br_false: bool,
    ) Option<bool> {
        let c_arg = self.val(b.edge_arg(e, c_slot));
        if let Some(kc) = int_bits(b, c_arg) {
            if ck == CK_DIRECT {
                return Some((kc & 0xFF) != 0);
            }
            if ck == CK_XOR1 {
                return Some(((kc ^ 1) & 0xFF) != 0);
            }
            if ck == CK_ICMP_LHS {
                return Some(holds_const(cmp_aux, kc, cmp_k, pty_bits));
            }
            return Some(holds_const(cmp_aux, cmp_k, kc, pty_bits));
        }
        if (is_br_true || is_br_false) && c_arg == self.val(pt.a) {
            if ck == CK_DIRECT {
                return Some(is_br_true);
            }
            if ck == CK_XOR1 {
                if is_br_false {
                    return Some(true);
                }
                if zero_one(b, c_arg, ZO_DEPTH) {
                    return Some(false);
                }
                return None;
            }
            if (ck == CK_ICMP_LHS || ck == CK_ICMP_RHS) && cmp_k == 0 && (cmp_aux == C_EQ || cmp_aux == C_NE) {
                return Some(is_br_true == (cmp_aux == C_NE));
            }
        }
        return None;
    }

    const fn edge_side_dom_ok(self: &Self, _b: &Body, v: Value, pb: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if (v & VPARAM) != 0 {
            let p = (v & ~VPARAM) as usize;
            return p < self.pblock.len() && self.pblock[p] != NONE && self.dominates(self.pblock[p], pb);
        }
        return v as usize < self.blk_of.len() && self.blk_of[v as usize] != NONE && self.dominates(
            self.blk_of[v as usize],
            pb,
        );
    }

    fn edge_with_select_arg(
        self: &mut Self,
        b: &mut Body,
        k: u32,
        cur_n: u32,
        ck: u8,
        c_slot: u32,
        cmp_aux: u16,
        cmp_k: u64,
        pty_bits: u32,
        pt: Inst,
        e: u32,
        is_br_true: bool,
        is_br_false: bool,
        t_slot: u32,
        f_slot: u32,
        t_dom_v: Value,
        f_dom_v: Value,
    ) u32 {
        let pick_t = self.edge_bool_for_cond(b, ck, c_slot, cmp_aux, cmp_k, pty_bits, pt, e, is_br_true, is_br_false).unwrap();
        let new_arg = if pick_t {
            if t_slot != NONE {
                self.val(b.edge_arg(e, t_slot))
            } else {
                t_dom_v
            }
        } else {
            if f_slot != NONE {
                self.val(b.edge_arg(e, f_slot))
            } else {
                f_dom_v
            }
        };
        self.uses.truncate(0);
        for q in 0..cur_n {
            self.uses.push(b.edge_arg(e, q));
        }
        self.uses.push(new_arg);
        return b.edge(k, &self.uses);
    }

    /// Folds `O_SELECT(cond, tval, fval)` in block `k` into a new block parameter of `k` when
    /// `cond` derives from a block parameter of `k` whose incoming edge values resolve statically
    /// on all `O_JMP`/`O_BR` predecessors and both selected arms are valid on every incoming edge.
    pub(module) fn select_edge_phi(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        if k == 0 || self.rpo[k as usize] == NONE || self.selected || self.exits {
            return false;
        }
        let t = b.insts[i as usize];
        if t.op != O_SELECT || t.ty == T_NONE {
            return false;
        }
        let bk = b.blocks[k as usize];
        let old_p0 = bk.param_start;
        let cur_n = bk.param_len as u32;
        if cur_n == 0 || cur_n + 1 > lv::MAX_ARGS {
            return false;
        }
        let dp0 = self.pred_at[k as usize];
        let dp1 = self.pred_at[k as usize + 1];
        if dp1 <= dp0 {
            return false;
        }
        let mut ck = CK_DIRECT;
        let mut c_slot = param_slot_in_block(t.a, old_p0, cur_n);
        let mut cmp_aux: u16 = 0;
        let mut cmp_k: u64 = 0;
        let mut pty_bits: u32 = 8;
        if c_slot == NONE && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 {
            let ca = b.insts[t.a as usize];
            if ca.op == O_XOR {
                if int_bits(b, ca.b) == Some(1u64) {
                    c_slot = param_slot_in_block(self.val(ca.a), old_p0, cur_n);
                    ck = CK_XOR1;
                } else if int_bits(b, ca.a) == Some(1u64) {
                    c_slot = param_slot_in_block(self.val(ca.b), old_p0, cur_n);
                    ck = CK_XOR1;
                }
            } else if ca.op == O_ICMP && !is_vec(b.type_of(ca.a)) {
                let pty = b.type_of(ca.a);
                if is_int(pty) && pty != T_I128 || pty == T_PTR {
                    pty_bits = type_bits(pty, pk.ptr_bytes);
                    cmp_aux = ca.aux;
                    if let Some(kc) = int_bits(b, self.val(ca.b)) {
                        c_slot = param_slot_in_block(self.val(ca.a), old_p0, cur_n);
                        cmp_k = kc;
                        ck = CK_ICMP_LHS;
                    } else if let Some(kc) = int_bits(b, self.val(ca.a)) {
                        c_slot = param_slot_in_block(self.val(ca.b), old_p0, cur_n);
                        cmp_k = kc;
                        ck = CK_ICMP_RHS;
                    }
                }
            }
        }
        if c_slot == NONE {
            return false;
        }
        let tval = self.val(t.b);
        let fval = self.val(t.c);
        let t_slot = param_slot_in_block(tval, old_p0, cur_n);
        let f_slot = param_slot_in_block(fval, old_p0, cur_n);
        let t_const = if is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR {
            int_bits(b, tval)
        } else {
            Option::<u64>::None
        };
        let f_const = if is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR {
            int_bits(b, fval)
        } else {
            Option::<u64>::None
        };
        let t_fconst = if t.ty == T_F32 || t.ty == T_F64 {
            float_const(b, tval)
        } else {
            Option::<u64>::None
        };
        let f_fconst = if t.ty == T_F32 || t.ty == T_F64 {
            float_const(b, fval)
        } else {
            Option::<u64>::None
        };
        let mut any_edge = false;
        for px in dp0..dp1 {
            let pb = self.preds[px as usize];
            if px > dp0 && self.preds[px as usize - 1] == pb {
                continue;
            }
            if pb >= b.blocks.len() as u32 || self.rpo[pb as usize] == NONE || b.blocks[pb as usize].len == 0 {
                return false;
            }
            let pbk = b.blocks[pb as usize];
            let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
            if pt.op != O_JMP && pt.op != O_BR {
                return false;
            }
            let edges: [u32; 2] = if pt.op == O_JMP {
                [pt.a, NONE]
            } else {
                [pt.b, pt.c]
            };
            let ne: usize = if pt.op == O_JMP || pt.b == pt.c {
                1
            } else {
                2
            };
            let distinct_br = pt.op == O_BR && pt.b != pt.c;
            for ei in 0..ne {
                let e = edges[ei];
                if b.edge_target(e) != k {
                    continue;
                }
                if b.edge_nargs(e) != cur_n {
                    return false;
                }
                let pick_t = self.edge_bool_for_cond(
                    b,
                    ck,
                    c_slot,
                    cmp_aux,
                    cmp_k,
                    pty_bits,
                    pt,
                    e,
                    distinct_br && ei == 0,
                    distinct_br && ei == 1,
                );
                if pick_t.is_none() {
                    return false;
                }
                any_edge = true;
                if pick_t.unwrap() {
                    if t_slot == NONE && t_const.is_none() && t_fconst.is_none() && !self.edge_side_dom_ok(b, tval, pb) {
                        return false;
                    }
                } else {
                    if f_slot == NONE && f_const.is_none() && f_fconst.is_none() && !self.edge_side_dom_ok(b, fval, pb) {
                        return false;
                    }
                }
            }
        }
        if !any_edge {
            return false;
        }
        if old_p0 + cur_n != b.params.len() as u32 {
            for q in 0..cur_n {
                if self.prepl[(old_p0 + q) as usize] != VNONE {
                    return false;
                }
            }
            let mut sub = Vector::<u32>::new();
            sub.push(k);
            let mut si: usize = 0;
            while si < sub.len() {
                let sb = sub[si];
                si += 1;
                let sblk = b.blocks[sb as usize];
                for ix in sblk.start..sblk.start + sblk.len {
                    let op = b.insts[ix as usize].op;
                    if op == O_ASM || op == O_VOP {
                        return false;
                    }
                }
                for ci in self.kid_at[sb as usize]..self.kid_at[sb as usize + 1] {
                    sub.push(self.kids[ci as usize]);
                }
            }
            for q in 0..self.pre.len() {
                let op = b.insts[(self.pre[q] as u32) as usize].op;
                if op == O_ASM || op == O_VOP {
                    return false;
                }
            }
            for q in 0..self.hoisted.len() {
                let op = b.insts[(self.hoisted[q] as u32) as usize].op;
                if op == O_ASM || op == O_VOP {
                    return false;
                }
            }
            let new_p0 = b.params.len() as u32;
            for q in 0..cur_n {
                let op = (old_p0 + q) as usize;
                let ty_q = b.params[op];
                b.params.push(ty_q);
                self.pblock.push(k);
                if self.pcls.len() == (new_p0 + q) as usize {
                    let cl = self.pcls[op];
                    self.pcls.push(cl);
                }
                self.prepl.push(VNONE);
                if self.aggal.len() == (new_p0 + q) as usize {
                    let al = self.aggal[op];
                    self.aggal.push(al);
                }
                self.prepl[op] = VPARAM | new_p0 + q;
            }
            b.blocks.index_mut(k as usize).param_start = new_p0;
            for sj in 0..sub.len() {
                let sblk = b.blocks[sub[sj] as usize];
                for ix in sblk.start..sblk.start + sblk.len {
                    self.reloc_block_params_inst(b, ix, old_p0, cur_n, new_p0);
                }
            }
            for q in 0..self.pre.len() {
                self.reloc_block_params_inst(b, self.pre[q] as u32, old_p0, cur_n, new_p0);
            }
            for q in 0..self.hoisted.len() {
                self.reloc_block_params_inst(b, self.hoisted[q] as u32, old_p0, cur_n, new_p0);
            }
        }
        let mut t_dom_v = tval;
        if t_slot == NONE && (t_const.is_some() || t_fconst.is_some()) {
            let need_hoist = tval as usize >= self.blk_of.len() || self.blk_of[tval as usize] != 0;
            if need_hoist {
                if let Some(kc) = t_const {
                    let ct = iconst(t.ty, kc & mask_of(type_bits(t.ty, pk.ptr_bytes)));
                    t_dom_v = self.add_const(b, ct, hash(ct));
                } else if let Some(fc) = t_fconst {
                    t_dom_v = self.fconst_of(b, t.ty, fc);
                    if t_dom_v as usize >= self.blk_of.len() || self.blk_of[t_dom_v as usize] != 0 {
                        let ft = Inst { op: O_FCONST, ty: t.ty, aux: 0, a: fc as u32, b: (fc >> 32) as u32, c: VNONE };
                        t_dom_v = self.add_const(b, ft, hash(ft));
                    }
                }
            }
        }
        let mut f_dom_v = fval;
        if f_slot == NONE && (f_const.is_some() || f_fconst.is_some()) {
            let need_hoist = fval as usize >= self.blk_of.len() || self.blk_of[fval as usize] != 0;
            if need_hoist {
                if let Some(kc) = f_const {
                    let ct = iconst(t.ty, kc & mask_of(type_bits(t.ty, pk.ptr_bytes)));
                    f_dom_v = self.add_const(b, ct, hash(ct));
                } else if let Some(fc) = f_fconst {
                    f_dom_v = self.fconst_of(b, t.ty, fc);
                    if f_dom_v as usize >= self.blk_of.len() || self.blk_of[f_dom_v as usize] != 0 {
                        let ft = Inst { op: O_FCONST, ty: t.ty, aux: 0, a: fc as u32, b: (fc >> 32) as u32, c: VNONE };
                        f_dom_v = self.add_const(b, ft, hash(ft));
                    }
                }
            }
        }
        let pid = b.params.len() as u32;
        b.params.push(t.ty);
        b.blocks.index_mut(k as usize).param_len = (cur_n + 1) as u16;
        self.pblock.push(k);
        if self.pcls.len() == pid as usize {
            self.pcls.push(CL_OTHER);
        }
        self.prepl.push(VNONE);
        if self.aggal.len() == pid as usize {
            self.aggal.push(NONE);
        }
        for px in dp0..dp1 {
            let pb = self.preds[px as usize];
            if px > dp0 && self.preds[px as usize - 1] == pb {
                continue;
            }
            let pbk = b.blocks[pb as usize];
            let pi = pbk.start + pbk.len - 1;
            let mut pt = b.insts[pi as usize];
            if pt.op == O_JMP {
                if b.edge_target(pt.a) == k {
                    pt.a = self.edge_with_select_arg(
                        b,
                        k,
                        cur_n,
                        ck,
                        c_slot,
                        cmp_aux,
                        cmp_k,
                        pty_bits,
                        pt,
                        pt.a,
                        false,
                        false,
                        t_slot,
                        f_slot,
                        t_dom_v,
                        f_dom_v,
                    );
                    b.insts[pi as usize] = pt;
                }
            } else if pt.op == O_BR {
                if pt.b == pt.c {
                    if b.edge_target(pt.b) == k {
                        let ne = self.edge_with_select_arg(
                            b,
                            k,
                            cur_n,
                            ck,
                            c_slot,
                            cmp_aux,
                            cmp_k,
                            pty_bits,
                            pt,
                            pt.b,
                            false,
                            false,
                            t_slot,
                            f_slot,
                            t_dom_v,
                            f_dom_v,
                        );
                        pt.b = ne;
                        pt.c = ne;
                        b.insts[pi as usize] = pt;
                    }
                } else {
                    let mut ch = false;
                    let orig_b = pt.b;
                    let orig_c = pt.c;
                    if b.edge_target(orig_b) == k {
                        pt.b = self.edge_with_select_arg(
                            b,
                            k,
                            cur_n,
                            ck,
                            c_slot,
                            cmp_aux,
                            cmp_k,
                            pty_bits,
                            pt,
                            orig_b,
                            true,
                            false,
                            t_slot,
                            f_slot,
                            t_dom_v,
                            f_dom_v,
                        );
                        ch = true;
                    }
                    if b.edge_target(orig_c) == k {
                        pt.c = self.edge_with_select_arg(
                            b,
                            k,
                            cur_n,
                            ck,
                            c_slot,
                            cmp_aux,
                            cmp_k,
                            pty_bits,
                            pt,
                            orig_c,
                            false,
                            true,
                            t_slot,
                            f_slot,
                            t_dom_v,
                            f_dom_v,
                        );
                        ch = true;
                    }
                    if ch {
                        b.insts[pi as usize] = pt;
                    }
                }
            }
        }
        self.pre_d_args.truncate(0);
        self.pre_c_args.truncate(0);
        self.repl[i as usize] = VPARAM | pid;
        self.refold = true;
        return true;
    }
}
