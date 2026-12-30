// Formal verification lemmas for prover term and float folding.
import prove::terms::core as *;
import prove::terms::table as *;
import ast::ast as *;

const fn fold_float_w<const B: usize>(op: u8, w: u16, sg: bool, k: u64, sw: u16, a: Int<B>, b: Int<B>) Option<Int<B>> {
    let fd = k & 0xFFFFFFFF;
    let xa = a.limb(0);
    let xb = b.limb(0);
    let hw = host_fw(w, fd);
    if op == T_ITOF {
        if hw == 0 || a.is_negative() && !(wide_w::<B>(i64::MIN) <= a) || !a.is_negative() && !(a <= u64_val_w::<B>(
            u64::MAX,
        )) {
            return None;
        }
        let neg = a.is_negative();
        return Some(
            if hw == 32 {
                u64_val_w::<B>(pick(neg, (xa as i64) as f32, xa as f32).to_bits())
            } else {
                u64_val_w::<B>(pick(neg, (xa as i64) as f64, xa as f64).to_bits())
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
        let (lo, hi) = range_w::<B>(w, sg);
        let v = if sg {
            wide_w::<B>(fa as i64)
        } else {
            u64_val_w::<B>(fa as u64)
        };
        return Some(pick(v < lo, lo, pick(hi < v, hi, v)));
    }
    if op == T_FCVT {
        if fa.is_nan() || hw == 0 {
            return None;
        }
        return Some(u64_val_w::<B>(pick(hw == 32, (fa as f32).to_bits(), fa.to_bits())));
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
        return pick(r.is_nan(), Option::<Int<B>>::None, Some(u64_val_w::<B>(r.to_bits())));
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
    return pick(r.is_nan(), Option::<Int<B>>::None, Some(u64_val_w::<B>(r.to_bits())));
}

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
    ensures bits_of_w::<NUM_NARROW>(wide_w::<NUM_NARROW>(x), w) <= width_mask(w)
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
    ensures !sg ==> val_of_w::<128>(b, w, false) >= Int::<128>::zero()
    ensures !sg ==> val_of_w::<128>(b, w, false) <= u64_val_w::<128>(width_mask(w))
    ensures sg && w == 8 ==> val_of_w::<128>(b, 8, true) >= Int::<128>::zero() - u64_val_w::<128>(128) && val_of_w::<
        128
    >(b, 8, true) <= u64_val_w::<128>(127)
    ensures sg && w == 16 ==> val_of_w::<128>(b, 16, true) >= Int::<128>::zero() - u64_val_w::<128>(32768) && val_of_w::<
        128
    >(b, 16, true) <= u64_val_w::<128>(32767)
    ensures sg && w == 32 ==> val_of_w::<128>(b, 32, true) >= Int::<128>::zero() - u64_val_w::<128>(2147483648) && val_of_w::<
        128
    >(b, 32, true) <= u64_val_w::<128>(2147483647)
{}

lemma val_of_in_range_64(b: u64, sg: bool)
    ensures !sg ==> val_of_w::<128>(b, 64, false) >= Int::<128>::zero()
    ensures !sg ==> val_of_w::<128>(b, 64, false) <= u64_val_w::<128>(u64::MAX)
    ensures sg ==> (b >> 63 & 1) == 0 ==> val_of_w::<128>(b, 64, true) >= Int::<128>::zero() && val_of_w::<128>(
        b,
        64,
        true,
    ) <= u64_val_w::<128>((1u64 << 63) - 1)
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
    ensures bits_of_w::<NUM_NARROW>(val_of_w::<NUM_NARROW>(b, w, sg), w) == b
{}

lemma wrap_matches_val_of(v: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    ensures wrap_w::<128>(u64_val_w::<128>(v), w, sg) == val_of_w::<128>(
        bits_of_w::<128>(u64_val_w::<128>(v), w),
        w,
        sg,
    )
{}

lemma wrap_in_range(v: u64, w: u16, sg: bool)
    requires w == 8 || w == 16 || w == 32
    ensures !sg ==> wrap_w::<128>(u64_val_w::<128>(v), w, false) >= Int::<128>::zero()
    ensures !sg ==> wrap_w::<128>(u64_val_w::<128>(v), w, false) <= u64_val_w::<128>(width_mask(w))
    ensures sg && w == 8 ==> wrap_w::<128>(u64_val_w::<128>(v), 8, true) >= Int::<128>::zero() - u64_val_w::<128>(128) && wrap_w::<
        128
    >(u64_val_w::<128>(v), 8, true) <= u64_val_w::<128>(127)
    ensures sg && w == 16 ==> wrap_w::<128>(u64_val_w::<128>(v), 16, true) >= Int::<128>::zero() - u64_val_w::<128>(
        32768,
    ) && wrap_w::<128>(u64_val_w::<128>(v), 16, true) <= u64_val_w::<128>(32767)
    ensures sg && w == 32 ==> wrap_w::<128>(u64_val_w::<128>(v), 32, true) >= Int::<128>::zero() - u64_val_w::<128>(
        2147483648,
    ) && wrap_w::<128>(u64_val_w::<128>(v), 32, true) <= u64_val_w::<128>(2147483647)
{
    let b = bits_of_w::<128>(u64_val_w::<128>(v), w);
    assert b <= width_mask(w) by {};
    val_of_in_range_widths(b, w, sg);
}

lemma wrap_idempotent(v: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    ensures wrap_w::<128>(wrap_w::<128>(u64_val_w::<128>(v), w, sg), w, sg) == wrap_w::<128>(u64_val_w::<128>(v), w, sg)
{
    let b = bits_of_w::<128>(u64_val_w::<128>(v), w);
    assert b <= width_mask(w) by {};
    assert bits_of_w::<128>(val_of_w::<128>(b, w, sg), w) == b by {};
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
    ensures fold_float_w::<NUM_NARROW>(op, w, false, fd, w, u64_val_w::<NUM_NARROW>(a), u64_val_w::<NUM_NARROW>(b)).is_none()
{}

lemma fold_float_fadd_commutes(a: u64, b: u64, is64: bool)
    ensures fold_float_w::<NUM_NARROW>(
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
        u64_val_w::<NUM_NARROW>(a),
        u64_val_w::<NUM_NARROW>(b),
    ) == fold_float_w::<NUM_NARROW>(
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
        u64_val_w::<NUM_NARROW>(b),
        u64_val_w::<NUM_NARROW>(a),
    )
{}

lemma fold_float_fmul_commutes(a: u64, b: u64, is64: bool)
    ensures fold_float_w::<NUM_NARROW>(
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
        u64_val_w::<NUM_NARROW>(a),
        u64_val_w::<NUM_NARROW>(b),
    ) == fold_float_w::<NUM_NARROW>(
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
        u64_val_w::<NUM_NARROW>(b),
        u64_val_w::<NUM_NARROW>(a),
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
    ensures ck_w::<NUM_NARROW>(None).is_none()
{}

lemma ck_accepts_u64(v: u64)
    ensures ck_w::<NUM_NARROW>(Some(u64_val_w::<NUM_NARROW>(v))) == Some(u64_val_w::<NUM_NARROW>(v))
{}

lemma ck_rejects_min_narrow(m: Int<NUM_NARROW>)
    requires m.limb(3) == 1u64 << 63
    requires m.limb(0) == 0 && m.limb(1) == 0 && m.limb(2) == 0
    requires m.is_negative()
    ensures ck_w::<NUM_NARROW>(Some(m)).is_none()
{}

lemma fits_u64_of_u64_val(v: u64, x: Int<NUM_NARROW>)
    requires x == u64_val_w::<NUM_NARROW>(v)
    ensures fits_u64_w::<NUM_NARROW>(&x)
{}

lemma key_of_sign_partition_f32(p: u64, n: u64)
    requires p < 1u64 << 31
    requires n >= 1u64 << 31 && n < 1u64 << 32
    ensures key_of_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(n), 32) < key_of_w::<NUM_NARROW>(
        u64_val_w::<NUM_NARROW>(p),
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
