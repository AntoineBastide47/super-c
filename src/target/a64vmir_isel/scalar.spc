// ARM64 VMIR scalar ALU, overflow, i128, FP, conversion, memory, and atomic instruction selection.
import target::a64vmir_isel::isel as *;
import target::a64vmir_isel::ctrl_call as *;
import target::a64vmir_isel::simd as *;
import lir::ir as *;
import lir::ir as ir;
import codegen::abi as ab;
import codegen::live as lv;
import codegen::obj as ob;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import target::a64 as a;
import target::a64vmir as m;
import ast::ast as ast;

extend Isel {
    // ---- Scalar integer ALU, shifts, multiplies, divides, overflow, bit ops ----

    pub(module) const fn ext_use_opt(self: &Self, cr: &place::Core, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return 0;
        }
        let x = cr.b().insts[v as usize];
        if x.op != O_ZEXT && x.op != O_SEXT || x.ty != T_I64 || cr.vt(x.a) != T_I32 {
            return 0;
        }
        if !cr.lv.pfold[v as usize] && cr.lv.count[v as usize] != 1 {
            return 0;
        }
        return if x.op == O_ZEXT {
            2u32
        } else {
            6u32
        };
    }

    pub(module) const fn is_bool_val(self: &Self, cr: &place::Core, v: Value, depth: u32) bool {
        let b = cr.b();
        if v == VNONE {
            return false;
        }
        if (v & VFLAG) != 0 {
            return true;
        }
        if (v & VPARAM) != 0 {
            let p = (v & ~VPARAM) as usize;
            return p < cr.lv.bool_p.len() && cr.lv.bool_p[p];
        }
        let t = b.insts[v as usize];
        if t.op == O_ICMP || t.op == O_FCMP {
            return true;
        }
        if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & SIG_BOOL) != 0 {
            return true;
        }
        if t.op == O_ICONST {
            let u = t.b as u64 << 32 | t.a as u64;
            return u == 0 || u == 1;
        }
        if depth == 0 || !is_int(t.ty) {
            return false;
        }
        if t.op == O_AND {
            return self.is_bool_val(cr, t.a, depth - 1) || self.is_bool_val(cr, t.b, depth - 1);
        }
        if t.op == O_OR || t.op == O_XOR {
            let mut kv: u64 = 0;
            return self.is_bool_val(cr, t.a, depth - 1) && (self.is_bool_val(cr, t.b, depth - 1) || t.op == O_XOR && cr.const_of(
                t.b,
                &mut kv,
            ) && kv == 1);
        }
        if t.op == O_SELECT {
            return self.is_bool_val(cr, t.b, depth - 1) && self.is_bool_val(cr, t.c, depth - 1);
        }
        return (t.op == O_ZEXT || t.op == O_TRUNC) && self.is_bool_val(cr, t.a, depth - 1);
    }

    const fn can_mul_const_val(sf: bool, mval: u64) bool {
        if mval == 0 {
            return true;
        }
        let sh_lim: u32 = if sf {
            64
        } else {
            32
        };
        let s = mval.trailing_zeros() as u32;
        let odd = mval >> s as u64;
        if odd == 1 && s < sh_lim {
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a_sh = (odd - 1).trailing_zeros() as u32;
            return a_sh < sh_lim && s < sh_lim;
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a_sh = (odd + 1).trailing_zeros() as u32;
            return a_sh + s < sh_lim;
        }
        return false;
    }

    fn try_lower_mul_add_const(
        self: &mut Self,
        mf: &mut m::MirFn,
        sf: bool,
        is_sub: bool,
        dst: u32,
        rb: u32,
        rn: u32,
        mval: u64,
    ) bool {
        if mval == 0 {
            self.emit_copy(
                mf,
                dst,
                rb,
                false,
                if sf {
                    8u8
                } else {
                    4u8
                },
            );
            return true;
        }
        let sh_lim: u32 = if sf {
            64
        } else {
            32
        };
        let s = mval.trailing_zeros() as u32;
        let odd = mval >> s as u64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        if odd == 1 && s < sh_lim {
            self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, 0, s), dst, rb, rn, fl64);
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a_sh = (odd - 1).trailing_zeros() as u32;
            if a_sh < sh_lim && s < sh_lim {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, a_sh), tmp, rn, rn, fl64);
                self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, 0, s), dst, rb, tmp, fl64);
                return true;
            }
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a_sh = (odd + 1).trailing_zeros() as u32;
            if a_sh + s < sh_lim {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(
                    mf,
                    a::addsub_reg(
                        sf,
                        if is_sub {
                            0u32
                        } else {
                            1u32
                        },
                        false,
                        0,
                        0,
                        0,
                        0,
                        s,
                    ),
                    tmp,
                    rb,
                    rn,
                    fl64,
                );
                self.emit_raw2(
                    mf,
                    a::addsub_reg(
                        sf,
                        if is_sub {
                            1u32
                        } else {
                            0u32
                        },
                        false,
                        0,
                        0,
                        0,
                        0,
                        a_sh + s,
                    ),
                    dst,
                    tmp,
                    rn,
                    fl64,
                );
                return true;
            }
        }
        return false;
    }

    pub(module) fn lower_carry_adc(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let b = cr.b();
        let sub = t.op == O_SUB || t.op == O_SUBO;
        let sf = type_bits(t.ty, 8) == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let sets = cr.lv.carry[i as usize] == lv::CARRY_ADCS;
        let dst = self.ensure_vreg(mf, i, t.ty);
        let w = lv::adc_word(b, &cr.lv.carry, i);
        let fl = fl64 | m::AIF_RFLAGS | if sets {
            m::AIF_WFLAGS
        } else {
            0u16
        };
        if w != VNONE {
            let mut kz: u64 = 1;
            if cr.const_of(w, &mut kz) && (kz & mask_of(type_bits(t.ty, 8))) == 0 {
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, a::ZR, a::ZR),
                    m::RAW_RD,
                    dst,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else {
                let ra = self.val_reg(cr, cfg, mf, w);
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, 0, a::ZR),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            }
        } else {
            let h = if (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[t.a as usize] == lv::CARRY_PART && b.insts[t.a as usize].op != O_ZEXT {
                t.a
            } else {
                t.b
            };
            let s = b.insts[h as usize];
            let mut ka: u64 = 1;
            let mut kb: u64 = 1;
            let az = cr.const_of(s.a, &mut ka) && (ka & mask_of(type_bits(t.ty, 8))) == 0;
            let bz = cr.const_of(s.b, &mut kb) && (kb & mask_of(type_bits(t.ty, 8))) == 0;
            if az && bz {
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, a::ZR, a::ZR),
                    m::RAW_RD,
                    dst,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else if az {
                let rb = self.val_reg(cr, cfg, mf, s.b);
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, a::ZR, 0),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    dst,
                    rb,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else if bz {
                let ra = self.val_reg(cr, cfg, mf, s.a);
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, 0, a::ZR),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else {
                let ra = self.val_reg(cr, cfg, mf, s.a);
                let rb = self.val_reg(cr, cfg, mf, s.b);
                self.emit_raw2(mf, a::adc(sf, sub as u32, sets, 0, 0, 0), dst, ra, rb, fl);
            }
        }
        if sets && i + 1 < self.ni && cr.lv.carry[i as usize + 1] != lv::CARRY_PART {
            let f = cr.lv.flag_of[i as usize];
            if f != NONE && cr.lv.uses[f as usize] != 0 {
                if self.flag_map[i as usize] == m::NO_REG {
                    self.flag_map[i as usize] = mf.new_vreg(false, 8);
                }
                let cc = if sub {
                    a::LO
                } else {
                    a::HS
                };
                self.emit_raw(
                    mf,
                    a::cset(false, 0, cc),
                    m::RAW_RD,
                    self.flag_map[i as usize],
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        }
    }

    pub(module) fn lower_int_bin(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        if ty == T_I128 {
            self.lower_i128_bin(cr, cfg, mf, i, t);
            return;
        }
        let op = t.op;
        if cr.lv.conj[i as usize] != 0 {
            let dst = self.ensure_vreg(mf, i, ty);
            let cc = self.emit_conj_flags(cr, cfg, mf, i);
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.clean[i as usize] = true;
            return;
        }
        let jp = cr.lv.join_part(cr.b(), i);
        if jp != VNONE {
            let y = if t.a == jp {
                t.b
            } else {
                t.a
            };
            let ry = self.val_reg(cr, cfg, mf, y);
            let cc = if cr.lv.conj[jp as usize] != 0 {
                self.emit_conj_flags(cr, cfg, mf, jp)
            } else {
                self.emit_icmp_flags(cr, cfg, mf, cr.b().insts[jp as usize])
            };
            let dst = self.ensure_vreg(mf, i, ty);
            if op == O_AND {
                self.emit_raw(
                    mf,
                    a::csel(false, 0, 0, 0, 0, a::ZR, cc),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ry,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            } else {
                self.emit_raw(
                    mf,
                    a::csel(false, 0, 1, 0, 0, a::ZR, a::invert(cc)),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ry,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
            if self.clean[self.vx(y) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let dst = self.ensure_vreg(mf, i, ty);

        // Rotation (`lv::rotate_of` -> `extr`/`rorv`/narrow rotate).
        if (op == O_OR || op == O_XOR || op == O_ADD) && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
            let rot = lv::rotate_of(cr.b(), i);
            if rot.x != VNONE {
                if bits < 32 {
                    let xz = self.val_zext(cr, cfg, mf, rot.x, ty);
                    if rot.amt == VNONE {
                        let tmp = mf.new_vreg(false, 8);
                        self.emit_raw1(mf, a::lsr_imm(false, 0, 0, bits - rot.k), tmp, xz, 0);
                        self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, rot.k), dst, tmp, xz, 0);
                    } else {
                        let rn = self.val_reg(cr, cfg, mf, lv::rot_amount(cr.b(), &cr.lv.pfold, rot));
                        let rep0 = mf.new_vreg(false, 8);
                        self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, bits), rep0, xz, xz, 0);
                        let rep = if bits == 8 {
                            let rep1 = mf.new_vreg(false, 8);
                            self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, 16), rep1, rep0, rep0, 0);
                            rep1
                        } else {
                            rep0
                        };
                        if rot.right {
                            self.emit_raw2(mf, a::dp2(false, a::DP2_RORV, 0, 0, 0), dst, rep, rn, 0);
                        } else {
                            let neg = mf.new_vreg(false, 8);
                            self.emit_raw(
                                mf,
                                a::addsub_reg(false, 1, false, 0, a::ZR, 0, 0, 0),
                                m::RAW_RD | m::RAW_RM_AS_RN,
                                neg,
                                rn,
                                m::NO_REG,
                                m::NO_REG,
                                0,
                            );
                            self.emit_raw2(mf, a::dp2(false, a::DP2_RORV, 0, 0, 0), dst, rep, neg, 0);
                        }
                    }
                    return;
                }
                let ra = self.val_reg(cr, cfg, mf, rot.x);
                if rot.amt == VNONE {
                    let ry = self.val_reg(cr, cfg, mf, rot.y);
                    self.emit_raw2(mf, a::extr(sf, 0, 0, 0, (bits - rot.k) % bits), dst, ra, ry, fl64);
                    return;
                }
                let rn = self.val_reg(cr, cfg, mf, lv::rot_amount(cr.b(), &cr.lv.pfold, rot));
                if rot.right {
                    self.emit_raw2(mf, a::dp2(sf, a::DP2_RORV, 0, 0, 0), dst, ra, rn, fl64);
                } else {
                    let neg = mf.new_vreg(false, 8);
                    self.emit_raw(
                        mf,
                        a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, 0),
                        m::RAW_RD | m::RAW_RM_AS_RN,
                        neg,
                        rn,
                        m::NO_REG,
                        m::NO_REG,
                        fl64,
                    );
                    self.emit_raw2(mf, a::dp2(sf, a::DP2_RORV, 0, 0, 0), dst, ra, neg, fl64);
                }
                return;
            }
        }

        // Bitfield insert (`lv::bfi_of` -> `bfi`).
        if op == O_OR && bits >= 32 && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize] && cr.lv.pfold[t.b as usize] {
            let f = lv::bfi_of(cr.b(), t);
            if f.x != VNONE {
                let rx = self.val_reg(cr, cfg, mf, f.x);
                let rv = self.val_reg(cr, cfg, mf, f.v);
                self.emit_raw_tied(
                    mf,
                    a::bitfield(sf, 1, 0, 0, (bits - f.s) % bits, f.w - 1),
                    m::RAW_RN,
                    dst,
                    rx,
                    rv,
                    m::NO_REG,
                    fl64,
                );
                return;
            }
        }

        // `add` / `sub`
        if op == O_ADD || op == O_SUB {
            let is_sub = op == O_SUB;
            // Fold `a +/- (x * y)` -> strength-reduced shift-add or `madd` / `msub`.
            let (mul_side, other) = if !is_sub && self.is_fold_mul(cr, i, t.a, ty) {
                (t.a, t.b)
            } else if self.is_fold_mul(cr, i, t.b, ty) {
                (t.b, t.a)
            } else {
                (VNONE, VNONE)
            };
            if mul_side != VNONE {
                let mt = cr.b().insts[mul_side as usize];
                let mut km: u64 = 0;
                let kmb = cr.const_of(mt.b, &mut km);
                let kma = !kmb && cr.const_of(mt.a, &mut km);
                if kmb || kma {
                    let cv = km & mask_of(bits);
                    if cv >= 3 && Isel::can_mul_const_val(sf, cv) {
                        let mv_src = if kmb {
                            mt.a
                        } else {
                            mt.b
                        };
                        let mut ko: u64 = 0;
                        if !is_sub && cr.const_of(other, &mut ko) {
                            let uo = ko & mask_of(bits);
                            let (ok_p, im_p, sh_p) = addsub_imm_enc(uo);
                            let neg_uo = 0u64.wrapping_sub(uo) & mask_of(bits);
                            let (ok_n, im_n, sh_n) = addsub_imm_enc(neg_uo);
                            if ok_p || ok_n {
                                let tmp = mf.new_vreg(false, 8);
                                if self.try_lower_mul_const(cr, cfg, mf, tmp, mv_src, cv, sf) {
                                    let (sub_op, im, sh12) = if ok_p {
                                        (0u32, im_p, sh_p)
                                    } else {
                                        (1u32, im_n, sh_n)
                                    };
                                    self.emit_raw1(mf, a::addsub_imm(sf, sub_op, false, 0, 0, im, sh12), dst, tmp, fl64);
                                    return;
                                }
                            }
                        }
                        let ra = self.val_reg(cr, cfg, mf, other);
                        let rn = self.val_reg(cr, cfg, mf, mv_src);
                        if self.try_lower_mul_add_const(mf, sf, is_sub, dst, ra, rn, cv) {
                            return;
                        }
                    }
                }
                let rn = self.val_reg(cr, cfg, mf, mt.a);
                let rm = self.val_reg(cr, cfg, mf, mt.b);
                let ra = self.val_reg(cr, cfg, mf, other);
                self.emit_raw3(mf, a::madd(sf, is_sub, 0, 0, 0, 0), dst, rn, rm, ra, fl64);
                return;
            }
            // Fold `a +/- zext/sext(w)` -> `add/sub xd, xn, wm, uxtw/sxtw`.
            if sf {
                let xb = self.ext_use_opt(cr, t.b);
                if xb != 0 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.b as usize].a);
                    self.emit_raw2(
                        mf,
                        a::addsub_ext(true, is_sub as u32, false, 0, 0, 0, xb, 0),
                        dst,
                        rn,
                        rm,
                        m::AIF_64,
                    );
                    return;
                }
                if !is_sub {
                    let xa = self.ext_use_opt(cr, t.a);
                    if xa != 0 {
                        let rn = self.val_reg(cr, cfg, mf, t.b);
                        let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.a as usize].a);
                        self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, xa, 0), dst, rn, rm, m::AIF_64);
                        return;
                    }
                }
            }
            // Immediate operand on RHS (or LHS for commutative `add`).
            let mut kv: u64 = 0;
            if cr.const_of(t.b, &mut kv) {
                let km = kv & mask_of(bits);
                let sv = sign_ext_imm(kv, bits);
                if sv > -(1i64 << 24) && sv < 1i64 << 24 {
                    let mag = if sv < 0 {
                        -sv
                    } else {
                        sv
                    } as u64;
                    let sub_eff = is_sub != sv < 0;
                    let (ok, imm12, sh) = addsub_imm_enc(mag);
                    if ok {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_raw1(mf, a::addsub_imm(sf, sub_eff as u32, false, 0, 0, imm12, sh), dst, rn, fl64);
                        return;
                    }
                    // 24-bit non-aligned constant past 16 bits: two `addsub_imm` (`lsl #12` + imm12).
                    if mag >= 65536 && a::logical_imm(mag, sf) == NONE && a::logical_imm(kv, sf) == NONE {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        let mid = mf.new_vreg(false, 8);
                        self.emit_raw1(
                            mf,
                            a::addsub_imm(sf, sub_eff as u32, false, 0, 0, (mag >> 12) as u32, true),
                            mid,
                            rn,
                            fl64,
                        );
                        self.emit_raw1(
                            mf,
                            a::addsub_imm(sf, sub_eff as u32, false, 0, 0, (mag & 0xFFF) as u32, false),
                            dst,
                            mid,
                            fl64,
                        );
                        return;
                    }
                }
                // Top bit of width added or subtracted flips it: `eor` of that bit, no constant move.
                if km == 1u64 << (bits - 1) as u64 {
                    let nrs = a::logical_imm(km, sf);
                    if nrs != NONE {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_raw1(mf, a::logic_imm(sf, 2, 0, 0, nrs), dst, rn, fl64);
                        return;
                    }
                }
            } else if !is_sub && cr.const_of(t.a, &mut kv) {
                let km = kv & mask_of(bits);
                let (ok, imm12, sh) = addsub_imm_enc(km);
                if ok {
                    let rn = self.val_reg(cr, cfg, mf, t.b);
                    self.emit_raw1(mf, a::addsub_imm(sf, 0, false, 0, 0, imm12, sh), dst, rn, fl64);
                    return;
                }
            } else if is_sub && cr.const_of(t.a, &mut kv) && (kv & mask_of(bits)) == 0 {
                let rm = self.val_reg(cr, cfg, mf, t.b);
                self.emit_raw(
                    mf,
                    a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, 0),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    dst,
                    rm,
                    m::NO_REG,
                    m::NO_REG,
                    fl64,
                );
                return;
            }
            // Shifted RHS (`a +/- (b << k)` / `lsr` / `asr`).
            let (sh_ok, sh_kind, sh_amt, sh_base) = self.match_shift_imm(cr, i, t.b, bits);
            if sh_ok {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, sh_base);
                self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, sh_kind, sh_amt), dst, rn, rm, fl64);
                return;
            }
            if !is_sub {
                let (sh_ok2, sh_kind2, sh_amt2, sh_base2) = self.match_shift_imm(cr, i, t.a, bits);
                if sh_ok2 {
                    let rn = self.val_reg(cr, cfg, mf, t.b);
                    let rm = self.val_reg(cr, cfg, mf, sh_base2);
                    self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, sh_kind2, sh_amt2), dst, rn, rm, fl64);
                    return;
                }
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, 0, 0), dst, rn, rm, fl64);
            return;
        }

        // `and` / `or` / `xor`
        if op == O_AND || op == O_OR || op == O_XOR {
            let opc: u32 = if op == O_AND {
                0
            } else if op == O_OR {
                1
            } else {
                2
            };
            // Fold `a op ~b` -> `bic` / `orn` / `eon`.
            let (not_v, other_v) = if self.is_fold_not(cr, i, t.b, ty) {
                (t.b, t.a)
            } else if self.is_fold_not(cr, i, t.a, ty) {
                (t.a, t.b)
            } else {
                (VNONE, VNONE)
            };
            if not_v != VNONE {
                let nt = cr.b().insts[not_v as usize];
                let rn = self.val_reg(cr, cfg, mf, other_v);
                let rm = self.val_reg(cr, cfg, mf, nt.a);
                self.emit_raw2(mf, a::logic_reg(sf, opc, true, 0, 0, 0, 0, 0), dst, rn, rm, fl64);
                return;
            }
            // Fold `(a >> s) & mask` -> `ubfx` when `mask == (1 << w) - 1`.
            if op == O_AND {
                let mut km: u64 = 0;
                if cr.const_of(t.b, &mut km) {
                    let mm = km & mask_of(
                        if sf {
                            64
                        } else {
                            32
                        },
                    );
                    if mm != 0 && (mm & mm + 1) == 0 && (t.a & (VPARAM | VFLAG)) == 0 {
                        let st = cr.b().insts[t.a as usize];
                        let mut sh: u64 = 0;
                        if (st.op == O_LSHR || st.op == O_ASHR) && type_bits(st.ty, 8) == bits && cr.const_of(
                            st.b,
                            &mut sh,
                        ) {
                            let width = mm.count_ones() as u32;
                            let lsb = sh as u32 & bits - 1;
                            if lsb + width <= bits && width > 0 && width < bits {
                                let rn = if bits < 32 {
                                    self.val_zext(cr, cfg, mf, st.a, ty)
                                } else {
                                    self.val_reg(cr, cfg, mf, st.a)
                                };
                                self.emit_raw1(mf, a::bitfield(sf, 2, 0, 0, lsb, lsb + width - 1), dst, rn, fl64);
                                self.clean[i as usize] = true;
                                return;
                            }
                        }
                    }
                }
            }
            // Fold `x & 0xFFFFFFFF` (64-bit) -> 32-bit `mov w` (or copy if clean).
            if op == O_AND && sf {
                let mut km: u64 = 0;
                if cr.const_of(t.b, &mut km) && km == 0xFFFFFFFFu64 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                    return;
                }
            }
            // Logical immediate encoding (`and`/`orr`/`eor` imm).
            let mut kv: u64 = 0;
            let (imm_v, reg_v) = if cr.const_of(t.b, &mut kv) {
                (t.b, t.a)
            } else if cr.const_of(t.a, &mut kv) {
                (t.a, t.b)
            } else {
                (VNONE, VNONE)
            };
            if imm_v != VNONE {
                let km = kv & mask_of(
                    if sf {
                        64
                    } else {
                        32
                    },
                );
                let nrs = a::logical_imm(km, sf);
                if nrs != NONE {
                    let rn = self.val_reg(cr, cfg, mf, reg_v);
                    self.emit_raw1(mf, a::logic_imm(sf, opc, 0, 0, nrs), dst, rn, fl64);
                    if bits < 32 && (km & ~mask_of(bits)) == 0 && (op == O_AND || self.clean[self.vx(reg_v) as usize]) {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
            // Shifted operand.
            let (sh_ok, sh_kind, sh_amt, sh_base) = self.match_shift_imm(cr, i, t.b, bits);
            if sh_ok {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, sh_base);
                self.emit_raw2(mf, a::logic_reg(sf, opc, false, 0, 0, 0, sh_kind, sh_amt), dst, rn, rm, fl64);
                return;
            }
            let (sh_ok2, sh_kind2, sh_amt2, sh_base2) = self.match_shift_imm(cr, i, t.a, bits);
            if sh_ok2 {
                let rn = self.val_reg(cr, cfg, mf, t.b);
                let rm = self.val_reg(cr, cfg, mf, sh_base2);
                self.emit_raw2(mf, a::logic_reg(sf, opc, false, 0, 0, 0, sh_kind2, sh_amt2), dst, rn, rm, fl64);
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, a::logic_reg(sf, opc, false, 0, 0, 0, 0, 0), dst, rn, rm, fl64);
            if op == O_AND && bits < 32 && (self.clean[self.vx(t.a) as usize] || self.clean[self.vx(t.b) as usize]) {
                self.clean[i as usize] = true;
            } else if bits < 32 && self.clean[self.vx(t.a) as usize] && self.clean[self.vx(t.b) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }

        // `mul`
        if op == O_MUL {
            // Widening 32x32->64 multiply (`smull` / `umull`).
            if sf && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
                let ta = cr.b().insts[t.a as usize];
                let tb = cr.b().insts[t.b as usize];
                if (ta.op == O_SEXT || ta.op == O_ZEXT) && ta.op == tb.op && cr.vt(ta.a) == T_I32 && cr.vt(tb.a) == T_I32 {
                    let rn = self.val_reg(cr, cfg, mf, ta.a);
                    let rm = self.val_reg(cr, cfg, mf, tb.a);
                    self.emit_raw2(mf, a::mull(ta.op == O_SEXT, 0, 0, 0), dst, rn, rm, m::AIF_64);
                    return;
                }
            }
            // Strength-reduce small constant multipliers (`2^s`, `(2^a + 1)*2^s`, `(2^a - 1)*2^s`).
            let mut kv: u64 = 0;
            let (cv, rv) = if cr.const_of(t.b, &mut kv) {
                (t.b, t.a)
            } else if cr.const_of(t.a, &mut kv) {
                (t.a, t.b)
            } else {
                (VNONE, VNONE)
            };
            if cv != VNONE && self.try_lower_mul_const(
                cr,
                cfg,
                mf,
                dst,
                rv,
                kv & mask_of(
                    if sf {
                        64
                    } else {
                        32
                    },
                ),
                sf,
            ) {
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, a::mul(sf, 0, 0, 0), dst, rn, rm, fl64);
            return;
        }

        // `mulhu` / `mulhs`
        if op == O_MULHU || op == O_MULHS {
            let signed = op == O_MULHS;
            if sf {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, t.b);
                self.emit_raw2(mf, a::mulh(signed, 0, 0, 0), dst, rn, rm, m::AIF_64);
            } else if bits == 32 {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, t.b);
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mull(signed, 0, 0, 0), tmp, rn, rm, m::AIF_64);
                self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 32), dst, tmp, m::AIF_64);
            } else {
                let rn = if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                };
                let rm = if signed {
                    self.val_sext(cr, cfg, mf, t.b, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.b, ty)
                };
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mul(false, 0, 0, 0), tmp, rn, rm, 0);
                self.emit_raw1(mf, a::lsr_imm(false, 0, 0, bits), dst, tmp, 0);
            }
            return;
        }

        // `sdiv` / `udiv` / `srem` / `urem`
        if op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM {
            let signed = op == O_SDIV || op == O_SREM;
            let is_rem = op == O_SREM || op == O_UREM;
            let rn = if bits < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            let rm = if bits < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.b, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.b, ty)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.b)
            };
            let opc: u32 = if signed {
                a::DP2_SDIV
            } else {
                a::DP2_UDIV
            };
            if !is_rem {
                let cur_blk = cr.lv.def_blk[i as usize];
                for rq in 0..self.rem_q_op.len() {
                    if self.rem_q_op[rq] == op && self.rem_q_ty[rq] == ty && self.rem_q_a[rq] == t.a && self.rem_q_b[rq] == t.b && cr.lv.dominates_small(
                        self.rem_q_blk[rq],
                        cur_blk,
                    ) {
                        self.emit_copy(mf, dst, self.rem_q_reg[rq], false, 8);
                        if !signed && bits < 32 {
                            self.clean[i as usize] = true;
                        }
                        return;
                    }
                }
                self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), dst, rn, rm, fl64);
                if !signed && bits < 32 {
                    self.clean[i as usize] = true;
                }
            } else {
                let q = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), q, rn, rm, fl64);
                self.emit_raw3(mf, a::madd(sf, true, 0, 0, 0, 0), dst, q, rm, rn, fl64);
                if !signed && bits < 32 {
                    self.clean[i as usize] = true;
                }
                if self.rem_q_op.len() < 16 {
                    self.rem_q_op.push(ast::pick(signed, O_SDIV, O_UDIV));
                    self.rem_q_ty.push(ty);
                    self.rem_q_a.push(t.a);
                    self.rem_q_b.push(t.b);
                    self.rem_q_blk.push(cr.lv.def_blk[i as usize]);
                    self.rem_q_reg.push(q);
                }
            }
            return;
        }

        // `shl` / `lshr` / `ashr`
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            // Fold `(x << l) >> k` -> `ubfx` / `sbfx`.
            if (op == O_LSHR || op == O_ASHR) && bits >= 32 && (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize] && cr.b().insts[t.a as usize].op == O_SHL {
                let s = cr.b().insts[t.a as usize];
                let mut l: u64 = 0;
                let mut k: u64 = 0;
                if cr.const_of(s.b, &mut l) && cr.const_of(t.b, &mut k) && k >= l && k < bits as u64 {
                    let rn = self.val_reg(cr, cfg, mf, s.a);
                    self.emit_raw1(
                        mf,
                        a::bitfield(
                            sf,
                            if op == O_ASHR {
                                0u32
                            } else {
                                2u32
                            },
                            0,
                            0,
                            (k - l) as u32,
                            bits - 1 - l as u32,
                        ),
                        dst,
                        rn,
                        fl64,
                    );
                    if op == O_LSHR {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
            let mut kv: u64 = 0;
            if cr.const_of(t.b, &mut kv) {
                let sh = kv as u32 & bits - 1;
                let mut src_a = if op == O_SHL {
                    lv::shl_source(cr.b(), &cr.lv.pfold, t.a)
                } else {
                    t.a
                };
                if op == O_SHL && sh > 0 && src_a != VNONE && (src_a & (VPARAM | VFLAG)) == 0 {
                    let xt = cr.b().insts[src_a as usize];
                    if (xt.op == O_ZEXT || xt.op == O_SEXT) && type_bits(cr.vt(xt.a), 8) >= bits - sh {
                        src_a = xt.a;
                    }
                }
                let rn = if op == O_LSHR && bits < 32 {
                    self.val_zext(cr, cfg, mf, src_a, ty)
                } else if op == O_ASHR && bits < 32 {
                    self.val_sext(cr, cfg, mf, src_a, ty, false)
                } else {
                    self.val_reg(cr, cfg, mf, src_a)
                };
                if sh == 0 {
                    self.emit_copy(
                        mf,
                        dst,
                        rn,
                        false,
                        if sf {
                            8u8
                        } else {
                            4u8
                        },
                    );
                    return;
                }
                if op == O_SHL {
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, sh), dst, rn, fl64);
                } else if bits < 32 {
                    let r_raw = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw1(
                        mf,
                        a::bitfield(
                            false,
                            if op == O_LSHR {
                                2u32
                            } else {
                                0u32
                            },
                            0,
                            0,
                            sh,
                            bits - 1,
                        ),
                        dst,
                        r_raw,
                        0,
                    );
                    if op == O_LSHR {
                        self.clean[i as usize] = true;
                    }
                } else if op == O_LSHR {
                    self.emit_raw1(mf, a::lsr_imm(sf, 0, 0, sh), dst, rn, fl64);
                } else {
                    self.emit_raw1(mf, a::asr_imm(sf, 0, 0, sh), dst, rn, fl64);
                }
                return;
            }
            let rn = if op == O_LSHR && bits < 32 {
                self.val_zext(cr, cfg, mf, t.a, ty)
            } else if op == O_ASHR && bits < 32 {
                self.val_sext(cr, cfg, mf, t.a, ty, false)
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            let amt_v = lv::shift_amount(cr.b(), &cr.lv.pfold, t.b);
            let mut rm = self.val_reg(cr, cfg, mf, amt_v);
            if bits < 32 {
                let masked = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(bits - 1, false)), masked, rm, 0);
                rm = masked;
            }
            let opc: u32 = if op == O_SHL {
                a::DP2_LSLV
            } else if op == O_LSHR {
                a::DP2_LSRV
            } else {
                a::DP2_ASRV
            };
            self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), dst, rn, rm, fl64);
            if op == O_LSHR && bits < 32 {
                self.clean[i as usize] = true;
            }
            return;
        }
    }

    const fn is_fold_mul(self: &Self, cr: &place::Core, user_i: u32, v: Value, ty: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let x = v as usize;
        let t = cr.b().insts[x];
        if t.op != O_MUL || t.ty != ty {
            return false;
        }
        return cr.lv.pfold[x] || cr.lv.count[x] == 1 && cr.lv.def_blk[x] == cr.lv.def_blk[user_i as usize];
    }

    const fn is_fold_not(self: &Self, cr: &place::Core, user_i: u32, v: Value, ty: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let x = v as usize;
        let t = cr.b().insts[x];
        if t.op != O_NOT || t.ty != ty {
            return false;
        }
        return cr.lv.pfold[x] || cr.lv.count[x] == 1 && cr.lv.def_blk[x] == cr.lv.def_blk[user_i as usize];
    }

    const fn match_shift_imm(self: &Self, cr: &place::Core, user_i: u32, v: Value, bits: u32) (bool, u32, u32, Value) {
        if bits < 32 || (v & (VPARAM | VFLAG)) != 0 {
            return (false, 0u32, 0u32, VNONE);
        }
        let x = v as usize;
        if !cr.lv.pfold[x] && !(cr.lv.count[x] == 1 && cr.lv.def_blk[x] == cr.lv.def_blk[user_i as usize]) {
            return (false, 0u32, 0u32, VNONE);
        }
        let t = cr.b().insts[x];
        if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || type_bits(t.ty, 8) != bits {
            return (false, 0u32, 0u32, VNONE);
        }
        let mut kv: u64 = 0;
        if !cr.const_of(t.b, &mut kv) {
            return (false, 0u32, 0u32, VNONE);
        }
        let sh = kv as u32 & bits - 1;
        let kind: u32 = if t.op == O_SHL {
            0
        } else if t.op == O_LSHR {
            1
        } else {
            2
        };
        let mut base = t.a;
        if kind == 0 && sh > 0 && base != VNONE && (base & (VPARAM | VFLAG)) == 0 {
            let xt = cr.b().insts[base as usize];
            if (xt.op == O_ZEXT || xt.op == O_SEXT) && type_bits(cr.vt(xt.a), 8) >= bits - sh {
                base = xt.a;
            }
        }
        return (true, kind, sh, base);
    }

    fn try_lower_mul_const(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        dst: u32,
        rv: Value,
        mval: u64,
        sf: bool,
    ) bool {
        if mval == 0 {
            self.emit_movi(mf, dst, 0, sf, false);
            return true;
        }
        let sh_lim: u32 = if sf {
            64
        } else {
            32
        };
        let s = mval.trailing_zeros() as u32;
        let odd = mval >> s as u64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        if odd == 1 && s < sh_lim {
            let rn = self.val_reg(cr, cfg, mf, rv);
            if s == 0 {
                self.emit_copy(
                    mf,
                    dst,
                    rn,
                    false,
                    if sf {
                        8u8
                    } else {
                        4u8
                    },
                );
            } else {
                self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, rn, fl64);
            }
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a_sh = (odd - 1).trailing_zeros() as u32;
            if a_sh < sh_lim && s < sh_lim {
                let rn = self.val_reg(cr, cfg, mf, rv);
                if s == 0 {
                    self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, a_sh), dst, rn, rn, fl64);
                } else {
                    let tmp = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, a_sh), tmp, rn, rn, fl64);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, tmp, fl64);
                }
                return true;
            }
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a_sh = (odd + 1).trailing_zeros() as u32;
            if a_sh + s < sh_lim {
                let rn = self.val_reg(cr, cfg, mf, rv);
                if s == 0 {
                    let shv = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, a_sh), shv, rn, fl64);
                    self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), dst, shv, rn, fl64);
                } else {
                    let shv = mf.new_vreg(false, 8);
                    let tmp = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, a_sh), shv, rn, fl64);
                    self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), tmp, shv, rn, fl64);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, tmp, fl64);
                }
                return true;
            }
        }
        return false;
    }

    pub(module) fn lower_int_un(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        if ty == T_I128 {
            self.lower_i128_un(cr, cfg, mf, i, t);
            return;
        }
        let op = t.op;
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let dst = self.ensure_vreg(mf, i, ty);

        if op == O_NEG {
            let rm = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dst,
                rm,
                m::NO_REG,
                m::NO_REG,
                fl64,
            );
            return;
        }
        if op == O_NOT {
            let rm = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::logic_reg(sf, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dst,
                rm,
                m::NO_REG,
                m::NO_REG,
                fl64,
            );
            return;
        }
        if op == O_CLZ {
            let rn = if bits < 32 {
                self.val_zext(cr, cfg, mf, t.a, ty)
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            if bits < 32 {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::dp1(false, a::DP1_CLZ, 0, 0), tmp, rn, 0);
                self.emit_raw1(mf, a::sub_imm(false, 0, 0, 32 - bits), dst, tmp, 0);
            } else {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CLZ, 0, 0), dst, rn, fl64);
            }
            self.clean[i as usize] = true;
            return;
        }
        if op == O_CTZ {
            let mut rn = self.val_reg(cr, cfg, mf, t.a);
            if cfg.cpu.cssc {
                if bits < 32 {
                    let or_v = mf.new_vreg(false, 8);
                    let nrs = a::logical_imm(1u64 << bits as u64, false);
                    self.emit_raw1(mf, a::logic_imm(false, 1, 0, 0, nrs), or_v, rn, 0);
                    rn = or_v;
                }
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CTZ, 0, 0), dst, rn, fl64);
                self.clean[i as usize] = true;
                return;
            }
            let rev = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(sf, a::DP1_RBIT, 0, 0), rev, rn, fl64);
            if bits < 32 {
                let mask_bit = 1u64 << (31 - bits) as u64;
                let or_v = mf.new_vreg(false, 8);
                let nrs = a::logical_imm(mask_bit, false);
                self.emit_raw1(mf, a::logic_imm(false, 1, 0, 0, nrs), or_v, rev, 0);
                self.emit_raw1(mf, a::dp1(false, a::DP1_CLZ, 0, 0), dst, or_v, 0);
            } else {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CLZ, 0, 0), dst, rev, fl64);
            }
            self.clean[i as usize] = true;
            return;
        }
        if op == O_POPCNT {
            let rn = if bits < 32 {
                self.val_zext(cr, cfg, mf, t.a, ty)
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            if cfg.cpu.cssc {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CNT, 0, 0), dst, rn, fl64);
                self.clean[i as usize] = true;
                return;
            }
            let vf0 = mf.new_vreg(true, 8);
            let vf1 = mf.new_vreg(true, 8);
            let vf2 = mf.new_vreg(true, 8);
            // `fmov s, w` zeroes bits [63:32] of the d-register in one instruction.
            self.emit_raw1(mf, a::fmov_gv(sf, true, 0, 0), vf0, rn, m::AIF_FP);
            self.emit_raw1(mf, a::cnt8b(0, 0), vf1, vf0, m::AIF_FP);
            self.emit_raw1(mf, a::addv8b(0, 0), vf2, vf1, m::AIF_FP);
            self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst, vf2, 0);
            self.clean[i as usize] = true;
            return;
        }
        if op == O_BSWAP {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if bits == 64 {
                self.emit_raw1(mf, a::dp1(true, a::DP1_REV64, 0, 0), dst, rn, m::AIF_64);
            } else if bits == 32 {
                self.emit_raw1(mf, a::dp1(false, a::DP1_REV32, 0, 0), dst, rn, 0);
            } else if bits == 16 {
                let ax = self.vx(t.a) as usize;
                if (t.a & VFLAG) == 0 && self.clean[ax] || cr.is_clean_z(t.a, false) || cr.arrived_ext(t.a, false) {
                    self.emit_raw1(mf, a::dp1(false, a::DP1_REV16, 0, 0), dst, rn, 0);
                } else {
                    let tmp = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::dp1(false, a::DP1_REV16, 0, 0), tmp, rn, 0);
                    self.emit_raw1(mf, a::uxt(0, 0, 16), dst, tmp, 0);
                }
                self.clean[i as usize] = true;
            } else {
                self.emit_copy(mf, dst, rn, false, 4);
            }
            return;
        }
        if op == O_BITREV {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if bits >= 32 {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_RBIT, 0, 0), dst, rn, fl64);
            } else {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::dp1(false, a::DP1_RBIT, 0, 0), tmp, rn, 0);
                self.emit_raw1(mf, a::lsr_imm(false, 0, 0, 32 - bits), dst, tmp, 0);
                self.clean[i as usize] = true;
            }
            return;
        }
    }

    // ---- Overflow arithmetic (`O_ADDO`, `O_SUBO`, `O_MULO`) ----
    // Result value is `i`; overflow flag is `i | VFLAG` (stored in `flag_map[i]`).
    pub(module) fn lower_ovf(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let signed = t.aux == OV_SIGNED;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let keep_carry = cr.lv.carry[i as usize] == lv::CARRY_LO;
        let f_idx = cr.lv.flag_of[i as usize];
        let need_flag = !keep_carry && (f_idx == NONE || cr.lv.uses[f_idx as usize] != 0);
        if need_flag && self.flag_map[i as usize] == m::NO_REG {
            self.flag_map[i as usize] = mf.new_vreg(false, 8);
        }
        let flag_v = if need_flag {
            self.flag_map[i as usize]
        } else {
            m::NO_REG
        };

        if ty == T_I128 {
            if self.flag_map[i as usize] == m::NO_REG {
                self.flag_map[i as usize] = mf.new_vreg(false, 8);
            }
            self.lower_i128_ovf(cr, cfg, mf, i, t, self.flag_map[i as usize]);
            return;
        }
        let dst = self.ensure_vreg(mf, i, ty);
        let need_res = cr.lv.uses[self.vx(i) as usize] != 0;

        if t.op == O_ADDO || t.op == O_SUBO {
            let is_sub = t.op == O_SUBO;
            if bits >= 32 {
                let mut kv: u64 = 0;
                if cr.const_of(t.b, &mut kv) && kv < 4096 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw1(
                        mf,
                        a::addsub_imm(sf, is_sub as u32, true, 0, 0, kv as u32, false),
                        dst,
                        rn,
                        fl64 | m::AIF_WFLAGS,
                    );
                } else {
                    let mut kz: u64 = 1;
                    let az = cr.const_of(t.a, &mut kz) && (kz & mask_of(bits)) == 0;
                    let rm = self.val_reg(cr, cfg, mf, t.b);
                    if az {
                        self.emit_raw(
                            mf,
                            a::addsub_reg(sf, is_sub as u32, true, 0, a::ZR, 0, 0, 0),
                            m::RAW_RD | m::RAW_RM_AS_RN,
                            dst,
                            rm,
                            m::NO_REG,
                            m::NO_REG,
                            fl64 | m::AIF_WFLAGS,
                        );
                    } else {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_raw2(
                            mf,
                            a::addsub_reg(sf, is_sub as u32, true, 0, 0, 0, 0, 0),
                            dst,
                            rn,
                            rm,
                            fl64 | m::AIF_WFLAGS,
                        );
                    }
                }
                if flag_v != m::NO_REG {
                    let cc = if signed {
                        a::VS
                    } else if is_sub {
                        a::LO
                    } else {
                        a::HS
                    };
                    self.emit_raw(
                        mf,
                        a::cset(false, 0, cc),
                        m::RAW_RD,
                        flag_v,
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_RFLAGS,
                    );
                }
            } else {
                let rn = if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                };
                let rm = if signed {
                    self.val_sext(cr, cfg, mf, t.b, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.b, ty)
                };
                self.emit_raw2(mf, a::addsub_reg(false, is_sub as u32, false, 0, 0, 0, 0, 0), dst, rn, rm, 0);
                if flag_v != m::NO_REG {
                    let opt = if signed {
                        4u32
                    } else {
                        0u32
                    } + if bits == 16 {
                        1u32
                    } else {
                        0u32
                    };
                    self.emit_raw(
                        mf,
                        a::addsub_ext(false, 1, true, a::ZR, 0, 0, opt, 0),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        m::NO_REG,
                        dst,
                        dst,
                        m::NO_REG,
                        m::AIF_WFLAGS,
                    );
                    self.emit_raw(
                        mf,
                        a::cset(false, 0, a::NE),
                        m::RAW_RD,
                        flag_v,
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_RFLAGS,
                    );
                }
            }
            return;
        }

        // `O_MULO`: constant multiplier fast paths (avoids `umulh` and preserves overflow flags).
        if bits >= 32 {
            let mut k: u64 = 0;
            let kb = cr.const_of(t.b, &mut k);
            let ka = !kb && cr.const_of(t.a, &mut k);
            if kb || ka {
                let va = if kb {
                    t.a
                } else {
                    t.b
                };
                let ra = self.val_reg(cr, cfg, mf, va);
                let max_u = mask_of(bits);
                let mval = k & max_u;
                if mval == 0 {
                    if need_res {
                        self.emit_movi(mf, dst, 0, sf, false);
                    }
                    if flag_v != m::NO_REG {
                        self.emit_movi(mf, flag_v, 0, false, false);
                    }
                    return;
                }
                if mval == 1 {
                    if need_res {
                        self.emit_copy(
                            mf,
                            dst,
                            ra,
                            false,
                            if sf {
                                8u8
                            } else {
                                4u8
                            },
                        );
                    }
                    if flag_v != m::NO_REG {
                        self.emit_movi(mf, flag_v, 0, false, false);
                    }
                    return;
                }
                if !signed {
                    if mval == 2 {
                        self.emit_raw2(mf, a::addsub_reg(sf, 0, true, 0, 0, 0, 0, 0), dst, ra, ra, fl64 | m::AIF_WFLAGS);
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::HS),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if (mval & mval - 1) == 0 {
                        let s = mval.trailing_zeros() as u32;
                        let top = ~(max_u >> s as u64) & max_u;
                        let li = a::logical_imm(top, sf);
                        if need_res {
                            self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, ra, fl64);
                        }
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::logic_imm(sf, 3, a::ZR, 0, li),
                                m::RAW_RN | m::RAW_NO_WR,
                                m::NO_REG,
                                ra,
                                m::NO_REG,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::NE),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    let limit = max_u / mval;
                    if limit < 4096 || imm_insts_count(limit, sf) <= 2 {
                        if need_res {
                            if !self.try_lower_mul_const(cr, cfg, mf, dst, va, mval, sf) {
                                let mr = mf.new_vreg(false, 8);
                                self.emit_movi(mf, mr, mval, sf, false);
                                self.emit_raw2(mf, a::mul(sf, 0, 0, 0), dst, ra, mr, fl64);
                            }
                        }
                        if flag_v != m::NO_REG {
                            if limit < 4096 {
                                self.emit_raw(
                                    mf,
                                    a::cmp_imm(sf, 0, limit as u32),
                                    m::RAW_RN | m::RAW_NO_WR,
                                    m::NO_REG,
                                    ra,
                                    m::NO_REG,
                                    m::NO_REG,
                                    fl64 | m::AIF_WFLAGS,
                                );
                            } else {
                                let lr = mf.new_vreg(false, 8);
                                self.emit_movi(mf, lr, limit, sf, false);
                                self.emit_raw(
                                    mf,
                                    a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0),
                                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                                    m::NO_REG,
                                    ra,
                                    lr,
                                    m::NO_REG,
                                    fl64 | m::AIF_WFLAGS,
                                );
                            }
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::HI),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                } else {
                    if mval == max_u {
                        let shv = if need_res {
                            dst
                        } else {
                            mf.new_vreg(false, 8)
                        };
                        self.emit_raw(
                            mf,
                            a::addsub_reg(sf, 1, true, 0, a::ZR, 0, 0, 0),
                            m::RAW_RD | m::RAW_RM_AS_RN,
                            shv,
                            ra,
                            m::NO_REG,
                            m::NO_REG,
                            fl64 | m::AIF_WFLAGS,
                        );
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::VS),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if mval == 2 {
                        let shv = if need_res {
                            dst
                        } else {
                            mf.new_vreg(false, 8)
                        };
                        self.emit_raw2(mf, a::addsub_reg(sf, 0, true, 0, 0, 0, 0, 0), shv, ra, ra, fl64 | m::AIF_WFLAGS);
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::VS),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if (mval & mval - 1) == 0 && mval < 1u64 << (bits - 1) as u64 {
                        let s = mval.trailing_zeros() as u32;
                        let shv = if need_res {
                            dst
                        } else {
                            mf.new_vreg(false, 8)
                        };
                        self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), shv, ra, fl64);
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 2, s),
                                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                                m::NO_REG,
                                ra,
                                shv,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::NE),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    let neg_m = (~mval).wrapping_add(1) & max_u;
                    if (neg_m & neg_m - 1) == 0 && neg_m >= 2 && neg_m < 1u64 << (bits - 1) as u64 {
                        let s = neg_m.trailing_zeros() as u32;
                        let shv = if need_res {
                            dst
                        } else {
                            mf.new_vreg(false, 8)
                        };
                        self.emit_raw(
                            mf,
                            a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, s),
                            m::RAW_RD | m::RAW_RM_AS_RN,
                            shv,
                            ra,
                            m::NO_REG,
                            m::NO_REG,
                            fl64,
                        );
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::addsub_reg(sf, 0, true, a::ZR, 0, 0, 2, s),
                                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                                m::NO_REG,
                                ra,
                                shv,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::NE),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if mval == 1u64 << (bits - 1) as u64 {
                        if need_res {
                            self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, bits - 1), dst, ra, fl64);
                        }
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cmp_imm(sf, 0, 1),
                                m::RAW_RN | m::RAW_NO_WR,
                                m::NO_REG,
                                ra,
                                m::NO_REG,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::HI),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    let cs = sign_extend(mval, bits);
                    let smin = (~0u64 << (bits - 1) as u64) as i64;
                    let smax = (1u64 << (bits - 1) as u64).wrapping_sub(1) as i64;
                    let lo = if cs > 0 {
                        smin / cs
                    } else {
                        smax / cs
                    };
                    let hi = if cs > 0 {
                        smax / cs
                    } else {
                        smin / cs
                    };
                    let span = (hi as u64).wrapping_sub(lo as u64);
                    let off_u = lo.wrapping_neg() as u64 & max_u;
                    let (off_imm_ok, off_imm12, off_sh) = addsub_imm_enc(off_u);
                    let (sp_imm_ok, sp_imm12, sp_sh) = addsub_imm_enc(span);
                    let off_cost: u32 = if lo == 0 {
                        0
                    } else if off_imm_ok {
                        1
                    } else {
                        imm_insts_count(off_u, sf) + 1
                    };
                    let cmp_cost: u32 = if sp_imm_ok {
                        1
                    } else {
                        imm_insts_count(span, sf) + 1
                    };
                    if flag_v != m::NO_REG && (!need_res && off_cost + cmp_cost <= 4 || off_cost + cmp_cost <= 2) {
                        if need_res {
                            if !self.try_lower_mul_const(cr, cfg, mf, dst, va, mval, sf) {
                                let mr = mf.new_vreg(false, 8);
                                self.emit_movi(mf, mr, mval, sf, false);
                                self.emit_raw2(mf, a::mul(sf, 0, 0, 0), dst, ra, mr, fl64);
                            }
                        }
                        let shifted = if lo == 0 {
                            ra
                        } else {
                            let tr = mf.new_vreg(false, 8);
                            if off_imm_ok {
                                self.emit_raw1(mf, a::addsub_imm(sf, 0, false, 0, 0, off_imm12, off_sh), tr, ra, fl64);
                            } else {
                                let or_r = mf.new_vreg(false, 8);
                                self.emit_movi(mf, or_r, off_u, sf, false);
                                self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, 0), tr, ra, or_r, fl64);
                            }
                            tr
                        };
                        if sp_imm_ok {
                            self.emit_raw(
                                mf,
                                a::addsub_imm(sf, 1, true, a::ZR, 0, sp_imm12, sp_sh),
                                m::RAW_RN | m::RAW_NO_WR,
                                m::NO_REG,
                                shifted,
                                m::NO_REG,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                        } else {
                            let lr = mf.new_vreg(false, 8);
                            self.emit_movi(mf, lr, span, sf, false);
                            self.emit_raw(
                                mf,
                                a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0),
                                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                                m::NO_REG,
                                shifted,
                                lr,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                        }
                        self.emit_raw(
                            mf,
                            a::cset(false, 0, a::HI),
                            m::RAW_RD,
                            flag_v,
                            m::NO_REG,
                            m::NO_REG,
                            m::NO_REG,
                            m::AIF_RFLAGS,
                        );
                        return;
                    }
                }
            }
        }

        // General `O_MULO`.
        if bits == 64 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let mut hi = m::NO_REG;
            if flag_v != m::NO_REG {
                hi = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mulh(signed, 0, 0, 0), hi, rn, rm, m::AIF_64);
            }
            if need_res || signed && flag_v != m::NO_REG {
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), dst, rn, rm, m::AIF_64);
            }
            if flag_v != m::NO_REG {
                if signed {
                    self.emit_raw(
                        mf,
                        a::addsub_reg(true, 1, true, a::ZR, 0, 0, 2, 63),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        m::NO_REG,
                        hi,
                        dst,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                } else {
                    self.emit_raw(
                        mf,
                        a::cmp_imm(true, 0, 0),
                        m::RAW_RN | m::RAW_NO_WR,
                        m::NO_REG,
                        hi,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                }
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        } else if bits == 32 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let prod = mf.new_vreg(false, 8);
            self.emit_raw2(mf, a::mull(signed, 0, 0, 0), prod, rn, rm, m::AIF_64);
            if flag_v != m::NO_REG {
                if signed {
                    self.emit_raw(
                        mf,
                        a::addsub_ext(true, 1, true, a::ZR, 0, 0, 6, 0),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        m::NO_REG,
                        prod,
                        prod,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                } else {
                    self.emit_raw(
                        mf,
                        a::addsub_reg(true, 1, true, a::ZR, a::ZR, 0, 1, 32),
                        m::RAW_RM_AS_RN | m::RAW_NO_WR,
                        m::NO_REG,
                        prod,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                }
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
            if need_res {
                self.emit_copy(mf, dst, prod, false, 4);
            }
        } else {
            let rn = if signed {
                self.val_sext(cr, cfg, mf, t.a, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, t.a, ty)
            };
            let rm = if signed {
                self.val_sext(cr, cfg, mf, t.b, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, t.b, ty)
            };
            self.emit_raw2(mf, a::mul(false, 0, 0, 0), dst, rn, rm, 0);
            if flag_v != m::NO_REG {
                let opt = if signed {
                    4u32
                } else {
                    0u32
                } + if bits == 16 {
                    1u32
                } else {
                    0u32
                };
                self.emit_raw(
                    mf,
                    a::addsub_ext(false, 1, true, a::ZR, 0, 0, opt, 0),
                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                    m::NO_REG,
                    dst,
                    dst,
                    m::NO_REG,
                    m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        }
    }

    // ---- 128-bit integer (`T_I128`) register-pair `(v_lo, v_hi)` lowering ----

    fn emit_libcall_i128(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        sym_name: str,
        arg_mask: u64,
        ret_mask: u64,
    ) {
        let os = cr.obj().sym(sym_name);
        mf.has_call = true;
        let clob: u64 = self.default_call_clob(cfg) | arg_mask | ret_mask;
        let ci = mf.calls.len() as u32;
        mf.calls.push(
            m::MirCall {
                lir_sym: NONE,
                obj_sym: os,
                arg_mask: arg_mask,
                ret_mask: ret_mask,
                clob_mask: clob,
                is_indirect: false,
                is_noret: false,
                is_term_noret: false,
                is_pm: false,
                is_const_thunk: false,
                is_tick: false,
                got_ind: false,
                pkg_sym: NONE,
            },
        );
        let mut ins = m::minit(m::AI_CALL, 8);
        ins.imm_idx = ci;
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
        if self.cur_mblk == 0 {
            self.entry_called = true;
        }
    }

    fn lower_i128_bin(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let (dlo, dhi) = self.ensure_i128(mf, i);
        let (wl, wh) = lv::pair_join(cr.b(), &cr.lv.pfold, i);
        if wl != VNONE {
            let rl = self.val_reg(cr, cfg, mf, wl);
            let rh = self.val_reg(cr, cfg, mf, wh);
            self.emit_copy(mf, dlo, rl, false, 8);
            self.emit_copy(mf, dhi, rh, false, 8);
            return;
        }
        let (alo, ahi) = self.val_i128(cr, mf, t.a);
        let (blo, bhi) = self.val_i128(cr, mf, t.b);
        let op = t.op;
        if op == O_ADD {
            self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 0, false, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        if op == O_SUB {
            self.emit_raw2(mf, a::addsub_reg(true, 1, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 1, false, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        if op == O_MUL {
            let t0 = mf.new_vreg(false, 8);
            let t1 = mf.new_vreg(false, 8);
            self.emit_raw2(mf, a::mul(true, 0, 0, 0), dlo, alo, blo, m::AIF_64);
            self.emit_raw2(mf, a::mulh(false, 0, 0, 0), t0, alo, blo, m::AIF_64);
            self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), t1, alo, bhi, t0, m::AIF_64);
            self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), dhi, ahi, blo, t1, m::AIF_64);
            return;
        }
        if op == O_AND || op == O_OR || op == O_XOR {
            let opc: u32 = if op == O_AND {
                0
            } else if op == O_OR {
                1
            } else {
                2
            };
            self.emit_raw2(mf, a::logic_reg(true, opc, false, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64);
            self.emit_raw2(mf, a::logic_reg(true, opc, false, 0, 0, 0, 0, 0), dhi, ahi, bhi, m::AIF_64);
            return;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            let mut kv: u64 = 0;
            let mut has_const = cr.const_of(t.b, &mut kv);
            if !has_const && (t.b & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.b as usize].op == O_WCONST {
                let (w0, _) = self.wconst_words(cr.b(), cr.b().insts[t.b as usize]);
                kv = w0;
                has_const = true;
            }
            if has_const {
                let sh = kv as u32 & 127;
                if sh == 0 {
                    self.emit_copy(mf, dlo, alo, false, 8);
                    self.emit_copy(mf, dhi, ahi, false, 8);
                } else if op == O_SHL {
                    if sh < 64 {
                        self.emit_raw1(mf, a::lsl_imm(true, 0, 0, sh), dlo, alo, m::AIF_64);
                        self.emit_raw2(mf, a::extr(true, 0, 0, 0, 64 - sh), dhi, ahi, alo, m::AIF_64);
                    } else if sh == 64 {
                        self.emit_movi(mf, dlo, 0, true, false);
                        self.emit_copy(mf, dhi, alo, false, 8);
                    } else {
                        self.emit_movi(mf, dlo, 0, true, false);
                        self.emit_raw1(mf, a::lsl_imm(true, 0, 0, sh - 64), dhi, alo, m::AIF_64);
                    }
                } else if op == O_LSHR {
                    if sh < 64 {
                        self.emit_raw2(mf, a::extr(true, 0, 0, 0, sh), dlo, ahi, alo, m::AIF_64);
                        self.emit_raw1(mf, a::lsr_imm(true, 0, 0, sh), dhi, ahi, m::AIF_64);
                    } else if sh == 64 {
                        self.emit_copy(mf, dlo, ahi, false, 8);
                        self.emit_movi(mf, dhi, 0, true, false);
                    } else {
                        self.emit_raw1(mf, a::lsr_imm(true, 0, 0, sh - 64), dlo, ahi, m::AIF_64);
                        self.emit_movi(mf, dhi, 0, true, false);
                    }
                } else {
                    if sh < 64 {
                        self.emit_raw2(mf, a::extr(true, 0, 0, 0, sh), dlo, ahi, alo, m::AIF_64);
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, sh), dhi, ahi, m::AIF_64);
                    } else if sh == 64 {
                        self.emit_copy(mf, dlo, ahi, false, 8);
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), dhi, ahi, m::AIF_64);
                    } else {
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, sh - 64), dlo, ahi, m::AIF_64);
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), dhi, ahi, m::AIF_64);
                    }
                }
                return;
            }
            // Variable 128-bit shift using `(x >> 1) >> (~s & 63)` branchless identity.
            let sh = blo;
            let not_s = mf.new_vreg(false, 8);
            self.emit_raw(
                mf,
                a::logic_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                not_s,
                sh,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64,
            );
            if op == O_SHL {
                let lo_s = mf.new_vreg(false, 8);
                let hi_s = mf.new_vreg(false, 8);
                let lo1 = mf.new_vreg(false, 8);
                let carry = mf.new_vreg(false, 8);
                let hi_lt = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSLV, 0, 0, 0), lo_s, alo, sh, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSLV, 0, 0, 0), hi_s, ahi, sh, m::AIF_64);
                self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 1), lo1, alo, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSRV, 0, 0, 0), carry, lo1, not_s, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), hi_lt, hi_s, carry, m::AIF_64);
                self.emit_raw(
                    mf,
                    a::logic_imm(true, 3, a::ZR, 0, a::logical_imm(64u64, true)),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    sh,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::csel(true, 0, 0, 0, a::ZR, 0, a::NE),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    dlo,
                    lo_s,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::NE), dhi, lo_s, hi_lt, m::AIF_64 | m::AIF_RFLAGS);
            } else {
                let is_ar = op == O_ASHR;
                let hi_op: u32 = if is_ar {
                    a::DP2_ASRV
                } else {
                    a::DP2_LSRV
                };
                let lo_s = mf.new_vreg(false, 8);
                let hi_s = mf.new_vreg(false, 8);
                let hi1 = mf.new_vreg(false, 8);
                let carry = mf.new_vreg(false, 8);
                let lo_lt = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSRV, 0, 0, 0), lo_s, alo, sh, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, hi_op, 0, 0, 0), hi_s, ahi, sh, m::AIF_64);
                self.emit_raw1(mf, a::lsl_imm(true, 0, 0, 1), hi1, ahi, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSLV, 0, 0, 0), carry, hi1, not_s, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), lo_lt, lo_s, carry, m::AIF_64);
                let hi_ge = if is_ar {
                    let sgn = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), sgn, ahi, m::AIF_64);
                    sgn
                } else {
                    m::NO_REG
                };
                self.emit_raw(
                    mf,
                    a::logic_imm(true, 3, a::ZR, 0, a::logical_imm(64u64, true)),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    sh,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::NE), dlo, hi_s, lo_lt, m::AIF_64 | m::AIF_RFLAGS);
                if is_ar {
                    self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::NE), dhi, hi_ge, hi_s, m::AIF_64 | m::AIF_RFLAGS);
                } else {
                    self.emit_raw(
                        mf,
                        a::csel(true, 0, 0, 0, a::ZR, 0, a::NE),
                        m::RAW_RD | m::RAW_RM_AS_RN,
                        dhi,
                        hi_s,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_RFLAGS,
                    );
                }
            }
            return;
        }
        if op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM {
            self.emit_copy(mf, 0, alo, false, 8);
            self.emit_copy(mf, 1, ahi, false, 8);
            self.emit_copy(mf, 2, blo, false, 8);
            self.emit_copy(mf, 3, bhi, false, 8);
            self.emit_libcall_i128(cr, cfg, mf, place::rt128_arith(op), 0xFu64, 0x3u64);
            self.emit_copy(mf, dlo, 0, false, 8);
            self.emit_copy(mf, dhi, 1, false, 8);
            return;
        }
    }

    fn lower_i128_un(self: &mut Self, cr: &mut place::Core, _cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let (dlo, dhi) = self.ensure_i128(mf, i);
        let (alo, ahi) = self.val_i128(cr, mf, t.a);
        let op = t.op;
        if op == O_NEG {
            self.emit_raw(
                mf,
                a::addsub_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dlo,
                alo,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw(
                mf,
                a::adc(true, 1, false, 0, a::ZR, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dhi,
                ahi,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_RFLAGS,
            );
        } else if op == O_NOT {
            self.emit_raw(
                mf,
                a::logic_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dlo,
                alo,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64,
            );
            self.emit_raw(
                mf,
                a::logic_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dhi,
                ahi,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64,
            );
        } else if op == O_BSWAP {
            self.emit_raw1(mf, a::dp1(true, a::DP1_REV64, 0, 0), dlo, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_REV64, 0, 0), dhi, alo, m::AIF_64);
        } else if op == O_BITREV {
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), dlo, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), dhi, alo, m::AIF_64);
        } else if op == O_CLZ {
            let cl_hi = mf.new_vreg(false, 8);
            let cl_lo = mf.new_vreg(false, 8);
            let cl_lo64 = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), cl_hi, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), cl_lo, alo, m::AIF_64);
            self.emit_raw1(mf, a::add_imm(true, 0, 0, 64), cl_lo64, cl_lo, m::AIF_64);
            self.emit_raw(
                mf,
                a::cmp_imm(true, 0, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                ahi,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::EQ), dlo, cl_lo64, cl_hi, m::AIF_64 | m::AIF_RFLAGS);
            self.emit_movi(mf, dhi, 0, true, false);
        } else if op == O_CTZ {
            let rlo = mf.new_vreg(false, 8);
            let rhi = mf.new_vreg(false, 8);
            let ct_lo = mf.new_vreg(false, 8);
            let ct_hi = mf.new_vreg(false, 8);
            let ct_hi64 = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), rlo, alo, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), rhi, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), ct_lo, rlo, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), ct_hi, rhi, m::AIF_64);
            self.emit_raw1(mf, a::add_imm(true, 0, 0, 64), ct_hi64, ct_hi, m::AIF_64);
            self.emit_raw(
                mf,
                a::cmp_imm(true, 0, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                alo,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::EQ), dlo, ct_hi64, ct_lo, m::AIF_64 | m::AIF_RFLAGS);
            self.emit_movi(mf, dhi, 0, true, false);
        } else if op == O_POPCNT {
            let v0 = mf.new_vreg(true, 16);
            let v1 = mf.new_vreg(true, 16);
            let v2 = mf.new_vreg(true, 16);
            let v3 = mf.new_vreg(true, 8);
            self.emit_raw1(mf, a::fmov_gv(true, true, 0, 0), v0, alo, m::AIF_FP);
            self.emit_raw_tied(mf, 0x4E181C00u32, m::RAW_RN, v1, v0, ahi, m::NO_REG, m::AIF_FP); // ins v.d[1], x
            self.emit_raw1(mf, a::v2op(true, a::V2_CNT, 0, 0, 0), v2, v1, m::AIF_FP);
            self.emit_raw1(mf, 0x4E31B800u32, v3, v2, m::AIF_FP); // addv b, v.16b
            self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dlo, v3, 0);
            self.emit_movi(mf, dhi, 0, true, false);
        }
    }

    fn lower_i128_ovf(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        flag_v: u32,
    ) {
        let (dlo, dhi) = self.ensure_i128(mf, i);
        let (alo, ahi) = self.val_i128(cr, mf, t.a);
        let (blo, bhi) = self.val_i128(cr, mf, t.b);
        let signed = t.aux == OV_SIGNED;
        if t.op == O_ADDO {
            self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 0, true, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS | m::AIF_WFLAGS);
            let cc = if signed {
                a::VS
            } else {
                a::HS
            };
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, flag_v, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
        } else if t.op == O_SUBO {
            self.emit_raw2(mf, a::addsub_reg(true, 1, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 1, true, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS | m::AIF_WFLAGS);
            let cc = if signed {
                a::VS
            } else {
                a::LO
            };
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, flag_v, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
        } else {
            // `O_MULO` for i128: exact 128-bit multiply + overflow check.
            if !signed {
                // Unsigned: overflow iff (ahi != 0 && bhi != 0) || umulh(alo, bhi) != 0 || umulh(ahi, blo) != 0
                // || umulh(alo, blo) + alo*bhi + ahi*blo overflows 64 bits.
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), dlo, alo, blo, m::AIF_64);
                let h0 = mf.new_vreg(false, 8);
                let p1 = mf.new_vreg(false, 8);
                let h1 = mf.new_vreg(false, 8);
                let p2 = mf.new_vreg(false, 8);
                let h2 = mf.new_vreg(false, 8);
                let s1 = mf.new_vreg(false, 8);
                let c1 = mf.new_vreg(false, 8);
                let c2 = mf.new_vreg(false, 8);
                let hh = mf.new_vreg(false, 8);
                let ov1 = mf.new_vreg(false, 8);
                let ov2 = mf.new_vreg(false, 8);
                let ov3 = mf.new_vreg(false, 8);
                let ov4 = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mulh(false, 0, 0, 0), h0, alo, blo, m::AIF_64);
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), p1, alo, bhi, m::AIF_64);
                self.emit_raw2(mf, a::mulh(false, 0, 0, 0), h1, alo, bhi, m::AIF_64);
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), p2, ahi, blo, m::AIF_64);
                self.emit_raw2(mf, a::mulh(false, 0, 0, 0), h2, ahi, blo, m::AIF_64);
                self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), s1, h0, p1, m::AIF_64 | m::AIF_WFLAGS);
                self.emit_raw(
                    mf,
                    a::cset(true, 0, a::HS),
                    m::RAW_RD,
                    c1,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), dhi, s1, p2, m::AIF_64 | m::AIF_WFLAGS);
                self.emit_raw(
                    mf,
                    a::cset(true, 0, a::HS),
                    m::RAW_RD,
                    c2,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                // hh = (ahi != 0 && bhi != 0)
                self.emit_raw(
                    mf,
                    a::cmp_imm(true, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ahi,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::csel(true, 0, 0, 0, 0, a::ZR, a::NE),
                    m::RAW_RD | m::RAW_RN,
                    hh,
                    bhi,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov1, h1, h2, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov2, c1, c2, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov3, ov1, ov2, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov4, ov3, hh, m::AIF_64);
                self.emit_raw(
                    mf,
                    a::cmp_imm(true, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ov4,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            } else {
                // Signed i128 overflow multiply via `__muloti4(a, b, &ov)`.
                let ov_slot = cr.slot_alloc(4, 4) as i32;
                let ov_ptr = mf.new_vreg(false, 8);
                self.emit_adroff(mf, ov_ptr, m::MEM_SP_SLOT, ov_slot, false);
                self.emit_copy(mf, 0, alo, false, 8);
                self.emit_copy(mf, 1, ahi, false, 8);
                self.emit_copy(mf, 2, blo, false, 8);
                self.emit_copy(mf, 3, bhi, false, 8);
                self.emit_copy(mf, 4, ov_ptr, false, 8);
                self.emit_libcall_i128(cr, cfg, mf, "__muloti4", 0x1Fu64, 0x3u64);
                self.emit_copy(mf, dlo, 0, false, 8);
                self.emit_copy(mf, dhi, 1, false, 8);
                let ov_raw = mf.new_vreg(false, 8);
                self.emit_load(mf, ov_raw, m::MEM_SP_SLOT, ov_slot, 4, false, false, 0);
                self.emit_raw(
                    mf,
                    a::cmp_imm(false, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ov_raw,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        }
    }

    // ---- Floating-point scalar & half-precision ----

    pub(module) fn lower_fp_op(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        let d = ty == T_F64;
        let dst = self.ensure_vreg(mf, i, ty);
        if t.op == O_FADD && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
            let ea = cr.b().insts[t.a as usize];
            let eb = cr.b().insts[t.b as usize];
            if ea.op == O_VEXTRACT && eb.op == O_VEXTRACT && ea.a == eb.a && ea.aux + eb.aux == 1 && ea.aux != eb.aux && in_vreg(
                cr.vt(ea.a),
            ) && cr.lv.count[t.a as usize] == 1 && cr.lv.count[t.b as usize] == 1 {
                let rv = self.val_reg(cr, cfg, mf, ea.a);
                self.emit_raw1(mf, 0x7E30D800u32 | a::on(d, 1u32 << 22), dst, rv, m::AIF_FP);
                return;
            }
        }
        if t.op == O_FNEG {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fp1(d, a::FP_NEG, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if t.op == O_FSQRT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fp1(d, a::FP_SQRT, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if t.op == O_FMA {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let ra = self.val_reg(cr, cfg, mf, t.c);
            self.emit_raw3(mf, a::fmadd(d, false, 0, 0, 0, 0), dst, rn, rm, ra, m::AIF_FP);
            return;
        }
        let rn = self.val_reg(cr, cfg, mf, t.a);
        let rm = self.val_reg(cr, cfg, mf, t.b);
        let opc: u32 = switch t.op {
            ir::O_FADD => a::FP_ADD,
            ir::O_FSUB => a::FP_SUB,
            ir::O_FMUL => a::FP_MUL,
            _ => a::FP_DIV,
        };
        self.emit_raw2(mf, a::fp2(d, opc, 0, 0, 0), dst, rn, rm, m::AIF_FP);
    }

    pub(module) fn lower_half_conv(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let dst = self.ensure_vreg(mf, i, t.ty);
        if t.op == O_HTOF {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let vh = mf.new_vreg(true, 8);
            self.emit_raw1(mf, a::fmov_gv(false, true, 0, 0), vh, rn, m::AIF_FP);
            self.emit_raw1(mf, a::fcvt_h(true, 0, 0), dst, vh, m::AIF_FP);
        } else {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let vh = mf.new_vreg(true, 8);
            self.emit_raw1(mf, a::fcvt_h(false, 0, 0), vh, rn, m::AIF_FP);
            self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst, vh, 0);
            self.clean[i as usize] = true;
        }
    }

    // ---- Scalar conversions (`O_SEXT`..`O_INTTOPTR`) ----

    pub(module) fn lower_conv(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let op = t.op;
        let ft = cr.vt(t.a);
        let tt = t.ty;
        if is_vec(tt) || is_vec(ft) {
            self.lower_vec_conv(cr, cfg, mf, i, t);
            return;
        }
        // Handle `T_I128` source or destination conversions.
        if tt == T_I128 || ft == T_I128 {
            self.lower_i128_conv(cr, cfg, mf, i, t, ft, tt);
            return;
        }
        let dst = self.ensure_vreg(mf, i, tt);
        let fb = type_bits(ft, 8);
        let tb = type_bits(tt, 8);

        if op == O_PTRTOINT || op == O_INTTOPTR {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb == 64 && fb == 64 {
                self.emit_copy(mf, dst, rn, false, 8);
            } else if fb < 64 && tb == 64 {
                let z = self.val_zext(cr, cfg, mf, t.a, ft);
                self.emit_zext32_to_64(cr, mf, dst, t.a, z);
            } else {
                self.emit_copy(
                    mf,
                    dst,
                    rn,
                    false,
                    if tb == 64 {
                        8u8
                    } else {
                        4u8
                    },
                );
            }
            return;
        }
        if op == O_BITCAST {
            let (is_cs, mag_v, sgn_v, mag_bits, sgn_bits) = lv::match_copysign(cr.b(), t);
            if is_cs {
                let d = tt == T_F64;
                let sz: u8 = ast::pick(d, 8u8, 4u8);
                let rmag = if mag_v != VNONE {
                    self.val_reg(cr, cfg, mf, mag_v)
                } else {
                    let mv = mf.new_vreg(true, sz);
                    self.emit_fmovi(mf, mv, mag_bits, 0, sz, true);
                    mv
                };
                if sgn_v == VNONE {
                    if sgn_bits == 0 {
                        self.emit_raw1(mf, a::fp1(d, a::FP_ABS, 0, 0), dst, rmag, m::AIF_FP);
                    } else {
                        let tmp = mf.new_vreg(true, sz);
                        self.emit_raw1(mf, a::fp1(d, a::FP_ABS, 0, 0), tmp, rmag, m::AIF_FP);
                        self.emit_raw1(mf, a::fp1(d, a::FP_NEG, 0, 0), dst, tmp, m::AIF_FP);
                    }
                    return;
                }
                let rsgn = self.val_reg(cr, cfg, mf, sgn_v);
                let mask_v = mf.new_vreg(true, 8);
                if d {
                    // `movi dTmp, #0xff00000000000000; shl dMask, dTmp, #7` -> `0x8000_0000_0000_0000`.
                    let tmp = mf.new_vreg(true, 8);
                    self.emit_fmovi(mf, tmp, 0xFF00000000000000u64, 0, 8, true);
                    self.emit_raw1(mf, 0x5F475400u32, mask_v, tmp, m::AIF_FP);
                } else {
                    // `movi vMask.2s, #0x80, lsl #24` -> `0x8000_0000` in lane 0 (and lane 1).
                    self.emit_fmovi(mf, mask_v, 0x8000000080000000u64, 0, 8, true);
                }
                // `bit vD.8b, vSgn.8b, vMask.8b` (vD tied to rmag): `(vMask & vSgn) | (~vMask & rmag)`.
                self.emit_raw_tied(
                    mf,
                    a::v3op(false, a::V3_EOR, 2, 0, 0, 0),
                    m::RAW_RN | m::RAW_RM,
                    dst,
                    rmag,
                    rsgn,
                    mask_v,
                    m::AIF_FP,
                );
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let ff = is_float(ft);
            let tf = is_float(tt);
            if ff == tf {
                let sz: u8 = if type_bytes(tt, 8) == 8 {
                    8u8
                } else {
                    4u8
                };
                self.emit_copy(mf, dst, rn, tf, sz);
            } else {
                let d = type_bytes(tt, 8) == 8;
                self.emit_raw1(
                    mf,
                    a::fmov_gv(d, tf, 0, 0),
                    dst,
                    rn,
                    if tf {
                        m::AIF_FP
                    } else {
                        0u16
                    },
                );
            }
            return;
        }
        if op == O_TRUNC {
            if cr.lv.xtrunc[i as usize] {
                if (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize] {
                    let s = cr.b().insts[t.a as usize];
                    let mut sh: u64 = 0;
                    if s.op == O_LSHR && cr.const_of(s.b, &mut sh) {
                        let rn = self.val_reg(cr, cfg, mf, s.a);
                        let sf = fb == 64;
                        self.emit_raw1(
                            mf,
                            a::bitfield(sf, 2, 0, 0, sh as u32, sh as u32 + tb - 1),
                            dst,
                            rn,
                            if sf {
                                m::AIF_64
                            } else {
                                0u16
                            },
                        );
                        self.clean[i as usize] = true;
                        return;
                    }
                }
                let rn = self.val_reg(cr, cfg, mf, t.a);
                if tb < 32 {
                    self.emit_raw1(mf, a::uxt(0, 0, tb), dst, rn, 0);
                } else {
                    self.emit_copy(mf, dst, rn, false, 4);
                }
                self.clean[i as usize] = true;
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb == 32 {
                self.emit_copy(mf, dst, rn, false, 8);
            } else if tb == 1 {
                self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), dst, rn, 0);
                self.clean[i as usize] = true;
            } else {
                self.emit_copy(mf, dst, rn, false, 4);
            }
            return;
        }
        if op == O_ZEXT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let ax = self.vx(t.a) as usize;
            let cz64 = cr.is_clean_z(t.a, true);
            let cz32 = tb <= 32 && cr.is_clean_z(t.a, false);
            if cz64 {
                self.emit_copy(
                    mf,
                    dst,
                    rn,
                    false,
                    if tb == 64 {
                        8u8
                    } else {
                        4u8
                    },
                );
                self.clean[i as usize] = true;
                return;
            }
            if cz32 || tb == 32 && cr.arrived_ext(t.a, false) {
                self.emit_copy(mf, dst, rn, false, 4);
                if cz32 {
                    self.clean[i as usize] = true;
                }
                return;
            }
            if fb == 32 && tb == 64 {
                self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                self.clean[i as usize] = true;
                return;
            }
            if fb < 32 && (self.zext_blk[ax] == self.cur_mblk || self.zext_blk[ax] == 0) && self.zext_vreg[ax] != m::NO_REG {
                self.emit_copy(
                    mf,
                    dst,
                    self.zext_vreg[ax],
                    false,
                    if tb == 64 {
                        8u8
                    } else {
                        4u8
                    },
                );
                self.clean[i as usize] = true;
                return;
            }
            if fb == 1 {
                if self.clean[ax] {
                    if tb == 64 {
                        self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                    } else {
                        self.emit_copy(mf, dst, rn, false, 4);
                    }
                } else {
                    self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), dst, rn, 0);
                    self.zext_vreg[ax] = dst;
                    self.zext_blk[ax] = self.cur_mblk;
                }
            } else if self.clean[ax] {
                if tb == 64 {
                    self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                } else {
                    self.emit_copy(mf, dst, rn, false, 4);
                }
            } else {
                self.emit_raw1(mf, a::uxt(0, 0, fb), dst, rn, 0);
                self.zext_vreg[ax] = dst;
                self.zext_blk[ax] = self.cur_mblk;
            }
            self.clean[i as usize] = true;
            return;
        }
        if op == O_SEXT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb == 32 && cr.arrived_ext(t.a, true) {
                self.emit_copy(mf, dst, rn, false, 4);
                return;
            }
            let sf = tb == 64;
            self.emit_raw1(
                mf,
                a::sxt(sf, 0, 0, fb),
                dst,
                rn,
                if sf {
                    m::AIF_64
                } else {
                    0u16
                },
            );
            return;
        }
        if op == O_FPEXT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fcvt(true, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if op == O_FPTRUNC {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fcvt(false, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let signed = op == O_SITOFP;
            let d = tt == T_F64;
            let sf = fb == 64;
            let rn = if fb < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.a, ft, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ft)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            self.emit_raw1(mf, a::cvtf(sf, d, signed, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if op == O_FPTOSI || op == O_FPTOUI {
            let signed = op == O_FPTOSI;
            let d = ft == T_F64;
            let sf = tb == 64;
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb < 32 && t.aux != CV_UNCHECKED {
                let raw = mf.new_vreg(false, 4);
                self.emit_raw1(mf, a::fcvtz(false, d, signed, 0, 0), raw, rn, 0);
                self.emit_clamp_lane(mf, dst, raw, tb, signed);
            } else {
                self.emit_raw1(
                    mf,
                    a::fcvtz(sf, d, signed, 0, 0),
                    dst,
                    rn,
                    if sf {
                        m::AIF_64
                    } else {
                        0u16
                    },
                );
            }
            return;
        }
    }

    pub(module) fn emit_clamp_lane(self: &Self, mf: &mut m::MirFn, dst: u32, src: u32, tb: u32, signed: bool) {
        let hi: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            (1u64 << tb as u64) - 1
        };
        let r_hi = mf.new_vreg(false, 4);
        self.emit_movi(mf, r_hi, hi, false, false);
        self.emit_raw(
            mf,
            a::addsub_reg(false, 1, true, a::ZR, 0, 0, 0, 0),
            m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
            m::NO_REG,
            src,
            r_hi,
            m::NO_REG,
            m::AIF_WFLAGS,
        );
        let mid = if signed {
            mf.new_vreg(false, 4)
        } else {
            dst
        };
        self.emit_raw2(
            mf,
            a::csel(
                false,
                0,
                0,
                0,
                0,
                0,
                if signed {
                    a::GT
                } else {
                    a::HI
                },
            ),
            mid,
            r_hi,
            src,
            m::AIF_RFLAGS,
        );
        if signed {
            let r_lo = mf.new_vreg(false, 4);
            self.emit_movi(mf, r_lo, ~hi & 0xFFFFFFFFu64, false, false);
            self.emit_raw(
                mf,
                a::addsub_reg(false, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                mid,
                r_lo,
                m::NO_REG,
                m::AIF_WFLAGS,
            );
            self.emit_raw2(mf, a::csel(false, 0, 0, 0, 0, 0, a::LT), dst, r_lo, mid, m::AIF_RFLAGS);
        }
    }

    fn lower_i128_conv(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        ft: u8,
        tt: u8,
    ) {
        let op = t.op;
        if op == O_TRUNC && ft == T_I128 {
            let (alo, _ahi) = self.val_i128(cr, mf, t.a);
            let dst = self.ensure_vreg(mf, i, tt);
            let tb = type_bits(tt, 8);
            if tb == 64 {
                self.emit_copy(mf, dst, alo, false, 8);
            } else if tb == 1 {
                self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), dst, alo, 0);
                self.clean[i as usize] = true;
            } else {
                self.emit_copy(mf, dst, alo, false, 4);
            }
            return;
        }
        if (op == O_ZEXT || op == O_SEXT) && tt == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let fb = type_bits(ft, 8);
            if op == O_ZEXT {
                if fb == 64 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_copy(mf, dlo, rn, false, 8);
                } else {
                    let rn = self.val_zext(cr, cfg, mf, t.a, ft);
                    self.emit_copy(mf, dlo, rn, false, 4);
                }
                self.emit_movi(mf, dhi, 0, true, false);
            } else {
                if fb == 64 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_copy(mf, dlo, rn, false, 8);
                } else {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw1(mf, a::sxt(true, 0, 0, fb), dlo, rn, m::AIF_64);
                }
                self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), dhi, dlo, m::AIF_64);
            }
            return;
        }
        if (op == O_SITOFP || op == O_UITOFP) && ft == T_I128 {
            let (alo, ahi) = self.val_i128(cr, mf, t.a);
            let dst = self.ensure_vreg(mf, i, tt);
            let d = tt == T_F64;
            self.emit_copy(mf, 0, alo, false, 8);
            self.emit_copy(mf, 1, ahi, false, 8);
            self.emit_libcall_i128(cr, cfg, mf, place::rt128_conv(op, ft, tt), 0x3u64, bit(m::FP_BASE));
            self.emit_copy(
                mf,
                dst,
                m::FP_BASE,
                true,
                if d {
                    8u8
                } else {
                    4u8
                },
            );
            return;
        }
        if (op == O_FPTOSI || op == O_FPTOUI) && tt == T_I128 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let fd = ft == T_F64;
            self.emit_copy(
                mf,
                m::FP_BASE,
                rn,
                true,
                if fd {
                    8u8
                } else {
                    4u8
                },
            );
            self.emit_libcall_i128(cr, cfg, mf, place::rt128_conv(op, ft, tt), bit(m::FP_BASE), 0x3u64);
            self.emit_copy(mf, dlo, 0, false, 8);
            self.emit_copy(mf, dhi, 1, false, 8);
            return;
        }
        if op == O_BITCAST {
            if ft == T_I128 && tt == T_I128 {
                let (alo, ahi) = self.val_i128(cr, mf, t.a);
                let (dlo, dhi) = self.ensure_i128(mf, i);
                self.emit_copy(mf, dlo, alo, false, 8);
                self.emit_copy(mf, dhi, ahi, false, 8);
            }
        }
    }

    // ---- Memory operations (`O_PTRADD`, `O_LOAD`, `O_STORE`, `O_MEMCPY`, `O_MEMSET`, atomics) ----

    pub(module) fn lower_ptradd(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let dst = self.ensure_vreg(mf, i, T_PTR);
        let scale = scale_of(t) as u64;
        let c_off = (t.c as i32) as i64;
        let mut kv: u64 = 0;
        let is_const = t.b == VNONE || cr.const_of(t.b, &mut kv);
        if is_const {
            let delta = if t.b == VNONE {
                c_off
            } else {
                c_off.wrapping_add((kv as i64).wrapping_mul(scale as i64))
            };
            if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SLOTADDR {
                let st = cr.b().insts[t.a as usize];
                let tot = cr.slot_off[st.a as usize] as i64 + delta;
                if tot >= -0x7FFFFFF0i64 && tot <= 0x7FFFFFF0i64 {
                    self.emit_adroff(mf, dst, m::MEM_SP_SLOT, tot as i32, true);
                    return;
                }
            }
            let base = self.val_reg(cr, cfg, mf, t.a);
            if delta == 0 {
                self.emit_copy(mf, dst, base, false, 8);
                return;
            }
            if delta >= -0x7FFFFFF0i64 && delta <= 0x7FFFFFF0i64 {
                self.emit_adroff(mf, dst, base, delta as i32, false);
                return;
            }
            let off_r = mf.new_vreg(false, 8);
            self.emit_movi(mf, off_r, delta as u64, true, false);
            self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, 0), dst, base, off_r, m::AIF_64);
            return;
        }
        let is_pow2 = scale != 0 && (scale & scale - 1) == 0;
        let sh = if is_pow2 {
            scale.trailing_zeros() as u32
        } else {
            99u32
        };
        // Direct `add xD, sp, xM, uxtx/uxtw/sxtw #sh` when base is `O_SLOTADDR` at offset 0.
        if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SLOTADDR {
            let s = cr.b().insts[t.a as usize].a as usize;
            if (s >= self.salias_ptr.len() || self.salias_ptr[s] == m::NO_REG) && cr.slot_off[s] == 0 && is_pow2 && sh <= 4 {
                let mid = if c_off != 0 {
                    mf.new_vreg(false, 8)
                } else {
                    dst
                };
                let mut ix_v = t.b;
                let mut opt_ext: u32 = 3; // uxtx
                if (ix_v & (VPARAM | VFLAG)) == 0 {
                    let bt = cr.b().insts[ix_v as usize];
                    if (bt.op == O_ZEXT || bt.op == O_SEXT) && cr.vt(bt.a) == T_I32 {
                        ix_v = bt.a;
                        opt_ext = if bt.op == O_ZEXT {
                            2
                        } else {
                            6
                        };
                    }
                }
                let ix = if opt_ext == 3 && type_bits(cr.vt(ix_v), 8) < 64 {
                    self.val_sext(cr, cfg, mf, ix_v, cr.vt(ix_v), true)
                } else {
                    self.val_reg(cr, cfg, mf, ix_v)
                };
                let id = self.emit_raw(
                    mf,
                    a::addsub_ext(true, 0, false, 0, a::SP, 0, opt_ext, sh),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    mid,
                    ix,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64,
                );
                mf.insts.index_mut(id as usize).base = m::MEM_SP_SLOT;
                if c_off != 0 {
                    self.emit_adroff(mf, dst, mid, t.c as i32, false);
                }
                return;
            }
        }
        let base = self.val_reg(cr, cfg, mf, t.a);
        let mid = if c_off != 0 {
            mf.new_vreg(false, 8)
        } else {
            dst
        };
        let mut done = false;
        if (t.b & (VPARAM | VFLAG)) == 0 {
            let bt = cr.b().insts[t.b as usize];
            if (bt.op == O_ZEXT || bt.op == O_SEXT) && cr.vt(bt.a) == T_I32 {
                let ix = self.val_reg(cr, cfg, mf, bt.a);
                let opt: u32 = if bt.op == O_ZEXT {
                    2
                } else {
                    6
                };
                if is_pow2 && sh <= 4 {
                    self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, opt, sh), mid, base, ix, m::AIF_64);
                    done = true;
                } else if cfg.opt_tail && scale <= 24 && scale.count_ones() == 2 {
                    let s1 = scale.trailing_zeros() as u32;
                    let s2 = (scale & scale - 1).trailing_zeros() as u32;
                    let t0 = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, opt, s1), t0, base, ix, m::AIF_64);
                    self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, opt, s2), mid, t0, ix, m::AIF_64);
                    done = true;
                } else if !is_pow2 && scale <= 0xFFFFFFFFu64 {
                    let sr = mf.new_vreg(false, 8);
                    self.emit_movi(mf, sr, scale, false, false);
                    self.emit_raw3(mf, a::maddl(bt.op == O_SEXT, 0, 0, 0, 0), mid, ix, sr, base, m::AIF_64);
                    done = true;
                }
            }
        }
        if !done {
            let ity = cr.vt(t.b);
            let ib = type_bits(ity, 8);
            let ix = if ib < 64 {
                self.val_sext(cr, cfg, mf, t.b, ity, true)
            } else {
                self.val_reg(cr, cfg, mf, t.b)
            };
            if scale == 1 {
                self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, 0), mid, base, ix, m::AIF_64);
            } else if is_pow2 && sh < 64 {
                self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, sh), mid, base, ix, m::AIF_64);
            } else if !self.try_lower_mul_add_const(mf, true, false, mid, base, ix, scale) {
                let sr = mf.new_vreg(false, 8);
                self.emit_movi(mf, sr, scale, true, false);
                self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), mid, ix, sr, base, m::AIF_64);
            }
        }
        if c_off != 0 {
            self.emit_adroff(mf, dst, mid, t.c as i32, false);
        }
    }

    // Whether a recent store (within 16 instructions, hopping up to 4 single-predecessor or hot loop-latch
    // blocks) wrote part of `[lo, lo + pair_size)` off `addr` without writing the exact same full range.
    const fn store_fwd_hazard(self: &Self, cr: &place::Core, i: u32, addr: Value, lo: i64, pair_size: i64) bool {
        let b = cr.b();
        let hi = lo + pair_size;
        let half = pair_size / 2;
        let start_bi = cr.lv.def_blk[i as usize];
        let mut bi = start_bi;
        let mut cur = i;
        let mut stop_at = b.blocks[bi as usize].start;
        let mut wrapped = false;
        let mut budget: u32 = 16;
        for _ in 0..4u32 {
            let bk = b.blocks[bi as usize];
            while cur > stop_at {
                cur -= 1;
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                let s = b.insts[cur as usize];
                if s.op == O_STORE {
                    if s.a == addr {
                        let slo = (s.c as i32) as i64;
                        let ssz = type_bytes(cr.vt(s.b), cr.ptr) as i64;
                        if slo < hi && lo < slo + ssz {
                            if slo == lo && ssz == pair_size {
                                return false;
                            }
                            if ssz == half && (slo == lo || slo == lo + half) {
                                let want = if slo == lo {
                                    lo + half
                                } else {
                                    lo
                                };
                                let mut exact_pair = false;
                                if cur > bk.start {
                                    let p = b.insts[(cur - 1) as usize];
                                    if p.op == O_STORE && p.a == addr && (p.c as i32) as i64 == want && type_bytes(
                                        cr.vt(p.b),
                                        cr.ptr,
                                    ) as i64 == half {
                                        exact_pair = true;
                                    }
                                }
                                if !exact_pair && cur + 1 < bk.start + bk.len {
                                    let n = b.insts[(cur + 1) as usize];
                                    if n.op == O_STORE && n.a == addr && (n.c as i32) as i64 == want && type_bytes(
                                        cr.vt(n.b),
                                        cr.ptr,
                                    ) as i64 == half {
                                        exact_pair = true;
                                    }
                                }
                                if exact_pair {
                                    return false;
                                }
                            }
                            return true;
                        }
                    }
                    continue;
                }
                if s.op == O_CALL || s.op == O_CALLIND || s.op == O_MEMCPY || s.op == O_MEMSET || s.op == O_ASM || s.op == O_FENCE {
                    return false;
                }
            }
            if wrapped || budget == 0 || (bi + 1) as usize >= cr.lv.pat.len() {
                return false;
            }
            let p0 = cr.lv.pat[bi as usize];
            let p1 = cr.lv.pat[(bi + 1) as usize];
            let mut prev = NONE;
            if p1 - p0 == 1 {
                prev = cr.lv.preds[p0 as usize];
            } else if bi as usize < cr.lv.inner.len() && cr.lv.inner[bi as usize] == bi {
                let mut nl: u32 = 0;
                for q in p0..p1 {
                    let pr = cr.lv.preds[q as usize];
                    if (b.blocks[pr as usize].flags & BLOCK_RARE) != 0 {
                        continue;
                    }
                    let mut l = cr.lv.inner[pr as usize];
                    let mut inside = false;
                    for _ in 0..b.blocks.len() {
                        if l == NONE {
                            break;
                        }
                        if l == bi {
                            inside = true;
                            break;
                        }
                        l = cr.lv.parent[l as usize];
                    }
                    if inside {
                        prev = pr;
                        nl += 1;
                    }
                }
                if nl != 1 {
                    prev = NONE;
                }
            }
            if prev == NONE {
                return false;
            }
            bi = prev;
            let pbk = b.blocks[bi as usize];
            cur = if pbk.len != 0 {
                pbk.start + pbk.len - 1
            } else {
                pbk.start
            };
            if bi == start_bi {
                wrapped = true;
                stop_at = i + 1;
            } else {
                stop_at = pbk.start;
            }
        }
        return false;
    }

    pub(module) fn lower_load(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        let vol = (t.aux & MEM_VOLATILE) != 0;
        let mut fl: u16 = if vol {
            m::AIF_VOLATILE | m::AIF_NO_LDP
        } else {
            0u16
        };
        let disp = t.c as i32;

        if ty == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 8, false, false);
            if !vol {
                let mut ins = m::minit(m::AI_LDP, 8);
                ins.dst = dlo;
                ins.dst2 = dhi;
                ins.base = ad.base;
                ins.disp = ad.disp;
                ins.fl = m::AIF_64;
                self.push_ins(mf, ins);
            } else {
                self.emit_load(mf, dlo, ad.base, ad.disp, 8, false, false, fl);
                self.emit_load(mf, dhi, ad.base, ad.disp + 8, 8, false, false, fl);
            }
            return;
        }
        if is_mem_ty(ty) {
            if i == self.ret_load {
                return;
            }
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 16, false, false);
            if ad.base == m::MEM_SP_SLOT && cr.load_in_place(i, ad.disp) {
                self.vslot[i as usize] = ad.disp;
                self.shared_mem[i as usize] = true;
                return;
            }
            let off = self.ensure_slot(cr, i, ty);
            self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, ad.base, ad.disp, type_bytes(ty, 8));
            return;
        }

        // Direct virtual-register read from an unspilled `L_REG` aggregate entry parameter.
        if !vol && (t.a & VPARAM) != 0 {
            let ax = self.vx(t.a) as usize;
            let pcnt = self.agg_part_cnt[ax];
            if pcnt != 0 {
                let pbase = self.agg_part_base[ax] as usize;
                let sz = type_bytes(ty, 8) as u8;
                let fp = is_fp_ty(ty);
                let dst = self.ensure_vreg(mf, i, ty);
                for q in 0..pcnt as usize {
                    let po = self.agg_part_off[pbase + q] as i32;
                    let ps = self.agg_part_sz[pbase + q] as i32;
                    if disp >= po && disp + sz as i32 <= po + ps {
                        let pvr = self.agg_part_vreg[pbase + q];
                        if self.agg_part_fp[pbase + q] != fp {
                            if disp == po && sz == ps as u8 && (sz == 4 || sz == 8) {
                                self.emit_raw1(
                                    mf,
                                    a::fmov_gv(sz == 8, fp, 0, 0),
                                    dst,
                                    pvr,
                                    if fp {
                                        m::AIF_FP
                                    } else if sz == 8 {
                                        m::AIF_64
                                    } else {
                                        0u16
                                    },
                                );
                                if !fp && sz <= 4 {
                                    self.clean[i as usize] = true;
                                }
                                return;
                            }
                            continue;
                        }
                        if disp == po && sz == ps as u8 {
                            self.emit_copy(
                                mf,
                                dst,
                                pvr,
                                fp,
                                if fp {
                                    sz
                                } else if sz > 4 {
                                    8u8
                                } else {
                                    4u8
                                },
                            );
                        } else if !fp {
                            let b_off = ((disp - po) * 8) as u32;
                            let b_wid = sz as u32 * 8;
                            self.emit_raw1(
                                mf,
                                a::bitfield(ps > 4, 2, 0, 0, b_off, b_off + b_wid - 1),
                                dst,
                                pvr,
                                if ps > 4 {
                                    m::AIF_64
                                } else {
                                    0u16
                                },
                            );
                        }
                        if !fp && sz <= 4 {
                            self.clean[i as usize] = true;
                        }
                        return;
                    }
                }
            }
        }

        let sz = type_bytes(ty, 8) as u8;
        let fp = is_fp_ty(ty);
        let dst = self.ensure_vreg(mf, i, ty);
        let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, sz, !vol, !vol);
        if ad.kind == 2 {
            let mut ins = m::minit(m::AI_LOAD_SYM, sz);
            ins.dst = dst;
            ins.disp = ad.disp;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else if ad.kind == 1 {
            let mut ins = m::minit(m::AI_LOAD_IX, sz);
            ins.dst = dst;
            ins.base = ad.base;
            ins.idx = ad.idx;
            ins.sub = ad.sub;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else {
            if !vol && (sz == 4 || sz == 8 || sz == 16) {
                let s64 = sz as i64;
                if self.store_fwd_hazard(cr, i, t.a, disp, 2 * s64) || self.store_fwd_hazard(
                    cr,
                    i,
                    t.a,
                    disp as i64 - s64,
                    2 * s64,
                ) {
                    fl |= m::AIF_NO_LDP;
                }
            }
            self.emit_load(mf, dst, ad.base, ad.disp, sz, fp, false, fl);
        }
        if !fp && sz <= 4 {
            self.clean[i as usize] = true;
        }
    }

    pub(module) fn try_relay_agg_arg(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        v: Value,
        loc: ab::ALoc,
        arg_mask: &mut u64,
    ) bool {
        let b = cr.b();
        if cr.lv.relay.len() == 0 || (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_SLOTADDR {
            return false;
        }
        let s = b.insts[v as usize].a;
        let (rlo, rhi) = cr.lv.relayed_of(i);
        let mut relayed = false;
        for rq_i in rlo..rhi {
            let rq = cr.lv.relayed[rq_i as usize];
            let st = b.insts[(rq & 0xFFFFFFFF) as usize];
            if b.insts[st.a as usize].a != s {
                continue;
            }
            let pq = place::arg_part(b, &cr.lay, cr.ptr, loc, st);
            if pq == NONE {
                continue;
            }
            relayed = true;
            let pa = cr.lay.parts[(loc.p0 + pq) as usize];
            let pr = if pa.v {
                m::FP_BASE + pa.reg as u32
            } else {
                pa.reg as u32
            };
            let sty = cr.vt(st.b);
            let sbytes = type_bytes(sty, 8);
            let sfp = is_fp_ty(sty);
            if sfp != pa.v {
                let sv = self.val_reg(cr, cfg, mf, st.b);
                self.emit_raw1(
                    mf,
                    a::fmov_gv(sbytes == 8, pa.v, 0, 0),
                    pr,
                    sv,
                    if pa.v {
                        m::AIF_FP
                    } else if sbytes == 8 {
                        m::AIF_64
                    } else {
                        0u16
                    },
                );
            } else {
                let sv = if !pa.v && sbytes < 4 {
                    self.val_zext(cr, cfg, mf, st.b, sty)
                } else {
                    self.val_reg(cr, cfg, mf, st.b)
                };
                let sz: u8 = if pa.v {
                    pa.size
                } else if sbytes == 8 {
                    8u8
                } else {
                    4u8
                };
                self.emit_copy(mf, pr, sv, pa.v, sz);
            }
            *arg_mask |= bit(pr);
        }
        return relayed;
    }

    pub(module) fn lower_store(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        bk: Block,
        i: u32,
        t: Inst,
    ) u32 {
        if i == self.into_store {
            return 0;
        }
        if i as usize < cr.lv.relay.len() && cr.lv.relay[i as usize] != NONE {
            return 0;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SLOTADDR {
            let s = cr.b().insts[t.a as usize].a as usize;
            if s < self.salias_x.len() && self.salias_x[s] != NONE && self.salias_x[s] != place::SLOT_RET && self.salias_x[s] == self.vx(
                t.b,
            ) {
                return 0;
            }
        }
        let ty = cr.vt(t.b);
        if self.has_ret_stores && i as usize < cr.rstore.len() && cr.rstore[i as usize] != 0 {
            let q = cr.rstore[i as usize] - 1;
            let pa = cr.self_lay.parts[(cr.self_lay.ret.p0 + q) as usize];
            let sv = self.val_reg(cr, cfg, mf, t.b);
            if is_fp_ty(ty) && !pa.v {
                let dv = mf.new_vreg(false, 8);
                self.emit_raw1(
                    mf,
                    a::fmov_gv(type_bytes(ty, 8) == 8, false, 0, 0),
                    dv,
                    sv,
                    if type_bytes(ty, 8) == 8 {
                        m::AIF_64
                    } else {
                        0u16
                    },
                );
                self.ret_part_vreg[q as usize] = dv;
            } else if !is_fp_ty(ty) && pa.v {
                let dv = mf.new_vreg(true, pa.size);
                self.emit_raw1(mf, a::fmov_gv(type_bytes(ty, 8) == 8, true, 0, 0), dv, sv, m::AIF_FP);
                self.ret_part_vreg[q as usize] = dv;
            } else {
                self.ret_part_vreg[q as usize] = sv;
            }
            return 0;
        }
        let vol = (t.aux & MEM_VOLATILE) != 0;
        let fl: u16 = if vol {
            m::AIF_VOLATILE | m::AIF_NO_LDP
        } else {
            0u16
        };
        let disp = t.c as i32;

        // Coalesce runs of 4*q consecutive 8-byte zero stores into `movi v31.2d, #0` + `stp q31, q31`.
        let mut zk: u64 = 1;
        if ty == T_I64 && !vol && cr.const_of(t.b, &mut zk) && zk == 0 {
            let b = cr.b();
            let end = bk.start + bk.len;
            let mut cnt: u32 = 1;
            let base_off = t.c as i32;
            while i + cnt < end {
                let u = b.insts[(i + cnt) as usize];
                let mut uk: u64 = 1;
                if u.op != O_STORE || u.a != t.a || u.aux != t.aux || cr.vt(u.b) != T_I64 || !cr.const_of(u.b, &mut uk) || uk != 0 || u.c as i32 != base_off + 8 * cnt as i32 {
                    break;
                }
                cnt += 1;
            }
            let quads = cnt / 4;
            if quads != 0 {
                let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 16, false, false);
                if ad.disp % 16 == 0 {
                    let near = ad.disp >= -1024 && ad.disp + 32 * (quads as i32 - 1) <= 1008;
                    if near || quads >= 2 && ad.disp >= 0 && ad.disp < 4096 {
                        let packed: i64 = ((ad.disp as u32) as u64) as i64;
                        let mut ins = m::minit(m::AI_MEMSET, 8);
                        ins.base = ad.base;
                        ins.disp = (32 * quads) as i32;
                        ins.imm_idx = mf.add_imm(packed);
                        ins.sub = if (t.aux & MEM_NONTEMPORAL) != 0 {
                            1u8
                        } else {
                            0u8
                        };
                        self.push_ins(mf, ins);
                        return 4 * quads - 1;
                    }
                }
            }
        }

        if ty == T_I128 {
            let (slo, shi) = self.val_i128(cr, mf, t.b);
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 8, false, false);
            if !vol {
                let mut ins = m::minit(m::AI_STP, 8);
                ins.src0 = slo;
                ins.src1 = shi;
                ins.base = ad.base;
                ins.disp = ad.disp;
                ins.fl = m::AIF_64;
                self.push_ins(mf, ins);
            } else {
                self.emit_store(mf, slo, ad.base, ad.disp, 8, false, fl);
                self.emit_store(mf, shi, ad.base, ad.disp + 8, 8, false, fl);
            }
            return 0;
        }
        if is_mem_ty(ty) {
            let sx = self.vx(t.b);
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 16, false, false);
            if self.ref_vreg[sx as usize] != m::NO_REG {
                self.emit_copy_slots(mf, ad.base, ad.disp, self.ref_vreg[sx as usize], 0, type_bytes(ty, 8));
            } else {
                let soff = self.vslot[sx as usize];
                self.emit_copy_slots(mf, ad.base, ad.disp, m::MEM_SP_SLOT, soff, type_bytes(ty, 8));
            }
            return 0;
        }

        let sz = type_bytes(ty, 8) as u8;
        let fp = is_fp_ty(ty);
        let mut zk0: u64 = 1;
        let src = if !fp && cr.const_of(t.b, &mut zk0) && (zk0 & mask_of(type_bits(ty, 8))) == 0 {
            a::ZR
        } else {
            self.val_reg(cr, cfg, mf, t.b)
        };
        let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, sz, !vol, !vol);
        if ad.kind == 2 {
            let mut ins = m::minit(m::AI_STORE_SYM, sz);
            ins.src0 = src;
            ins.disp = ad.disp;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else if ad.kind == 1 {
            let mut ins = m::minit(m::AI_STORE_IX, sz);
            ins.src0 = src;
            ins.base = ad.base;
            ins.idx = ad.idx;
            ins.sub = ad.sub;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else {
            self.emit_store(mf, src, ad.base, ad.disp, sz, fp, fl);
        }
        return 0;
    }

    fn make_mem_fast_stub(self: &Self, cr: &mut place::Core, cfg: &m::MirCfg, kind: usize, name: str) u32 {
        let sname = switch kind {
            0 => "__sc_out.mset0",
            1 => "__sc_out.mset",
            2 => "__sc_out.mcpy",
            _ => "__sc_out.mmov",
        };
        let o = cr.obj();
        let esym = o.sym(sname);
        if o.syms[esym as usize].sec != ob::NOSEC {
            return esym;
        }
        let mut ws = Vector::<u32>::new();
        let b_zero = ws.len() as u32;
        ws.push(a::cbz(true, false, 2, 0));
        let lim: u32 = if kind <= 1 {
            256u32
        } else if kind == 3 {
            64u32
        } else {
            256u32
        };
        ws.push(a::cmp_imm(true, 2, lim));
        let b_slow = ws.len() as u32;
        ws.push(a::bcond(a::HI, 0));
        if kind <= 1 {
            if kind == 0 {
                ws.push(0x6F00E41F); // movi v31.2d, #0
            } else {
                ws.push(0x4E010C00 | 1u32 << 5 | 31); // dup v31.16b, w1
            }
            ws.push(a::addsub_reg(true, 0, false, a::IP1, 0, 2, 0, 0));
            ws.push(a::cmp_imm(true, 2, 16));
            let b_lt16 = ws.len() as u32;
            ws.push(a::bcond(a::LO, 0));
            ws.push(a::cmp_imm(true, 2, 32));
            let b_gt32 = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            ws.push(a::ldst_uimm(a::M_VQ, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP1, -16));
            ws.push(a::RET);
            ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
            ws.push(a::cmp_imm(true, 2, 64));
            let b_gt64 = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, -32));
            ws.push(a::RET);
            ws[b_gt64 as usize] = a::repatch(ws[b_gt64 as usize], ((ws.len() as u32 - b_gt64) * 4) as i32);
            ws.push(a::sub_imm(true, a::IP1, a::IP1, 64));
            let loop_at = ws.len() as u32;
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 32));
            ws.push(a::ldstp(a::M_VQ, false, 1, 31, 31, 0, 64));
            ws.push(a::addsub_reg(true, 1, true, a::ZR, 0, a::IP1, 0, 0));
            ws.push(a::bcond(a::LO, ((loop_at as i64 - ws.len() as i64) * 4) as i32));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, 32));
            ws.push(a::RET);
            ws[b_lt16 as usize] = a::repatch(ws[b_lt16 as usize], ((ws.len() as u32 - b_lt16) * 4) as i32);
            let b_lt8 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 3, 0));
            ws.push(a::ldst_uimm(a::M_VD, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VD, false, 31, a::IP1, -8));
            ws.push(a::RET);
            ws[b_lt8 as usize] = a::repatch(ws[b_lt8 as usize], ((ws.len() as u32 - b_lt8) * 4) as i32);
            let b_lt4 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 2, 0));
            ws.push(a::ldst_uimm(a::M_VS, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VS, false, 31, a::IP1, -4));
            ws.push(a::RET);
            ws[b_lt4 as usize] = a::repatch(ws[b_lt4 as usize], ((ws.len() as u32 - b_lt4) * 4) as i32);
            let b_lt2 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 1, 0));
            ws.push(a::ldst_uimm(a::M_VH, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VH, false, 31, a::IP1, -2));
            ws.push(a::RET);
            ws[b_lt2 as usize] = a::repatch(ws[b_lt2 as usize], ((ws.len() as u32 - b_lt2) * 4) as i32);
            ws.push(a::ldst_uimm(a::M_VB, false, 31, 0, 0));
        } else {
            let overlap = kind == 3;
            ws.push(a::addsub_reg(true, 0, false, a::IP0, 0, 2, 0, 0));
            ws.push(a::addsub_reg(true, 0, false, a::IP1, 1, 2, 0, 0));
            ws.push(a::cmp_imm(true, 2, 16));
            let b_lt16 = ws.len() as u32;
            ws.push(a::bcond(a::LO, 0));
            ws.push(a::cmp_imm(true, 2, 32));
            let b_gt32 = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            ws.push(a::ldst_uimm(a::M_VQ, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VQ, true, 31, a::IP1, -16));
            ws.push(a::ldst_uimm(a::M_VQ, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP0, -16));
            ws.push(a::RET);
            ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
            let mut b_gt64 = NONE;
            if !overlap {
                ws.push(a::cmp_imm(true, 2, 64));
                b_gt64 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
            }
            ws.push(a::ldstp(a::M_VQ, true, 2, 28, 29, 1, 0));
            ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, a::IP1, -32));
            ws.push(a::ldstp(a::M_VQ, false, 2, 28, 29, 0, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, a::IP0, -32));
            ws.push(a::RET);
            if !overlap {
                ws[b_gt64 as usize] = a::repatch(ws[b_gt64 as usize], ((ws.len() as u32 - b_gt64) * 4) as i32);
                ws.push(a::sub_imm(true, a::IP0, a::IP0, 64));
                ws.push(a::sub_imm(true, a::IP1, a::IP1, 64));
                let loop_at = ws.len() as u32;
                ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, 1, 32));
                ws.push(a::ldstp(a::M_VQ, true, 1, 28, 29, 1, 64));
                ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, 0, 32));
                ws.push(a::ldstp(a::M_VQ, false, 1, 28, 29, 0, 64));
                ws.push(a::addsub_reg(true, 1, true, a::ZR, 0, a::IP0, 0, 0));
                ws.push(a::bcond(a::LO, ((loop_at as i64 - ws.len() as i64) * 4) as i32));
                ws.push(a::ldstp(a::M_VQ, true, 2, 28, 29, a::IP1, 0));
                ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, a::IP1, 32));
                ws.push(a::ldstp(a::M_VQ, false, 2, 28, 29, a::IP0, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, a::IP0, 32));
                ws.push(a::RET);
            }
            ws[b_lt16 as usize] = a::repatch(ws[b_lt16 as usize], ((ws.len() as u32 - b_lt16) * 4) as i32);
            let b_lt8 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 3, 0));
            ws.push(a::ldst_uimm(a::M_VD, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VD, true, 31, a::IP1, -8));
            ws.push(a::ldst_uimm(a::M_VD, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VD, false, 31, a::IP0, -8));
            ws.push(a::RET);
            ws[b_lt8 as usize] = a::repatch(ws[b_lt8 as usize], ((ws.len() as u32 - b_lt8) * 4) as i32);
            let b_lt4 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 2, 0));
            ws.push(a::ldst_uimm(a::M_VS, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VS, true, 31, a::IP1, -4));
            ws.push(a::ldst_uimm(a::M_VS, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VS, false, 31, a::IP0, -4));
            ws.push(a::RET);
            ws[b_lt4 as usize] = a::repatch(ws[b_lt4 as usize], ((ws.len() as u32 - b_lt4) * 4) as i32);
            let b_lt2 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 1, 0));
            ws.push(a::ldst_uimm(a::M_VH, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VH, true, 31, a::IP1, -2));
            ws.push(a::ldst_uimm(a::M_VH, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VH, false, 31, a::IP0, -2));
            ws.push(a::RET);
            ws[b_lt2 as usize] = a::repatch(ws[b_lt2 as usize], ((ws.len() as u32 - b_lt2) * 4) as i32);
            ws.push(a::ldst_uimm(a::M_VB, true, 30, 1, 0));
            ws.push(a::ldst_uimm(a::M_VB, false, 30, 0, 0));
        }
        ws[b_zero as usize] = a::repatch(ws[b_zero as usize], ((ws.len() as u32 - b_zero) * 4) as i32);
        ws.push(a::RET);
        let slow_at = ws.len() as u32;
        ws[b_slow as usize] = a::repatch(ws[b_slow as usize], ((slow_at - b_slow) * 4) as i32);
        let mut slow_rel = slow_at;
        if kind == 0 {
            let r_hi: u8 = ast::pick(cfg.elf, 18u8, 16u8);
            ws.push(a::ldstp(a::M_X, false, 3, 29, 30, a::SP, -144));
            ws.push(a::ldstp(a::M_X, false, 2, 1, 2, a::SP, 16));
            ws.push(a::ldstp(a::M_X, false, 2, 3, 4, a::SP, 32));
            ws.push(a::ldstp(a::M_X, false, 2, 5, 6, a::SP, 48));
            ws.push(a::ldstp(a::M_X, false, 2, 7, 8, a::SP, 64));
            ws.push(a::ldstp(a::M_X, false, 2, 9, 10, a::SP, 80));
            ws.push(a::ldstp(a::M_X, false, 2, 11, 12, a::SP, 96));
            ws.push(a::ldstp(a::M_X, false, 2, 13, 14, a::SP, 112));
            ws.push(a::ldstp(a::M_X, false, 2, 15, r_hi, a::SP, 128));
            ws.push(a::mov_reg(false, 1, a::ZR));
            slow_rel = ws.len() as u32;
            ws.push(a::bl(0));
            ws.push(a::ldstp(a::M_X, true, 2, 15, r_hi, a::SP, 128));
            ws.push(a::ldstp(a::M_X, true, 2, 13, 14, a::SP, 112));
            ws.push(a::ldstp(a::M_X, true, 2, 11, 12, a::SP, 96));
            ws.push(a::ldstp(a::M_X, true, 2, 9, 10, a::SP, 80));
            ws.push(a::ldstp(a::M_X, true, 2, 7, 8, a::SP, 64));
            ws.push(a::ldstp(a::M_X, true, 2, 5, 6, a::SP, 48));
            ws.push(a::ldstp(a::M_X, true, 2, 3, 4, a::SP, 32));
            ws.push(a::ldstp(a::M_X, true, 2, 1, 2, a::SP, 16));
            ws.push(a::ldstp(a::M_X, true, 1, 29, 30, a::SP, 144));
            ws.push(a::RET);
        } else {
            ws.push(a::b(0));
        }
        let ext = o.sym(name);
        let sz = (ws.len() * 4) as u32;
        let at = o.define(esym, ob::S_TEXT, 4, sz, ob::SF_FUNC);
        o.put_words(ob::S_TEXT, &ws);
        o.reloc(ob::S_TEXT, a::R_BRANCH26, at as u32 + slow_rel * 4, ext, 0);
        self.emit_thunk_frame(o, cfg, esym, sz);
        return esym;
    }

    pub(module) fn lower_memcpy_memset(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let mut n: u64 = 0;
        let is_const_n = cr.const_of(t.c, &mut n);
        let is_set = t.op == O_MEMSET;
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if is_set && self.has_ret_stores {
            let b = cr.b();
            let rt = b.pool[b.sig as usize + 2];
            if (rt & AGG) != 0 && cr.self_lay.ret.kind == ab::L_REG {
                let ret_v = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
                if t.a == ret_v {
                    let mut kb: u64 = 0;
                    let _ = cr.const_of(t.b, &mut kb);
                    let pat = (kb & 0xFF) * 0x0101010101010101u64;
                    let rl = cr.self_lay.ret;
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        if !pa.v {
                            let sf = pa.size == 8;
                            let bits = pa.size as u32 * 8;
                            let val = if bits >= 64 {
                                pat
                            } else {
                                pat & (1u64 << bits as u64) - 1
                            };
                            let dv = mf.new_vreg(false, 8);
                            self.emit_movi(mf, dv, val, sf, true);
                            self.ret_part_vreg[q as usize] = dv;
                        } else {
                            let dv = mf.new_vreg(true, pa.size);
                            let w = if pa.size == 4 {
                                pat & 0xFFFFFFFFu64
                            } else {
                                pat
                            };
                            self.emit_fmovi(mf, dv, w, pat, pa.size, true);
                            self.ret_part_vreg[q as usize] = dv;
                        }
                    }
                    return;
                }
            }
        }
        if is_const_n && n == 0 {
            return;
        }
        let inline_lim = if overlap {
            place::MEM_INLINE
        } else {
            256u64
        };
        if is_const_n && n <= inline_lim {
            let da = self.resolve_addr(cr, cfg, mf, t.a, 0, 8, false, false);
            if is_set {
                let mut kb: u64 = 0;
                let cbyte: u32 = if cr.const_of(t.b, &mut kb) {
                    (kb & 0xFF) as u32
                } else {
                    0x100u32
                };
                let packed: i64 = ((da.disp as u32) as u64 | cbyte as u64 << 32) as i64;
                let mut ins = m::minit(m::AI_MEMSET, 8);
                ins.base = da.base;
                ins.disp = n as i32;
                ins.imm_idx = mf.add_imm(packed);
                if cbyte == 0x100u32 {
                    ins.src0 = self.val_reg(cr, cfg, mf, t.b);
                }
                self.push_ins(mf, ins);
                return;
            }
            let sa = self.resolve_addr(cr, cfg, mf, t.b, 0, 8, false, false);
            if !overlap || n <= 16 && (n & n - 1) == 0 {
                self.emit_copy_slots(mf, da.base, da.disp, sa.base, sa.disp, n as u32);
                return;
            }
            // Overlapping inline copy (<= 128B): load all chunks into vregs first, then store all.
            let mut regs = Vector::<(u32, u8, bool, u32)>::new();
            let mut at: u32 = 0;
            while at as u64 < n {
                let left = n as u32 - at;
                let step: u8 = if left >= 16 {
                    16
                } else if left >= 8 {
                    8
                } else if left >= 4 {
                    4
                } else if left >= 2 {
                    2
                } else {
                    1
                };
                let fp = step == 16;
                let r = mf.new_vreg(fp, step);
                self.emit_load(mf, r, sa.base, sa.disp + at as i32, step, fp, false, 0);
                regs.push((r, step, fp, at));
                at += step;
            }
            for q in 0..regs.len() {
                let (r, step, fp, off) = regs[q];
                self.emit_store(mf, r, da.base, da.disp + off as i32, step, fp, 0);
            }
            return;
        }
        let name = gc::mem_block_name(t, overlap);
        if !cfg.pm && cr.mem_tail(i, t) {
            let r0 = self.val_reg(cr, cfg, mf, t.a);
            let r1 = self.val_reg(cr, cfg, mf, t.b);
            let r2 = self.val_reg(cr, cfg, mf, t.c);
            self.emit_copy(mf, 0, r0, false, 8);
            self.emit_copy(
                mf,
                1,
                r1,
                false,
                if is_set {
                    4u8
                } else {
                    8u8
                },
            );
            self.emit_copy(mf, 2, r2, false, 8);
            let os = cr.obj().sym(name);
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: os,
                    arg_mask: 0x7u64,
                    ret_mask: 0,
                    clob_mask: self.default_call_clob(cfg),
                    is_indirect: false,
                    is_noret: false,
                    is_term_noret: false,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: false,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_TAILCALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            self.tail_ret = i + 1;
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return;
        }
        if !is_const_n && !cr.rare(i) {
            let mut kb: u64 = 0;
            let kind: usize = if is_set {
                if cr.const_of(t.b, &mut kb) && (kb & 0xFF) == 0 {
                    0usize
                } else {
                    1usize
                }
            } else {
                if overlap {
                    3usize
                } else {
                    2usize
                }
            };
            let esym = self.make_mem_fast_stub(cr, cfg, kind, name);
            let r0 = self.val_reg(cr, cfg, mf, t.a);
            let r2 = self.val_reg(cr, cfg, mf, t.c);
            let argm: u64 = if kind == 0 {
                self.emit_copy(mf, 0, r0, false, 8);
                self.emit_copy(mf, 2, r2, false, 8);
                bit(0) | bit(2)
            } else {
                let r1 = self.val_reg(cr, cfg, mf, t.b);
                self.emit_copy(mf, 0, r0, false, 8);
                self.emit_copy(
                    mf,
                    1,
                    r1,
                    false,
                    if is_set {
                        4u8
                    } else {
                        8u8
                    },
                );
                self.emit_copy(mf, 2, r2, false, 8);
                0x7u64
            };
            let clob: u64 = if kind == 0 {
                bit(0) | bit(a::IP0) | bit(a::IP1) | bit(a::LR) | 0xFFFF_00FFu64 << 32
            } else {
                self.default_call_clob(cfg)
            };
            mf.has_call = true;
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: esym,
                    arg_mask: argm,
                    ret_mask: 0,
                    clob_mask: clob,
                    is_indirect: false,
                    is_noret: false,
                    is_term_noret: false,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: false,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_CALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            if self.cur_mblk == 0 {
                self.entry_called = true;
            }
            return;
        }
        // Call `memcpy` / `memset` / `memmove`.
        let r0 = self.val_reg(cr, cfg, mf, t.a);
        let r1 = self.val_reg(cr, cfg, mf, t.b);
        let r2 = self.val_reg(cr, cfg, mf, t.c);
        self.emit_copy(mf, 0, r0, false, 8);
        self.emit_copy(
            mf,
            1,
            r1,
            false,
            if is_set {
                4u8
            } else {
                8u8
            },
        );
        self.emit_copy(mf, 2, r2, false, 8);
        self.emit_libcall_i128(cr, cfg, mf, name, 0x7u64, 0x1u64);
    }

    pub(module) fn lower_atomic(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let op = t.op;
        if op == O_FENCE {
            let mut ins = m::minit(m::AI_FENCE, 8);
            ins.sub = (t.aux & 7) as u8;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return;
        }
        let ty = if op == O_ALOAD || op == O_ARMW {
            t.ty
        } else {
            cr.vt(t.b)
        };
        let bytes = type_bytes(ty, 8) as u8;
        let ord = (t.aux & 7) as u8;
        let ord_fail = (t.aux >> 3 & 7) as u8;
        let mut rmw_op = (t.aux >> 4) as u8;
        let mut fold_sub = false;
        let mut fold_neg_k: u64 = 0;
        if cfg.cpu.lse && op == O_ARMW && rmw_op == RMW_SUB as u8 {
            let mut k: u64 = 0;
            if cr.const_of(t.b, &mut k) {
                rmw_op = RMW_ADD as u8;
                fold_neg_k = 0u64.wrapping_sub(k) & mask_of(type_bits(ty, 8));
                fold_sub = true;
            }
        }
        let ai = mf.atomics.len() as u32;
        mf.atomics.push(
            m::MirAtomic { op: op, rmw_op: rmw_op, ord: ord, ord_fail: ord_fail, bytes: bytes, has_lse: cfg.cpu.lse },
        );
        let mut ins = m::minit(m::AI_ATOMIC, bytes);
        ins.imm_idx = ai;
        ins.fl = m::AIF_VOLATILE;
        let disp: i32 = if op == O_ACAS {
            0i32
        } else {
            t.c as i32
        };
        let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, bytes, false, false);
        ins.base = ad.base;
        ins.disp = ad.disp;
        if op == O_ALOAD {
            ins.dst = self.ensure_vreg(mf, i, t.ty);
            if bytes < 4 {
                self.clean[i as usize] = true;
            }
        } else if op == O_ASTORE {
            ins.src0 = self.val_reg(cr, cfg, mf, t.b);
        } else if op == O_ARMW {
            ins.dst = self.ensure_vreg(mf, i, t.ty);
            ins.src0 = if fold_sub {
                let rv = mf.new_vreg(false, 8);
                self.emit_movi(mf, rv, fold_neg_k, bytes == 8, true);
                rv
            } else {
                self.val_reg(cr, cfg, mf, t.b)
            };
            if !cfg.cpu.lse {
                ins.fl |= m::AIF_EARLY_CLOB;
            }
            if bytes < 4 {
                self.clean[i as usize] = true;
            }
        } else if op == O_ACAS {
            ins.dst = self.ensure_vreg(mf, i, T_I8);
            ins.src0 = self.val_reg(cr, cfg, mf, t.b);
            ins.src1 = self.val_reg(cr, cfg, mf, t.c);
            ins.fl |= m::AIF_EARLY_CLOB | m::AIF_WFLAGS;
            self.clean[i as usize] = true;
        }
        self.push_ins(mf, ins);
        if op == O_ACAS {
            self.set_live_cmp(mf, i, a::EQ);
        }
    }
}
